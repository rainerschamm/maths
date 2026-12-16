import Mathlib

/-!
# S151, the analysis: the per-term bounds

Pure real analysis for `Maths/Statements/S148.lean` (monograph `thm:missed-anchor-and-seed`,
statement 151). The limit itself is in `Maths/Random/S151Final.lean`.

With `L = log₂ n`, for `a, b ≥ 1`, `a + b ≤ n`, `n' = n - a - b`, `m = a + b`:

`s151B n a b = 2^{-(b² + 2ab)} · min(n' 2^{-(2a+b)},
  C(θ, n') (1 - 2^{-m} + (2^θ - 1) 2^{-(2a+b)})^{n'})`

with `C(θ, N) = exp(-θ(1 + log(N/θ)))` (`s151C`) and `θ = s151θ n a b` chosen by region. The
probability part shows that the event for one pair `(V, S)` of sizes `(a, b)` has probability at
most `s151B n a b`; here each term `C(n,a) C(n-a,b) s151B n a b` is bounded:

* `s151_tangent`: `(1 - 2^{-r})^N ≤ C(θ, N) (2^θ)^r` (the tangent line of `exp(-N 2^{-r})`; it
  replaces the book's Chernoff bound and cap).
* region (i), `b ≥ 2L`: `≤ n^{-4}` (`s151_region1`);
* region (ii), `b < 2L`, `a ≥ n/3`: `≤ n 2^{L²/4 - n/3}` (pool non-empty, `s151_region2`);
* region (iii), `L² ≤ a < n/3`: `θ = 2a - L` (`s151_region3`);
* region (iv), `a < L²`, `a + b ≤ L - 2 log₂ L`: `θ = 0` (`s151_region4`);
* region (v), `a < L²`, `b < 2L`, `a + b > L - 2 log₂ L`: `≤ exp(κ L + 200 (log L + 1)²)`
  (`s151g2`, `κ = ln(8/9)`), by `s151_region5a` (`b > L`), `s151_region5b` (`a < log₂ L + 4`,
  the book's Region II with `a` small; core inequality `s151_core_small`, whose worst case
  `a = 1` is the book's `2 + 2 ln γ - 3 ln 2 - 3γ/4 ≤ ln(8/9)`) and `s151_region5c`
  (`a ≥ log₂ L + 4`, the book's Region III and Region II with `a` large; core inequality
  `s151_core_large`, rate `-(ln 2 / 2) L`).
* `s151_term_le`, `s151_sum_le`: for `n` with `s151Good n`, the whole sum is at most
  `n² g₁(n) + 2 L³ g₂(L)`.
-/

namespace Modal.Random

open Finset Filter Topology Real

/-- `L = log₂ n`. -/
noncomputable def s151L (n : ℕ) : ℝ := Real.logb 2 n

/-- The tangent constant `C(θ, N) = exp(-θ(1 + log(N/θ)))`. -/
noncomputable def s151C (θ N : ℝ) : ℝ := Real.exp (-(θ * (1 + Real.log (N / θ))))

/-- The choice of `θ` by region. -/
noncomputable def s151θ (n a b : ℕ) : ℝ :=
  if 2 * s151L n ≤ b then 0
  else if s151L n ^ 2 ≤ a then 2 * a - s151L n
  else if (a + b : ℝ) ≤ s151L n - 2 * Real.logb 2 (s151L n) then 0
  else if s151L n < b then 0
  else max 0 (2 * a + b + Real.logb 2 (s151L n) - s151L n)

/-- The bound for one pair of sizes. -/
noncomputable def s151B (n a b : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (b * b + 2 * a * b) *
    min (((n - a - b : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b))
      (s151C (s151θ n a b) ((n - a - b : ℕ) : ℝ) *
        (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ (s151θ n a b) - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
          ^ (n - a - b))

/-- The tangent-line bound replacing Chernoff: `exp(-N 2^{-r}) ≤ C(θ, N) (2^θ)^r`, from
`exp z ≥ 1 + z` with `z = log(N/θ) - r log 2`. -/
lemma s151_tangent_exp {N : ℝ} (hN : 0 < N) {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) :
    Real.exp (-(N * (1 / 2 : ℝ) ^ r)) ≤ s151C θ N * ((2 : ℝ) ^ θ) ^ r := by
  rcases hθ.eq_or_lt with h0 | hpos
  · subst h0
    simp only [s151C, zero_mul, neg_zero, Real.exp_zero, Real.rpow_zero, one_pow, mul_one]
    have : 0 ≤ N * (1 / 2 : ℝ) ^ r := by positivity
    exact Real.exp_le_one_iff.2 (by linarith)
  · have h2 : ((2 : ℝ) ^ θ) ^ r = Real.exp (θ * r * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul]
      ring_nf
    have hz : Real.exp (Real.log (N / θ) - r * Real.log 2) = N / θ * (1 / 2 : ℝ) ^ r := by
      rw [Real.exp_sub, Real.exp_log (div_pos hN hpos), Real.exp_natCast_mul, Real.exp_log
        (by norm_num : (0 : ℝ) < 2)]
      rw [div_pow, one_pow]; field_simp
    have h1 := Real.add_one_le_exp (Real.log (N / θ) - r * Real.log 2)
    rw [hz] at h1
    have h3 : θ * (Real.log (N / θ) - r * Real.log 2 + 1) ≤ N * (1 / 2 : ℝ) ^ r := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      calc θ * (Real.log (N / θ) - r * Real.log 2 + 1) ≤ θ * (N / θ * (1 / 2 : ℝ) ^ r) := this
        _ = N * (1 / 2 : ℝ) ^ r := by field_simp
    rw [s151C, h2, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)

/-- The tangent-line bound for `(1 - 2^{-r})^N`. -/
lemma s151_tangent (N : ℕ) (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) :
    (1 - (1 / 2 : ℝ) ^ r) ^ N ≤ s151C θ N * ((2 : ℝ) ^ θ) ^ r := by
  refine le_trans ?_ (s151_tangent_exp (by exact_mod_cast hN) hθ r)
  have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ r := by
    have : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc (1 - (1 / 2 : ℝ) ^ r) ^ N ≤ (Real.exp (-(1 / 2 : ℝ) ^ r)) ^ N :=
        pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) N
    _ = Real.exp (-((N : ℝ) * (1 / 2 : ℝ) ^ r)) := by
        rw [← Real.exp_natCast_mul]; ring_nf

lemma s151C_nonneg (θ N : ℝ) : 0 ≤ s151C θ N := (Real.exp_pos _).le

lemma s151L_nonneg (n : ℕ) : 0 ≤ s151L n := by
  unfold s151L
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma s151θ_nonneg (n a b : ℕ) (ha : 1 ≤ a) : 0 ≤ s151θ n a b := by
  have hL := s151L_nonneg n
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  unfold s151θ
  split_ifs with h1 h2
  · exact le_refl 0
  · rcases le_or_gt (s151L n) 1 with h | h
    · linarith
    · nlinarith
  · exact le_refl 0
  · exact le_refl 0
  · exact le_max_left _ _

/-! ## Elementary facts -/

lemma s151_choose_le (n a b : ℕ) :
    (n.choose a : ℝ) * ((n - a).choose b : ℝ) ≤ ((n : ℝ) ^ a / a.factorial) *
      ((n : ℝ) ^ b / b.factorial) := by
  have h1 : (n.choose a : ℝ) ≤ (n : ℝ) ^ a / a.factorial := Nat.choose_le_pow_div a n
  have h2 : ((n - a).choose b : ℝ) ≤ ((n - a : ℕ) : ℝ) ^ b / b.factorial :=
    Nat.choose_le_pow_div b (n - a)
  have h3 : ((n - a : ℕ) : ℝ) ^ b / b.factorial ≤ (n : ℝ) ^ b / b.factorial :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.sub_le n a) b) (by positivity)
  exact mul_le_mul h1 (h2.trans h3) (by positivity) (by positivity)

lemma s151B_le_left (n a b : ℕ) :
    s151B n a b ≤ (1 / 2 : ℝ) ^ (b * b + 2 * a * b) *
      (((n - a - b : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b)) :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

lemma s151B_le_right (n a b : ℕ) :
    s151B n a b ≤ (1 / 2 : ℝ) ^ (b * b + 2 * a * b) *
      (s151C (s151θ n a b) ((n - a - b : ℕ) : ℝ) *
        (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ (s151θ n a b) - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
          ^ (n - a - b)) :=
  mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)

lemma s151B_nonneg (n b : ℕ) {a : ℕ} (ha : 1 ≤ a) : 0 ≤ s151B n a b := by
  have hθ := s151θ_nonneg n a b ha
  have h1 : (1 : ℝ) ≤ 2 ^ s151θ n a b := Real.one_le_rpow (by norm_num) hθ
  have h2 : (1 / 2 : ℝ) ^ (a + b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : 0 ≤ ((2 : ℝ) ^ s151θ n a b - 1) * (1 / 2 : ℝ) ^ (2 * a + b) :=
    mul_nonneg (by linarith) (by positivity)
  unfold s151B
  refine mul_nonneg (by positivity) (le_min (by positivity) (mul_nonneg (s151C_nonneg _ _)
    (pow_nonneg (by linarith) _)))

lemma s151_two_pow_L {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ s151L n = n := by
  unfold s151L
  exact Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)

/-- `n^k = 2^{L k}`. -/
lemma s151_n_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (n : ℝ) ^ k = (2 : ℝ) ^ (s151L n * k) := by
  rw [Real.rpow_mul (by norm_num), s151_two_pow_L hn, Real.rpow_natCast]

lemma s151_half_pow (k : ℕ) : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-! ## Region (i): `b ≥ 2L` -/

lemma s151_region1 {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hb2 : 2 * s151L n ≤ b) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤ (1 / (n : ℝ)) ^ 4 := by
  have hθ : s151θ n a b = 0 := by simp only [s151θ, hb2, ↓reduceIte]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : s151B n a b ≤ (1 / 2 : ℝ) ^ (b * b + 2 * a * b) := by
    refine (s151B_le_right n a b).trans ?_
    rw [hθ]
    have hC : s151C 0 ((n - a - b : ℕ) : ℝ) = 1 := by simp [s151C]
    rw [hC, Real.rpow_zero, sub_self, zero_mul, add_zero, one_mul]
    refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ ?_ ?_)
    · have : (1 / 2 : ℝ) ^ (a + b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · have : 0 < (1 / 2 : ℝ) ^ (a + b) := by positivity
      linarith
  have hch := s151_choose_le n a b
  -- `n^b 2^{-b²} ≤ n^{-b}` and `n^a 2^{-2ab} ≤ n^{-3a}`
  have h2b : (n : ℝ) ^ 2 ≤ 2 ^ b := by
    rw [← s151_two_pow_L hn, ← Real.rpow_natCast, ← Real.rpow_natCast 2 b,
      ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hkey : (n : ℝ) ^ a * (n : ℝ) ^ b * (1 / 2 : ℝ) ^ (b * b + 2 * a * b) ≤
      (1 / (n : ℝ)) ^ 4 := by
    have hpos : (0 : ℝ) < n := by linarith
    have e1 : (1 / 2 : ℝ) ^ (b * b + 2 * a * b) = ((1 / 2 : ℝ) ^ b) ^ b *
        (((1 / 2 : ℝ) ^ b) ^ 2) ^ a := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    have hhb : (1 / 2 : ℝ) ^ b ≤ 1 / (n : ℝ) ^ 2 := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h2b
    have hhb0 : 0 ≤ (1 / 2 : ℝ) ^ b := by positivity
    have hA : (n : ℝ) ^ b * ((1 / 2 : ℝ) ^ b) ^ b ≤ (1 / (n : ℝ)) ^ b := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ b
      calc (n : ℝ) * (1 / 2 : ℝ) ^ b ≤ n * (1 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hhb hpos.le
        _ = 1 / n := by field_simp
    have hB' : (n : ℝ) ^ a * (((1 / 2 : ℝ) ^ b) ^ 2) ^ a ≤ ((1 / (n : ℝ)) ^ 3) ^ a := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ a
      calc (n : ℝ) * ((1 / 2 : ℝ) ^ b) ^ 2 ≤ n * (1 / (n : ℝ) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhb0 hhb 2) hpos.le
        _ = (1 / n) ^ 3 := by field_simp
    have hle1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hpos]; exact hn'
    have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
    calc (n : ℝ) ^ a * (n : ℝ) ^ b * (1 / 2 : ℝ) ^ (b * b + 2 * a * b)
        = ((n : ℝ) ^ b * ((1 / 2 : ℝ) ^ b) ^ b) *
          ((n : ℝ) ^ a * (((1 / 2 : ℝ) ^ b) ^ 2) ^ a) := by rw [e1]; ring
      _ ≤ (1 / (n : ℝ)) ^ b * ((1 / (n : ℝ)) ^ 3) ^ a :=
          mul_le_mul hA hB' (by positivity) (by positivity)
      _ ≤ (1 / (n : ℝ)) ^ 1 * ((1 / (n : ℝ)) ^ 3) ^ 1 :=
          mul_le_mul (pow_le_pow_of_le_one h0 hle1 hb)
            (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ h0 hle1) ha)
            (by positivity) (by positivity)
      _ = (1 / (n : ℝ)) ^ 4 := by ring
  calc ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b
      ≤ ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
          (1 / 2 : ℝ) ^ (b * b + 2 * a * b) :=
        mul_le_mul hch hB (s151B_nonneg n b ha) (by positivity)
    _ ≤ (n : ℝ) ^ a * (n : ℝ) ^ b * (1 / 2 : ℝ) ^ (b * b + 2 * a * b) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul (div_le_self (by positivity) ?_) (div_le_self (by positivity) ?_)
          (by positivity) (by positivity)
        · exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero a)
        · exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero b)
    _ ≤ _ := hkey

/-- `n^b 2^{-b²} ≤ 2^{L²/4}`. -/
lemma s151_nb_le {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    (n : ℝ) ^ b * (1 / 2 : ℝ) ^ (b * b) ≤ (2 : ℝ) ^ (s151L n ^ 2 / 4) := by
  rw [s151_n_pow hn, s151_half_pow, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  nlinarith [sq_nonneg (s151L n / 2 - b)]

/-! ## Region (ii): `b < 2L`, `a ≥ n/3` -/

lemma s151_region2 {n a b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (ha3 : n ≤ 3 * a) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤
      n * (2 : ℝ) ^ (s151L n ^ 2 / 4 - n / 3) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n.choose a : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n a
  have h2 : ((n - a).choose b : ℝ) ≤ (n : ℝ) ^ b := by
    have := Nat.choose_le_pow (n - a) b
    calc ((n - a).choose b : ℝ) ≤ ((n - a : ℕ) : ℝ) ^ b := by exact_mod_cast this
      _ ≤ (n : ℝ) ^ b := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.sub_le n a) b
  have h3 : ((n - a - b : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hB := s151B_le_left n a b
  have hsplit : (1 / 2 : ℝ) ^ (b * b + 2 * a * b) * (1 / 2 : ℝ) ^ (2 * a + b) ≤
      (1 / 2 : ℝ) ^ (b * b) * (1 / 2 : ℝ) ^ (4 * a) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have h4a : (1 / 2 : ℝ) ^ (4 * a) ≤ (2 : ℝ) ^ (-(4 * (n : ℝ) / 3)) := by
    rw [s151_half_pow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (n : ℝ) ≤ 3 * a := by exact_mod_cast ha3
    push_cast; linarith
  have hnb := s151_nb_le hn b
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
  calc ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b
      ≤ ((2 : ℝ) ^ n * (n : ℝ) ^ b) * ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) *
          ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b))) := by
        refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
          (hB.trans ?_) (s151B_nonneg n b (by
            rcases Nat.eq_zero_or_pos a with h | h
            · omega
            · exact h)) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity))
          (by positivity)
    _ = (n : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) ^ b *
          ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) * (1 / 2 : ℝ) ^ (2 * a + b))) := by ring
    _ ≤ (n : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) ^ b *
          ((1 / 2 : ℝ) ^ (b * b) * (2 : ℝ) ^ (-(4 * (n : ℝ) / 3)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsplit.trans ?_)
          (by positivity)) (by positivity)
        exact mul_le_mul_of_nonneg_left h4a (by positivity)
    _ = (n : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) ^ b * (1 / 2 : ℝ) ^ (b * b)) *
          (2 : ℝ) ^ (-(4 * (n : ℝ) / 3)) := by ring
    _ ≤ (n : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ (s151L n ^ 2 / 4) *
          (2 : ℝ) ^ (-(4 * (n : ℝ) / 3)) := by gcongr
    _ = n * (2 : ℝ) ^ (s151L n ^ 2 / 4 - n / 3) := by
        rw [h2n, mul_assoc (n : ℝ), mul_assoc (n : ℝ), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 2; ring

/-- `x^k / k! ≤ exp(k (1 + log(x/k)))`. -/
lemma s151_pow_div_fact {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k / k.factorial ≤ Real.exp (k * (1 + Real.log (x / k))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (le_of_lt hk') k
  have hxk : x ^ k = (x / k) ^ k * (k : ℝ) ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ hk'.ne']
  rw [hxk, mul_div_assoc]
  calc (x / k) ^ k * ((k : ℝ) ^ k / k.factorial) ≤ (x / k) ^ k * Real.exp k :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp (k * (1 + Real.log (x / k))) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (x / k) ^ k), Real.log_pow,
          ← Real.exp_add]
        ring_nf

/-- The base of the last factor, `(1 - 2^{-m} + (t - 1) c)^N ≤ exp(N((t - 1)c - 2^{-m}))`. -/
lemma s151_base_le {m N : ℕ} {t c : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ c) :
    (1 - (1 / 2 : ℝ) ^ m + (t - 1) * c) ^ N ≤
      Real.exp (N * ((t - 1) * c - (1 / 2 : ℝ) ^ m)) := by
  have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ m + (t - 1) * c := by
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ (t - 1) * c := mul_nonneg (by linarith) hc
    linarith
  calc (1 - (1 / 2 : ℝ) ^ m + (t - 1) * c) ^ N
      ≤ (Real.exp ((t - 1) * c - (1 / 2 : ℝ) ^ m)) ^ N := by
        refine pow_le_pow_left₀ h0 ?_ N
        have := Real.add_one_le_exp ((t - 1) * c - (1 / 2 : ℝ) ^ m)
        linarith
    _ = _ := by rw [← Real.exp_natCast_mul]

/-! ## Region (iii): `b < 2L`, `L² ≤ a < n/3` -/

lemma s151_region3 {n a b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hb2 : (b : ℝ) < 2 * s151L n)
    (haL : s151L n ^ 2 ≤ a) (ha3 : 3 * a < n) (hL1 : 1 ≤ s151L n)
    (hnL : 12 * s151L n ≤ n) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤
      Real.exp (1 + s151L n ^ 2 / 4 - 2 / 3 * (s151L n ^ 2 - s151L n)) := by
  have hθ : s151θ n a b = 2 * a - s151L n := by
    have h1 : ¬ (2 * s151L n ≤ b) := not_le.2 hb2
    simp only [s151θ, h1, haL, ↓reduceIte]
  set L := s151L n with hLdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hLa : L ≤ a := by nlinarith
  have ha1 : 1 ≤ a := by exact_mod_cast hL1.trans hLa
  have ha0 : (0 : ℝ) < a := by linarith
  set θ := s151θ n a b with hθdef
  have hθpos : 0 < θ := by rw [hθ]; linarith
  have ha3' : 3 * (a : ℝ) < n := by exact_mod_cast ha3
  have hab : a + b ≤ n := by
    have : (a : ℝ) + b ≤ n := by linarith
    exact_mod_cast this
  set N := ((n - a - b : ℕ) : ℝ) with hNdef
  have hNeq : N = n - a - b := by
    rw [hNdef, Nat.sub_sub, Nat.cast_sub hab]; push_cast; ring
  have hN : (n : ℝ) / 2 ≤ N := by rw [hNeq]; linarith
  -- the four factors
  have hF1 : (n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b) ≤
      Real.exp (a * (1 + Real.log (n / 4 / a))) := by
    have : (n : ℝ) ^ a * (1 / 2 : ℝ) ^ (2 * a * b) ≤ ((n : ℝ) / 4) ^ a := by
      have e : ((n : ℝ) / 4) ^ a = (n : ℝ) ^ a * (1 / 2 : ℝ) ^ (2 * a) := by
        rw [pow_mul, div_pow, div_eq_mul_inv, ← inv_pow]; norm_num
      rw [e]
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
      have h1 : (1 / 2 : ℝ) ^ (2 * a * b) ≤ (1 / 2 : ℝ) ^ (2 * a) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      exact mul_le_mul_of_nonneg_left h1 h0
    calc (n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b)
        = (n : ℝ) ^ a * (1 / 2 : ℝ) ^ (2 * a * b) / a.factorial := by ring
      _ ≤ ((n : ℝ) / 4) ^ a / a.factorial :=
          div_le_div_of_nonneg_right this (by positivity)
      _ ≤ _ := s151_pow_div_fact (by positivity) ha1
  have hF2 : (n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b) ≤
      Real.exp (L ^ 2 / 4) := by
    have h := s151_nb_le hn b
    have h2 : (2 : ℝ) ^ (L ^ 2 / 4) ≤ Real.exp (L ^ 2 / 4) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have := Real.log_two_lt_d9
      have : 0 ≤ L ^ 2 / 4 := by positivity
      nlinarith
    calc (n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b)
        ≤ (n : ℝ) ^ b * (1 / 2 : ℝ) ^ (b * b) := by
          refine mul_le_mul_of_nonneg_right (div_le_self (by positivity) ?_) (by positivity)
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero b)
      _ ≤ _ := h.trans h2
  have hF3 : s151C θ N ≤ Real.exp (θ * (Real.log (4 * a / n) - 1)) := by
    unfold s151C
    refine Real.exp_le_exp.2 ?_
    have hNθ : (n : ℝ) / (4 * a) ≤ N / θ := by
      rw [div_le_div_iff₀ (by positivity) hθpos]
      rw [hθ]; nlinarith
    have hlog : Real.log (n / (4 * a)) ≤ Real.log (N / θ) :=
      Real.log_le_log (by positivity) hNθ
    have e : Real.log (4 * a / n) = - Real.log (n / (4 * a)) := by
      rw [← Real.log_inv, inv_div]
    rw [e]
    nlinarith
  have hF4 : (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) ^
      (n - a - b) ≤ Real.exp 1 := by
    refine (s151_base_le (Real.one_le_rpow (by norm_num) hθpos.le) (by positivity)).trans ?_
    refine Real.exp_le_exp.2 ?_
    have h2θ : (2 : ℝ) ^ θ * (1 / 2 : ℝ) ^ (2 * a + b) = (1 / 2 : ℝ) ^ b / n := by
      rw [hθ, s151_half_pow, s151_half_pow, ← Real.rpow_add (by norm_num)]
      rw [show 2 * (a : ℝ) - L + -((2 * a + b : ℕ) : ℝ) = -(b : ℝ) + -L by push_cast; ring,
        Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) L, hLdef,
        s151_two_pow_L hn]
      ring
    have hb1 : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hNn : N ≤ n := by rw [hNeq]; linarith
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ (a + b) := by positivity
    have hc0 : 0 ≤ (1 / 2 : ℝ) ^ (2 * a + b) := by positivity
    have : ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) ≤ 1 / n := by
      have : (2 : ℝ) ^ θ * (1 / 2 : ℝ) ^ (2 * a + b) ≤ 1 / n := by
        rw [h2θ]; exact div_le_div_of_nonneg_right hb1 hnpos.le
      nlinarith
    have hN0 : 0 ≤ N := by positivity
    calc N * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) - (1 / 2 : ℝ) ^ (a + b))
        ≤ N * (1 / n) := by nlinarith
      _ ≤ 1 := by rw [mul_one_div, div_le_one hnpos]; exact hNn
  -- combine
  have hch := s151_choose_le n a b
  have hB := s151B_le_right n a b
  have he : (1 / 2 : ℝ) ^ (b * b + 2 * a * b) = (1 / 2 : ℝ) ^ (2 * a * b) *
      (1 / 2 : ℝ) ^ (b * b) := by rw [← pow_add]; ring_nf
  have hsum : a * (1 + Real.log (n / 4 / a)) + L ^ 2 / 4 + θ * (Real.log (4 * a / n) - 1) + 1
      ≤ 1 + L ^ 2 / 4 - 2 / 3 * (L ^ 2 - L) := by
    have e : Real.log (n / 4 / a) = - Real.log (4 * a / n) := by
      rw [← Real.log_inv, inv_div, div_div]
    rw [e]
    have hl : Real.log (4 * a / n) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4 * a / n)
      have : 4 * (a : ℝ) / n ≤ 4 / 3 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
      linarith
    rw [hθ]
    nlinarith
  calc ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b
      ≤ ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
          ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) * (s151C θ N *
            (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
              ^ (n - a - b))) :=
        mul_le_mul hch hB (s151B_nonneg n b ha1) (by positivity)
    _ = ((n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b)) *
          ((n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b)) * s151C θ N *
            (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
              ^ (n - a - b) := by rw [he]; ring
    _ ≤ Real.exp (a * (1 + Real.log (n / 4 / a))) * Real.exp (L ^ 2 / 4) *
          Real.exp (θ * (Real.log (4 * a / n) - 1)) * Real.exp 1 := by
        have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (a + b) +
            ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) := by
          have : (1 / 2 : ℝ) ^ (a + b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have : 0 ≤ ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) :=
            mul_nonneg (by linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hθpos.le])
              (by positivity)
          linarith
        have hA0 : 0 ≤ (n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b) := by positivity
        have hB0 : 0 ≤ (n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b) := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul hF1 hF2 hB0 (Real.exp_pos _).le) hF3
          (s151C_nonneg _ _) (by positivity)) hF4 (pow_nonneg h0 _) (by positivity)
    _ = Real.exp (a * (1 + Real.log (n / 4 / a)) + L ^ 2 / 4 +
          θ * (Real.log (4 * a / n) - 1) + 1) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 hsum

/-- `n^a/a! · n^b/b! · 2^{-(b²+2ab)} ≤ n^{a+b}`. -/
lemma s151_drop (n a b : ℕ) :
    (n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial) * (1 / 2 : ℝ) ^ (b * b + 2 * a * b)
      ≤ (n : ℝ) ^ (a + b) := by
  rw [pow_add (n : ℝ) a b]
  have h1 : (n : ℝ) ^ a / a.factorial ≤ (n : ℝ) ^ a :=
    div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos a))
  have h2 : (n : ℝ) ^ b / b.factorial ≤ (n : ℝ) ^ b :=
    div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos b))
  have h3 : (1 / 2 : ℝ) ^ (b * b + 2 * a * b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial) * (1 / 2 : ℝ) ^ (b * b + 2 * a * b)
      ≤ (n : ℝ) ^ a * (n : ℝ) ^ b * 1 :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
          (by positivity)
    _ = _ := by ring

lemma s151_fact_drop (n a b : ℕ) :
    (n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial) ≤ (n : ℝ) ^ (a + b) := by
  rw [pow_add (n : ℝ) a b]
  exact mul_le_mul (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos a)))
    (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos b)))
    (by positivity) (by positivity)

/-! ## Region (iv): `b < 2L`, `a < L²`, `a + b ≤ L - 2 log₂ L` -/

lemma s151_region4 {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb2 : (b : ℝ) < 2 * s151L n)
    (haL : (a : ℝ) < s151L n ^ 2) (hm : (a + b : ℝ) ≤ s151L n - 2 * Real.logb 2 (s151L n))
    (hL1 : 1 ≤ s151L n) (hL3 : s151L n ^ 3 ≤ n) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤
      Real.exp (Real.log 2 * s151L n ^ 2 - s151L n ^ 2 + 1) := by
  have hθ : s151θ n a b = 0 := by
    have h1 : ¬ (2 * s151L n ≤ b) := not_le.2 hb2
    have h2 : ¬ (s151L n ^ 2 ≤ a) := not_le.2 haL
    simp only [s151θ, h1, h2, hm, ↓reduceIte]
  set L := s151L n with hLdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hmL : ((a + b : ℕ) : ℝ) ≤ L := by push_cast; linarith
  have hab : a + b ≤ n := by
    have : (L : ℝ) ≤ n := by nlinarith
    exact_mod_cast hmL.trans this
  have hch := s151_choose_le n a b
  have hB := s151B_le_right n a b
  rw [hθ] at hB
  have hC : s151C 0 ((n - a - b : ℕ) : ℝ) = 1 := by simp [s151C]
  rw [hC, one_mul, Real.rpow_zero] at hB
  have hbase := s151_base_le (m := a + b) (N := n - a - b) (t := (2 : ℝ) ^ (0 : ℝ))
    (c := (1 / 2 : ℝ) ^ (2 * a + b)) (by rw [Real.rpow_zero]) (by positivity)
  rw [Real.rpow_zero, sub_self, zero_mul, zero_sub] at hbase
  -- `2^{-m} ≥ L² / n`
  have hpow : L ^ 2 / n ≤ (1 / 2 : ℝ) ^ (a + b) := by
    rw [s151_half_pow, ← s151_two_pow_L hn, div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
      ← hLdef]
    have hL2 : L ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 L) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by linarith), Real.rpow_two]
    rw [hL2, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast at hmL ⊢; linarith)
  have hN : ((n - a - b : ℕ) : ℝ) = n - (a + b : ℕ) := by
    rw [Nat.sub_sub, Nat.cast_sub hab]
  have hexp : -(((n - a - b : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a + b)) ≤ -(L ^ 2) + 1 := by
    rw [hN]
    have h1 : ((n : ℝ) - (a + b : ℕ)) * (L ^ 2 / n) ≤
        ((n : ℝ) - (a + b : ℕ)) * (1 / 2 : ℝ) ^ (a + b) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    have h2 : ((n : ℝ) - (a + b : ℕ)) * (L ^ 2 / n) ≥ L ^ 2 - 1 := by
      rw [sub_mul, mul_div_assoc', mul_div_cancel_left₀ _ hnpos.ne']
      have : ((a + b : ℕ) : ℝ) * (L ^ 2 / n) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hnpos]
        nlinarith
      linarith
    linarith
  have hnm : (n : ℝ) ^ (a + b) ≤ Real.exp (Real.log 2 * L ^ 2) := by
    rw [s151_n_pow hn, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [← hLdef]
    have h := mul_le_mul_of_nonneg_left hmL (by linarith : (0 : ℝ) ≤ L)
    have h' := mul_le_mul_of_nonneg_left h this.le
    nlinarith
  calc ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b
      ≤ ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
          ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) * (1 - (1 / 2 : ℝ) ^ (a + b) +
            (1 - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) ^ (n - a - b)) :=
        mul_le_mul hch hB (s151B_nonneg n b ha) (by positivity)
    _ = ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial) *
          (1 / 2 : ℝ) ^ (b * b + 2 * a * b)) * (1 - (1 / 2 : ℝ) ^ (a + b) +
            (1 - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) ^ (n - a - b) := by ring
    _ ≤ (n : ℝ) ^ (a + b) * Real.exp (((n - a - b : ℕ) : ℝ) * -(1 / 2 : ℝ) ^ (a + b)) := by
        refine mul_le_mul (s151_drop n a b) ?_ ?_ (by positivity)
        · simpa using hbase
        · have : (1 / 2 : ℝ) ^ (a + b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          simp only [sub_self, zero_mul, add_zero]
          exact pow_nonneg (by linarith) _
    _ ≤ Real.exp (Real.log 2 * L ^ 2) * Real.exp (-(L ^ 2) + 1) := by
        refine mul_le_mul hnm (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        linarith
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ## Region (v): the core inequalities -/

/-- `x (1 + log(U/x)) ≤ U`. -/
lemma s151_P1 {x U : ℝ} (hx : 0 < x) (hU : 0 < U) : x * (1 + Real.log (U / x)) ≤ U := by
  have h := Real.log_le_sub_one_of_pos (div_pos hU hx)
  have : x * (U / x) = U := by field_simp
  nlinarith

/-- Monotonicity: `b (1 + log(U/b)) ≤ L (1 + log(U/L))` for `0 < b ≤ L ≤ U`. -/
lemma s151_M {b L U : ℝ} (hb : 0 < b) (hbL : b ≤ L) (hLU : L ≤ U) :
    b * (1 + Real.log (U / b)) ≤ L * (1 + Real.log (U / L)) := by
  have hL : 0 < L := hb.trans_le hbL
  have hU : 0 < U := hL.trans_le hLU
  have h1 := Real.log_le_sub_one_of_pos (div_pos hL hb)
  have h2 : b * Real.log (L / b) ≤ L - b := by
    have : b * (L / b) = L := by field_simp
    nlinarith
  have h3 : 0 ≤ Real.log (U / L) := Real.log_nonneg (by rw [le_div_iff₀ hL]; linarith)
  rw [Real.log_div hU.ne' hb.ne', Real.log_div hU.ne' hL.ne']
  rw [Real.log_div hL.ne' hb.ne'] at h2
  rw [Real.log_div hU.ne' hL.ne'] at h3
  nlinarith

lemma s151_log5 : 2 * Real.log 2 + 1 / 5 ≤ Real.log 5 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
  have e : Real.log (4 / 5) = 2 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  linarith

/-- The book's exponent `κ = ln(8/9) = 3 ln 2 - 2 ln 3`. -/
noncomputable def s151κ : ℝ := 3 * Real.log 2 - 2 * Real.log 3

lemma s151_log3 : 2 * Real.log 2 - 1 / 3 ≤ Real.log 3 ∧ Real.log 3 ≤ 2 * Real.log 2 - 1 / 4 := by
  have e : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]; push_cast; ring
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  rw [show (4 : ℝ) / 3 = (3 / 4)⁻¹ by norm_num, Real.log_inv] at h2
  constructor <;> linarith

lemma s151κ_eq : s151κ = Real.log (8 / 9) := by
  rw [s151κ, Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring

/-- Crude bounds on `κ` used below. -/
lemma s151κ_bounds : Real.log 2 - 1 ≤ s151κ ∧ -(Real.log 2 / 2) ≤ s151κ ∧
    1.25 - 3 * Real.log 2 ≤ s151κ ∧ 2 - 6 * Real.log 2 ≤ s151κ ∧ s151κ < 0 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  obtain ⟨h1, h2⟩ := s151_log3
  unfold s151κ
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The bracket for `γ ≥ 1`: `2 + 2 log γ - 3aλ - γ(2^{-a} + 4^{-a}) ≤ ln(8/9)`. -/
lemma s151_bracket {γ : ℝ} (hγ : 0 < γ) {a : ℕ} (ha : 1 ≤ a) :
    2 + 2 * Real.log γ - 3 * a * Real.log 2 - γ * ((1 / 2 : ℝ) ^ a + (1 / 4 : ℝ) ^ a) ≤
      s151κ := by
  set c := (1 / 2 : ℝ) ^ a + (1 / 4 : ℝ) ^ a with hc
  have hc0 : 0 < c := by positivity
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  -- `2 log γ - γ c ≤ 2 log(2/c) - 2`
  have h1 : 2 * Real.log γ - γ * c ≤ 2 * Real.log (2 / c) - 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < γ * c / 2)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hγ.ne' hc0.ne'] at h
    rw [Real.log_div (by norm_num) hc0.ne']
    linarith
  suffices h2 : 2 * Real.log (2 / c) - 3 * a * Real.log 2 ≤ s151κ by linarith
  obtain ⟨h31, h32⟩ := s151_log3
  unfold s151κ
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · interval_cases a
    · have e : c = 3 / 4 := by rw [hc]; norm_num
      rw [e, show (2 : ℝ) / (3 / 4) = 2 ^ 3 / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast; linarith
    · have e : c = 5 / 16 := by rw [hc]; norm_num
      rw [e, show (2 : ℝ) / (5 / 16) = 2 ^ 5 / 5 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      have := s151_log5
      push_cast; linarith
  · have hca : (1 / 2 : ℝ) ^ a ≤ c := by
      have : 0 ≤ (1 / 4 : ℝ) ^ a := by positivity
      rw [hc]; linarith
    have h4 : Real.log (2 / c) ≤ (a + 1) * Real.log 2 := by
      have : 2 / c ≤ 2 ^ (a + 1) := by
        rw [div_le_iff₀ hc0]
        calc (2 : ℝ) = 2 ^ (a + 1) * (1 / 2) ^ a := by
              rw [pow_succ, one_div_pow, mul_comm, ← mul_assoc]; field_simp
          _ ≤ 2 ^ (a + 1) * c := mul_le_mul_of_nonneg_left hca (by positivity)
      calc Real.log (2 / c) ≤ Real.log (2 ^ (a + 1)) := Real.log_le_log (by positivity) this
        _ = (a + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have : (3 : ℝ) ≤ a := by exact_mod_cast h3
    nlinarith

/-- **The core inequality for small `a`.** -/
lemma s151_core_small {L U b : ℝ} {a : ℕ} (hL : 0 < L) (hU : 1 ≤ U) (hb : 0 < b)
    (hbL : b ≤ L) (ha : 1 ≤ a) {θ : ℝ}
    (hθ : θ = max 0 (2 * a + Real.logb 2 L - Real.logb 2 U)) :
    -(a * Real.log 2 * L) + b * (1 + Real.log (U / b)) - θ * Real.log 2 * L -
      U * (1 / 2 : ℝ) ^ a + ((2 : ℝ) ^ θ - 1) * U * (1 / 4 : ℝ) ^ a ≤
      s151κ * L := by
  obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := s151κ_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  have hU0 : 0 < U := by linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set γ := U / L with hγ
  have hγ0 : 0 < γ := div_pos hU0 hL
  have hUγ : U = γ * L := by rw [hγ]; field_simp
  have h4a : (4 : ℝ) ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
  have hq : (1 / 4 : ℝ) ^ a * 4 ^ a = 1 := by rw [← mul_pow]; norm_num
  rcases le_or_gt (2 * a + Real.logb 2 L - Real.logb 2 U) 0 with hneg | hpos
  · -- θ = 0: `U ≥ 4^a L`
    have hθ0 : θ = 0 := by rw [hθ]; exact max_eq_left hneg
    rw [hθ0, Real.rpow_zero, sub_self, zero_mul, zero_mul, zero_mul, zero_mul, add_zero,
      sub_zero]
    have hU4 : (4 : ℝ) ^ a * L ≤ U := by
      have hlb : Real.logb 2 ((4 : ℝ) ^ a * L) = 2 * a + Real.logb 2 L := by
        rw [Real.logb_mul (by positivity) hL.ne', h4a, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        push_cast; ring
      have : Real.logb 2 ((4 : ℝ) ^ a * L) ≤ Real.logb 2 U := by rw [hlb]; linarith
      exact (Real.logb_le_logb (by norm_num) (by positivity) hU0).1 this
    have h4 : (1 : ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
    have hLU : L ≤ U := by nlinarith
    have hM := s151_M hb hbL hLU
    have hlog : Real.log γ ≤ 2 * a * Real.log 2 + γ * (1 / 4 : ℝ) ^ a - 1 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < γ * (1 / 4 : ℝ) ^ a)
      rw [Real.log_mul hγ0.ne' (by positivity), Real.log_pow,
        show Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) by
          rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow];
          push_cast; ring] at h
      linarith
    have hγ4 : (4 : ℝ) ^ a ≤ γ := by rw [hγ, le_div_iff₀ hL]; exact hU4
    have h2a : (a : ℝ) + 1 ≤ 2 ^ a := by
      have := Nat.lt_two_pow_self (n := a)
      exact_mod_cast this
    have hhalf : (1 / 2 : ℝ) ^ a * 4 ^ a = 2 ^ a := by
      rw [← mul_pow]; norm_num
    -- `L (aλ + γ (4^{-a} - 2^{-a})) ≤ L (aλ + 1 - 2^a)`
    have hdiff : γ * ((1 / 4 : ℝ) ^ a - (1 / 2 : ℝ) ^ a) ≤ 1 - 2 ^ a := by
      have hneg' : (1 / 4 : ℝ) ^ a - (1 / 2 : ℝ) ^ a ≤ 0 := by
        have : (1 / 4 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ a :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) a
        linarith
      calc γ * ((1 / 4 : ℝ) ^ a - (1 / 2 : ℝ) ^ a)
          ≤ 4 ^ a * ((1 / 4 : ℝ) ^ a - (1 / 2 : ℝ) ^ a) :=
            mul_le_mul_of_nonpos_right hγ4 hneg'
        _ = 1 - 2 ^ a := by rw [mul_sub, mul_comm, hq, mul_comm, hhalf]
    have hlogγ : Real.log γ = Real.log U - Real.log L := Real.log_div hU0.ne' hL.ne'
    rw [Real.log_div hU0.ne' hL.ne', ← hlogγ] at hM
    have hUh : U * (1 / 2 : ℝ) ^ a = L * (γ * (1 / 2 : ℝ) ^ a) := by rw [hUγ]; ring
    rw [hUh]
    have hstep : b * (1 + Real.log (U / b)) ≤ L * (2 * a * Real.log 2 + γ * (1 / 4 : ℝ) ^ a) :=
      hM.trans (mul_le_mul_of_nonneg_left (by linarith) hL.le)
    have hfin : a * Real.log 2 + γ * ((1 / 4 : ℝ) ^ a - (1 / 2 : ℝ) ^ a) ≤ s151κ := by
      have : (a : ℝ) * Real.log 2 + 1 - 2 ^ a ≤ s151κ := by nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left hfin hL.le
    nlinarith
  · -- θ > 0
    have hθp : θ = 2 * a + Real.logb 2 L - Real.logb 2 U := by rw [hθ]; exact max_eq_right hpos.le
    have h2θ : (2 : ℝ) ^ θ * U * (1 / 4 : ℝ) ^ a = L := by
      rw [hθp, Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hL,
        Real.rpow_logb (by norm_num) (by norm_num) hU0]
      rw [show (2 * (a : ℝ)) = ((2 * a : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        ← h4a]
      field_simp
      rw [mul_comm, hq]
    have hθL : θ * Real.log 2 * L = L * (2 * a * Real.log 2 - Real.log γ) := by
      rw [hθp, hγ, Real.log_div hU0.ne' hL.ne', Real.logb, Real.logb]
      field_simp
      ring
    have hexp : -(a * Real.log 2 * L) + b * (1 + Real.log (U / b)) - θ * Real.log 2 * L -
        U * (1 / 2 : ℝ) ^ a + ((2 : ℝ) ^ θ - 1) * U * (1 / 4 : ℝ) ^ a =
        -(3 * a * Real.log 2 * L) + b * (1 + Real.log (U / b)) + L * Real.log γ + L -
          γ * L * ((1 / 2 : ℝ) ^ a + (1 / 4 : ℝ) ^ a) := by
      rw [hθL, sub_mul, sub_mul, h2θ, hUγ]; ring
    rw [hexp]
    rcases le_or_gt 1 γ with hγ1 | hγ1
    · have hLU : L ≤ U := by rw [hUγ]; nlinarith
      have hM := s151_M hb hbL hLU
      have hbr := s151_bracket hγ0 ha
      rw [← hγ] at hM
      nlinarith
    · have hP := s151_P1 hb hU0
      have hl := Real.log_le_sub_one_of_pos hγ0
      have hc : 0 ≤ γ * L * ((1 / 2 : ℝ) ^ a + (1 / 4 : ℝ) ^ a) := by positivity
      have h1 : L * Real.log γ ≤ L * (γ - 1) := mul_le_mul_of_nonneg_left hl hL.le
      have h2 : 3 * Real.log 2 * L ≤ 3 * a * Real.log 2 * L := by
        have := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ 3 * Real.log 2 * L)
        linarith
      have h3 : γ * L ≤ L := by nlinarith
      have hP' := hP.trans (le_of_eq hUγ)
      rcases Nat.lt_or_ge a 2 with ha2 | ha2
      · have ha1 : a = 1 := by omega
        subst ha1
        have hlg : Real.log γ ≤ 0 := Real.log_nonpos hγ0.le hγ1.le
        have hLlg : L * Real.log γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le hlg
        have hk3L : (1.25 - 3 * Real.log 2) * L ≤ s151κ * L :=
          mul_le_mul_of_nonneg_right hk3 hL.le
        norm_num at hc ⊢
        nlinarith
      · have h2' : 6 * Real.log 2 * L ≤ 3 * a * Real.log 2 * L := by
          have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 3 * Real.log 2 * L)
          linarith
        have hk4L : (2 - 6 * Real.log 2) * L ≤ s151κ * L :=
          mul_le_mul_of_nonneg_right hk4 hL.le
        linarith

/-- Convexity of `x log x`: `y - y log y - x + x log x ≤ (x - y) log x`. -/
lemma s151_conv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - y * Real.log y - x + x * Real.log x ≤ (x - y) * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have : y * (x / y) = x := by field_simp
  nlinarith

/-- **The core inequality for large `a`.** -/
lemma s151_core_large {L a b : ℝ} (hL : 1 ≤ L) (h8 : 8 * Real.logb 2 L ≤ L)
    (ha : Real.logb 2 L + 4 ≤ a) (hb : 1 ≤ b) (hbL : b ≤ L)
    (hab : L - 2 * Real.logb 2 L < a + b) {θ : ℝ} (hθ : θ = 2 * a + b + Real.logb 2 L - L)
    (hθL : Real.log θ ≤ Real.log 2 * L / 2) :
    a - a * Real.log a + b - b * Real.log b +
      Real.log 2 * (a * L + b * L - b ^ 2 - 2 * a * b) -
      θ * (1 + Real.log 2 * L - Real.log θ) - (2 : ℝ) ^ (L - a - b) + L ≤
      2 * Real.log θ + 1 + 4 * Real.log L - Real.log 2 * L / 2 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  set l2 := Real.log 2 with hl2
  set lg := Real.logb 2 L with hlg
  have hlgL : l2 * lg = Real.log L := by
    rw [hlg, Real.logb, hl2]; field_simp
  have hlg0 : 0 ≤ lg := Real.logb_nonneg (by norm_num) hL
  have hlnL : 0 ≤ Real.log L := Real.log_nonneg hL
  set s := L - a - b with hs
  have hs2 : s < 2 * lg := by rw [hs]; linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hθ4 : 4 ≤ θ := by rw [hθ]; linarith
  have hθ0 : 0 < θ := by linarith
  have hlθ : 0 ≤ Real.log θ := Real.log_nonneg (by linarith)
  set d := lg - s with hd
  have hθa : θ - a = d := by rw [hθ, hd, hs]; ring
  -- step 1
  have h1 := s151_conv hθ0 ha0
  rw [hθa] at h1
  -- step 3: `2^s = L 2^{-d}`
  have h2s : (2 : ℝ) ^ s = L * Real.exp (-(l2 * d)) := by
    rw [show s = lg + -d by rw [hd]; ring, Real.rpow_add (by norm_num), hlg,
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_def_of_pos (by norm_num), ← hl2]
    ring_nf
  have hexp1 : 1 - l2 * d ≤ Real.exp (-(l2 * d)) := by
    have := Real.add_one_le_exp (-(l2 * d)); linarith
  have hexp0 : 0 ≤ Real.exp (-(l2 * d)) := (Real.exp_pos _).le
  -- claim A
  have hA : d * Real.log θ + (l2 * s * L - L * Real.log L + L - (2 : ℝ) ^ s) ≤
      2 * Real.log θ := by
    have e : l2 * s * L - L * Real.log L + L - (2 : ℝ) ^ s =
        L * (1 - l2 * d - Real.exp (-(l2 * d))) := by
      rw [h2s, ← hlgL, hd]; ring
    rw [e]
    have hneg : L * (1 - l2 * d - Real.exp (-(l2 * d))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rcases le_or_gt d 2 with hd2 | hd2
    · have : d * Real.log θ ≤ 2 * Real.log θ := mul_le_mul_of_nonneg_right hd2 hlθ
      linarith
    · have h3 : L * (1 - l2 * d - Real.exp (-(l2 * d))) ≤ L * (1 - l2 * d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : d * (l2 * L - Real.log θ) ≥ 2 * (l2 * L - Real.log θ) :=
        mul_le_mul_of_nonneg_right hd2.le (by linarith)
      nlinarith
  -- claim B
  have hB : l2 * (b ^ 2 - b * L + 2 * b * s) + b - b * Real.log b ≤
      1 + 4 * Real.log L - l2 * L / 2 := by
    have e : b ^ 2 - b * L + 2 * b * s = -(b * (a - s)) := by rw [hs]; ring
    rw [e]
    rcases le_or_gt b (L / 2) with hbh | hbh
    · have has : L / 2 - 4 * lg ≤ a - s := by rw [hs]; linarith
      have has0 : 0 ≤ L / 2 - 4 * lg := by linarith
      have h5 : a - s ≤ b * (a - s) := by nlinarith
      have h6 : b - b * Real.log b ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 hb0)
        rw [Real.log_inv] at this
        have : b * b⁻¹ = 1 := by field_simp
        nlinarith
      have h7 : l2 * (L / 2 - 4 * lg) ≤ l2 * (a - s) := mul_le_mul_of_nonneg_left has hl0.le
      nlinarith
    · have hlb : Real.log (L / 2) ≤ Real.log b := Real.log_le_log (by linarith) hbh.le
      rw [Real.log_div (by linarith) (by norm_num)] at hlb
      have has : 4 - lg ≤ a - s := by rw [hs]; linarith
      have h7 : l2 * (4 - lg) ≤ l2 * (a - s) := mul_le_mul_of_nonneg_left has hl0.le
      have h8' : 1 - Real.log b - l2 * (a - s) ≤ 1 - 3 * l2 := by nlinarith
      have hneg : 1 - 3 * l2 < 0 := by linarith
      have h9 : b * (1 - Real.log b - l2 * (a - s)) ≤ b * (1 - 3 * l2) :=
        mul_le_mul_of_nonneg_left h8' hb0.le
      have h10 : b * (1 - 3 * l2) ≤ L / 2 * (1 - 3 * l2) :=
        mul_le_mul_of_nonpos_right hbh.le hneg.le
      nlinarith
  -- combine
  have hθL' : θ * (l2 * L) = l2 * (2 * a * L + b * L - L ^ 2) + L * Real.log L := by
    rw [hθ, ← hlgL]; ring
  have hkey : l2 * (a * L + b * L - b ^ 2 - 2 * a * b) - θ * (l2 * L) =
      l2 * s * L - L * Real.log L + l2 * (b ^ 2 - b * L + 2 * b * s) := by
    rw [hθL', hs]; ring
  nlinarith

/-! ## Region (v) -/

/-- The common target of region (v). -/
noncomputable def s151g2 (L : ℝ) : ℝ :=
  Real.exp (s151κ * L + 200 * (Real.log L + 1) ^ 2)

/-- The generic bound `T ≤ (n^a/a!)(n^b/b!) 2^{-(b²+2ab)} C(θ,N) Base^N`. -/
lemma s151_T_le (n a b : ℕ) (ha : 1 ≤ a) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤
      ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
        ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) * (s151C (s151θ n a b) ((n - a - b : ℕ) : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ (s151θ n a b) - 1) *
            (1 / 2 : ℝ) ^ (2 * a + b)) ^ (n - a - b))) :=
  mul_le_mul (s151_choose_le n a b) (s151B_le_right n a b) (s151B_nonneg n b ha)
    (by positivity)

/-- Region (v), `b > L`: `T ≤ 1/n ≤ g₂`. -/
lemma s151_region5a {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb2 : (b : ℝ) < 2 * s151L n)
    (haL : (a : ℝ) < s151L n ^ 2) (hm : s151L n - 2 * Real.logb 2 (s151L n) < a + b)
    (hbL : s151L n < b) (_hL1 : 1 ≤ s151L n) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤ s151g2 (s151L n) := by
  have hθ : s151θ n a b = 0 := by
    have h1 : ¬ (2 * s151L n ≤ b) := not_le.2 hb2
    have h2 : ¬ (s151L n ^ 2 ≤ a) := not_le.2 haL
    have h3 : ¬ ((a + b : ℝ) ≤ s151L n - 2 * Real.logb 2 (s151L n)) := not_le.2 hm
    simp only [s151θ, h1, h2, h3, hbL, ↓reduceIte]
  have hT := s151_T_le n a b ha
  rw [hθ, Real.rpow_zero, sub_self, zero_mul, add_zero] at hT
  have hC : s151C 0 ((n - a - b : ℕ) : ℝ) = 1 := by simp [s151C]
  rw [hC, one_mul] at hT
  have hbase : (1 - (1 / 2 : ℝ) ^ (a + b)) ^ (n - a - b) ≤ 1 := by
    have : (1 / 2 : ℝ) ^ (a + b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_le_one₀ (by have : 0 < (1 / 2 : ℝ) ^ (a + b) := by positivity
                          linarith) (by have : 0 < (1 / 2 : ℝ) ^ (a + b) := by positivity
                                        linarith)
  have hdrop := s151_drop n a b
  set L := s151L n with hLdef
  have hexp : (n : ℝ) ^ (a + b) * (1 / 2 : ℝ) ^ (b * b + 2 * a * b) ≤ (2 : ℝ) ^ (-L) := by
    rw [s151_n_pow hn, s151_half_pow, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    nlinarith
  have hfin : (2 : ℝ) ^ (-L) ≤ s151g2 L := by
    rw [Real.rpow_def_of_pos (by norm_num), s151g2]
    refine Real.exp_le_exp.2 ?_
    have h0 : 0 ≤ (Real.log L + 1) ^ 2 := sq_nonneg _
    have hk := s151κ_bounds.2.1
    have hl2 := Real.log_two_gt_d9
    have h1 : s151κ * L ≥ -(Real.log 2 / 2) * L := mul_le_mul_of_nonneg_right hk (by linarith)
    have h2 : Real.log 2 * -L ≤ -(Real.log 2 / 2) * L := by nlinarith
    linarith
  calc ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b
      ≤ ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
          ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) * (1 - (1 / 2 : ℝ) ^ (a + b)) ^ (n - a - b)) := hT
    _ ≤ ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
          ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) * 1) := by gcongr
    _ ≤ (n : ℝ) ^ (a + b) * (1 / 2 : ℝ) ^ (b * b + 2 * a * b) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (s151_fact_drop n a b) (by positivity)
    _ ≤ _ := hexp.trans hfin

lemma s151_k_half (k : ℕ) : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
  have h : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact h.le

lemma s151_logb_le {L : ℝ} (hL : 1 ≤ L) : Real.logb 2 L ≤ 3 / 2 * Real.log L := by
  have hl2 := Real.log_two_gt_d9
  have h0 : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

lemma s151_log_n {n : ℕ} (_hn : 1 ≤ n) : Real.log n = Real.log 2 * s151L n := by
  rw [s151L, Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma s151_err {a lU θ lL : ℝ} (ha : 0 ≤ a) (ha4 : a ≤ 4 * (lL + 1)) (hlU0 : 0 ≤ lU)
    (hlU : lU ≤ 3 * (lL + 1)) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 10 * (lL + 1)) (hlL : 0 ≤ lL)
    (hθlog : θ * Real.log θ ≤ θ * θ) :
    2 * a * lU + θ * Real.log θ + 1 ≤ 200 * (lL + 1) ^ 2 := by
  have h1 : a * lU ≤ (4 * (lL + 1)) * (3 * (lL + 1)) := mul_le_mul ha4 hlU hlU0 (by positivity)
  have h2 : θ * θ ≤ (10 * (lL + 1)) * (10 * (lL + 1)) := mul_le_mul hθ hθ hθ0 (by positivity)
  have h3 : 1 ≤ (lL + 1) ^ 2 := by nlinarith
  nlinarith

/-- Region (v), small `a`. -/
lemma s151_region5b {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN2 : 2 * (a + b) ≤ n)
    (hb2 : (b : ℝ) < 2 * s151L n) (haL : (a : ℝ) < s151L n ^ 2)
    (hm : s151L n - 2 * Real.logb 2 (s151L n) < a + b) (hbL : (b : ℝ) ≤ s151L n)
    (hasmall : (a : ℝ) < Real.logb 2 (s151L n) + 4) (hL1 : 1 ≤ s151L n) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤ s151g2 (s151L n) := by
  have hθ : s151θ n a b = max 0 (2 * a + b + Real.logb 2 (s151L n) - s151L n) := by
    have h1 : ¬ (2 * s151L n ≤ b) := not_le.2 hb2
    have h2 : ¬ (s151L n ^ 2 ≤ a) := not_le.2 haL
    have h3 : ¬ ((a + b : ℝ) ≤ s151L n - 2 * Real.logb 2 (s151L n)) := not_le.2 hm
    have h4 : ¬ (s151L n < b) := not_lt.2 hbL
    simp only [s151θ, h1, h2, h3, h4, ↓reduceIte]
  have hT := s151_T_le n a b ha
  have hln := s151_log_n hn
  set L := s151L n with hLdef
  set θ := s151θ n a b with hθdef
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlg0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hlnL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlgle := s151_logb_le hL1
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact le_max_left _ _
  -- `U = n 2^{-b} = 2^{L-b}`
  set U : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ b with hUdef
  have hU2 : U = (2 : ℝ) ^ (L - b) := by
    rw [hUdef, Real.rpow_sub (by norm_num), hLdef, s151_two_pow_L hn, Real.rpow_natCast,
      one_div_pow, mul_one_div]
  have hlogU : Real.log U = Real.log 2 * (L - b) := by
    rw [hU2, Real.log_rpow (by norm_num)]; ring
  have hlogbU : Real.logb 2 U = L - b := by
    rw [hU2, Real.logb_rpow (by norm_num) (by norm_num)]
  have hU1 : 1 ≤ U := by rw [hU2]; exact Real.one_le_rpow (by norm_num) (by linarith)
  have hU0 : 0 < U := by linarith
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hlogU3 : Real.log U ≤ 3 * (Real.log L + 1) := by
    rw [hlogU]
    have : L - b < 3 * Real.logb 2 L + 4 := by linarith
    have h' : Real.log 2 * Real.logb 2 L = Real.log L := by
      rw [Real.logb]; field_simp
    nlinarith
  -- the four factors
  have hF1 : (n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b) ≤
      Real.exp (a * (2 * Real.log U - Real.log n)) := by
    have e : (n : ℝ) ^ a * (1 / 2 : ℝ) ^ (2 * a * b) = Real.exp (a * (2 * Real.log U -
        Real.log n)) := by
      have hq : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * b) = U ^ 2 / n := by
        rw [hUdef]; field_simp; ring
      rw [show (1 / 2 : ℝ) ^ (2 * a * b) = ((1 / 2 : ℝ) ^ (2 * b)) ^ a by
          rw [← pow_mul]; ring_nf, ← mul_pow, hq,
        ← Real.exp_log (by positivity : (0 : ℝ) < (U ^ 2 / n) ^ a), Real.log_pow,
        Real.log_div (by positivity) hnpos.ne', Real.log_pow]
      push_cast; ring_nf
    rw [← e]
    calc (n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b)
        ≤ (n : ℝ) ^ a * (1 / 2 : ℝ) ^ (2 * a * b) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity)
            (Nat.one_le_cast.mpr (Nat.factorial_pos a))) (by positivity)
      _ = _ := rfl
  have hF2 : (n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b) ≤
      Real.exp (b * (1 + Real.log (U / b))) := by
    have e : (n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b) = U ^ b / b.factorial := by
      rw [hUdef, mul_pow, ← pow_mul]; ring
    rw [e]; exact s151_pow_div_fact hU0 hb
  have hNge : (n : ℝ) / 2 ≤ ((n - a - b : ℕ) : ℝ) := by
    have : a + b ≤ n := by omega
    rw [Nat.sub_sub, Nat.cast_sub this]
    have : (2 : ℝ) * (a + b : ℕ) ≤ n := by exact_mod_cast hN2
    push_cast at this ⊢; linarith
  have hF3 : s151C θ ((n - a - b : ℕ) : ℝ) ≤ Real.exp (-(θ * (Real.log n - Real.log θ))) := by
    unfold s151C
    refine Real.exp_le_exp.2 ?_
    rcases hθ0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hN0 : (0 : ℝ) < ((n - a - b : ℕ) : ℝ) := by linarith
      rw [Real.log_div hN0.ne' hpos.ne']
      have : Real.log n - 1 ≤ Real.log ((n - a - b : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hNge
        rw [Real.log_div hnpos.ne' (by norm_num)] at h1
        linarith
      nlinarith
  have hF4 : (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) ^
      (n - a - b) ≤ Real.exp (-(U * (1 / 2 : ℝ) ^ a) + 1 +
        ((2 : ℝ) ^ θ - 1) * U * (1 / 4 : ℝ) ^ a) := by
    have h1 : (1 : ℝ) ≤ 2 ^ θ := Real.one_le_rpow (by norm_num) hθ0
    refine (s151_base_le h1 (by positivity)).trans (Real.exp_le_exp.2 ?_)
    have hab : a + b ≤ n := by omega
    have hN : ((n - a - b : ℕ) : ℝ) = n - (a + b : ℕ) := by rw [Nat.sub_sub, Nat.cast_sub hab]
    have e1 : (n : ℝ) * (1 / 2 : ℝ) ^ (a + b) = U * (1 / 2 : ℝ) ^ a := by
      rw [hUdef, pow_add]; ring
    have e2 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b) = U * (1 / 4 : ℝ) ^ a := by
      rw [hUdef, pow_add, pow_mul]; norm_num; ring
    have hk := s151_k_half (a + b)
    have hc0 : 0 ≤ ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) :=
      mul_nonneg (by linarith) (by positivity)
    have hNn : ((n - a - b : ℕ) : ℝ) ≤ n := by
      rw [hN]; have : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by positivity
      linarith
    rw [hN] at hNn ⊢
    have := mul_le_mul_of_nonneg_right hNn hc0
    calc ((n : ℝ) - (a + b : ℕ)) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) -
          (1 / 2 : ℝ) ^ (a + b))
        = ((n : ℝ) - (a + b : ℕ)) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) -
          (n : ℝ) * (1 / 2 : ℝ) ^ (a + b) + ((a + b : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a + b) := by ring
      _ ≤ (n : ℝ) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) -
          (n : ℝ) * (1 / 2 : ℝ) ^ (a + b) + 1 := by linarith
      _ = _ := by
          rw [e1, show (n : ℝ) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) =
            ((2 : ℝ) ^ θ - 1) * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b)) by ring, e2]; ring
  -- the core
  have hcore := s151_core_small (L := L) (U := U) (b := b) (a := a) (by linarith) hU1
    (by linarith) hbL ha (θ := θ) (by rw [hθ, hlogbU]; congr 1; ring)
  -- the errors
  have hθle : θ ≤ 10 * (Real.log L + 1) := by
    rw [hθ]
    refine max_le (by positivity) ?_
    have : (b : ℝ) - L ≤ 0 := by linarith
    nlinarith
  have hθlog : θ * Real.log θ ≤ θ * θ := by
    rcases hθ0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hpos).trans (by linarith))
        hθ0
  have ha4 : (a : ℝ) ≤ 4 * (Real.log L + 1) := by linarith
  have herr : 2 * a * Real.log U + θ * Real.log θ + 1 ≤ 200 * (Real.log L + 1) ^ 2 :=
    s151_err (by positivity) ha4 hlogU0 hlogU3 hθ0 hθle hlnL hθlog
  -- combine
  have hprod : ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
      ((1 / 2 : ℝ) ^ (b * b + 2 * a * b) * (s151C θ ((n - a - b : ℕ) : ℝ) *
        (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
          ^ (n - a - b))) =
      ((n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b)) *
        ((n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b)) * s151C θ ((n - a - b : ℕ) : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
            ^ (n - a - b) := by
    rw [show b * b + 2 * a * b = 2 * a * b + b * b by ring, pow_add]; ring
  have h0b : 0 ≤ 1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) := by
    have : (1 / 2 : ℝ) ^ (a + b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) :=
      mul_nonneg (by linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hθ0])
        (by positivity)
    linarith
  refine hT.trans ?_
  rw [hprod]
  calc ((n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b)) *
        ((n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b)) * s151C θ ((n - a - b : ℕ) : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
            ^ (n - a - b)
      ≤ Real.exp (a * (2 * Real.log U - Real.log n)) *
          Real.exp (b * (1 + Real.log (U / b))) *
          Real.exp (-(θ * (Real.log n - Real.log θ))) *
          Real.exp (-(U * (1 / 2 : ℝ) ^ a) + 1 + ((2 : ℝ) ^ θ - 1) * U * (1 / 4 : ℝ) ^ a) := by
        have hA0 : 0 ≤ (n : ℝ) ^ a / a.factorial * (1 / 2 : ℝ) ^ (2 * a * b) := by positivity
        have hB0 : 0 ≤ (n : ℝ) ^ b / b.factorial * (1 / 2 : ℝ) ^ (b * b) := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul hF1 hF2 hB0 (Real.exp_pos _).le) hF3
          (s151C_nonneg _ _) (by positivity)) hF4 (pow_nonneg h0b _) (by positivity)
    _ = Real.exp (a * (2 * Real.log U - Real.log n) + b * (1 + Real.log (U / b)) -
          θ * (Real.log n - Real.log θ) - U * (1 / 2 : ℝ) ^ a + 1 +
            ((2 : ℝ) ^ θ - 1) * U * (1 / 4 : ℝ) ^ a) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ s151g2 L := by
        rw [s151g2]
        refine Real.exp_le_exp.2 ?_
        rw [hln]
        have e : (a : ℝ) * (2 * Real.log U - Real.log 2 * L) + b * (1 + Real.log (U / b)) -
            θ * (Real.log 2 * L - Real.log θ) - U * (1 / 2 : ℝ) ^ a + 1 +
              ((2 : ℝ) ^ θ - 1) * U * (1 / 4 : ℝ) ^ a =
            (-(a * Real.log 2 * L) + b * (1 + Real.log (U / b)) - θ * Real.log 2 * L -
              U * (1 / 2 : ℝ) ^ a + ((2 : ℝ) ^ θ - 1) * U * (1 / 4 : ℝ) ^ a) +
            (2 * a * Real.log U + θ * Real.log θ + 1) := by ring
        rw [e]
        linarith only [hcore, herr]

set_option maxHeartbeats 1000000 in -- many `nlinarith` side goals in one proof
/-- Region (v), large `a`. -/
lemma s151_region5c {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN2 : 2 * (a + b) ≤ n)
    (hb2 : (b : ℝ) < 2 * s151L n) (haL : (a : ℝ) < s151L n ^ 2)
    (hm : s151L n - 2 * Real.logb 2 (s151L n) < a + b) (hbL : (b : ℝ) ≤ s151L n)
    (halarge : Real.logb 2 (s151L n) + 4 ≤ a) (hL1 : 1 ≤ s151L n)
    (h8 : 8 * Real.logb 2 (s151L n) ≤ s151L n)
    (hlog : Real.log (4 * s151L n ^ 2) ≤ Real.log 2 * s151L n / 2)
    (hδ : 8 * s151L n ^ 2 * (s151L n ^ 2 + 2 * s151L n) ≤ n) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤ s151g2 (s151L n) := by
  have hθ : s151θ n a b = 2 * a + b + Real.logb 2 (s151L n) - s151L n := by
    have h1 : ¬ (2 * s151L n ≤ b) := not_le.2 hb2
    have h2 : ¬ (s151L n ^ 2 ≤ a) := not_le.2 haL
    have h3 : ¬ ((a + b : ℝ) ≤ s151L n - 2 * Real.logb 2 (s151L n)) := not_le.2 hm
    have h4 : ¬ (s151L n < b) := not_lt.2 hbL
    simp only [s151θ, h1, h2, h3, h4, ↓reduceIte]
    exact max_eq_right (by linarith)
  have hT := s151_T_le n a b ha
  have hln := s151_log_n hn
  set L := s151L n with hLdef
  set θ := s151θ n a b with hθdef
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlg0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hlnL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hθpos : 4 ≤ θ := by rw [hθ]; linarith
  have hθ4 : θ ≤ 4 * L ^ 2 := by
    rw [hθ]
    have : Real.logb 2 L ≤ L := by linarith
    nlinarith
  have hlθ : Real.log θ ≤ Real.log 2 * L / 2 :=
    (Real.log_le_log (by linarith) hθ4).trans hlog
  have hlθ' : Real.log θ ≤ Real.log 4 + 2 * Real.log L := by
    have := Real.log_le_log (by linarith) hθ4
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have hab : a + b ≤ n := by omega
  set K : ℝ := ((a + b : ℕ) : ℝ) with hK
  have hN : ((n - a - b : ℕ) : ℝ) = n - K := by rw [hK, Nat.sub_sub, Nat.cast_sub hab]
  have hK2 : 2 * K ≤ n := by rw [hK]; exact_mod_cast hN2
  have hK0 : 0 ≤ K := by positivity
  have hKL : K ≤ L ^ 2 + 2 * L := by rw [hK]; push_cast; nlinarith
  -- the four factors
  have hF1 : (n : ℝ) ^ a / a.factorial ≤ Real.exp (a * (1 + Real.log (n / a))) :=
    s151_pow_div_fact hnpos ha
  have hF2 : (n : ℝ) ^ b / b.factorial ≤ Real.exp (b * (1 + Real.log (n / b))) :=
    s151_pow_div_fact hnpos hb
  have hF0 : (1 / 2 : ℝ) ^ (b * b + 2 * a * b) =
      Real.exp (-(Real.log 2 * (b ^ 2 + 2 * a * b))) := by
    rw [s151_half_pow, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
  have hF3 : s151C θ ((n - a - b : ℕ) : ℝ) ≤
      Real.exp (-(θ * (1 + Real.log n - 2 * K / n - Real.log θ))) := by
    unfold s151C
    refine Real.exp_le_exp.2 ?_
    have hN0 : (0 : ℝ) < n - K := by linarith
    rw [hN, Real.log_div hN0.ne' (by linarith)]
    have : Real.log n - 2 * K / n ≤ Real.log (n - K) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hnpos hN0)
      rw [Real.log_div hnpos.ne' hN0.ne'] at h1
      have h2 : (n : ℝ) / (n - K) - 1 ≤ 2 * K / n := by
        rw [div_sub_one hN0.ne', div_le_div_iff₀ hN0 hnpos]
        nlinarith
      linarith
    have hθ0 : 0 ≤ θ := by linarith
    nlinarith
  have hF4 : (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) ^
      (n - a - b) ≤ Real.exp (-((2 : ℝ) ^ (L - a - b)) + 1 + L) := by
    have h1 : (1 : ℝ) ≤ 2 ^ θ := Real.one_le_rpow (by norm_num) (by linarith)
    refine (s151_base_le h1 (by positivity)).trans (Real.exp_le_exp.2 ?_)
    have e1 : (n : ℝ) * (1 / 2 : ℝ) ^ (a + b) = (2 : ℝ) ^ (L - a - b) := by
      rw [s151_half_pow, hLdef, ← s151_two_pow_L hn, ← Real.rpow_add (by norm_num)]
      push_cast; ring_nf
    have e2 : (2 : ℝ) ^ θ * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b)) = L := by
      rw [s151_half_pow, hLdef, ← s151_two_pow_L hn, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num), hθ]
      rw [show 2 * (a : ℝ) + b + Real.logb 2 (s151L n) - s151L n + (s151L n +
        -((2 * a + b : ℕ) : ℝ)) = Real.logb 2 (s151L n) by push_cast; ring]
      exact Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    have hk := s151_k_half (a + b)
    have hc0 : 0 ≤ ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) :=
      mul_nonneg (by linarith) (by positivity)
    have hNn : (n : ℝ) - K ≤ n := by linarith
    have := mul_le_mul_of_nonneg_right hNn hc0
    have hp0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b) := by positivity
    rw [hN]
    calc ((n : ℝ) - K) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) -
          (1 / 2 : ℝ) ^ (a + b))
        = ((n : ℝ) - K) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) -
          (n : ℝ) * (1 / 2 : ℝ) ^ (a + b) + K * (1 / 2 : ℝ) ^ (a + b) := by ring
      _ ≤ (n : ℝ) * (((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b)) -
          (n : ℝ) * (1 / 2 : ℝ) ^ (a + b) + 1 := by rw [hK]; linarith
      _ = (2 : ℝ) ^ θ * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b)) -
          (n : ℝ) * (1 / 2 : ℝ) ^ (2 * a + b) - (n : ℝ) * (1 / 2 : ℝ) ^ (a + b) + 1 := by ring
      _ ≤ _ := by rw [e1, e2]; linarith
  -- the core
  have hcore := s151_core_large (L := L) (a := a) (b := b) hL1 h8 halarge hb' hbL
    hm (θ := θ) hθ hlθ
  -- `θ δ ≤ 1`
  have hθδ : θ * (2 * K / n) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hnpos]
    have h1 : θ * (2 * K) ≤ 4 * L ^ 2 * (2 * (L ^ 2 + 2 * L)) :=
      mul_le_mul hθ4 (by linarith) (by positivity) (by positivity)
    have e : 4 * L ^ 2 * (2 * (L ^ 2 + 2 * L)) = 8 * L ^ 2 * (L ^ 2 + 2 * L) := by ring
    linarith only [h1, e, hδ]
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have h2θ : (1 : ℝ) ≤ 2 ^ θ := Real.one_le_rpow (by norm_num) hθ0
  have h0b : 0 ≤ 1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) := by
    have h1 : (1 / 2 : ℝ) ^ (a + b) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 ≤ ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b) :=
      mul_nonneg (by linarith only [h2θ]) (by positivity)
    linarith only [h1, h2]
  refine hT.trans ?_
  rw [hF0]
  calc ((n : ℝ) ^ a / a.factorial * ((n : ℝ) ^ b / b.factorial)) *
        (Real.exp (-(Real.log 2 * (b ^ 2 + 2 * a * b))) * (s151C θ ((n - a - b : ℕ) : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (a + b) + ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * a + b))
            ^ (n - a - b)))
      ≤ (Real.exp (a * (1 + Real.log (n / a))) * Real.exp (b * (1 + Real.log (n / b)))) *
          (Real.exp (-(Real.log 2 * (b ^ 2 + 2 * a * b))) *
            (Real.exp (-(θ * (1 + Real.log n - 2 * K / n - Real.log θ))) *
              Real.exp (-((2 : ℝ) ^ (L - a - b)) + 1 + L))) := by
        refine mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (Real.exp_pos _).le) ?_
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (s151C_nonneg _ _) (pow_nonneg h0b _)))
          (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul hF3 hF4 (pow_nonneg h0b _)
          (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (a * (1 + Real.log (n / a)) + b * (1 + Real.log (n / b)) -
          Real.log 2 * (b ^ 2 + 2 * a * b) -
            θ * (1 + Real.log n - 2 * K / n - Real.log θ) - (2 : ℝ) ^ (L - a - b) + 1 + L) := by
        simp only [← Real.exp_add]; ring_nf
    _ ≤ s151g2 L := by
        rw [s151g2]
        refine Real.exp_le_exp.2 ?_
        have ha0 : (0 : ℝ) < a := by linarith
        have hb0 : (0 : ℝ) < b := by linarith
        rw [Real.log_div hnpos.ne' ha0.ne', Real.log_div hnpos.ne' hb0.ne', hln]
        have e : (a : ℝ) * (1 + (Real.log 2 * L - Real.log a)) +
            b * (1 + (Real.log 2 * L - Real.log b)) - Real.log 2 * (b ^ 2 + 2 * a * b) -
            θ * (1 + Real.log 2 * L - 2 * K / n - Real.log θ) - (2 : ℝ) ^ (L - a - b) + 1 + L =
            (a - a * Real.log a + b - b * Real.log b +
              Real.log 2 * (a * L + b * L - b ^ 2 - 2 * a * b) -
              θ * (1 + Real.log 2 * L - Real.log θ) - (2 : ℝ) ^ (L - a - b) + L) +
            (θ * (2 * K / n) + 1) := by ring
        rw [e]
        have h3 : 0 ≤ (Real.log L + 1) ^ 2 := sq_nonneg _
        have h4 : Real.log 4 < 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        have h5 : 8 * Real.log L + 2 * Real.log 4 + 3 ≤ 200 * (Real.log L + 1) ^ 2 := by
          nlinarith
        have h6 : -(Real.log 2 * L / 2) ≤ s151κ * L := by
          have := mul_le_mul_of_nonneg_right s151κ_bounds.2.1 (by linarith : (0 : ℝ) ≤ L)
          linarith
        linarith only [hcore, hθδ, hlθ', h5, h6]

/-! ## Assembly -/

/-- The conditions on `n` used by the regions ("for large `n`"). -/
def s151Good (n : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ s151L n ∧ 24 * s151L n ^ 4 ≤ n ∧ 8 * Real.logb 2 (s151L n) ≤ s151L n ∧
    Real.log (4 * s151L n ^ 2) ≤ Real.log 2 * s151L n / 2

/-- The bound outside region (v). -/
noncomputable def s151g1 (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) ^ 4 + n * (2 : ℝ) ^ (s151L n ^ 2 / 4 - n / 3) +
    Real.exp (1 + s151L n ^ 2 / 4 - 2 / 3 * (s151L n ^ 2 - s151L n)) +
    Real.exp (Real.log 2 * s151L n ^ 2 - s151L n ^ 2 + 1)

lemma s151g1_parts_nonneg (n : ℕ) :
    0 ≤ (1 / (n : ℝ)) ^ 4 ∧ 0 ≤ n * (2 : ℝ) ^ (s151L n ^ 2 / 4 - n / 3) ∧
    0 ≤ Real.exp (1 + s151L n ^ 2 / 4 - 2 / 3 * (s151L n ^ 2 - s151L n)) ∧
    0 ≤ Real.exp (Real.log 2 * s151L n ^ 2 - s151L n ^ 2 + 1) :=
  ⟨by positivity, by positivity, (Real.exp_pos _).le, (Real.exp_pos _).le⟩

lemma s151g2_nonneg (L : ℝ) : 0 ≤ s151g2 L := (Real.exp_pos _).le

/-- **The per-term bound.** -/
lemma s151_term_le {n a b : ℕ} (hg : s151Good n) (ha : 1 ≤ a) (hb : 1 ≤ b) (_hab : a + b ≤ n) :
    ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤
      s151g1 n + (if (a : ℝ) < s151L n ^ 2 ∧ (b : ℝ) < 2 * s151L n then s151g2 (s151L n)
        else 0) := by
  obtain ⟨hn, hL1, h24, h8, hlog⟩ := hg
  obtain ⟨p1, p2, p3, p4⟩ := s151g1_parts_nonneg n
  have hg1 : ∀ x, x = (1 / (n : ℝ)) ^ 4 ∨ x = n * (2 : ℝ) ^ (s151L n ^ 2 / 4 - n / 3) ∨
      x = Real.exp (1 + s151L n ^ 2 / 4 - 2 / 3 * (s151L n ^ 2 - s151L n)) ∨
      x = Real.exp (Real.log 2 * s151L n ^ 2 - s151L n ^ 2 + 1) → x ≤ s151g1 n := by
    rintro x (rfl | rfl | rfl | rfl) <;> unfold s151g1 <;> linarith
  have hite0 : 0 ≤ (if (a : ℝ) < s151L n ^ 2 ∧ (b : ℝ) < 2 * s151L n then s151g2 (s151L n)
      else 0) := by split_ifs <;> simp [s151g2_nonneg]
  set L := s151L n with hLdef
  have hL4 : L ^ 3 ≤ L ^ 4 := by nlinarith [pow_le_pow_right₀ hL1 (by norm_num : 3 ≤ 4)]
  have hn3 : L ^ 3 ≤ n := by nlinarith
  have hn12 : 12 * L ≤ n := by nlinarith
  have hn8 : 8 * L ^ 2 * (L ^ 2 + 2 * L) ≤ n := by nlinarith
  rcases le_or_gt (2 * L) b with hb2 | hb2
  · exact (s151_region1 hn ha hb hb2).trans ((hg1 _ (Or.inl rfl)).trans (by linarith))
  rcases le_or_gt (L ^ 2) a with haL | haL
  · rcases le_or_gt n (3 * a) with ha3 | ha3
    · exact (s151_region2 hn hb ha3).trans ((hg1 _ (Or.inr (Or.inl rfl))).trans
        (by linarith))
    · exact (s151_region3 hn hb hb2 haL ha3 hL1 hn12).trans
        ((hg1 _ (Or.inr (Or.inr (Or.inl rfl)))).trans (by linarith))
  have hite : (if (a : ℝ) < L ^ 2 ∧ (b : ℝ) < 2 * L then s151g2 L else 0) = s151g2 L := by
    simp only [haL, hb2, and_self, ↓reduceIte]
  rcases le_or_gt ((a + b : ℝ)) (L - 2 * Real.logb 2 L) with hm | hm
  · exact (s151_region4 hn ha hb2 haL hm hL1 hn3).trans
      ((hg1 _ (Or.inr (Or.inr (Or.inr rfl)))).trans (by linarith))
  have hN2 : 2 * (a + b) ≤ n := by
    have : (2 : ℝ) * (a + b) ≤ n := by nlinarith
    exact_mod_cast this
  have hg1n : 0 ≤ s151g1 n := by unfold s151g1; linarith
  rw [hite]
  refine le_trans ?_ (le_add_of_nonneg_left hg1n)
  rcases lt_or_ge L b with hbL | hbL
  · exact s151_region5a hn ha hb2 haL hm hbL hL1
  rcases lt_or_ge (a : ℝ) (Real.logb 2 L + 4) with has | has
  · exact s151_region5b hn ha hb hN2 hb2 haL hm hbL has hL1
  · exact s151_region5c hn ha hb hN2 hb2 haL hm hbL has hL1 h8 hlog hn8

/-- Counting: `∑_{b=1}^{N} [b < X] c ≤ X c`. -/
lemma s151_count {X c : ℝ} (hX : 0 ≤ X) (hc : 0 ≤ c) (N : ℕ) :
    ∑ b ∈ Icc 1 N, (if (b : ℝ) < X then c else 0) ≤ X * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have hsub : (Icc 1 N).filter (fun b : ℕ => (b : ℝ) < X) ⊆ Icc 1 ⌊X⌋₊ := by
    intro b hb
    simp only [mem_filter, mem_Icc] at hb ⊢
    exact ⟨hb.1.1, Nat.le_floor hb.2.le⟩
  calc (((Icc 1 N).filter (fun b : ℕ => (b : ℝ) < X)).card : ℝ) ≤ (Icc 1 ⌊X⌋₊).card := by
        exact_mod_cast card_le_card hsub
    _ = ⌊X⌋₊ := by simp
    _ ≤ X := Nat.floor_le hX

/-- **The sum bound.** -/
lemma s151_sum_le {n : ℕ} (hg : s151Good n) :
    ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a),
      ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤
      (n : ℝ) * n * s151g1 n + s151L n ^ 2 * (2 * s151L n * s151g2 (s151L n)) := by
  have hL1 := hg.2.1
  obtain ⟨p1, p2, p3, p4⟩ := s151g1_parts_nonneg n
  have hg1 : 0 ≤ s151g1 n := by unfold s151g1; linarith
  have hg2 := s151g2_nonneg (s151L n)
  have hterm : ∀ a ∈ Icc 1 n, ∀ b ∈ Icc 1 (n - a),
      ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b ≤
        s151g1 n + (if (a : ℝ) < s151L n ^ 2 then
          (if (b : ℝ) < 2 * s151L n then s151g2 (s151L n) else 0) else 0) := by
    intro a ha b hb
    simp only [mem_Icc] at ha hb
    have := s151_term_le hg ha.1 hb.1 (by omega)
    refine this.trans (le_of_eq ?_)
    congr 1
    by_cases h1 : (a : ℝ) < s151L n ^ 2 <;> by_cases h2 : (b : ℝ) < 2 * s151L n <;>
      simp [h1, h2]
  refine (sum_le_sum fun a ha => sum_le_sum (hterm a ha)).trans ?_
  simp_rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h1 : ∑ a ∈ Icc 1 n, ((n - a + 1 - 1 : ℕ) : ℝ) * s151g1 n ≤ (n : ℝ) * n * s151g1 n := by
    calc ∑ a ∈ Icc 1 n, ((n - a + 1 - 1 : ℕ) : ℝ) * s151g1 n ≤ ∑ a ∈ Icc 1 n, (n : ℝ) * s151g1 n :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) hg1
      _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf
  have h2 : ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a), (if (a : ℝ) < s151L n ^ 2 then
        (if (b : ℝ) < 2 * s151L n then s151g2 (s151L n) else 0) else 0) ≤
      s151L n ^ 2 * (2 * s151L n * s151g2 (s151L n)) := by
    have hin : ∀ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a), (if (a : ℝ) < s151L n ^ 2 then
        (if (b : ℝ) < 2 * s151L n then s151g2 (s151L n) else 0) else 0) ≤
        (if (a : ℝ) < s151L n ^ 2 then 2 * s151L n * s151g2 (s151L n) else 0) := by
      intro a _
      split_ifs
      · exact s151_count (by linarith) hg2 _
      · simp
    refine (sum_le_sum hin).trans (s151_count (by positivity) (by positivity) n)
  linarith

end Modal.Random
