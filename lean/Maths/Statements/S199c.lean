import Maths.Statements.S199cParams

/-!
# S199(c) (monograph Theorem 10.41(c), `thm:simple-share`, with Lemma 10.45(b))

**Theorem 199(c).** For every `k ≥ 2^38`, `S_k ≥ 2^{k² - k log₂ 3 - k/(4 log₂ k)}`, where
`S_k = s198S k` is the number of labelled simple frames with `k` non-central points.

* `S199c`: this bound, in `ℝ`, with `Real.logb 2`.

**Proof.** The book's, with the parameters of `Maths/Statements/S199cParams.lean`
(`ℓ = ⌈log₂ k⌉` in place of `log k`): `s199c_count` with `m₀ = 2ℓ + 4` and `κ₀ = 2^30` gives
`S_k ≥ c · 2^{k²} 2^{-k} 2^{-(s-1)} τ^{k-s}` with `c ≥ 1/2` (here
`δ ≤ 1/16 + 1/16`, `s k 2^{-m₀} ≤ 1/16`); `τ ≥ 2/3 - 1/(16ℓ) = (2/3)(1 - 3/(32ℓ))`
(`s199c_τ_ge`, as `K₀ ℓ ≤ 2^{h-2}`); and `-log₂(1 - y) ≤ 1.5 y` for `y = 3/(32ℓ)` and
`64 ℓ s ≤ 7k` give the exponent, as in the book (`log₂ k ≤ ℓ`). All arithmetic conditions are
consequences of `s199c_master` (`ℓ ≥ 38`), which is where the threshold `2^38` enters (the book's
threshold of Lemma 201(b)).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Real

lemma s199c_two_pow_le_exp (M : ℕ) {x : ℝ} (hx : M * 0.7 ≤ x) : (2 : ℝ) ^ M ≤ exp x := by
  have h1 : exp (M * log 2) = 2 ^ M := by rw [exp_natCast_mul, exp_log (by norm_num)]
  rw [← h1]
  refine exp_le_exp.2 (le_trans ?_ hx)
  have := log_two_lt_d9
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

lemma s199c_aux1 {n a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L) (hab : a ≤ 64 * b)
    (hn : 180 * b * (3 * L + 22) ≤ n) : (3 * L + 8) * 0.7 ≤ n / (4 * a) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (3 * L + 8) * 0.7 * (4 * a) ≤ (3 * L + 8) * 0.7 * (4 * (64 * b)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

lemma s199c_aux2 (N : ℕ) {n : ℝ} (hn : ((N + 4 : ℕ) : ℝ) * 0.7 ≤ n / 32) :
    (2 : ℝ) ^ N * exp (-n / 32) ≤ 1 / 16 := by
  have hE := s199c_two_pow_le_exp (N + 4) hn
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc (2 : ℝ) ^ N = 1 / 16 * 2 ^ (N + 4) := by rw [pow_add]; ring
    _ ≤ 1 / 16 * exp (n / 32) := by gcongr

/-- The exponent: with `y = 3/(32ℓ)`, `ℓ ≥ 38`, `k ≤ 2^ℓ` and `64 ℓ s ≤ 7k`,
`2^{k² - k log₂ 3 - k/(4 log₂ k)} ≤ (1/2) 2^{k²} 2^{-k} 2^{-(s-1)} ((2/3)(1 - y))^k`. -/
lemma s199c_exponent {k S l : ℕ} (hl : 38 ≤ l) (hk1 : 1 < k) (hup : k ≤ 2 ^ l) (hS1 : 1 ≤ S)
    (hks : 64 * l * S ≤ 7 * k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k)) ≤
      (1 / 2 : ℝ) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) *
        (2 / 3 * (1 - 3 / (32 * (l : ℝ)))) ^ k) := by
  have hlr : (38 : ℝ) ≤ l := by exact_mod_cast hl
  set y : ℝ := 3 / (32 * (l : ℝ)) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 3 / 1216 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set c : ℝ := 3 / 2 * y with hc
  have hkpos : (1 : ℝ) < k := by exact_mod_cast hk1
  have hL : 0 < logb 2 k := logb_pos (by norm_num) hkpos
  have hLl : logb 2 k ≤ l := by
    have : (k : ℝ) ≤ 2 ^ l := by exact_mod_cast hup
    calc logb 2 k ≤ logb 2 (2 ^ l) := logb_le_logb_of_le (by norm_num) (by linarith) this
      _ = l := by rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]
  -- `2^{-c} ≤ 1 - y`
  have h1y : 0 < 1 - y := by linarith
  have hlog1y : -c ≤ logb 2 (1 - y) := by
    have hl1 := one_sub_inv_le_log_of_pos h1y
    have hlog2pos : 0 < log 2 := log_pos (by norm_num)
    have hlog2 := log_two_gt_d9
    rw [logb, le_div_iff₀ hlog2pos]
    have : 1 - (1 - y)⁻¹ = -(y / (1 - y)) := by field_simp; ring
    rw [this] at hl1
    have h2 : y / (1 - y) ≤ c * log 2 := by
      rw [div_le_iff₀ h1y, hc]
      have h3 : 1 ≤ 3 / 2 * log 2 * (1 - y) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hy0.le
      linarith
    linarith
  have hcy : (2 : ℝ) ^ (-c) ≤ 1 - y := by
    calc (2 : ℝ) ^ (-c) ≤ 2 ^ (logb 2 (1 - y)) :=
          rpow_le_rpow_of_exponent_le (by norm_num) hlog1y
      _ = 1 - y := rpow_logb (by norm_num) (by norm_num) h1y
  -- the exponent
  have hfin : (S : ℝ) + k * c ≤ k / (4 * logb 2 k) := by
    have hlpos : (0 : ℝ) < l := by linarith
    have h1 : (k : ℝ) / (4 * l) ≤ k / (4 * logb 2 k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hksr : 64 * (l : ℝ) * S ≤ 7 * k := by exact_mod_cast hks
    have h2 : (S : ℝ) + k * c ≤ k / (4 * l) := by
      rw [le_div_iff₀ (by positivity)]
      have : ((S : ℝ) + k * c) * (4 * l) = 4 * l * S + 9 * k / 16 := by
        rw [hc, hy]; field_simp; ring
      rw [this]
      nlinarith
    linarith
  have hmono : (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k)) ≤
      2 ^ ((k : ℝ) ^ 2 - S - k * logb 2 3 + k * (-c)) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine le_trans hmono (le_of_eq_of_le (b := 2 ^ (k * k) * (1 / 2 : ℝ) ^ S *
    ((1 / 3 : ℝ) ^ k * ((2 : ℝ) ^ (-c)) ^ k)) ?_ ?_)
  · have e1 : (2 : ℝ) ^ ((k : ℝ) ^ 2) = 2 ^ (k * k) := by
      rw [show (k : ℝ) ^ 2 = ((k * k : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    have e2 : (2 : ℝ) ^ (S : ℝ) = 2 ^ S := rpow_natCast 2 S
    have e3 : (2 : ℝ) ^ ((k : ℝ) * logb 2 3) = 3 ^ k := by
      rw [mul_comm, rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) (by norm_num),
        rpow_natCast]
    have e4 : (2 : ℝ) ^ ((k : ℝ) * (-c)) = ((2 : ℝ) ^ (-c)) ^ k := by
      rw [mul_comm, rpow_mul (by norm_num), rpow_natCast]
    rw [rpow_add (by norm_num), rpow_sub (by norm_num), rpow_sub (by norm_num), e1, e2, e3, e4]
    rw [one_div_pow, one_div_pow]
    field_simp
  · have hS : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (S - 1) = (1 / 2) ^ S := by
      rw [← pow_succ', show S - 1 + 1 = S by omega]
    have hk : (1 / 2 : ℝ) ^ k * (2 / 3 * (1 - y)) ^ k = (1 / 3 : ℝ) ^ k * (1 - y) ^ k := by
      rw [← mul_pow, ← mul_pow]; ring_nf
    calc 2 ^ (k * k) * (1 / 2 : ℝ) ^ S * ((1 / 3 : ℝ) ^ k * ((2 : ℝ) ^ (-c)) ^ k)
        ≤ 2 ^ (k * k) * (1 / 2 : ℝ) ^ S * ((1 / 3 : ℝ) ^ k * (1 - y) ^ k) := by
          gcongr
      _ = (1 / 2 : ℝ) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) *
          (2 / 3 * (1 - y)) ^ k) := by
          rw [← hS, ← hk]; ring

/-- **Theorem 199(c)** with the threshold of Lemma 201(b): for every `k ≥ 2^38`,
`S_k ≥ 2^{k² - k log₂ 3 - k/(4 log₂ k)}`. -/
theorem S199c {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k)) ≤ (s198S k : ℝ) := by
  obtain ⟨hl38, hlow, hup, hh2, hhl, hK, h4h, hS3, hSk⟩ := s199c_params hk
  set l := s199cL k with hl
  set H := s199cH k with hH
  set K0 := s199cK0 k with hK0
  set S := s199cS k with hS
  have hK0l : K0 = l + 14 := rfl
  have hSHK : S = H + K0 := rfl
  have hm := s199c_master hl38
  have hl1 : 2 ^ 37 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpoly : 28 * l ^ 2 + 100 * l + 100 ≤ 2 ^ (l - 1) := by
    have hX : 1 ≤ (l + 14) ^ 2 * (3 * l + 22) := by
      have : 0 < (l + 14) ^ 2 * (3 * l + 22) := by positivity
      omega
    have h1 : 180 * l ^ 2 ≤ 180 * (l + 14) ^ 2 * l ^ 2 * (3 * l + 22) := by
      calc 180 * l ^ 2 = 180 * l ^ 2 * 1 := by ring
        _ ≤ 180 * l ^ 2 * ((l + 14) ^ 2 * (3 * l + 22)) := Nat.mul_le_mul_left _ hX
        _ = _ := by ring
    have h2 : 28 * l ^ 2 + 100 * l + 50 ≤ 180 * l ^ 2 := by nlinarith
    omega
  have hkH : H ≤ k := by omega
  have hHS : H < S := by rw [hSHK, hK0l]; omega
  -- the arithmetic conditions of `s199c_pr_wit`
  have hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ H * 4 ^ u ≤ 2 ^ k := by
    intro u hu
    have h1 : k + 1 ≤ 2 ^ (l + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : 2 ^ H ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hhl.le
    have h3 : (4 : ℕ) ^ u = 2 ^ (2 * u) := by rw [pow_mul]; norm_num
    calc 32 * k * (k + 1) * 2 ^ H * 4 ^ u ≤ 2 ^ 5 * 2 ^ l * 2 ^ (l + 1) * 2 ^ l * 2 ^ (2 * u) := by
          rw [h3]
          gcongr
          norm_num
      _ = 2 ^ (5 + l + (l + 1) + l + 2 * u) := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (S - H) := by
    rw [show S - H = l + 14 by rw [hSHK, hK0l]; omega]
    have : k + 1 ≤ 2 ^ (l + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    calc 2 ^ 13 * (k + 1) ≤ 2 ^ 13 * 2 ^ (l + 1) := Nat.mul_le_mul_left _ this
      _ = 2 ^ (l + 14) := by rw [← pow_add]; ring_nf
  have hcount := s199c_count (cvB := s199cB k) hkH hSk hHS hh2 (s199cB_zero k hh2)
    (s199cB_one k hh2) (s199cB_inj hk) (m₀ := 2 * l + 4) (κ₀ := 2 ^ 30) (by omega) le_rfl
    hC1 hC2
  generalize hN : (2 ^ 30 : ℕ) = N at hcount
  -- the constant
  set n : ℝ := ((k - S : ℕ) : ℝ) with hn
  have hnK : 180 * K0 ^ 2 * l ^ 2 * (3 * l + 22) ≤ k - S := by rw [hK0l]; omega
  have hn36 : (2 : ℝ) ^ 36 ≤ n := by
    have : 2 ^ 36 ≤ k - S := by
      have : 2 ^ 37 = 2 * 2 ^ 36 := by norm_num
      omega
    rw [hn]; exact_mod_cast this
  have hδ1 : (2 : ℝ) ^ H * 2 ^ (2 * l + 4) * exp (-n / (4 * 4 ^ H)) ≤ 1 / 16 := by
    have h64 : (4 : ℝ) ^ H ≤ 64 * ((K0 : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
      have : ((4 ^ H : ℕ) : ℝ) ≤ ((64 * K0 ^ 2 * l ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4h.le
      push_cast at this; linarith
    have hnr : 180 * ((K0 : ℝ) ^ 2 * (l : ℝ) ^ 2) * (3 * l + 22) ≤ n := by
      have : ((180 * K0 ^ 2 * l ^ 2 * (3 * l + 22) : ℕ) : ℝ) ≤ n := by
        rw [hn]; exact_mod_cast hnK
      push_cast at this; linarith
    have hKl : (0 : ℝ) < (K0 : ℝ) ^ 2 * (l : ℝ) ^ 2 := by
      have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have : (0 : ℝ) < K0 := by exact_mod_cast (show 0 < K0 by omega)
      positivity
    have hx := s199c_aux1 (by positivity) hKl (Nat.cast_nonneg l) h64 hnr
    have hE : (2 : ℝ) ^ (3 * l + 8) ≤ exp (n / (4 * 4 ^ H)) :=
      s199c_two_pow_le_exp _ (by push_cast; linarith)
    have hHl : (2 : ℝ) ^ H * 2 ^ (2 * l + 4) ≤ 2 ^ (3 * l + 4) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    calc (2 : ℝ) ^ H * 2 ^ (2 * l + 4) ≤ 2 ^ (3 * l + 4) := hHl
      _ = 1 / 16 * 2 ^ (3 * l + 8) := by rw [pow_add, pow_add]; ring
      _ ≤ 1 / 16 * exp (n / (4 * 4 ^ H)) := by gcongr
  have hδ2 : (2 : ℝ) ^ N * exp (-n / 32) ≤ 1 / 16 := by
    refine s199c_aux2 N ?_
    rw [← hN]
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hε3 : (S * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 4) ≤ 1 / 16 := by
    have h1 : (S : ℝ) ≤ 2 ^ l := by
      have : S ≤ 2 ^ l := by omega
      exact_mod_cast this
    have h2 : (k : ℝ) ≤ 2 ^ l := by exact_mod_cast hup
    have hh : (1 / 2 : ℝ) ^ l * 2 ^ l = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ (2 * l + 4) * (2 ^ l * 2 ^ l) = 1 / 16 := by
      calc (1 / 2 : ℝ) ^ (2 * l + 4) * (2 ^ l * 2 ^ l) =
            (1 / 2) ^ 4 * ((1 / 2) ^ l * 2 ^ l) * ((1 / 2) ^ l * 2 ^ l) := by
            rw [show 2 * l + 4 = l + l + 4 by ring, pow_add, pow_add]; ring
        _ = 1 / 16 := by rw [hh]; norm_num
    calc (S * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 4) ≤ (2 ^ l * 2 ^ l) * (1 / 2 : ℝ) ^ (2 * l + 4) := by
          gcongr
      _ = 1 / 16 := by rw [mul_comm]; exact h3
  have hc : (1 / 2 : ℝ) ≤ 1 - (2 ^ H * 2 ^ (2 * l + 4) * exp (-n / (4 * 4 ^ H)) +
      2 ^ N * exp (-n / 32)) - (S * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 4) - 1 / 10 - 1 / 31 := by
    linarith
  -- `τ ≥ 2/3 - 1/(16ℓ)`
  have hτ := s199c_τ_ge (s := S) (cvB := s199cB k) hHS hh2 (s199cB_zero k hh2) (s199cB_one k hh2)
  have hlr : (38 : ℝ) ≤ l := by exact_mod_cast hl38
  have hτ0 : 2 / 3 - 1 / (16 * (l : ℝ)) ≤ s199cτ S H (s199cB k) := by
    refine le_trans ?_ hτ
    have hKr : ((S - H - 1 : ℕ) : ℝ) ≤ K0 := by
      have : S - H - 1 ≤ K0 := by omega
      exact_mod_cast this
    have h2H : 16 * (K0 : ℝ) * l ≤ 2 ^ (H + 2) := by
      have : 16 * (K0 * l) ≤ 2 ^ (H + 2) := by
        rw [show H + 2 = (H - 2) + 4 by omega, pow_add]; norm_num; omega
      exact_mod_cast (by rw [← mul_assoc] at this; exact this)
    have hK0r : (0 : ℝ) < K0 := by exact_mod_cast (show 0 < K0 by omega)
    have : ((S - H - 1 : ℕ) : ℝ) / 2 ^ (H + 2) ≤ 1 / (16 * l) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  set τ := s199cτ S H (s199cB k)
  have hτ1 : τ ≤ 1 := s199c_τ_le
  set y : ℝ := 3 / (32 * l) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 3 / 1216 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hτ0' : 2 / 3 * (1 - y) ≤ τ := by
    have : 2 / 3 * (1 - y) = 2 / 3 - 1 / (16 * (l : ℝ)) := by rw [hy]; field_simp; ring
    rw [this]; exact hτ0
  have hτpos : 0 < 2 / 3 * (1 - y) := by nlinarith
  have hτk : (2 / 3 * (1 - y)) ^ k ≤ τ ^ (k - S) := by
    calc (2 / 3 * (1 - y)) ^ k ≤ τ ^ k := pow_le_pow_left₀ hτpos.le hτ0' k
      _ ≤ τ ^ (k - S) := pow_le_pow_of_le_one (by linarith) hτ1 (Nat.sub_le k S)
  -- the lower bound in product form
  have hlower : (1 / 2 : ℝ) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) *
      (2 / 3 * (1 - y)) ^ k) ≤ (s198S k : ℝ) := by
    refine le_trans ?_ hcount
    have hpos : (0 : ℝ) ≤ 2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) := by positivity
    have hτnn : (0 : ℝ) ≤ τ := by linarith
    calc (1 / 2 : ℝ) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) *
          (2 / 3 * (1 - y)) ^ k)
        ≤ (1 / 2 : ℝ) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) * τ ^ (k - S)) := by
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hpos (pow_nonneg hτnn _))
  refine le_trans ?_ hlower
  have hks : 64 * l * S ≤ 7 * k := by
    have : 64 * l * S ≤ 192 * l ^ 2 := by
      calc 64 * l * S ≤ 64 * l * (3 * l) := Nat.mul_le_mul_left _ hS3
        _ = 192 * l ^ 2 := by ring
    omega
  exact s199c_exponent hl38 (by omega) hup (by omega) hks

end Modal
