import Maths.Random.S133Lam
import Maths.Random.S133Map

/-!
# S133, part 5: the sizes and the first moment at `p = 1/2`

Sizes (`L = log₂ n`, `q = 1/2`): `n 2^{-k} ∈ [√2 L, 2√2 L]` (the book's window, `s062k30639`),
`y = ⌈2 log₂ L⌉` (as the book), `t` with `n 2^{-t} ∈ [y, 2y]` (`s062c15831`; the book:
`(y, 2y]` in variant α, `(y/2, y]` in variant β), and `c` with `n 2^{-c} ∈ [L/√2, √2 L]`
(`s062c30639`; the book: `n 2^{-c} ∈ (λt/2, λt]` with `λ = 2 ln 2`, a window relative to `t`).
Thresholds `i₁ = ⌊L/10⌋`, `i₂ = ⌈3L/5⌉` (as frame 30639).

The first moment: `E_low ≥ C(n,k) 2^{-k²} e^Y` with `Y ≥ -6L` and
`C(n,k) 2^{-k²} e^Y ≥ e^{L - 60 (ln L)² - 60}`, from
`log E ≥ L Φ₁(γ) + L (1 + ln ρ - ρ) - O((log L)²)` with `Φ₁(γ) = 2 + 2 ln γ - γ ≥ 1.25` on
`[√2, 2√2]` and `1 + ln ρ - ρ ≥ -0.07` on `[1/√2, √2]` (`ρ = n 2^{-c}/L`); the book's
`Φ₁ - 0.0597`. The factor of `Y` (`C(n,y) 2^{-ty-y²} (1 - 2^{-t})^n`) and the extra factor
`(1 - 2^{-t})^n` of the requirement (d5) cost only `e^{-O((log L)²)}`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- **The middle range is negligible** (`s062_Mid30639_tendsto` with any `E` in place of the first
moment of frame 30639): `Mid / E² → 0` when `E ≥ C(n,k) 2^{-k²} e^Y` with `Y ≥ -6L`. -/
theorem s133_Mid_tendsto (E : ℕ → ℝ) (hE : ∀ᶠ n : ℕ in atTop, ∃ Y : ℝ, -6 * s059L n ≤ Y ∧
    (n.choose (s062k30639 n) : ℝ) * ((1 / 2 : ℝ) ^ s062k30639 n) ^ s062k30639 n * Real.exp Y ≤
      E n) :
    Tendsto (fun n => s062Mid (1 / 2) n (s062k30639 n)
    (s062i1_30639 n) (s062i2_30639 n) / E n ^ 2) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < Real.log 2 / 40 := by positivity
  have hlim : Tendsto (fun n : ℕ => Real.exp (13 * s059L n + 0 - Real.log 2 / 40 * s059L n ^ 2))
      atTop (𝓝 0) := (tendsto_exp_quad 13 0 hc).comp s059_tendsto_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    unfold s062Mid
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
      (sq_nonneg _)
  have ez := s062_ev_small 2 (b := 3 / 20) (by norm_num) 2 (c := 1) one_pos
  filter_upwards [hE, s062_sizes30639, ez, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with n hE hs hz hL100 hn
  obtain ⟨Y, hY6, hYE⟩ := hE
  obtain ⟨⟨k1, k2, -, -, -⟩, -, -, -⟩ := hs
  set L := s059L n with hL
  set k := s062k30639 n
  set i₁ := s062i1_30639 n
  set i₂ := s062i2_30639 n
  have hz' : 2 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 20 * L))) ≤ 1 := hz
  have h2L : 2 * L ^ 2 ≤ (2 : ℝ) ^ (3 / 20 * L) := by
    have := mul_le_mul_of_nonneg_right hz' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 20 * L))
    rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num)] at this
    simpa using this
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  set Tk := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k with hTk
  have hk2 : 2 * k ^ 2 ≤ n := by
    have : ((2 * k ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
      have h1 := h2L
      have h2 : (2 : ℝ) ^ (3 / 20 * L) ≤ (2 : ℝ) ^ L :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [hnL]; linarith
    exact_mod_cast this
  have hchk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by nlinarith)
  have hTk0 : 0 < Tk := by positivity
  have hEpos : 0 < Tk * Real.exp Y := by positivity
  have hE0 : 0 < E n := lt_of_lt_of_le hEpos hYE
  -- the parameter `z`
  set z := L ^ 2 * (2 : ℝ) ^ (3 / 5 * L + 1) / n with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hzq : z ≤ (2 : ℝ) ^ (-(1 / 4 * L)) := by
    rw [hzdef, div_le_iff₀ hn0, hnL]
    have e1 : (2 : ℝ) ^ (3 / 5 * L + 1) = 2 * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have e2 : (2 : ℝ) ^ (-(1 / 4 * L)) * (2 : ℝ) ^ L =
        (2 : ℝ) ^ (3 / 20 * L) * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right h2L (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 5 * L))
    linarith
  have hz1 : z ≤ 1 := hzq.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  -- the terms
  have hi₂L : (i₂ : ℝ) ≤ 3 / 5 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hi₁L : L / 10 ≤ (i₁ : ℝ) + 1 := (Nat.lt_floor_add_one (L / 10)).le
  have hterm : ∀ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) *
      ((n - k).choose (k - i) : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)) ≤
      2 * Tk ^ 2 * z ^ (i₁ + 1) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
    by_cases hik : i ≤ k
    · have hr := s062_meet_ratio hik k1 hk2
      have hq : (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k *
          ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2) := by
        have hle : i ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        have h1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (i ^ 2) =
            (1 / 2) ^ (2 * k ^ 2) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2 : (1 / 2 : ℝ) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2) = 1 := by
          rw [← mul_pow]; norm_num
        have h3 : (1 / 2 : ℝ) ^ (2 * k ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        calc (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)
            = (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * ((1 / 2) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2)) := by
              rw [h2, mul_one]
          _ = (1 / 2 : ℝ) ^ (2 * k ^ 2) * (2 : ℝ) ^ (i ^ 2) := by rw [← mul_assoc, h1]
          _ = _ := by rw [h3]
      have hki : (k : ℝ) ^ 2 * (2 : ℝ) ^ i / n ≤ z := by
        rw [hzdef]
        refine div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) k2 2)
          ?_ (by positivity) (by positivity)) hn0.le
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ i₂ := by exact_mod_cast hi2
          linarith)
      have hzi : ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i ≤ z ^ (i₁ + 1) :=
        (pow_le_pow_left₀ (by positivity) hki i).trans (pow_le_pow_of_le_one hz0 hz1 hi1)
      rw [hq]
      have e : ((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2) = ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, sq i]; ring
      calc (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2)))
          ≤ (n.choose k : ℝ) * ((2 * ((k : ℝ) ^ 2 / n) ^ i * (n.choose k : ℝ)) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2))) := by
            gcongr
        _ = 2 * Tk ^ 2 * (((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2)) := by rw [hTk]; ring
        _ ≤ 2 * Tk ^ 2 * z ^ (i₁ + 1) := by rw [e]; gcongr
    · push Not at hik
      rw [Nat.choose_eq_zero_of_lt hik]
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
  -- the sum
  have hsum : s062Mid (1 / 2) n k i₁ i₂ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
    unfold s062Mid
    rw [Finset.mul_sum]
    calc ∑ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2))
        ≤ ∑ _i ∈ Ioc i₁ i₂, 2 * Tk ^ 2 * z ^ (i₁ + 1) := Finset.sum_le_sum hterm
      _ = ((i₂ - i₁ : ℕ) : ℝ) * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((i₂ - i₁ : ℕ) : ℝ) ≤ i₂ := by exact_mod_cast Nat.sub_le _ _
          linarith
  -- conclude
  have hzp : z ^ (i₁ + 1) ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) := by
    calc z ^ (i₁ + 1) ≤ ((2 : ℝ) ^ (-(1 / 4 * L))) ^ (i₁ + 1) :=
          pow_le_pow_left₀ hz0 hzq _
      _ = (2 : ℝ) ^ (-(1 / 4 * L) * ((i₁ + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          nlinarith
  have hYe : Real.exp (-(2 * Y)) ≤ Real.exp (12 * L) := Real.exp_le_exp.2 (by linarith)
  calc s062Mid (1 / 2) n k i₁ i₂ / E n ^ 2
      ≤ s062Mid (1 / 2) n k i₁ i₂ / (Tk * Real.exp Y) ^ 2 := by
        refine div_le_div_of_nonneg_left (by
          unfold s062Mid
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
          (by positivity) (pow_le_pow_left₀ hEpos.le hYE 2)
    _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) / (Tk * Real.exp Y) ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = 2 * L * z ^ (i₁ + 1) * Real.exp (-(2 * Y)) := by
        have hT : Tk ≠ 0 := hTk0.ne'
        rw [show Real.exp (-(2 * Y)) = (Real.exp Y ^ 2)⁻¹ by
          rw [Real.exp_neg, ← Real.exp_natCast_mul]; norm_num]
        field_simp
    _ ≤ 2 * L * (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) * Real.exp (12 * L) := by
        gcongr
    _ ≤ Real.exp (13 * L + 0 - Real.log 2 / 40 * L ^ 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have hlog : Real.log (2 * L) ≤ L := by
          have := Real.log_le_sub_one_of_pos hL0
          rw [Real.log_mul (by norm_num) hL0.ne']
          have := Real.log_two_lt_d9
          linarith
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * L), ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e : Real.log 2 * (-(1 / 4 * L) * (L / 10)) = -(Real.log 2 / 40 * L ^ 2) := by ring
        rw [e]; linarith

/-! ## Sizes -/

noncomputable def s133k (n : ℕ) : ℕ := s062k30639 n
noncomputable def s133c (n : ℕ) : ℕ := s062c30639 n
noncomputable def s133t (n : ℕ) : ℕ := s062c15831 n
noncomputable def s133y (n : ℕ) : ℕ := s062y15831 n

/-- All the size facts. -/
lemma s133_sizes : ∀ᶠ n : ℕ in atTop,
    (1 ≤ s133k n ∧ (s133k n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (2 + 1 * Real.log (s059L n)) ≤ s133k n ∧
      2 * √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s133k n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s133k n ≤ 2 * √2 * s059L n) ∧
    (1 ≤ s133c n ∧ (s133c n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (1 + 1 * Real.log (s059L n)) ≤ s133c n ∧
      √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s133c n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s133c n ≤ √2 * s059L n) ∧
    (1 ≤ s133t n ∧ (s133t n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (2 + Real.log (s059L n)) ≤ s133t n ∧
      (s133y n : ℝ) ≤ n * (1 / 2 : ℝ) ^ s133t n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s133t n ≤ 2 * s133y n) ∧
    (1 ≤ s133y n ∧ (s133y n : ℝ) ≤ 3 * Real.log (s059L n) + 1 ∧
      2 * Real.logb 2 (s059L n) ≤ s133y n ∧ (1 / 2 : ℝ) ^ s133y n ≤ 1 / s059L n ^ 2) := by
  filter_upwards [s062_sizes30639, s062_sizes15831] with n h1 h2
  obtain ⟨hk, hc, -, -⟩ := h1
  obtain ⟨-, -, -, -, -, t1, t2, t3, t4, t5, y1, y3, y2, y4⟩ := h2
  exact ⟨hk, hc, ⟨t1, t2, t3, t4, t5⟩, ⟨y1, y3, y2, y4⟩⟩

/-- `y + 1 ≤ L` and `y ≤ 4 log L`, eventually; `4y ≤ L/5`. -/
lemma s133_y_small : ∀ᶠ n : ℕ in atTop, (s133y n : ℝ) + 1 ≤ s059L n ∧
    (s133y n : ℝ) ≤ 4 * Real.log (s059L n) ∧ 4 * (s133y n : ℝ) ≤ s059L n / 5 := by
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) / s059L n ≤ 1 / 100 :=
    s059_tendsto_L.eventually (hlog.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [s133_sizes, s059_tendsto_L.eventually_ge_atTop 200,
    s059_tendsto_L.eventually_ge_atTop (Real.exp 1), h1] with n hs hL hLe hl
  obtain ⟨-, -, -, ⟨-, y3, -, -⟩⟩ := hs
  have hL0 : 0 < s059L n := by linarith
  rw [div_le_iff₀ hL0] at hl
  have hlog1 : 1 ≤ Real.log (s059L n) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## The first moment -/

/-- `q^{k²+ck+tc+yt+y²}` as a product. -/
lemma s133_q_alpha (lp : Bool) (k c t y : ℕ) :
    ((1 - 1 / 2 : ℝ) ^ k) ^ k * ((1 - 1 / 2 : ℝ) ^ k) ^ c * ((1 - 1 / 2 : ℝ) ^ c) ^ t *
      ((1 - 1 / 2 : ℝ) ^ (y * t) * (1 - 1 / 2 : ℝ) ^ (y * y)) ≤
      (1 - 1 / 2 : ℝ) ^ s133α lp k c t y := by
  have e : ((1 - 1 / 2 : ℝ) ^ k) ^ k * ((1 - 1 / 2 : ℝ) ^ k) ^ c * ((1 - 1 / 2 : ℝ) ^ c) ^ t *
      ((1 - 1 / 2 : ℝ) ^ (y * t) * (1 - 1 / 2 : ℝ) ^ (y * y)) =
      (1 - 1 / 2 : ℝ) ^ (k ^ 2 + c * k + t * c + y * t + y * y) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [e]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  unfold s133α
  split_ifs <;> omega

lemma s133_e0 (vb lp : Bool) (n k c t y : ℕ) :
    s062e0 (1 - 1 / 2) (s133D vb lp n k c t y).s (s133D vb lp n k c t y).rq =
      (1 - (1 - 1 / 2 : ℝ) ^ k) * (1 - (1 - 1 / 2 : ℝ) ^ c) * (1 - (1 - 1 / 2 : ℝ) ^ t) *
        (1 - (1 - 1 / 2 : ℝ) ^ t) := by
  simp [s062e0, s133D, s133rq, Fin.prod_univ_four]

lemma s133_t_sum (vb lp : Bool) (n k c t y : ℕ) :
    ∑ a, (s133D vb lp n k c t y).s a = k + c + t + y := by
  simp [s133D, Fin.sum_univ_four]

/-- `E_low ≥ (1 - T²/n) ι ∏ (factors) e₀^n`. -/
lemma s133_Elow_ge {vb lp : Bool} {n k c t y : ℕ} {ι : ℝ} (hn : 1 ≤ n)
    (ht2 : ((k + c + t + y : ℕ) : ℝ) ^ 2 ≤ n) (hι : 0 ≤ ι) :
    (1 - ((k + c + t + y : ℕ) : ℝ) ^ 2 / n) * ι *
      ((n.choose k : ℝ) * ((1 - 1 / 2 : ℝ) ^ k) ^ k) *
      ((n.choose c : ℝ) * ((1 - 1 / 2 : ℝ) ^ k) ^ c) *
      ((n.choose t : ℝ) * ((1 - 1 / 2 : ℝ) ^ c) ^ t) *
      ((n.choose y : ℝ) * ((1 - 1 / 2 : ℝ) ^ (y * t) * (1 - 1 / 2 : ℝ) ^ (y * y))) *
      s062e0 (1 - 1 / 2) (s133D vb lp n k c t y).s (s133D vb lp n k c t y).rq ^ n ≤
      s062Elow (1 / 2) (s133D vb lp n k c t y) (s133α lp k c t y) ι := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q (s133D vb lp n k c t y).s (s133D vb lp n k c t y).rq
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hfr : 0 ≤ 1 - ((k + c + t + y : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge (s133D vb lp n k c t y).s hn
  have hprod : ∏ a, (n.choose ((s133D vb lp n k c t y).s a) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose t * n.choose y := by
    simp [s133D, Fin.prod_univ_four]
  have hsum : ∑ a, ((s133D vb lp n k c t y).s a : ℝ) = ((k + c + t + y : ℕ) : ℝ) := by
    simp [s133D, Fin.sum_univ_four]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  rw [s133_t_sum]
  have hα := s133_q_alpha lp k c t y
  have he : e0 ^ n ≤ e0 ^ (n - (k + c + t + y)) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set N := ((s062Cfg n (s133D vb lp n k c t y).s).card : ℝ)
  set P := (q ^ k) ^ k * (q ^ k) ^ c * (q ^ c) ^ t * (q ^ (y * t) * q ^ (y * y))
  have hP : 0 ≤ P := by positivity
  set X := (n.choose k : ℝ) * n.choose c * n.choose t * n.choose y
  set F := 1 - ((k + c + t + y : ℕ) : ℝ) ^ 2 / n
  calc F * ι * ((n.choose k : ℝ) * (q ^ k) ^ k) * ((n.choose c : ℝ) * (q ^ k) ^ c) *
        ((n.choose t : ℝ) * (q ^ c) ^ t) * ((n.choose y : ℝ) * (q ^ (y * t) * q ^ (y * y))) *
        e0 ^ n
      = (X * F) * (P * ι * e0 ^ n) := by ring
    _ ≤ N * (q ^ s133α lp k c t y * ι * e0 ^ (n - (k + c + t + y))) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hα hι) he (by positivity) (by positivity)
    _ = _ := by ring

/-- The exponent (real-number step). -/
lemma s133_exp {L ℓ k c t γ ρ A B : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hk : L - 2 * (2 + ℓ) ≤ k) (hc : L - 2 * (1 + ℓ) ≤ c) (ht : L - 2 * (2 + ℓ) ≤ t)
    (a0 : 0 ≤ A) (a3 : A ≤ 3) (b0 : 0 ≤ B) (b2 : B ≤ 2) (f1 : 125 / 100 ≤ 2 * A - γ)
    (f2 : -7 / 100 ≤ B - ρ) :
    118 / 100 * L - 26 - 16 * ℓ ≤ (k + c) * A + t * B - (γ + ρ) * L := by
  have h1 : 0 ≤ (k + c - (2 * L - 6 - 4 * ℓ)) * A := mul_nonneg (by linarith) a0
  have h2 : 0 ≤ (t - (L - 4 - 2 * ℓ)) * B := mul_nonneg (by linarith) b0
  have h3 : 0 ≤ (6 + 4 * ℓ) * (3 - A) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (4 + 2 * ℓ) * (2 - B) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ L * (2 * A - γ - 125 / 100) := mul_nonneg hL (by linarith)
  have h6 : 0 ≤ L * (B - ρ + 7 / 100) := mul_nonneg hL (by linarith)
  nlinarith

/-- `ι` at `n`. -/
noncomputable def s133ι (n : ℕ) : ℝ :=
  (1 - (1 - 1 / 2 : ℝ) ^ s133y n) ^ (4 * (s133k n + s133c n + s133t n + s133y n))

/-- The data at `n`. -/
noncomputable def s133Dn (vb lp : Bool) (n : ℕ) : S062Data n 4 4 :=
  s133D vb lp n (s133k n) (s133c n) (s133t n) (s133y n)

/-- The number of forbidden arrows at `n`. -/
noncomputable def s133αn (lp : Bool) (n : ℕ) : ℕ := s133α lp (s133k n) (s133c n) (s133t n) (s133y n)

/-- The lower bound of the first moment at `n`. -/
noncomputable def s133Elow (vb lp : Bool) (n : ℕ) : ℝ :=
  s062Elow (1 / 2) (s133Dn vb lp n) (s133αn lp n) (s133ι n)

lemma s133_ι_ge : ∀ᶠ n : ℕ in atTop, 1 - 16 / s059L n ≤ s133ι n ∧ s133ι n ≤ 1 := by
  filter_upwards [s133_sizes, s133_y_small, s059_tendsto_L.eventually_ge_atTop 32] with n hs hy hL
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, t2, -, -, -⟩, ⟨-, -, -, y4⟩⟩ := hs
  obtain ⟨hy1, -, -⟩ := hy
  have hL0 : 0 < s059L n := by linarith
  unfold s133ι
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hq1 : (1 / 2 : ℝ) ^ s133y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s133y n := by positivity
  refine ⟨le_trans ?_ (one_sub_pow_ge hq1 _), pow_le_one₀ (by linarith) (by linarith)⟩
  have ht : ((4 * (s133k n + s133c n + s133t n + s133y n) : ℕ) : ℝ) ≤ 16 * s059L n := by
    push_cast; linarith
  calc 1 - 16 / s059L n = 1 - 16 * s059L n * (1 / s059L n ^ 2) := by field_simp
    _ ≤ 1 - ((4 * (s133k n + s133c n + s133t n + s133y n) : ℕ) : ℝ) *
          (1 / 2 : ℝ) ^ s133y n := by
        have := mul_le_mul ht y4 hq0 (by positivity)
        linarith

set_option maxHeartbeats 1600000 in
/-- **The first moment**, split as `E_low ≥ C(n,k) 2^{-k²} e^Y` with `Y ≥ -6L` and
`C(n,k) 2^{-k²} e^Y ≥ e^{L - 60 (ln L)² - 60}`. -/
theorem s133_Elow_ev (vb lp : Bool) : ∀ᶠ n : ℕ in atTop, ∃ Y : ℝ, -6 * s059L n ≤ Y ∧
    (n.choose (s062k30639 n) : ℝ) * ((1 / 2 : ℝ) ^ s062k30639 n) ^ s062k30639 n * Real.exp Y ≤
      s133Elow vb lp n ∧
    Real.exp (s059L n - 60 * Real.log (s059L n) ^ 2 - 60) ≤
      (n.choose (s062k30639 n) : ℝ) * ((1 / 2 : ℝ) ^ s062k30639 n) ^ s062k30639 n *
        Real.exp Y := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have e1 := s062_ev_small 2 (b := 1) one_pos 200 (c := 1) one_pos
  have hlog2 : Tendsto (fun L : ℝ => Real.log L ^ 2 / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have e2 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) ^ 2 ≤ 1 / 100 * s059L n := by
    filter_upwards [s059_tendsto_L.eventually (hlog2.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 100))), s059_tendsto_L.eventually_ge_atTop 1] with n h hL
    rwa [div_le_iff₀ (by linarith)] at h
  filter_upwards [s133_sizes, s133_y_small, s133_ι_ge, e1, e2,
    s059_tendsto_L.eventually_ge_atTop 100, s059_tendsto_L.eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop 1] with n hs hys hι h1 hlog hL100 hLe hn
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, ⟨c1, c2, c3, c4, c5⟩, ⟨t1, t2, t3, t4, t5⟩,
    ⟨y1, -, -, -⟩⟩ := hs
  obtain ⟨hy1, hy4, -⟩ := hys
  obtain ⟨hι1, -⟩ := hι
  set L := s059L n with hL
  set ℓ := Real.log L with hℓ
  set k := s133k n
  set c := s133c n
  set t := s133t n
  set y := s133y n
  have hkk : s062k30639 n = k := rfl
  rw [hkk]
  have h1' : 200 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hLn : 200 * L ^ 2 ≤ n := by
    have e : 200 * L ^ 2 = 200 * (L ^ 2 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith only [h1', hn0]
  have hlog1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ L + 1 → 2 * s ^ 2 ≤ n := by
    intro s hs
    have : ((2 * s ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have h0 : (0 : ℝ) ≤ s := by positivity
      nlinarith only [hs, h0, hLn, hL100]
    exact_mod_cast this
  -- the parameters
  set γ := (n : ℝ) * (1 / 2 : ℝ) ^ k / L with hγ
  set ρ := (n : ℝ) * (1 / 2 : ℝ) ^ c / L with hρ
  have hγ1 : √2 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ hL0]; linarith
  have hρ1 : √2 / 2 ≤ ρ := by rw [hρ, le_div_iff₀ hL0]; linarith
  have hρ2 : ρ ≤ √2 := by rw [hρ, div_le_iff₀ hL0]; linarith
  have hγn : (n : ℝ) * (1 / 2 : ℝ) ^ k = γ * L := by rw [hγ]; field_simp
  have hρn : (n : ℝ) * (1 / 2 : ℝ) ^ c = ρ * L := by rw [hρ]; field_simp
  have lg1 : 1 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have lg3 : 1 + Real.log γ ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < γ); linarith
  have lb0 : 0 ≤ 1 + Real.log ρ := by
    have h := Real.log_le_log (by positivity) hρ1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2] at h; linarith
  have lb2 : 1 + Real.log ρ ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ρ); linarith
  -- the factors
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have Tk := s062_T_ge (n := n) (s := k) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    k1 (hsn k (by linarith)) (by linarith) hγn k2
  have Tc := s062_T_ge (n := n) (s := c) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    c1 (hsn c (by linarith)) (by linarith) hγn c2
  have Tt := s062_T_ge (n := n) (s := t) (x := (1 / 2 : ℝ) ^ c) (ρ := ρ) (L := L)
    (by positivity) t1 (hsn t (by linarith)) (by linarith) hρn t2
  have hx : ∀ s : ℕ, 1 ≤ s → (1 / 2 : ℝ) ^ s ≤ 1 / 2 := fun s hs => by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have hy2n : 2 * y ≤ n := by
    have : ((2 * y : ℕ) : ℝ) ≤ n := by push_cast; nlinarith only [hy1, hLn, hL100]
    exact_mod_cast this
  have Ty := s062_B2_ge (n := n) (c := t) (y := y) y1 hy2n t4 t5 (hx t t1)
  have hyy := s062_yy_bound (y := y) (ℓ := ℓ) hy4 hlog1
  -- the factors of `e₀^n`
  have hx3 : ∀ s : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ 3 * L →
      (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) ≤ 1 / 5 := by
    intro s hs
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
    have : (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 / n := by
      field_simp
    rw [this, div_le_iff₀ hn0]
    have : ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 ≤ 9 * L ^ 2 := by
      have h00 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s := by positivity
      nlinarith only [hs, h00]
    nlinarith only [this, hLn]
  have a1 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ k) (by positivity) (hx k k1) n
  have a2 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ c) (by positivity) (hx c c1) n
  have a3 := s062_one_sub_pow_ge (x := (1 / 2 : ℝ) ^ t) (by positivity) (hx t t1) n
  have q1 := hx3 k (by nlinarith only [k5, s2, hL0])
  have q2 := hx3 c (by nlinarith only [c5, s2, hL0])
  have hp : ∀ s : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ s) ^ n := by
    intro s
    have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) n
  have hE3 : Real.exp (-(γ + ρ) * L - 2 / 5 - 4 * y) ≤
      (1 - (1 / 2 : ℝ) ^ k) ^ n * (1 - (1 / 2 : ℝ) ^ c) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n := by
    refine le_trans ?_ (mul_le_mul (mul_le_mul a1 a2 (Real.exp_pos _).le (hp k)) a3
      (Real.exp_pos _).le (mul_nonneg (hp k) (hp c)))
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsplit : ∀ x : ℝ, (n : ℝ) * (x + 2 * x ^ 2) = n * x + n * (2 * x ^ 2) := fun x => by ring
    simp only [hsplit]
    have : 2 * (n : ℝ) * (1 / 2 : ℝ) ^ t ≤ 4 * y := by linarith only [t5]
    linarith only [hγn, hρn, q1, q2, this]
  -- `(1 - T²/n) ι ≥ 1/4`
  have hT : ((k + c + t + y : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hT2 : ((k + c + t + y : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have := pow_le_pow_left₀ (by positivity) hT 2
    nlinarith only [this, hLn]
  have hF : 1 / 2 ≤ 1 - ((k + c + t + y : ℕ) : ℝ) ^ 2 / n := by
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  have hι2 : 1 / 2 ≤ s133ι n := by
    have : 16 / L ≤ 1 / 2 := by rw [div_le_iff₀ hL0]; linarith
    linarith
  have hFι : 1 / 4 ≤ (1 - ((k + c + t + y : ℕ) : ℝ) ^ 2 / n) * s133ι n := by
    nlinarith only [hF, hι2]
  have hlow := s133_Elow_ge (vb := vb) (lp := lp) (n := n) (k := k) (c := c) (t := t) (y := y)
    (ι := s133ι n) hn (by linarith) (by linarith)
  rw [s133_e0, hq, mul_pow, mul_pow, mul_pow] at hlow
  -- assemble
  set Lg := Real.log (2 * Real.exp 1 * (L + 1)) with hLgdef
  have hlc : Real.log (2 * Real.exp 1 * c) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlt : Real.log (2 * Real.exp 1 * t) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlk : Real.log (2 * Real.exp 1 * k) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hLg := s062_Lg_le (L := L) (by linarith only [hL100])
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hy0 : (0 : ℝ) ≤ y := by positivity
  refine ⟨c * (1 + Real.log γ) + t * (1 + Real.log ρ) - 2 * Lg - (γ + ρ) * L - 2 / 5 - 4 * y -
    36 * ℓ ^ 2 - Real.log 4, ?_, ?_, ?_⟩
  · -- `Y ≥ -6L`
    have h1 : 0 ≤ (c : ℝ) * (1 + Real.log γ) := by positivity
    have h2 : 0 ≤ (t : ℝ) * (1 + Real.log ρ) := mul_nonneg (by positivity) lb0
    have hgr : (γ + ρ) * L ≤ 3 * (141422 / 100000) * L := by
      have : γ + ρ ≤ 3 * (141422 / 100000) := by linarith
      exact mul_le_mul_of_nonneg_right this hL0.le
    have hsq : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hlog1 (by norm_num)
    linarith only [h1, h2, hgr, hsq, hLg, hlog, hy4, h4, hL100, hlog1, hℓ, hLgdef]
  · -- `C(n,k) 2^{-k²} e^Y ≤ E_low`
    set Tk' := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k
    set Tc' := (n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c
    set Tt' := (n.choose t : ℝ) * ((1 / 2 : ℝ) ^ c) ^ t
    set Ty' := (n.choose y : ℝ) * ((1 / 2 : ℝ) ^ (y * t) * (1 / 2 : ℝ) ^ (y * y))
    set Ak := (1 - (1 / 2 : ℝ) ^ k) ^ n
    set Ac := (1 - (1 / 2 : ℝ) ^ c) ^ n
    set At := (1 - (1 / 2 : ℝ) ^ t) ^ n
    have Ty2 : Real.exp (-(36 * ℓ ^ 2)) ≤ Ty' * At := by
      have := hyy.trans Ty
      simpa only [hq] using this
    have hTc : Real.exp (c * (1 + Real.log γ) - Lg) ≤ Tc' :=
      le_trans (Real.exp_le_exp.2 (by linarith only [hlc])) Tc
    have hTt : Real.exp (t * (1 + Real.log ρ) - Lg) ≤ Tt' :=
      le_trans (Real.exp_le_exp.2 (by linarith only [hlt])) Tt
    have hY : Real.exp (c * (1 + Real.log γ) + t * (1 + Real.log ρ) - 2 * Lg - (γ + ρ) * L -
        2 / 5 - 4 * y - 36 * ℓ ^ 2 - Real.log 4) ≤
        1 / 4 * (Tc' * Tt' * (Ty' * At) * (Ak * Ac * At)) := by
      have := mul_le_mul (mul_le_mul (mul_le_mul hTc hTt (Real.exp_pos _).le
        (le_trans (Real.exp_pos _).le hTc)) Ty2 (Real.exp_pos _).le (by
          exact mul_nonneg (le_trans (Real.exp_pos _).le hTc)
            (le_trans (Real.exp_pos _).le hTt))) hE3 (Real.exp_pos _).le (by
          exact mul_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le hTc)
            (le_trans (Real.exp_pos _).le hTt)) (le_trans (Real.exp_pos _).le Ty2))
      rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
      simp only [← Real.exp_add]
      exact Real.exp_le_exp.2 (le_of_eq (by ring))
    have hTk0 : 0 ≤ Tk' := by positivity
    have hP : 0 ≤ Tk' * (Tc' * Tt' * (Ty' * At) * (Ak * Ac * At)) :=
      mul_nonneg hTk0 (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (mul_nonneg (by positivity) (hp t))) (mul_nonneg (mul_nonneg (hp k) (hp c)) (hp t)))
    have hlow' : (1 - ((k + c + t + y : ℕ) : ℝ) ^ 2 / n) * s133ι n *
        (Tk' * (Tc' * Tt' * (Ty' * At) * (Ak * Ac * At))) ≤ s133Elow vb lp n := by
      refine le_trans (le_of_eq ?_) hlow
      ring
    calc Tk' * Real.exp (c * (1 + Real.log γ) + t * (1 + Real.log ρ) - 2 * Lg - (γ + ρ) * L -
          2 / 5 - 4 * y - 36 * ℓ ^ 2 - Real.log 4)
        ≤ Tk' * (1 / 4 * (Tc' * Tt' * (Ty' * At) * (Ak * Ac * At))) :=
          mul_le_mul_of_nonneg_left hY hTk0
      _ = 1 / 4 * (Tk' * (Tc' * Tt' * (Ty' * At) * (Ak * Ac * At))) := by ring
      _ ≤ (1 - ((k + c + t + y : ℕ) : ℝ) ^ 2 / n) * s133ι n *
          (Tk' * (Tc' * Tt' * (Ty' * At) * (Ak * Ac * At))) :=
          mul_le_mul_of_nonneg_right hFι hP
      _ ≤ s133Elow vb lp n := hlow'
  · -- the exponent
    have hex := s133_exp (L := L) (ℓ := ℓ) (k := k) (c := c) (t := t) (γ := γ) (ρ := ρ)
      (A := 1 + Real.log γ) (B := 1 + Real.log ρ) hL0.le (by linarith only [hlog1])
      (by linarith only [k3]) (by linarith only [c3]) (by linarith only [t3])
      (by linarith only [lg1]) lg3 lb0 lb2 (by linarith only [s062_f1_ge hγ1 hγ2])
      (by linarith only [s062_f2_ge hρ1 hρ2])
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Tk (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsq : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hlog1 (by norm_num)
    have e : (k : ℝ) * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * k) +
        (c * (1 + Real.log γ) + t * (1 + Real.log ρ) - 2 * Lg - (γ + ρ) * L - 2 / 5 - 4 * y -
          36 * ℓ ^ 2 - Real.log 4) = ((k + c) * (1 + Real.log γ) + t * (1 + Real.log ρ) -
          (γ + ρ) * L) - Real.log (2 * Real.exp 1 * k) - 2 * Lg - 2 / 5 - 4 * y - 36 * ℓ ^ 2 -
          Real.log 4 := by ring
    rw [e]
    linarith only [hex, hlk, hLg, h4, hsq, hy4, hL0, hℓ, hLgdef, hlog]

end Modal.Random
