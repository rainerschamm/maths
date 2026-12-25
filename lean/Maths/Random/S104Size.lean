import Maths.Random.S104Num
import Maths.Random.S077BSize

/-!
# S104, part 9: the sizes

`L = log₂ n`. Our sizes for frame 16119775:
* `k = |S|`: `U = n 2^{-k} ∈ (√2 L, 2√2 L]` (`s184kc (1/2)`);
* `c = |C|`: `μ = n 2^{-c} ∈ (L/2, L]` (`s184kc (-1)`);
* `m = |P|`: `λ = n 2^{-m} ∈ (2^{-9/8} L, 2^{-1/8} L]` (`s184kc (-9/8)`);
* `d = |D|`: `λ₂ = n 2^{-d} ∈ (L/(2√2), L/√2]` (`s184kc (-3/2)`);
* `b = |P ∪ Q| = ⌈3L/2⌉`, `r = |D ∪ T| = ⌈4L/3⌉`, `e = |E| = ⌈L⌉`;
* `i₁ = ⌊L/100⌋` (far pairs), `i₂ = ⌈3L/5⌉` (middle pairs),
  `j₀ = ⌈3 log₂ L⌉ + 3` and `m₀ = 2 j₀` (the exclusions).

**Deviation from the book**, which has `r = ⌈1.3 L⌉` and `λ/L ∈ (0.4, 0.8]`: our windows are of
the form `(2^a L, 2^{a+1} L]` (`s184kc a`); with `r = 4L/3` and `a = -9/8` every margin stays
positive when each window is taken at its worst end separately (`S104Num.lean`).
`S104Sz n` collects the facts about these sizes; `s104_sizes`: they hold for large `n`.
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM

noncomputable def s104kk (n : ℕ) : ℕ := s184kc (1 / 2) n
noncomputable def s104cc (n : ℕ) : ℕ := s184kc (-1) n
noncomputable def s104mm (n : ℕ) : ℕ := s184kc (-9 / 8) n
noncomputable def s104dd (n : ℕ) : ℕ := s184kc (-3 / 2) n
noncomputable def s104bb (n : ℕ) : ℕ := ⌈3 / 2 * s059L n⌉₊
noncomputable def s104rr (n : ℕ) : ℕ := ⌈4 / 3 * s059L n⌉₊
noncomputable def s104ee (n : ℕ) : ℕ := ⌈s059L n⌉₊
noncomputable def s104i1 (n : ℕ) : ℕ := ⌊s059L n / 100⌋₊
noncomputable def s104i2 (n : ℕ) : ℕ := ⌈3 / 5 * s059L n⌉₊
noncomputable def s104j0 (n : ℕ) : ℕ := ⌈3 * Real.logb 2 (s059L n)⌉₊ + 3
noncomputable def s104m0 (n : ℕ) : ℕ := 2 * s104j0 n

/-- The facts about the sizes at one `n`. -/
structure S104Sz (n : ℕ) : Prop where
  n1 : 1 ≤ n
  L1 : 90000 ≤ s059L n
  k1 : 1 ≤ s104kk n
  kL : (s104kk n : ℝ) ≤ s059L n
  kD : s059L n - Real.logb 2 (s059L n) - 3 / 2 ≤ s104kk n
  U1 : √2 * s059L n < n * (1 / 2 : ℝ) ^ s104kk n
  U2 : (n : ℝ) * (1 / 2 : ℝ) ^ s104kk n ≤ 2 * √2 * s059L n
  c1 : 1 ≤ s104cc n
  cL : (s104cc n : ℝ) ≤ s059L n
  cD : s059L n - Real.logb 2 (s059L n) ≤ s104cc n
  mu1 : s059L n / 2 < n * (1 / 2 : ℝ) ^ s104cc n
  mu2 : (n : ℝ) * (1 / 2 : ℝ) ^ s104cc n ≤ s059L n
  m1 : 1 ≤ s104mm n
  mL : (s104mm n : ℝ) ≤ s059L n
  mD : s059L n - Real.logb 2 (s059L n) + 1 / 8 ≤ s104mm n
  la1 : (2 : ℝ) ^ (-9 / 8 : ℝ) * s059L n < n * (1 / 2 : ℝ) ^ s104mm n
  la2 : (n : ℝ) * (1 / 2 : ℝ) ^ s104mm n ≤ (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) * s059L n
  d1 : 1 ≤ s104dd n
  dL : (s104dd n : ℝ) ≤ s059L n
  dD : s059L n - Real.logb 2 (s059L n) + 1 / 2 ≤ s104dd n
  lb1 : s059L n / (2 * √2) < n * (1 / 2 : ℝ) ^ s104dd n
  lb2 : (n : ℝ) * (1 / 2 : ℝ) ^ s104dd n ≤ s059L n / √2
  b1 : 3 / 2 * s059L n ≤ s104bb n
  b2 : (s104bb n : ℝ) < 3 / 2 * s059L n + 1
  r1 : 4 / 3 * s059L n ≤ s104rr n
  r2 : (s104rr n : ℝ) < 4 / 3 * s059L n + 1
  e1 : s059L n ≤ s104ee n
  e2 : (s104ee n : ℝ) < s059L n + 1
  i1 : (s104i1 n : ℝ) ≤ s059L n / 100
  i1' : s059L n / 100 - 1 < s104i1 n
  i2 : 3 / 5 * s059L n ≤ s104i2 n
  i2' : (s104i2 n : ℝ) < 3 / 5 * s059L n + 1
  j01 : 3 * Real.logb 2 (s059L n) + 3 ≤ s104j0 n
  j02 : (s104j0 n : ℝ) < 3 * Real.logb 2 (s059L n) + 4
  lgL : 0 ≤ Real.logb 2 (s059L n)
  lgL' : Real.logb 2 (s059L n) ≤ s059L n / 100
  lg2 : (Real.logb 2 (s059L n) + 1) ^ 2 ≤ s059L n / 10000
  cube : 10 ^ 6 * s059L n ^ 3 ≤ n

/-- **The sizes for large `n`.** -/
theorem s104_sizes : ∀ᶠ n : ℕ in atTop, S104Sz n := by
  have wk := s184_window (1 / 2)
  have wc := s184_window (-1)
  have wm := s184_window (-9 / 8)
  have wd := s184_window (-3 / 2)
  have hL := s059_tendsto_L.eventually_ge_atTop (90000 : ℝ)
  filter_upwards [wk, wc, wm, wd, hL, s077b_ev_logb, s077b_ev_lg2, s077b_ev_cube] with n
    ⟨hn, k1, kL, kD, U1, U2⟩ ⟨_, c1, cL, cD, mu1, mu2⟩ ⟨_, m1, mL, mD, la1, la2⟩
    ⟨_, d1, dL, dD, lb1, lb2⟩ hL4 ⟨_, hlg⟩ hlg2 hcube
  rw [show s184kc (1 / 2) n = s104kk n from rfl] at k1 kL kD U1 U2
  rw [show s184kc (-1) n = s104cc n from rfl] at c1 cL cD mu1 mu2
  rw [show s184kc (-9 / 8) n = s104mm n from rfl] at m1 mL mD la1 la2
  rw [show s184kc (-3 / 2) n = s104dd n from rfl] at d1 dL dD lb1 lb2
  set L := s059L n
  have hL0 : 0 ≤ L := by linarith
  have hlg0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hs2 : (0 : ℝ) < √2 := by positivity
  refine ⟨hn, hL4, k1, kL, by linarith, ?_, ?_, c1, cL, by linarith, ?_, ?_, m1, mL,
    by linarith, la1, la2, d1, dL, by linarith, ?_, ?_, Nat.le_ceil _,
    Nat.ceil_lt_add_one (by positivity), Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity),
    Nat.le_ceil _, Nat.ceil_lt_add_one hL0, Nat.floor_le (by positivity), ?_,
    Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity), ?_, ?_, hlg0, hlg, hlg2, hcube⟩
  · rwa [s077b_two_rpow_half] at U1
  · rwa [show (1 / 2 + 1 : ℝ) = 1 / 2 + 1 from rfl, s077b_two_rpow_three_half] at U2
  · rw [Real.rpow_neg_one] at mu1; simpa [div_eq_inv_mul] using mu1
  · norm_num at mu2; exact mu2
  · have e : (2 : ℝ) ^ (-3 / 2 : ℝ) = 1 / (2 * √2) := by
      rw [show (-3 / 2 : ℝ) = -(1 / 2 + 1) by norm_num, Real.rpow_neg (by norm_num),
        s077b_two_rpow_three_half, one_div]
    rw [e] at lb1
    calc L / (2 * √2) = 1 / (2 * √2) * L := by ring
      _ < _ := lb1
  · have e : (2 : ℝ) ^ (-3 / 2 + 1 : ℝ) = 1 / √2 := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
        s077b_two_rpow_half, one_div]
    rw [e] at lb2
    calc (n : ℝ) * (1 / 2 : ℝ) ^ s104dd n ≤ 1 / √2 * L := lb2
      _ = L / √2 := by ring
  · have := Nat.lt_floor_add_one (L / 100)
    simp only [s104i1]; linarith
  · simp only [s104j0]; push_cast
    have := Nat.le_ceil (3 * Real.logb 2 L); linarith
  · simp only [s104j0]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.logb 2 L by positivity); linarith

end Modal.S104
