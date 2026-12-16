import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The first-moment sum of Theorem 148 tends to zero

Monograph, chapter 5, Theorem `thm:chain-source-absent` (statement 148), at `p = 1/2`.
A partition of a frame with (H1) to (H4) gives a seed `S` (`k` points), its class `C`
(`h` points), the cluster `Y = Z(C)` (`j` points), and the *whole pool* `Π` of the points
outside `S ∪ C ∪ Y` that receive no arrow from `S ∪ Y` and send none into `Y`. The union bound
over `(S, C, Y)` and over the exact pool `R = Π` (probability side: `Part148`, to be merged into
`Maths/Statements/S148.lean`) gives the sum `s148Sum n` defined here; its term for sizes
`(k, h, j)` is the book's exact product `Pr(B_τ)` summed over the pool size `e` with the
binomial weights of the pool (`s148F`, `s148Pool`). We prove `s148Sum n → 0`
(`s148_sum_tendsto_zero`) with the explicit bound `s148_sum_eventually_le`:
`s148Sum n ≤ 8/⌊log₂ n⌋! + 4/n² + 4000 (ℒ/10)³ e^{-ℒ/10}` for large `n`, `ℒ = ln n`,
that is `O((log n)³ n^{-1/10})`. The book's rate `e^{-0.14 L} = n^{-0.20}` is not verified;
ours is weaker.

## Proof (differs from the book's in the tools; no events `G_1, …, G_5`, no Chernoff bound)

Write `x = 2^{-k}`, `U = n x`, `y = 2^{-h}`, `L = log₂ n`, `ℒ = ln n`, `γ = U/L`.

* The pool factor `Pool(N, π, M) = ∑_e C(N,e) π^e (1-π)^{N-e} (1-2^{-e})^M` is at most `1`,
  at most `N π`, and, by the tangent line `M 2^{-e} ≥ θ (1 + ln(M/θ) - e ln 2)` of the convex
  function `e ↦ M 2^{-e}`, at most `exp(-θ (1 + ln(M/θ)) + (2^θ - 1) π N)` for every `θ > 0`
  (`s148_pool_le_tangent`; this replaces the book's Chernoff bound).
* `C(n-k,h) 2^{-hk} (1-x)^{n-k-h} ≤ 2 b(h)`, with `b(h) = C(n,h) x^h (1-x)^{n-h}`, and
  `C(n-k-h,j) 2^{-jh} (1-y)^{n-j} ≤ c_h(j) = C(n,j) y^j (1-y)^{n-j}` (`s148_term_le`): binomial
  weights, so sums over `h` of `b(h) s^h` are `(1 - x + x s)^n ≤ e^{-U(1-s)}`.
* `U ≤ 1`: the term is at most `2 U/k!` (`s148_small`). `U ≥ ℒ²`: some `j ≥ 1` costs
  `∑_{j ≥ 1} c_h(j) ≤ n y`, so the term is at most `2 · 4^k n e^{-U/4}` (`s148_large`).
* `1 < U < ℒ²` (`s148_window`), by `j`, each piece at most `e^{-ℒ/10}` for large `n`:
  `j = 1` (`s148_piece1`): `c ≤ 1`, `β^{k+h} = 2^{-k-h}`, pool with `2^θ = 4L/U`: exponent
  `L (2 + 2 ln γ - 3 ln 2 - 3γ/4) ≤ L ln(8/9)` (the exponent `ln(8/9) = -0.118` of Theorem 151;
  the book's `Ψ_1` has maximum `-0.146`; ours is weaker because the sum over `h` is bounded by a
  binomial moment). `j = 2` (`s148_piece2`): `c ≤ n y/2` (from `μ² e^{-μ} ≤ μ/e`), pool with
  `2^θ = 16 L/U`: `L (2 + 2 ln γ + ln 3 - 5 ln 2 - 11γ/16) ≤ -L/5`. `3 ≤ j ≤ ℒ²`
  (`s148_piece3`): `c ≤ (n y)^j/j!`, pool with `2^θ = 4^j L/U`:
  `L (2 + 2 ln γ - 7γ/8) - j ℒ ≤ -L/3`. `j > ℒ²` (`s148_piece4`): `Pool ≤ n π = U 4^{-j}`.
  The errors are `O((ln ℒ)²)` (`s148_err`).
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

/-! ## Definitions -/

/-- The pool factor `∑_e C(N,e) π^e (1-π)^{N-e} (1 - 2^{-e})^M`. -/
noncomputable def s148Pool (N : ℕ) (q : ℝ) (M : ℕ) : ℝ :=
  ∑ e ∈ range (N + 1), (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) *
    (1 - (1 / 2 : ℝ) ^ e) ^ M

/-- The bound for one triple of sizes `(k, h, j)` (before the binomial coefficients). -/
noncomputable def s148F (n k h j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k * k + h * k + j * h) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - h) *
    (1 - (1 / 2 : ℝ) ^ h) ^ (n - j) * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) *
    s148Pool (n - k - h - j) ((1 / 2 : ℝ) ^ (k + 2 * j)) (n - k - j)

/-- `s148F` for non-empty sets, `0` otherwise. -/
noncomputable def s148G (n k h j : ℕ) : ℝ :=
  if 1 ≤ k ∧ 1 ≤ h ∧ 1 ≤ j then s148F n k h j else 0

/-- The inner sums for a fixed seed size `k`. -/
noncomputable def s148Inner (n k : ℕ) : ℝ :=
  ∑ h ∈ range (n - k + 1), ((n - k).choose h : ℝ) *
    ∑ j ∈ range (n - k - h + 1), ((n - k - h).choose j : ℝ) * s148G n k h j

/-- The union bound of Theorem 148. -/
noncomputable def s148Sum (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * s148Inner n k

/-! ## Elementary facts -/

lemma s148_hp_nonneg (e : ℕ) : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e := by positivity

lemma s148_hp_le_one (e : ℕ) : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma s148_hp_le_half {e : ℕ} (he : 1 ≤ e) : (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
  calc (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    _ = 1 / 2 := by norm_num

lemma s148_one_sub_hp_nonneg (e : ℕ) : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ e := by
  linarith [s148_hp_le_one e]

/-- The binomial weights sum to one. -/
lemma s148_binom_sum (N : ℕ) (q : ℝ) :
    ∑ e ∈ range (N + 1), (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) = 1 := by
  calc ∑ e ∈ range (N + 1), (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e)
      = ∑ e ∈ range (N + 1), q ^ e * (1 - q) ^ (N - e) * (N.choose e : ℝ) :=
        sum_congr rfl fun e _ => by ring
    _ = (q + (1 - q)) ^ N := (add_pow q (1 - q) N).symm
    _ = 1 := by ring

/-- The binomial moment `∑_h C(N,h) q^h (1-q)^{N-h} s^h = (1 - q + q s)^N`. -/
lemma s148_binom_moment (N : ℕ) (q s : ℝ) :
    ∑ e ∈ range (N + 1), (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) * s ^ e =
      (1 - q + q * s) ^ N := by
  have := add_pow (q * s) (1 - q) N
  rw [show q * s + (1 - q) = 1 - q + q * s by ring] at this
  rw [this]; exact sum_congr rfl fun e _ => by rw [mul_pow]; ring

/-- `(1 - q + q s)^N ≤ exp(-N q (1 - s))` for `0 ≤ q ≤ 1`, `0 ≤ s`. -/
lemma s148_moment_le_exp {q s : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s) (N : ℕ) :
    (1 - q + q * s) ^ N ≤ Real.exp (-(N * q * (1 - s))) := by
  have h0 : 0 ≤ 1 - q + q * s := by nlinarith
  have h1 : 1 - q + q * s ≤ Real.exp (-(q * (1 - s))) := by
    linarith [Real.add_one_le_exp (-(q * (1 - s)))]
  calc (1 - q + q * s) ^ N ≤ Real.exp (-(q * (1 - s))) ^ N := pow_le_pow_left₀ h0 h1 N
    _ = Real.exp (-(N * q * (1 - s))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring

/-! ## The pool factor -/

section Pool

variable {q : ℝ}

lemma s148_pool_term_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) (N M e : ℕ) :
    0 ≤ (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) * (1 - (1 / 2 : ℝ) ^ e) ^ M := by
  have : 0 ≤ 1 - q := by linarith
  have := s148_one_sub_hp_nonneg e
  positivity

lemma s148_pool_nonneg (hq : 0 ≤ q) (hq1 : q ≤ 1) (N M : ℕ) : 0 ≤ s148Pool N q M :=
  sum_nonneg fun e _ => s148_pool_term_nonneg hq hq1 N M e

lemma s148_pool_le_one (hq : 0 ≤ q) (hq1 : q ≤ 1) (N M : ℕ) : s148Pool N q M ≤ 1 := by
  rw [← s148_binom_sum N q]
  refine sum_le_sum fun e _ => ?_
  have h1 : (1 - (1 / 2 : ℝ) ^ e) ^ M ≤ 1 :=
    pow_le_one₀ (s148_one_sub_hp_nonneg e) (by linarith [s148_hp_nonneg e])
  have : 0 ≤ 1 - q := by linarith
  have h2 : 0 ≤ (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) := by positivity
  calc (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) * (1 - (1 / 2 : ℝ) ^ e) ^ M
      ≤ (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) * 1 := by gcongr
    _ = _ := mul_one _

/-- `Pool ≤ N π` when `M ≥ 1` (the empty pool cannot dominate). -/
lemma s148_pool_le_mean (hq : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    s148Pool N q M ≤ N * q := by
  have hterm : ∀ e ∈ range (N + 1),
      (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) * (1 - (1 / 2 : ℝ) ^ e) ^ M ≤
        (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) - if e = 0 then (1 - q) ^ N else 0 := by
    intro e _
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [zero_pow (by omega : M ≠ 0)]
    · have h1 : (1 - (1 / 2 : ℝ) ^ e) ^ M ≤ 1 :=
        pow_le_one₀ (s148_one_sub_hp_nonneg e) (by linarith [s148_hp_nonneg e])
      have : 0 ≤ 1 - q := by linarith
      have h2 : 0 ≤ (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) := by positivity
      rw [if_neg (show e ≠ 0 by omega), sub_zero]
      calc _ ≤ (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) * 1 := by gcongr
        _ = _ := mul_one _
  calc s148Pool N q M ≤ ∑ e ∈ range (N + 1),
        ((N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) - if e = 0 then (1 - q) ^ N else 0) :=
        sum_le_sum hterm
    _ = 1 - (1 - q) ^ N := by
        rw [sum_sub_distrib, s148_binom_sum, sum_ite_eq' (range (N + 1)) 0]
        simp
    _ ≤ N * q := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) N
        rw [← sub_eq_add_neg] at this
        linarith

/-- The tangent line: `(1 - 2^{-e})^M ≤ exp(-θ (1 + ln(M/θ))) · exp(θ ln 2)^e`. -/
lemma s148_tangent {θ : ℝ} (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M) (e : ℕ) :
    (1 - (1 / 2 : ℝ) ^ e) ^ M ≤
      Real.exp (-(θ * (1 + Real.log (M / θ)))) * Real.exp (θ * Real.log 2) ^ e := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hx : (1 / 2 : ℝ) ^ e = Real.exp (-(e * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [one_div, inv_pow]
  have hkey : (M : ℝ) * (1 / 2) ^ e =
      θ * Real.exp (Real.log (M / θ) - e * Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by positivity), hx, Real.exp_neg]
    field_simp
  have htan : θ * (1 + (Real.log (M / θ) - e * Real.log 2)) ≤ (M : ℝ) * (1 / 2) ^ e := by
    rw [hkey]
    have := Real.add_one_le_exp (Real.log (M / θ) - e * Real.log 2)
    nlinarith
  have h1 : (1 - (1 / 2 : ℝ) ^ e) ^ M ≤ Real.exp (-((M : ℝ) * (1 / 2) ^ e)) := by
    calc (1 - (1 / 2 : ℝ) ^ e) ^ M ≤ Real.exp (-((1 / 2 : ℝ) ^ e)) ^ M :=
          pow_le_pow_left₀ (s148_one_sub_hp_nonneg e) (Real.one_sub_le_exp_neg _) M
      _ = Real.exp (-((M : ℝ) * (1 / 2) ^ e)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  refine h1.trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

/-- The tangent bound for the pool: for `θ > 0` and `M ≥ 1`,
`Pool ≤ exp(-θ (1 + ln(M/θ)) + (2^θ - 1) π N)`. -/
lemma s148_pool_le_tangent (hq : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {θ : ℝ} (hθ : 0 < θ) :
    s148Pool N q M ≤ Real.exp (-(θ * (1 + Real.log (M / θ))) +
      (Real.exp (θ * Real.log 2) - 1) * q * N) := by
  set t := Real.exp (θ * Real.log 2) with ht
  have ht1 : 1 ≤ t := by
    rw [ht]; apply Real.one_le_exp; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set c := Real.exp (-(θ * (1 + Real.log (M / θ)))) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  calc s148Pool N q M ≤ ∑ e ∈ range (N + 1),
        (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) * (c * t ^ e) := by
        refine sum_le_sum fun e _ => ?_
        have : 0 ≤ 1 - q := by linarith
        have h2 : 0 ≤ (N.choose e : ℝ) * q ^ e * (1 - q) ^ (N - e) := by positivity
        exact mul_le_mul_of_nonneg_left (s148_tangent hθ hM e) h2
    _ = c * (1 - q + q * t) ^ N := by
        rw [← s148_binom_moment, mul_sum]
        exact sum_congr rfl fun e _ => by ring
    _ ≤ c * Real.exp ((t - 1) * q * N) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have h0 : 0 ≤ 1 - q + q * t := by nlinarith
        calc (1 - q + q * t) ^ N ≤ Real.exp ((t - 1) * q) ^ N := by
              refine pow_le_pow_left₀ h0 ?_ N
              linarith [Real.add_one_le_exp ((t - 1) * q)]
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ = _ := by rw [hc, ← Real.exp_add]

end Pool

/-! ## The bound for one triple of sizes -/

section Term

/-- `2k ≤ 2^k` for `k ≥ 1`. -/
lemma s148_two_mul_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := Nat.lt_two_pow_self (n := m)
  rw [pow_succ]; omega

/-- `(1 - 2^{-k})^k ≥ 1/2` for `k ≥ 1`. -/
lemma s148_one_sub_pow_ge {k : ℕ} (hk : 1 ≤ k) : 1 / 2 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ k := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 : ℝ) ^ k by
    linarith [s148_hp_le_one k]) k
  rw [← sub_eq_add_neg] at h1
  have h2 : (k : ℝ) * (1 / 2) ^ k ≤ 1 / 2 := by
    have : ((2 * k : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast s148_two_mul_le_two_pow hk
    push_cast at this
    rw [one_div, inv_pow]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ h2k]; linarith
  linarith

/-- The weight `b(h) = C(n,h) x^h (1-x)^{n-h}` with `x = 2^{-k}`. -/
noncomputable def s148b (n k h : ℕ) : ℝ :=
  (n.choose h : ℝ) * ((1 / 2 : ℝ) ^ k) ^ h * (1 - (1 / 2 : ℝ) ^ k) ^ (n - h)

/-- The weight `c_h(j) = C(n,j) y^j (1-y)^{n-j}` with `y = 2^{-h}`. -/
noncomputable def s148c (n h j : ℕ) : ℝ :=
  (n.choose j : ℝ) * ((1 / 2 : ℝ) ^ h) ^ j * (1 - (1 / 2 : ℝ) ^ h) ^ (n - j)

lemma s148b_nonneg (n k h : ℕ) : 0 ≤ s148b n k h := by
  have := s148_one_sub_hp_nonneg k; unfold s148b; positivity

lemma s148c_nonneg (n h j : ℕ) : 0 ≤ s148c n h j := by
  have := s148_one_sub_hp_nonneg h; unfold s148c; positivity

/-- The pool factor for the sizes `(k, h, j)`. -/
noncomputable def s148P (n k h j : ℕ) : ℝ :=
  s148Pool (n - k - h - j) ((1 / 2 : ℝ) ^ (k + 2 * j)) (n - k - j)

/-- The bound for one triple. -/
lemma s148_term_le {n k h j : ℕ} (hk : 1 ≤ k) (hkh : k + h ≤ n) :
    ((n - k).choose h : ℝ) * (((n - k - h).choose j : ℝ) * s148F n k h j) ≤
      2 * (1 / 2 : ℝ) ^ (k * k) * s148b n k h * s148c n h j *
        (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) * s148P n k h j := by
  set x := (1 / 2 : ℝ) ^ k with hx
  set y := (1 / 2 : ℝ) ^ h with hy
  have hx1 := s148_one_sub_hp_nonneg k
  have hy1 := s148_one_sub_hp_nonneg h
  have hj1 := s148_one_sub_hp_nonneg j
  have hP : 0 ≤ s148P n k h j :=
    s148_pool_nonneg (s148_hp_nonneg _) (s148_hp_le_one _) _ _
  have hpow : (1 / 2 : ℝ) ^ (k * k + h * k + j * h) = (1 / 2 : ℝ) ^ (k * k) * x ^ h * y ^ j := by
    rw [pow_add, pow_add, hx, hy, ← pow_mul, ← pow_mul, mul_comm k h, mul_comm h j]
  have hxk : (1 - x) ^ (n - k - h) ≤ 2 * (1 - x) ^ (n - h) := by
    have hsplit : (1 - x) ^ (n - h) = (1 - x) ^ (n - k - h) * (1 - x) ^ k := by
      rw [← pow_add]; congr 1; omega
    have := s148_one_sub_pow_ge hk
    rw [hsplit]
    have h0 : 0 ≤ (1 - x) ^ (n - k - h) := pow_nonneg hx1 _
    nlinarith
  have hc1 : ((n - k).choose h : ℝ) ≤ n.choose h := by
    exact_mod_cast Nat.choose_le_choose h (Nat.sub_le n k)
  have hc2 : ((n - k - h).choose j : ℝ) ≤ n.choose j := by
    exact_mod_cast Nat.choose_le_choose j (by omega)
  unfold s148F s148b s148c
  rw [hpow, ← hx, ← hy]
  change _ ≤ _ * (_ * (1 - x) ^ (n - h)) * _ * _ * s148Pool (n - k - h - j)
    ((1 / 2 : ℝ) ^ (k + 2 * j)) (n - k - j)
  set P := s148Pool (n - k - h - j) ((1 / 2 : ℝ) ^ (k + 2 * j)) (n - k - j)
  have hx0 : 0 ≤ x := s148_hp_nonneg k
  have hy0 : 0 ≤ y := s148_hp_nonneg h
  have hP' : 0 ≤ P := hP
  have hx1' : 0 ≤ 1 - x := hx1
  have hy1' : 0 ≤ 1 - y := hy1
  calc ((n - k).choose h : ℝ) * (((n - k - h).choose j : ℝ) *
        ((1 / 2 : ℝ) ^ (k * k) * x ^ h * y ^ j * (1 - x) ^ (n - k - h) *
          (1 - y) ^ (n - j) * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) * P))
      = (((n - k).choose h : ℝ) * (1 - x) ^ (n - k - h)) *
        (((n - k - h).choose j : ℝ) * ((1 / 2 : ℝ) ^ (k * k) * x ^ h * y ^ j *
          (1 - y) ^ (n - j) * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) * P)) := by ring
    _ ≤ ((n.choose h : ℝ) * (2 * (1 - x) ^ (n - h))) *
        ((n.choose j : ℝ) * ((1 / 2 : ℝ) ^ (k * k) * x ^ h * y ^ j *
          (1 - y) ^ (n - j) * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) * P)) := by
        gcongr
    _ = _ := by ring

end Term

/-! ## The inner sums for a fixed `k` -/

section Inner

/-- `Q(k, j) = ∑_h b(h) c_h(j) (1 - 2^{-j})^{k+h}`. -/
noncomputable def s148Q (n k j : ℕ) : ℝ :=
  ∑ h ∈ Icc 1 n, s148b n k h * s148c n h j * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h)

lemma s148Q_nonneg (n k j : ℕ) : 0 ≤ s148Q n k j :=
  sum_nonneg fun h _ => by
    have := s148b_nonneg n k h; have := s148c_nonneg n h j
    have := s148_one_sub_hp_nonneg j; positivity

/-- The inner sums, bounded by `2 · 2^{-k²} ∑_j Q(k,j) P_j` for any bounds `P_j` of the pool
factors. -/
lemma s148_inner_le {n k : ℕ} (hk : 1 ≤ k) (P : ℕ → ℝ) (hP0 : ∀ j, 0 ≤ P j)
    (hP : ∀ j ∈ Icc 1 n, ∀ h, 1 ≤ h → k + h + j ≤ n → s148P n k h j ≤ P j) :
    s148Inner n k ≤ 2 * (1 / 2 : ℝ) ^ (k * k) * ∑ j ∈ Icc 1 n, s148Q n k j * P j := by
  set A := 2 * (1 / 2 : ℝ) ^ (k * k) with hA
  have hA0 : 0 ≤ A := by positivity
  set τ : ℕ → ℕ → ℝ := fun h j =>
    A * s148b n k h * s148c n h j * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) * P j with hτ
  have hτ0 : ∀ h j, 0 ≤ τ h j := fun h j => by
    have := s148b_nonneg n k h; have := s148c_nonneg n h j
    have := s148_one_sub_hp_nonneg j; have := hP0 j
    simp only [hτ]; positivity
  have hstep : ∀ h ∈ range (n - k + 1), ((n - k).choose h : ℝ) *
      ∑ j ∈ range (n - k - h + 1), ((n - k - h).choose j : ℝ) * s148G n k h j ≤
        if 1 ≤ h then ∑ j ∈ Icc 1 n, τ h j else 0 := by
    intro h hh
    by_cases h1 : 1 ≤ h
    · have hkh : k + h ≤ n := by simp only [mem_range] at hh; omega
      rw [if_pos h1, mul_sum]
      calc ∑ j ∈ range (n - k - h + 1), ((n - k).choose h : ℝ) *
            (((n - k - h).choose j : ℝ) * s148G n k h j)
          ≤ ∑ j ∈ range (n - k - h + 1), (if j ∈ Icc 1 n then τ h j else 0) := by
            refine sum_le_sum fun j hj => ?_
            by_cases hj1 : 1 ≤ j
            · have hjn : j ∈ Icc 1 n := by simp only [mem_range] at hj; simp only [mem_Icc]; omega
              rw [if_pos hjn]
              unfold s148G
              rw [if_pos ⟨hk, h1, hj1⟩]
              refine (s148_term_le hk hkh).trans ?_
              simp only [hτ, hA]
              have := s148b_nonneg n k h; have := s148c_nonneg n h j
              have := s148_one_sub_hp_nonneg j
              gcongr
              exact hP j hjn h h1 (by simp only [mem_range] at hj; omega)
            · unfold s148G
              rw [if_neg (by omega)]
              simp only [mul_zero]
              split_ifs
              · exact hτ0 h j
              · exact le_refl 0
        _ = ∑ j ∈ range (n - k - h + 1) ∩ Icc 1 n, τ h j := sum_ite_mem _ _ _
        _ ≤ ∑ j ∈ Icc 1 n, τ h j :=
            sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ => hτ0 h j
    · rw [if_neg h1]
      have h0 : h = 0 := by omega
      subst h0
      refine le_of_eq ?_
      refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ => ?_)
      unfold s148G; simp
  unfold s148Inner
  calc ∑ h ∈ range (n - k + 1), ((n - k).choose h : ℝ) *
        ∑ j ∈ range (n - k - h + 1), ((n - k - h).choose j : ℝ) * s148G n k h j
      ≤ ∑ h ∈ range (n - k + 1), (if 1 ≤ h then ∑ j ∈ Icc 1 n, τ h j else 0) :=
        sum_le_sum hstep
    _ = ∑ h ∈ (range (n - k + 1)).filter (1 ≤ ·), ∑ j ∈ Icc 1 n, τ h j := (sum_filter _ _).symm
    _ ≤ ∑ h ∈ Icc 1 n, ∑ j ∈ Icc 1 n, τ h j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => sum_nonneg fun j _ => hτ0 h j
        intro h hh
        simp only [mem_filter, mem_range] at hh
        simp only [mem_Icc]; omega
    _ = ∑ j ∈ Icc 1 n, ∑ h ∈ Icc 1 n, τ h j := sum_comm
    _ = A * ∑ j ∈ Icc 1 n, s148Q n k j * P j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold s148Q
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun h _ => ?_
        simp only [hτ]; ring

end Inner

/-! ## Bounds for `Q(k, j)` -/

section QBounds

/-- `∑_{h ≥ 1} b(h) s^h ≤ exp(-n x (1 - s))`. -/
lemma s148_b_moment_le (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ h ∈ Icc 1 n, s148b n k h * s ^ h ≤
      Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 - s))) := by
  have hsub : Icc 1 n ⊆ range (n + 1) := by
    intro h hh; simp only [mem_Icc] at hh; simp only [mem_range]; omega
  calc ∑ h ∈ Icc 1 n, s148b n k h * s ^ h ≤ ∑ h ∈ range (n + 1), s148b n k h * s ^ h :=
        sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => by
          have := s148b_nonneg n k h; positivity
    _ = (1 - (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k * s) ^ n := by
        rw [← s148_binom_moment]; rfl
    _ ≤ _ := s148_moment_le_exp (s148_hp_nonneg k) (s148_hp_le_one k) hs n

lemma s148_sum_c (n h : ℕ) : ∑ j ∈ range (n + 1), s148c n h j = 1 := s148_binom_sum n _

lemma s148_c_le_one (n h j : ℕ) : s148c n h j ≤ 1 := by
  rcases le_or_gt j n with hj | hj
  · rw [← s148_sum_c n h]
    exact single_le_sum (fun j _ => s148c_nonneg n h j) (mem_range.2 (by omega))
  · unfold s148c; rw [Nat.choose_eq_zero_of_lt hj]; simp

lemma s148_sum_c_Icc (n h : ℕ) :
    ∑ j ∈ Icc 1 n, s148c n h j ≤ min 1 (n * (1 / 2 : ℝ) ^ h) := by
  have hsplit : ∑ j ∈ range (n + 1), s148c n h j =
      s148c n h 0 + ∑ j ∈ Icc 1 n, s148c n h j := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    rfl
  have h0 : s148c n h 0 = (1 - (1 / 2 : ℝ) ^ h) ^ n := by unfold s148c; simp
  rw [s148_sum_c, h0] at hsplit
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 : ℝ) ^ h by
    linarith [s148_hp_le_one h]) n
  rw [← sub_eq_add_neg] at hb
  have := pow_nonneg (s148_one_sub_hp_nonneg h) n
  refine le_min ?_ ?_ <;> nlinarith

/-- `c_h(2) ≤ n 2^{-h} / 2` for `h ≥ 1` (from `μ² e^{-μ} ≤ μ/e`). -/
lemma s148_c_two_le (n : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    s148c n h 2 ≤ n * (1 / 2 : ℝ) ^ h / 2 := by
  set y := (1 / 2 : ℝ) ^ h with hy
  have hy0 : 0 ≤ y := s148_hp_nonneg h
  have hy2 : y ≤ 1 / 2 := s148_hp_le_half hh
  set μ := (n : ℝ) * y with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hch : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have := Nat.choose_le_pow_div (α := ℝ) 2 n
    simpa using this
  have hpow : (1 - y) ^ (n - 2) ≤ Real.exp (1 - μ) := by
    calc (1 - y) ^ (n - 2) ≤ Real.exp (-y) ^ (n - 2) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg y) _
      _ = Real.exp (-(((n - 2 : ℕ) : ℝ) * y)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (1 - μ) := by
          apply Real.exp_le_exp.2
          have : (n : ℝ) - 2 ≤ ((n - 2 : ℕ) : ℝ) := by
            rcases le_or_gt 2 n with h2 | h2
            · rw [Nat.cast_sub h2]; norm_num
            · have : (n : ℝ) < 2 := by exact_mod_cast h2
              have : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
              linarith
          rw [hμ]; nlinarith
  have hkey : μ * Real.exp (1 - μ) ≤ 1 := by
    have h1 := Real.add_one_le_exp (μ - 1)
    have h2 : Real.exp (1 - μ) * Real.exp (μ - 1) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 0 ≤ Real.exp (1 - μ) := (Real.exp_pos _).le
    nlinarith
  unfold s148c
  rw [← hy]
  have he0 : 0 ≤ (1 - y) ^ (n - 2) := pow_nonneg (by linarith) _
  calc (n.choose 2 : ℝ) * y ^ 2 * (1 - y) ^ (n - 2)
      ≤ (n : ℝ) ^ 2 / 2 * y ^ 2 * Real.exp (1 - μ) := by gcongr
    _ = μ / 2 * (μ * Real.exp (1 - μ)) := by rw [hμ]; ring
    _ ≤ μ / 2 * 1 := by gcongr
    _ = n * y / 2 := by rw [hμ]; ring

/-- `c_h(j) ≤ n^j 2^{-hj} / j!`. -/
lemma s148_c_le_pow (n h j : ℕ) :
    s148c n h j ≤ (n : ℝ) ^ j / j ! * ((1 / 2 : ℝ) ^ j) ^ h := by
  have hch := Nat.choose_le_pow_div (α := ℝ) j n
  have h1 : (1 - (1 / 2 : ℝ) ^ h) ^ (n - j) ≤ 1 :=
    pow_le_one₀ (s148_one_sub_hp_nonneg h) (by linarith [s148_hp_nonneg h])
  have h2 : ((1 / 2 : ℝ) ^ h) ^ j = ((1 / 2 : ℝ) ^ j) ^ h := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  unfold s148c
  rw [h2]
  have : 0 ≤ ((1 / 2 : ℝ) ^ j) ^ h := by positivity
  have := pow_nonneg (s148_one_sub_hp_nonneg h) (n - j)
  calc (n.choose j : ℝ) * ((1 / 2 : ℝ) ^ j) ^ h * (1 - (1 / 2 : ℝ) ^ h) ^ (n - j)
      ≤ (n : ℝ) ^ j / j ! * ((1 / 2 : ℝ) ^ j) ^ h * 1 := by gcongr
    _ = _ := mul_one _

/-- `∑_j Q(k,j) ≤ 1`. -/
lemma s148_sumQ_le_one (n k : ℕ) : ∑ j ∈ Icc 1 n, s148Q n k j ≤ 1 := by
  unfold s148Q
  rw [sum_comm]
  calc ∑ h ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
        s148b n k h * s148c n h j * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h)
      ≤ ∑ h ∈ Icc 1 n, s148b n k h * ∑ j ∈ Icc 1 n, s148c n h j := by
        refine sum_le_sum fun h _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        have := s148b_nonneg n k h; have := s148c_nonneg n h j
        have h1 : (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) ≤ 1 :=
          pow_le_one₀ (s148_one_sub_hp_nonneg j) (by linarith [s148_hp_nonneg j])
        calc _ ≤ s148b n k h * s148c n h j * 1 := by gcongr
          _ = _ := mul_one _
    _ ≤ ∑ h ∈ Icc 1 n, s148b n k h * (1 : ℝ) ^ h := by
        refine sum_le_sum fun h _ => ?_
        rw [one_pow]
        exact mul_le_mul_of_nonneg_left ((s148_sum_c_Icc n h).trans (min_le_left _ _))
          (s148b_nonneg n k h)
    _ ≤ Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 - 1))) := s148_b_moment_le n k zero_le_one
    _ = 1 := by simp

/-- `∑_j Q(k,j) ≤ n e^{-U/2}`: some `j ≥ 1` costs `n 2^{-h}`. -/
lemma s148_sumQ_le_mean (n k : ℕ) :
    ∑ j ∈ Icc 1 n, s148Q n k j ≤ n * Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 / 2))) := by
  unfold s148Q
  rw [sum_comm]
  calc ∑ h ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
        s148b n k h * s148c n h j * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h)
      ≤ ∑ h ∈ Icc 1 n, s148b n k h * ∑ j ∈ Icc 1 n, s148c n h j := by
        refine sum_le_sum fun h _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        have := s148b_nonneg n k h; have := s148c_nonneg n h j
        have h1 : (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) ≤ 1 :=
          pow_le_one₀ (s148_one_sub_hp_nonneg j) (by linarith [s148_hp_nonneg j])
        calc _ ≤ s148b n k h * s148c n h j * 1 := by gcongr
          _ = _ := mul_one _
    _ ≤ ∑ h ∈ Icc 1 n, (n : ℝ) * (s148b n k h * (1 / 2 : ℝ) ^ h) := by
        refine sum_le_sum fun h _ => ?_
        have := mul_le_mul_of_nonneg_left ((s148_sum_c_Icc n h).trans (min_le_right _ _))
          (s148b_nonneg n k h)
        linarith
    _ = n * ∑ h ∈ Icc 1 n, s148b n k h * (1 / 2 : ℝ) ^ h := (mul_sum _ _ _).symm
    _ ≤ n * Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 - 1 / 2))) := by
        gcongr; exact s148_b_moment_le n k (by norm_num)
    _ = _ := by norm_num

lemma s148_Q1_le (n k : ℕ) :
    s148Q n k 1 ≤ (1 / 2 : ℝ) ^ k * Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 / 2))) := by
  unfold s148Q
  calc ∑ h ∈ Icc 1 n, s148b n k h * s148c n h 1 * (1 - (1 / 2 : ℝ) ^ 1) ^ (k + h)
      ≤ ∑ h ∈ Icc 1 n, (1 / 2 : ℝ) ^ k * (s148b n k h * (1 / 2 : ℝ) ^ h) := by
        refine sum_le_sum fun h _ => ?_
        have := s148b_nonneg n k h
        have h1 := s148_c_le_one n h 1
        have : (1 - (1 / 2 : ℝ) ^ 1) ^ (k + h) = (1 / 2) ^ k * (1 / 2) ^ h := by
          rw [pow_add]; norm_num
        rw [this]
        have : 0 ≤ (1 / 2 : ℝ) ^ k * (1 / 2) ^ h := by positivity
        calc s148b n k h * s148c n h 1 * ((1 / 2) ^ k * (1 / 2) ^ h)
            ≤ s148b n k h * 1 * ((1 / 2) ^ k * (1 / 2) ^ h) := by gcongr
          _ = _ := by ring
    _ = (1 / 2 : ℝ) ^ k * ∑ h ∈ Icc 1 n, s148b n k h * (1 / 2 : ℝ) ^ h := (mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ k * Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 - 1 / 2))) := by
        gcongr; exact s148_b_moment_le n k (by norm_num)
    _ = _ := by norm_num

lemma s148_Q2_le (n k : ℕ) :
    s148Q n k 2 ≤ (3 / 4 : ℝ) ^ k * (n / 2) *
      Real.exp (-(n * (1 / 2 : ℝ) ^ k * (5 / 8))) := by
  unfold s148Q
  calc ∑ h ∈ Icc 1 n, s148b n k h * s148c n h 2 * (1 - (1 / 2 : ℝ) ^ 2) ^ (k + h)
      ≤ ∑ h ∈ Icc 1 n, (3 / 4 : ℝ) ^ k * (n / 2) * (s148b n k h * (3 / 8 : ℝ) ^ h) := by
        refine sum_le_sum fun h hh => ?_
        have hh1 : 1 ≤ h := (mem_Icc.1 hh).1
        have := s148b_nonneg n k h
        have h1 := s148_c_two_le n hh1
        have : (1 - (1 / 2 : ℝ) ^ 2) ^ (k + h) = (3 / 4) ^ k * (3 / 4) ^ h := by
          rw [pow_add]; norm_num
        rw [this]
        have : 0 ≤ (3 / 4 : ℝ) ^ k * (3 / 4) ^ h := by positivity
        calc s148b n k h * s148c n h 2 * ((3 / 4) ^ k * (3 / 4) ^ h)
            ≤ s148b n k h * (n * (1 / 2 : ℝ) ^ h / 2) * ((3 / 4) ^ k * (3 / 4) ^ h) := by
              gcongr
          _ = _ := by
              rw [show (3 / 8 : ℝ) ^ h = (1 / 2) ^ h * (3 / 4) ^ h by rw [← mul_pow]; norm_num]
              ring
    _ = (3 / 4 : ℝ) ^ k * (n / 2) * ∑ h ∈ Icc 1 n, s148b n k h * (3 / 8 : ℝ) ^ h :=
        (mul_sum _ _ _).symm
    _ ≤ (3 / 4 : ℝ) ^ k * (n / 2) * Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 - 3 / 8))) := by
        gcongr; exact s148_b_moment_le n k (by norm_num)
    _ = _ := by norm_num

lemma s148_Q3_le (n k : ℕ) {j : ℕ} (hj : 3 ≤ j) :
    s148Q n k j ≤ (n : ℝ) ^ j / j ! * Real.exp (-(n * (1 / 2 : ℝ) ^ k * (7 / 8))) := by
  have hj8 : (1 / 2 : ℝ) ^ j ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = 1 / 8 := by norm_num
  have hF : (0 : ℝ) ≤ (n : ℝ) ^ j / j ! := by positivity
  unfold s148Q
  calc ∑ h ∈ Icc 1 n, s148b n k h * s148c n h j * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h)
      ≤ ∑ h ∈ Icc 1 n, (n : ℝ) ^ j / j ! * (s148b n k h * ((1 / 2 : ℝ) ^ j) ^ h) := by
        refine sum_le_sum fun h _ => ?_
        have := s148b_nonneg n k h
        have := s148c_nonneg n h j
        have h1 := s148_c_le_pow n h j
        have h2 : (1 - (1 / 2 : ℝ) ^ j) ^ (k + h) ≤ 1 :=
          pow_le_one₀ (s148_one_sub_hp_nonneg j) (by linarith [s148_hp_nonneg j])
        have := pow_nonneg (s148_one_sub_hp_nonneg j) (k + h)
        calc s148b n k h * s148c n h j * (1 - (1 / 2 : ℝ) ^ j) ^ (k + h)
            ≤ s148b n k h * ((n : ℝ) ^ j / j ! * ((1 / 2 : ℝ) ^ j) ^ h) * 1 := by gcongr
          _ = _ := by ring
    _ = (n : ℝ) ^ j / j ! * ∑ h ∈ Icc 1 n, s148b n k h * ((1 / 2 : ℝ) ^ j) ^ h :=
        (mul_sum _ _ _).symm
    _ ≤ (n : ℝ) ^ j / j ! * Real.exp (-(n * (1 / 2 : ℝ) ^ k * (1 - (1 / 2) ^ j))) := by
        gcongr; exact s148_b_moment_le n k (s148_hp_nonneg j)
    _ ≤ _ := by
        gcongr
        have : 0 ≤ (n : ℝ) * (1 / 2) ^ k := by positivity
        nlinarith

end QBounds

/-! ## The main window: the pieces `j = 1`, `j = 2`, `3 ≤ j ≤ ℒ²` -/

section Window

open Real

/-- `V^k/k! ≤ e^L (V/L)^k`. -/
lemma s148_kp {L V : ℝ} (hL : 0 < L) (hV : 0 ≤ V) (k : ℕ) :
    V ^ k / k ! ≤ exp (L + k * log (V / L)) ∨ V = 0 := by
  rcases hV.eq_or_lt with h | h
  · exact Or.inr h.symm
  left
  have h1 := pow_div_factorial_le_exp L hL.le k
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h2 : (V / L) ^ k = exp (k * log (V / L)) := by
    rw [exp_natCast_mul, exp_log (by positivity)]
  rw [exp_add, ← h2]
  calc V ^ k / k ! = (V / L) ^ k * (L ^ k / k !) := by
        rw [div_pow]; field_simp
    _ ≤ (V / L) ^ k * exp L := by gcongr
    _ = _ := by ring

lemma s148_main1 {γ : ℝ} (hγ : 0 < γ) : 2 + 2 * log γ - 3 * log 2 - 3 * γ / 4 ≤ -1 / 9 := by
  have h1 := log_le_sub_one_of_pos (show 0 < 3 * γ / 8 by positivity)
  have h2 : log (3 * γ / 8) = log 3 + log γ - 3 * log 2 := by
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) hγ.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; push_cast; ring
  have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
  have h4 : log (8 / 9) = 3 * log 2 - 2 * log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, log_pow]; push_cast; ring
  linarith

lemma s148_main2 {γ : ℝ} (hγ : 0 < γ) :
    2 + log 3 - 5 * log 2 + 2 * log γ - 11 * γ / 16 ≤ -1 / 5 := by
  have h1 := log_le_sub_one_of_pos (show 0 < 11 * γ / 32 by positivity)
  have h2 : log (11 * γ / 32) = log 11 + log γ - 5 * log 2 := by
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) hγ.ne',
      show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; push_cast; ring
  have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < 96 / 121 by norm_num)
  have h4 : log (96 / 121) = log 3 + 5 * log 2 - 2 * log 11 := by
    rw [log_div (by norm_num) (by norm_num), show (96 : ℝ) = 3 * 2 ^ 5 by norm_num,
      show (121 : ℝ) = 11 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow,
      log_pow]; push_cast; ring
  linarith

lemma s148_main3 {γ : ℝ} (hγ : 0 < γ) : 2 + 2 * log γ - 7 * γ / 8 - 3 * log 2 ≤ -1 / 3 := by
  have h1 := log_le_sub_one_of_pos (show 0 < 7 * γ / 16 by positivity)
  have h2 : log (7 * γ / 16) = log 7 + log γ - 4 * log 2 := by
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) hγ.ne',
      show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; ring
  have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < 32 / 49 by norm_num)
  have h4 : log (32 / 49) = 5 * log 2 - 2 * log 7 := by
    rw [log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
      show (49 : ℝ) = 7 ^ 2 by norm_num, log_pow, log_pow]; push_cast; ring
  linarith

/-- The pool bound used for `j ≤ ℒ²`: with `L = ℒ / ln 2`, if `U < 4^j L` then
`exp(-θ (ℒ - ln 2 - ln(3ℒ²)) + L - U/4^j)` with `2^θ = 4^j L / U`, else `1`. -/
noncomputable def s148PB (ℒ U : ℝ) (j : ℕ) : ℝ :=
  if U < 4 ^ j * (ℒ / log 2) then
    exp (-(log (4 ^ j * (ℒ / log 2) / U) / log 2 * (ℒ - log 2 - log (3 * ℒ ^ 2))) +
      ℒ / log 2 - U / 4 ^ j)
  else 1

lemma s148PB_nonneg (ℒ U : ℝ) (j : ℕ) : 0 ≤ s148PB ℒ U j := by
  unfold s148PB; split_ifs
  · exact (exp_pos _).le
  · exact zero_le_one

/-- Facts about `ln 2` used below. -/
lemma s148_log2 : 0.69 < log 2 ∧ log 2 < 0.7 := by
  constructor
  · linarith [log_two_gt_d9]
  · linarith [log_two_lt_d9]

/-- The common error estimates in the window. -/
lemma s148_window_facts {ℒ U : ℝ} (hℒ : 1 ≤ ℒ) (hU1 : 1 ≤ U) (hU2 : U ≤ ℒ ^ 2) :
    0 ≤ log ℒ ∧ 0 ≤ log U ∧ log U ≤ 2 * log ℒ ∧ log ℒ ≤ log (ℒ / log 2) ∧
      log (ℒ / log 2) ≤ log ℒ + 0.7 ∧ log (3 * ℒ ^ 2) ≤ 1.2 + 2 * log ℒ ∧
      0 ≤ log (3 * ℒ ^ 2) := by
  obtain ⟨hl1, hl2⟩ := s148_log2
  have hs : 0 ≤ log ℒ := log_nonneg hℒ
  have hla : log (log 2) ≥ -0.7 := by
    have := log_le_sub_one_of_pos (show 0 < 1 / log 2 by positivity)
    rw [log_div (by norm_num) (by positivity), log_one] at this
    have : 1 / log 2 - 1 ≤ 0.7 := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hla1 : log (log 2) ≤ 0 := log_nonpos (by positivity) (by linarith)
  have hL : log (ℒ / log 2) = log ℒ - log (log 2) :=
    log_div (by positivity) (by positivity)
  have h3 : log (3 * ℒ ^ 2) = log 3 + 2 * log ℒ := by
    rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
  have hlog3 : log 3 ≤ 1.2 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 / exp 1 by positivity)
    rw [log_div (by norm_num) (by positivity), log_exp] at this
    have he : 2.7 < exp 1 := by
      have := exp_one_gt_d9; linarith
    have : 3 / exp 1 ≤ 3 / 2.7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he.le
    linarith
  refine ⟨hs, log_nonneg hU1, ?_, ?_, ?_, ?_, ?_⟩
  · calc log U ≤ log (ℒ ^ 2) := log_le_log (by linarith) hU2
      _ = 2 * log ℒ := by rw [log_pow]; push_cast; ring
  · rw [hL]; linarith
  · rw [hL]; linarith
  · rw [h3]; linarith
  · rw [h3]; have := log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); linarith

/-- Combining `2 · e^A · e^B · e^C`. -/
lemma s148_exp4 (A B C : ℝ) :
    2 * exp A * exp B * exp C = exp (log 2 + A + B + C) := by
  rw [exp_add, exp_add, exp_add, exp_log (by norm_num)]

/-- The error terms in the window. -/
lemma s148_err {s D a b lam θ lB c : ℝ} (hs : 0 ≤ s) (hD0 : 0 ≤ D) (hD1 : D ≤ 3 * s)
    (ha0 : 0 ≤ a) (hb1 : b ≤ s + 0.7) (hl2 : lam < 0.7) (hl1 : 0.69 < lam) (hc : c ≤ 0.7)
    (hθ1 : θ ≤ 7.5 + 1.5 * s) (hB0 : 0 ≤ lB) (hB1 : lB ≤ 1.2 + 2 * s) :
    lam + D * (b + c - a) + θ * (lam + lB) ≤ 25 * (s + 1) ^ 2 := by
  have h1 : D * (b + c - a) ≤ 3 * s * (s + 1.4) := by
    have : D * (b + c - a) ≤ D * (s + 1.4) := mul_le_mul_of_nonneg_left (by linarith) hD0
    have : D * (s + 1.4) ≤ 3 * s * (s + 1.4) := mul_le_mul_of_nonneg_right hD1 (by linarith)
    linarith
  have h2 : θ * (lam + lB) ≤ (7.5 + 1.5 * s) * (1.9 + 2 * s) :=
    mul_le_mul hθ1 (by linarith) (by linarith) (by positivity)
  nlinarith

/-- The final comparison: a main term `≤ -L/9` and errors `≤ ℒ/20` give `≤ -ℒ/10`. -/
lemma s148_fin {ℒ L lam M E c : ℝ} (hM : M ≤ L * -c) (hc : 1 / 9 ≤ c) (hℒL : ℒ = lam * L)
    (hl2 : lam < 0.7) (hL0 : 0 < L) (hE : E ≤ ℒ / 20) : M + E ≤ -(ℒ / 10) := by
  have : L * -c ≤ L * -(1 / 9) := mul_le_mul_of_nonneg_left (by linarith) hL0.le
  subst hℒL
  nlinarith

/-- The setting of the window: `1 ≤ U ≤ ℒ²`, `k ln 2 = ℒ - ln U`. -/
structure s148Win (ℒ U : ℝ) (k : ℕ) : Prop where
  hℒ : 1 ≤ ℒ
  hU1 : 1 ≤ U
  hU2 : U ≤ ℒ ^ 2
  hkU : (k : ℝ) * log 2 = ℒ - log U
  hbud : 25 * (log ℒ + 1) ^ 2 ≤ ℒ / 20

/-- The piece `j = 1`. -/
lemma s148_piece1 {ℒ U : ℝ} {k : ℕ} (hw : s148Win ℒ U k) :
    2 * ((U / 2) ^ k / k !) * exp (-(U / 2)) * s148PB ℒ U 1 ≤ exp (-(ℒ / 10)) := by
  obtain ⟨hℒ, hU1, hU2, hkU, hbud⟩ := hw
  obtain ⟨hs, ha0, ha2, hb0, hb1, hB1, hB0⟩ := s148_window_facts hℒ hU1 hU2
  obtain ⟨hl1, hl2⟩ := s148_log2
  have hL0 : 0 < ℒ / log 2 := by positivity
  have hℒL : ℒ = log 2 * (ℒ / log 2) := by field_simp
  have hUγ : U = U / (ℒ / log 2) * (ℒ / log 2) := by field_simp
  have hγ0 : 0 < U / (ℒ / log 2) := by positivity
  have hlogγ : log (U / (ℒ / log 2)) = log U - log (ℒ / log 2) := log_div (by positivity) hL0.ne'
  have hk' : (k : ℝ) = ℒ / log 2 - log U / log 2 := by
    field_simp; linarith
  have hD0 : 0 ≤ log U / log 2 := by positivity
  have hD1 : log U / log 2 ≤ 3 * log ℒ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hkp : (U / 2) ^ k / k ! ≤ exp (ℒ / log 2 + k * log (U / 2 / (ℒ / log 2))) := by
    rcases s148_kp hL0 (show 0 ≤ U / 2 by positivity) k with h | h
    · exact h
    · linarith
  have hlog1 : log (U / 2 / (ℒ / log 2)) = log U - log 2 - log (ℒ / log 2) := by
    rw [log_div (by positivity) hL0.ne', log_div (by positivity) (by norm_num)]
  have hE0 : 0 ≤ 2 * ((U / 2) ^ k / k !) * exp (-(U / 2)) := by positivity
  unfold s148PB
  generalize hLg : ℒ / log 2 = L at *
  generalize hγg : U / L = γ at *
  generalize hag : log U = a at *
  generalize hbg : log L = b at *
  generalize hlg : log 2 = lam at *
  generalize hBg : log (3 * ℒ ^ 2) = lB at *
  generalize hsg : log ℒ = s at *
  split_ifs with hcase
  · have hlog4 : log (4 ^ 1 * L / U) = 2 * lam + b - a := by
      rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hL0.ne',
        show ((4 : ℝ) ^ 1) = 2 ^ 2 by norm_num, log_pow, hag, hbg, ← hlg]; push_cast; ring
    rw [hlog4]
    have hθ1 : (2 * lam + b - a) / lam ≤ 3.5 + 1.5 * s := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hθℒ : (2 * lam + b - a) / lam * ℒ = (2 * lam + b - a) * L := by
      rw [hℒL]; field_simp
    have hm1 := s148_main1 hγ0
    rw [hlg] at hm1
    have hmain : L * (2 + 2 * log γ - 3 * lam - 3 * γ / 4) ≤ L * -(1 / 9) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    have herr := s148_err (c := lam) hs hD0 hD1 ha0 hb1 hl2 hl1 (by linarith)
      (hθ1.trans (by linarith)) hB0 hB1
    calc 2 * ((U / 2) ^ k / k !) * exp (-(U / 2)) *
          exp (-((2 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 1)
        ≤ 2 * exp (L + k * log (U / 2 / L)) * exp (-(U / 2)) *
          exp (-((2 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 1) := by gcongr
      _ = exp (log 2 + (L + k * log (U / 2 / L)) + -(U / 2) +
          (-((2 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 1)) := s148_exp4 _ _ _
      _ ≤ exp (-(ℒ / 10)) := by
          apply exp_le_exp.2
          rw [hlog1, hk', hlg]
          have hexp : lam + (L + (L - a / lam) * (a - lam - b)) + -(U / 2) +
              (-((2 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 1) =
              L * (2 + 2 * log γ - 3 * lam - 3 * γ / 4) +
                (lam + a / lam * (b + lam - a) + (2 * lam + b - a) / lam * (lam + lB)) := by
            rw [hlogγ, hUγ]; linear_combination (-1 : ℝ) * hθℒ
          rw [hexp]
          exact s148_fin hmain le_rfl hℒL hl2 hL0 (herr.trans hbud)
  · have hγ4 : 4 ≤ γ := by
      rw [← hγg, le_div_iff₀ hL0]; have := not_lt.1 hcase; linarith
    have hlγ : 2 * lam ≤ log γ := by
      have := log_le_log (by norm_num) hγ4
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, hlg] at this; push_cast at this; linarith
    have h4 := log_le_sub_one_of_pos (show 0 < γ / 4 by positivity)
    rw [log_div hγ0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, hlg] at h4
    push_cast at h4
    have hmain : L * (1 + log γ - lam - γ / 2) ≤ L * -(3 / 10) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    have hDl : 0 ≤ a / lam * (log γ - lam) := mul_nonneg hD0 (by linarith)
    calc 2 * ((U / 2) ^ k / k !) * exp (-(U / 2)) * 1
        ≤ 2 * exp (L + k * log (U / 2 / L)) * exp (-(U / 2)) * exp 0 := by
          rw [exp_zero]; gcongr
      _ = exp (log 2 + (L + k * log (U / 2 / L)) + -(U / 2) + 0) := s148_exp4 _ _ _
      _ ≤ exp (-(ℒ / 10)) := by
          apply exp_le_exp.2
          rw [hlog1, hk', hlg]
          have hexp : lam + (L + (L - a / lam) * (a - lam - b)) + -(U / 2) + 0 =
              L * (1 + log γ - lam - γ / 2) + (lam - a / lam * (log γ - lam)) := by
            rw [hlogγ, hUγ]; ring
          rw [hexp]
          refine s148_fin hmain (by norm_num) hℒL hl2 hL0 ?_
          nlinarith

/-- The piece `j = 2`. -/
lemma s148_piece2 {ℒ U : ℝ} {k : ℕ} (hw : s148Win ℒ U k) :
    2 * ((3 * U / 4) ^ k / k !) * (exp ℒ / 2) * exp (-(U * (5 / 8))) * s148PB ℒ U 2 ≤
      exp (-(ℒ / 10)) := by
  obtain ⟨hℒ, hU1, hU2, hkU, hbud⟩ := hw
  obtain ⟨hs, ha0, ha2, hb0, hb1, hB1, hB0⟩ := s148_window_facts hℒ hU1 hU2
  obtain ⟨hl1, hl2⟩ := s148_log2
  have hlog3 : 1 ≤ log 3 := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hlog3' : log 3 ≤ 1.2 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 / exp 1 by positivity)
    rw [log_div (by norm_num) (by positivity), log_exp] at this
    have he : 2.7 < exp 1 := by have := exp_one_gt_d9; linarith
    have : 3 / exp 1 ≤ 3 / 2.7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he.le
    linarith
  have hL0 : 0 < ℒ / log 2 := by positivity
  have hℒL : ℒ = log 2 * (ℒ / log 2) := by field_simp
  have hUγ : U = U / (ℒ / log 2) * (ℒ / log 2) := by field_simp
  have hγ0 : 0 < U / (ℒ / log 2) := by positivity
  have hlogγ : log (U / (ℒ / log 2)) = log U - log (ℒ / log 2) := log_div (by positivity) hL0.ne'
  have hk' : (k : ℝ) = ℒ / log 2 - log U / log 2 := by
    field_simp; linarith
  have hD0 : 0 ≤ log U / log 2 := by positivity
  have hD1 : log U / log 2 ≤ 3 * log ℒ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hkp : (3 * U / 4) ^ k / k ! ≤ exp (ℒ / log 2 + k * log (3 * U / 4 / (ℒ / log 2))) := by
    rcases s148_kp hL0 (show 0 ≤ 3 * U / 4 by positivity) k with h | h
    · exact h
    · linarith
  have hlog1 : log (3 * U / 4 / (ℒ / log 2)) =
      log 3 + log U - 2 * log 2 - log (ℒ / log 2) := by
    rw [log_div (by positivity) hL0.ne', log_div (by positivity) (by norm_num),
      log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast; ring
  have hn2 : exp ℒ / 2 = exp (ℒ - log 2) := by
    rw [exp_sub, exp_log (by norm_num)]
  rw [hn2]
  have hE0 : 0 ≤ 2 * ((3 * U / 4) ^ k / k !) * exp (ℒ - log 2) * exp (-(U * (5 / 8))) := by
    positivity
  unfold s148PB
  generalize hLg : ℒ / log 2 = L at *
  generalize hγg : U / L = γ at *
  generalize hag : log U = a at *
  generalize hbg : log L = b at *
  generalize hlg : log 2 = lam at *
  generalize hBg : log (3 * ℒ ^ 2) = lB at *
  generalize hsg : log ℒ = s at *
  generalize h3g : log 3 = l3 at *
  have hexp5 : ∀ A B C D : ℝ, 2 * exp A * exp B * exp C * exp D =
      exp (lam + A + B + C + D) := by
    intro A B C D
    rw [exp_add, exp_add, exp_add, exp_add, ← hlg, exp_log (by norm_num)]
  split_ifs with hcase
  · have hlog4 : log (4 ^ 2 * L / U) = 4 * lam + b - a := by
      rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hL0.ne',
        show ((4 : ℝ) ^ 2) = 2 ^ 4 by norm_num, log_pow, hag, hbg, ← hlg]; push_cast; ring
    rw [hlog4]
    have hθ1 : (4 * lam + b - a) / lam ≤ 7.5 + 1.5 * s := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hθℒ : (4 * lam + b - a) / lam * ℒ = (4 * lam + b - a) * L := by
      rw [hℒL]; field_simp
    have hm2 := s148_main2 hγ0
    rw [hlg, h3g] at hm2
    have hmain : L * (2 + l3 - 5 * lam + 2 * log γ - 11 * γ / 16) ≤ L * -(1 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    have herr := s148_err (c := 2 * lam - l3) (θ := (4 * lam + b - a) / lam) hs hD0 hD1 ha0
      hb1 hl2 hl1 (by linarith) hθ1 hB0 hB1
    calc 2 * ((3 * U / 4) ^ k / k !) * exp (ℒ - lam) * exp (-(U * (5 / 8))) *
          exp (-((4 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 2)
        ≤ 2 * exp (L + k * log (3 * U / 4 / L)) * exp (ℒ - lam) * exp (-(U * (5 / 8))) *
          exp (-((4 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 2) := by gcongr
      _ = exp (lam + (L + k * log (3 * U / 4 / L)) + (ℒ - lam) + -(U * (5 / 8)) +
          (-((4 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 2)) := hexp5 _ _ _ _
      _ ≤ exp (-(ℒ / 10)) := by
          apply exp_le_exp.2
          rw [hlog1, hk']
          have hexp : lam + (L + (L - a / lam) * (l3 + a - 2 * lam - b)) + (ℒ - lam) +
              -(U * (5 / 8)) +
              (-((4 * lam + b - a) / lam * (ℒ - lam - lB)) + L - U / 4 ^ 2) =
              L * (2 + l3 - 5 * lam + 2 * log γ - 11 * γ / 16) +
                (lam + a / lam * (b + (2 * lam - l3) - a) +
                  (4 * lam + b - a) / lam * (lam + lB) - lam) := by
            rw [hlogγ, hUγ]; linear_combination (-1 : ℝ) * hθℒ + hℒL
          rw [hexp]
          exact s148_fin hmain (by norm_num) hℒL hl2 hL0 (by linarith)
  · have hγ16 : 16 ≤ γ := by
      rw [← hγg, le_div_iff₀ hL0]; have := not_lt.1 hcase; norm_num at this; linarith
    have hlγ : 4 * lam ≤ log γ := by
      have := log_le_log (by norm_num) hγ16
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow, hlg] at this; push_cast at this; linarith
    have h4 := log_le_sub_one_of_pos (show 0 < γ / 16 by positivity)
    rw [log_div hγ0.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow, hlg] at h4
    push_cast at h4
    have hmain : L * (1 + (l3 + log γ - 2 * lam) + lam - 5 * γ / 8) ≤ L * -(1 / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hL0.le
    have hDl : 0 ≤ a / lam * (l3 + log γ - 2 * lam) := mul_nonneg hD0 (by linarith)
    calc 2 * ((3 * U / 4) ^ k / k !) * exp (ℒ - lam) * exp (-(U * (5 / 8))) * 1
        ≤ 2 * exp (L + k * log (3 * U / 4 / L)) * exp (ℒ - lam) * exp (-(U * (5 / 8))) *
          exp 0 := by rw [exp_zero]; gcongr
      _ = exp (lam + (L + k * log (3 * U / 4 / L)) + (ℒ - lam) + -(U * (5 / 8)) + 0) :=
          hexp5 _ _ _ _
      _ ≤ exp (-(ℒ / 10)) := by
          apply exp_le_exp.2
          rw [hlog1, hk']
          have hexp : lam + (L + (L - a / lam) * (l3 + a - 2 * lam - b)) + (ℒ - lam) +
              -(U * (5 / 8)) + 0 =
              L * (1 + (l3 + log γ - 2 * lam) + lam - 5 * γ / 8) +
                (lam - a / lam * (l3 + log γ - 2 * lam) - lam) := by
            rw [hlogγ, hUγ]; linear_combination hℒL
          rw [hexp]
          refine s148_fin hmain (by norm_num) hℒL hl2 hL0 ?_
          nlinarith

/-- The pieces `j ≥ 3`. -/
lemma s148_piece3 {ℒ U : ℝ} {k j : ℕ} (hw : s148Win ℒ U k) (hj : 3 ≤ j) :
    2 * (U ^ k / k !) * (exp ℒ ^ j / j !) * exp (-(U * (7 / 8))) * s148PB ℒ U j ≤
      exp (-(ℒ / 10)) := by
  obtain ⟨hℒ, hU1, hU2, hkU, hbud⟩ := hw
  obtain ⟨hs, ha0, ha2, hb0, hb1, hB1, hB0⟩ := s148_window_facts hℒ hU1 hU2
  obtain ⟨hl1, hl2⟩ := s148_log2
  have hL0 : 0 < ℒ / log 2 := by positivity
  have hℒL : ℒ = log 2 * (ℒ / log 2) := by field_simp
  have hUγ : U = U / (ℒ / log 2) * (ℒ / log 2) := by field_simp
  have hγ0 : 0 < U / (ℒ / log 2) := by positivity
  have hlogγ : log (U / (ℒ / log 2)) = log U - log (ℒ / log 2) := log_div (by positivity) hL0.ne'
  have hk' : (k : ℝ) = ℒ / log 2 - log U / log 2 := by
    field_simp; linarith
  have hD0 : 0 ≤ log U / log 2 := by positivity
  have hD1 : log U / log 2 ≤ 3 * log ℒ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hkp : U ^ k / k ! ≤ exp (ℒ / log 2 + k * log (U / (ℒ / log 2))) := by
    rcases s148_kp hL0 (show 0 ≤ U by positivity) k with h | h
    · exact h
    · linarith
  have hjf : exp ℒ ^ j / j ! ≤ exp (j * ℒ) := by
    rw [exp_natCast_mul]
    have : (1 : ℝ) ≤ j ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
    exact div_le_self (by positivity) this
  have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have h4j : log ((4 : ℝ) ^ j) = 2 * j * log 2 := by
    rw [log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have h4j0 : (0 : ℝ) < 4 ^ j := by positivity
  have hE0 : 0 ≤ 2 * (U ^ k / k !) * (exp ℒ ^ j / j !) * exp (-(U * (7 / 8))) := by
    positivity
  unfold s148PB
  generalize hLg : ℒ / log 2 = L at *
  generalize hγg : U / L = γ at *
  generalize hag : log U = a at *
  generalize hbg : log L = b at *
  generalize hlg : log 2 = lam at *
  generalize hBg : log (3 * ℒ ^ 2) = lB at *
  generalize hsg : log ℒ = s at *
  have hexp5 : ∀ A B C D : ℝ, 2 * exp A * exp B * exp C * exp D =
      exp (lam + A + B + C + D) := by
    intro A B C D
    rw [exp_add, exp_add, exp_add, exp_add, ← hlg, exp_log (by norm_num)]
  split_ifs with hcase
  · have hlog4 : log (4 ^ j * L / U) = 2 * j * lam + b - a := by
      rw [log_div (by positivity) (by positivity), log_mul h4j0.ne' hL0.ne', h4j, hag, hbg]
    rw [hlog4]
    have hθs : (2 * j * lam + b - a) / lam = 2 * j + (b - a) / lam := by
      field_simp; ring
    have hθℒ : (2 * j + (b - a) / lam) * ℒ = (2 * j * lam + b - a) * L := by
      rw [hℒL]; field_simp; ring
    rw [hθs]
    have hm3 := s148_main3 hγ0
    rw [hlg] at hm3
    have hmain : L * (2 + 2 * log γ - 7 * γ / 8 - 3 * lam) ≤ L * -(1 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    have hθ1 : (b - a) / lam + 6 ≤ 7.5 + 1.5 * s := by
      have : (b - a) / lam ≤ 1.5 * (s + 0.7) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have herr := s148_err (c := 0) (θ := (b - a) / lam + 6) hs hD0 hD1 ha0 hb1 hl2 hl1
      (by norm_num) hθ1 hB0 hB1
    have hbig : 0 ≤ ((j : ℝ) - 3) * (ℒ - 2 * (lam + lB)) := by
      apply mul_nonneg (by linarith); nlinarith
    have hU4 : 0 ≤ U / 4 ^ j := by positivity
    calc 2 * (U ^ k / k !) * (exp ℒ ^ j / j !) * exp (-(U * (7 / 8))) *
          exp (-((2 * j + (b - a) / lam) * (ℒ - lam - lB)) + L - U / 4 ^ j)
        ≤ 2 * exp (L + k * log γ) * exp (j * ℒ) * exp (-(U * (7 / 8))) *
          exp (-((2 * j + (b - a) / lam) * (ℒ - lam - lB)) + L - U / 4 ^ j) := by gcongr
      _ = exp (lam + (L + k * log γ) + (j * ℒ) + -(U * (7 / 8)) +
          (-((2 * j + (b - a) / lam) * (ℒ - lam - lB)) + L - U / 4 ^ j)) := hexp5 _ _ _ _
      _ ≤ exp (-(ℒ / 10)) := by
          apply exp_le_exp.2
          rw [hlogγ, hk']
          have hexp : lam + (L + (L - a / lam) * (a - b)) + (j * ℒ) + -(U * (7 / 8)) +
              (-((2 * j + (b - a) / lam) * (ℒ - lam - lB)) + L - U / 4 ^ j) =
              L * (2 + 2 * (a - b) - 7 * γ / 8 - 3 * lam) +
                ((lam + a / lam * (b + 0 - a) + ((b - a) / lam + 6) * (lam + lB)) -
                  ((j : ℝ) - 3) * (ℒ - 2 * (lam + lB)) - U / 4 ^ j) := by
            rw [hUγ]; linear_combination (-1 : ℝ) * hθℒ + (2 * (j : ℝ) - 3) * hℒL
          rw [hexp]
          rw [hlogγ] at hmain
          exact s148_fin hmain (by norm_num) hℒL hl2 hL0 (by linarith)
  · have h64 : (64 : ℝ) ≤ 4 ^ j := by
      calc (64 : ℝ) = 4 ^ 3 := by norm_num
        _ ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hj
    have hγ4 : 4 ^ j ≤ γ := by
      rw [← hγg, le_div_iff₀ hL0]; have := not_lt.1 hcase; linarith
    have hlγ : 2 * j * lam ≤ log γ := by
      have := log_le_log h4j0 hγ4
      rw [h4j] at this; linarith
    have h4 := log_le_sub_one_of_pos (show 0 < γ / 4 by positivity)
    rw [log_div hγ0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, hlg] at h4
    push_cast at h4
    have hmain : L * (1 + log γ + j * lam - 7 * γ / 8) ≤ L * -(1 / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hL0.le
    have hDl : 0 ≤ a / lam * log γ := mul_nonneg hD0 (by nlinarith)
    calc 2 * (U ^ k / k !) * (exp ℒ ^ j / j !) * exp (-(U * (7 / 8))) * 1
        ≤ 2 * exp (L + k * log γ) * exp (j * ℒ) * exp (-(U * (7 / 8))) *
          exp 0 := by rw [exp_zero]; gcongr
      _ = exp (lam + (L + k * log γ) + (j * ℒ) + -(U * (7 / 8)) + 0) :=
          hexp5 _ _ _ _
      _ ≤ exp (-(ℒ / 10)) := by
          apply exp_le_exp.2
          rw [hk']
          have hexp : lam + (L + (L - a / lam) * log γ) + (j * ℒ) + -(U * (7 / 8)) + 0 =
              L * (1 + log γ + j * lam - 7 * γ / 8) + (lam - a / lam * log γ) := by
            rw [hUγ]; linear_combination (j : ℝ) * hℒL
          rw [hexp]
          refine s148_fin hmain (by norm_num) hℒL hl2 hL0 ?_
          have : (1 : ℝ) ≤ (s + 1) ^ 2 := one_le_pow₀ (by linarith)
          linarith

/-- The tail `j > J`: `2 (U^k/k!) U 4^{-J} ≤ e^{-ℒ/10}` when `U ≤ ℒ² ≤ J`. -/
lemma s148_piece4 {ℒ U : ℝ} {k J : ℕ} (hℒ : 10 ≤ ℒ) (hU0 : 0 ≤ U) (hU2 : U ≤ ℒ ^ 2)
    (hJ : ℒ ^ 2 ≤ J) : 2 * (U ^ k / k !) * (U / 4 ^ J) ≤ exp (-(ℒ / 10)) := by
  obtain ⟨hl1, hl2⟩ := s148_log2
  have h1 : U ^ k / k ! ≤ exp (ℒ ^ 2) :=
    (pow_div_factorial_le_exp U hU0 k).trans (exp_le_exp.2 hU2)
  have h4 : (4 : ℝ) ^ J = exp (J * (2 * log 2)) := by
    rw [exp_natCast_mul, ← log_rpow (by norm_num), ← Real.rpow_natCast]
    rw [exp_log (by positivity)]; norm_num
  have h4' : exp (ℒ ^ 2 * (2 * log 2)) ≤ 4 ^ J := by
    rw [h4]; apply exp_le_exp.2; nlinarith
  have hsq : ℒ ^ 2 ≤ 2 * exp ℒ := by
    have := pow_div_factorial_le_exp ℒ (by linarith) 2
    norm_num [Nat.factorial] at this; linarith
  have hJ0 : (0 : ℝ) < 4 ^ J := by positivity
  have h4e : (4 : ℝ) ≤ exp 1.5 := by
    have h2 : exp 1.5 = exp 1 * exp 0.5 := by rw [← exp_add]; norm_num
    have h3 := add_one_le_exp 0.5
    have h4 := exp_one_gt_d9
    nlinarith
  calc 2 * (U ^ k / k !) * (U / 4 ^ J) ≤ 2 * exp (ℒ ^ 2) * (ℒ ^ 2 / exp (ℒ ^ 2 * (2 * log 2))) := by
        gcongr
    _ ≤ 2 * exp (ℒ ^ 2) * (2 * exp ℒ / exp (ℒ ^ 2 * (2 * log 2))) := by gcongr
    _ = 4 * exp (ℒ + ℒ ^ 2 * (1 - 2 * log 2)) := by
        rw [div_eq_mul_inv, ← exp_neg, mul_sub, mul_one]
        rw [show ℒ + (ℒ ^ 2 - ℒ ^ 2 * (2 * log 2)) = ℒ ^ 2 + ℒ + -(ℒ ^ 2 * (2 * log 2)) by ring,
          exp_add, exp_add]; ring
    _ ≤ exp 1.5 * exp (ℒ + ℒ ^ 2 * (1 - 2 * log 2)) := by gcongr
    _ = exp (1.5 + ℒ + ℒ ^ 2 * (1 - 2 * log 2)) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(ℒ / 10)) := by
        apply exp_le_exp.2; nlinarith

/-- The pool factor is at most `s148PB` for `j` with `θ ≤ 3ℒ²` and `M ≥ n/2`. -/
lemma s148_pool_le_PB {n k j N M : ℕ} (hn : 2 ≤ n) (hM : (n : ℝ) / 2 ≤ M) (hN : N ≤ n)
    (hU1 : 1 ≤ (n : ℝ) * (1 / 2) ^ k)
    (hθ : log (4 ^ j * (log n / log 2) / ((n : ℝ) * (1 / 2) ^ k)) / log 2 ≤
      3 * log n ^ 2) :
    s148Pool N ((1 / 2 : ℝ) ^ (k + 2 * j)) M ≤ s148PB (log n) ((n : ℝ) * (1 / 2) ^ k) j := by
  have hq0 := s148_hp_nonneg (k + 2 * j)
  have hq1 := s148_hp_le_one (k + 2 * j)
  obtain ⟨hl1, hl2⟩ := s148_log2
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℒ : 0 < log (n : ℝ) := log_pos (by linarith)
  unfold s148PB
  split_ifs with hcase
  · set U := (n : ℝ) * (1 / 2) ^ k with hU
    set L := log n / log 2 with hL
    have hL0 : 0 < L := by positivity
    set θ := log (4 ^ j * L / U) / log 2 with hθdef
    have hθ0 : 0 < θ := by
      apply div_pos _ (by positivity)
      apply log_pos; rw [one_lt_div (by positivity)]; exact hcase
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) ≤ M := by linarith
      exact_mod_cast this
    have ht : exp (θ * log 2) = 4 ^ j * L / U := by
      rw [hθdef, div_mul_cancel₀ _ (by positivity), exp_log (by positivity)]
    have hpool := s148_pool_le_tangent hq0 hq1 N hM1 hθ0
    rw [ht] at hpool
    refine hpool.trans (exp_le_exp.2 ?_)
    have hqn : (1 / 2 : ℝ) ^ (k + 2 * j) * N ≤ U / 4 ^ j := by
      have : (1 / 2 : ℝ) ^ (k + 2 * j) * N ≤ (1 / 2 : ℝ) ^ (k + 2 * j) * n := by
        gcongr
      refine this.trans (le_of_eq ?_)
      rw [hU, pow_add, pow_mul]; field_simp
      rw [← mul_pow]; norm_num
    have ht1 : 0 ≤ 4 ^ j * L / U - 1 := by
      rw [sub_nonneg, one_le_div (by positivity)]; exact hcase.le
    have h1 : (4 ^ j * L / U - 1) * (1 / 2 : ℝ) ^ (k + 2 * j) * N ≤ L - U / 4 ^ j := by
      calc (4 ^ j * L / U - 1) * (1 / 2 : ℝ) ^ (k + 2 * j) * N
          = (4 ^ j * L / U - 1) * ((1 / 2 : ℝ) ^ (k + 2 * j) * N) := by ring
        _ ≤ (4 ^ j * L / U - 1) * (U / 4 ^ j) := mul_le_mul_of_nonneg_left hqn ht1
        _ = L - U / 4 ^ j := by field_simp
    have h2 : log (n : ℝ) - log 2 - log (3 * log n ^ 2) ≤ 1 + log (M / θ) := by
      have hMl : log ((n : ℝ) / 2) ≤ log M := log_le_log (by positivity) hM
      rw [log_div (by positivity) (by norm_num)] at hMl
      have hθl : log θ ≤ log (3 * log n ^ 2) := log_le_log hθ0 hθ
      rw [log_div (by positivity) hθ0.ne']
      linarith
    have h3 : -(θ * (1 + log (M / θ))) ≤ -(θ * (log n - log 2 - log (3 * log n ^ 2))) := by
      have := mul_le_mul_of_nonneg_left h2 hθ0.le; linarith
    linarith
  · exact s148_pool_le_one hq0 hq1 N M

/-- `C(n,k) 2^{-k²} ≤ U^k / k!`. -/
lemma s148_A_le (n k : ℕ) :
    (n.choose k : ℝ) * (1 / 2) ^ (k * k) ≤ ((n : ℝ) * (1 / 2) ^ k) ^ k / k ! := by
  have := Nat.choose_le_pow_div (α := ℝ) k n
  have h2 : (1 / 2 : ℝ) ^ (k * k) = ((1 / 2) ^ k) ^ k := by rw [← pow_mul]
  rw [h2, mul_pow]
  calc (n.choose k : ℝ) * ((1 / 2) ^ k) ^ k ≤ (n : ℝ) ^ k / k ! * ((1 / 2) ^ k) ^ k := by
        gcongr
    _ = _ := by ring

/-- The main window: for `1 ≤ U ≤ ℒ²`, `C(n,k) · Inner ≤ (⌈ℒ²⌉ + 1) e^{-ℒ/10}`. -/
lemma s148_window {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hU1 : 1 ≤ (n : ℝ) * (1 / 2) ^ k)
    (hU2 : (n : ℝ) * (1 / 2) ^ k ≤ log n ^ 2)
    (hbud : 25 * (log (log n) + 1) ^ 2 ≤ log n / 20) (hℒ10 : 10 ≤ log n)
    (hroom : 2 * log n + log n ^ 2 + 2 ≤ n / 2) :
    (n.choose k : ℝ) * s148Inner n k ≤ (⌈log (n : ℝ) ^ 2⌉₊ + 1) * exp (-(log n / 10)) := by
  obtain ⟨hl1, hl2⟩ := s148_log2
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set ℒ := log (n : ℝ) with hℒ
  set U := (n : ℝ) * (1 / 2) ^ k with hU
  set J := ⌈ℒ ^ 2⌉₊ with hJ
  have hJ1 : ℒ ^ 2 ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) ≤ ℒ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set e := exp (-(ℒ / 10)) with he
  have he0 : 0 ≤ e := (exp_pos _).le
  -- `k ln 2 = ℒ - ln U`
  have hlogU : log U = ℒ - k * log 2 := by
    rw [hU, log_mul (by positivity) (by positivity), log_pow, one_div, log_inv]; ring
  have hw : s148Win ℒ U k := ⟨by linarith, hU1, hU2, by linarith, hbud⟩
  have hk15 : (k : ℝ) ≤ 1.5 * ℒ := by
    have : (k : ℝ) * log 2 ≤ ℒ := by have := log_nonneg hU1; linarith
    nlinarith
  have hA := s148_A_le n k
  set A := (n.choose k : ℝ) * (1 / 2) ^ (k * k) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hUk0 : 0 ≤ U ^ k / k ! := by positivity
  -- the pool bounds
  set P : ℕ → ℝ := fun j => if j ≤ J then s148PB ℒ U j else U / 4 ^ J with hPdef
  have hP0 : ∀ j, 0 ≤ P j := fun j => by
    simp only [hPdef]; split_ifs
    · exact s148PB_nonneg _ _ _
    · positivity
  have hP : ∀ j ∈ Icc 1 n, ∀ h, 1 ≤ h → k + h + j ≤ n → s148P n k h j ≤ P j := by
    intro j hj h hh hkhj
    simp only [hPdef]
    unfold s148P
    split_ifs with hjJ
    · refine s148_pool_le_PB hn ?_ (by omega) hU1 ?_
      · have hjr : (j : ℝ) ≤ ℒ ^ 2 + 1 := (by exact_mod_cast hjJ : (j : ℝ) ≤ J).trans hJ2
        have : ((n - k - j : ℕ) : ℝ) = n - k - j := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [this]; linarith
      · have hjr : (j : ℝ) ≤ ℒ ^ 2 + 1 := (by exact_mod_cast hjJ : (j : ℝ) ≤ J).trans hJ2
        have hL0 : 0 < ℒ / log 2 := by positivity
        have h1 : log (4 ^ j * (ℒ / log 2) / U) ≤ log (4 ^ j * (ℒ / log 2)) :=
          log_le_log (by positivity) (div_le_self (by positivity) hU1)
        have h2 : log (4 ^ j * (ℒ / log 2)) = 2 * j * log 2 + log (ℒ / log 2) := by
          rw [log_mul (by positivity) hL0.ne', log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
            log_pow]; push_cast; ring
        have h3 : log (ℒ / log 2) ≤ ℒ / log 2 := (log_le_sub_one_of_pos hL0).trans (by linarith)
        have h4 : ℒ / log 2 ≤ 1.5 * ℒ := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith
    · have hM1 : 1 ≤ n - k - j := by omega
      refine (s148_pool_le_mean (s148_hp_nonneg _) (s148_hp_le_one _) _ hM1).trans ?_
      have hjJ' : J ≤ j := by omega
      calc ((n - k - h - j : ℕ) : ℝ) * (1 / 2) ^ (k + 2 * j) ≤ n * (1 / 2) ^ (k + 2 * j) := by
            gcongr; exact_mod_cast Nat.sub_le _ _ |>.trans (Nat.sub_le _ _) |>.trans
              (Nat.sub_le _ _)
        _ = U * (1 / 4) ^ j := by
            rw [hU, pow_add, pow_mul]; norm_num; ring
        _ ≤ U * (1 / 4) ^ J :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjJ')
              (by linarith)
        _ = U / 4 ^ J := by rw [one_div_pow, mul_one_div]
  have hin := s148_inner_le hk P hP0 hP
  -- split the sum over `j`
  have hsplit : ∑ j ∈ Icc 1 n, s148Q n k j * P j ≤
      ∑ j ∈ Icc 1 n, (if j ≤ J then s148Q n k j * s148PB ℒ U j else 0) +
        U / 4 ^ J * ∑ j ∈ Icc 1 n, s148Q n k j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hQ := s148Q_nonneg n k j
    have : 0 ≤ U / 4 ^ J := by positivity
    simp only [hPdef]
    split_ifs
    · nlinarith
    · linarith
  have hpiece : ∀ j ∈ Icc 1 n, 2 * A * (if j ≤ J then s148Q n k j * s148PB ℒ U j else 0) ≤
      if j ≤ J then e else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    split_ifs with hjJ
    · have hPB := s148PB_nonneg ℒ U j
      rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
      · have hQ := s148_Q1_le n k
        have hQ0 := s148Q_nonneg n k 1
        calc 2 * A * (s148Q n k 1 * s148PB ℒ U 1)
            ≤ 2 * (U ^ k / k !) * ((1 / 2 : ℝ) ^ k * exp (-(U * (1 / 2))) * s148PB ℒ U 1) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hQ hPB)
                (mul_nonneg hQ0 hPB) (by positivity)
          _ = 2 * ((U / 2) ^ k / k !) * exp (-(U / 2)) * s148PB ℒ U 1 := by
              rw [show U * (1 / 2) = U / 2 by ring, div_eq_mul_one_div U 2, mul_pow]; ring
          _ ≤ e := s148_piece1 hw
      · have hQ := s148_Q2_le n k
        have hQ0 := s148Q_nonneg n k 2
        have hne : (n : ℝ) = exp ℒ := (exp_log (by positivity)).symm
        rw [← hU] at hQ
        rw [hne] at hQ
        calc 2 * A * (s148Q n k 2 * s148PB ℒ U 2)
            ≤ 2 * (U ^ k / k !) * ((3 / 4 : ℝ) ^ k * (exp ℒ / 2) * exp (-(U * (5 / 8))) *
                s148PB ℒ U 2) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hQ hPB)
                (mul_nonneg hQ0 hPB) (by positivity)
          _ = 2 * ((3 * U / 4) ^ k / k !) * (exp ℒ / 2) * exp (-(U * (5 / 8))) *
                s148PB ℒ U 2 := by
              rw [show 3 * U / 4 = 3 / 4 * U by ring, mul_pow]; ring
          _ ≤ e := s148_piece2 hw
      · have hQ := s148_Q3_le n k hj3
        have hQ0 := s148Q_nonneg n k j
        have hne : (n : ℝ) = exp ℒ := (exp_log (by positivity)).symm
        rw [← hU] at hQ
        rw [hne] at hQ
        calc 2 * A * (s148Q n k j * s148PB ℒ U j)
            ≤ 2 * (U ^ k / k !) * (exp ℒ ^ j / j ! * exp (-(U * (7 / 8))) *
                s148PB ℒ U j) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hQ hPB)
                (mul_nonneg hQ0 hPB) (by positivity)
          _ = 2 * (U ^ k / k !) * (exp ℒ ^ j / j !) * exp (-(U * (7 / 8))) *
                s148PB ℒ U j := by ring
          _ ≤ e := s148_piece3 hw hj3
    · simp
  have htail : 2 * A * (U / 4 ^ J * ∑ j ∈ Icc 1 n, s148Q n k j) ≤ e := by
    have hs := s148_sumQ_le_one n k
    have hs0 : 0 ≤ ∑ j ∈ Icc 1 n, s148Q n k j := sum_nonneg fun j _ => s148Q_nonneg n k j
    have hUJ : 0 ≤ U / 4 ^ J := by positivity
    calc 2 * A * (U / 4 ^ J * ∑ j ∈ Icc 1 n, s148Q n k j)
        ≤ 2 * (U ^ k / k !) * (U / 4 ^ J * 1) := by
          gcongr
      _ = 2 * (U ^ k / k !) * (U / 4 ^ J) := by ring
      _ ≤ e := s148_piece4 hℒ10 (by linarith) hU2 hJ1
  have hcount : ∑ j ∈ Icc 1 n, (if j ≤ J then e else 0) ≤ J * e := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ he0
    calc (((Icc 1 n).filter (· ≤ J)).card : ℝ) ≤ ((Icc 1 J).card : ℝ) := by
          exact_mod_cast card_le_card fun j hj => by
            simp only [mem_filter, mem_Icc] at hj ⊢; omega
      _ = J := by simp
  calc (n.choose k : ℝ) * s148Inner n k
      ≤ (n.choose k : ℝ) * (2 * (1 / 2 : ℝ) ^ (k * k) * ∑ j ∈ Icc 1 n, s148Q n k j * P j) := by
        gcongr
    _ = 2 * A * ∑ j ∈ Icc 1 n, s148Q n k j * P j := by rw [hAdef]; ring
    _ ≤ 2 * A * (∑ j ∈ Icc 1 n, (if j ≤ J then s148Q n k j * s148PB ℒ U j else 0) +
        U / 4 ^ J * ∑ j ∈ Icc 1 n, s148Q n k j) := by gcongr
    _ = ∑ j ∈ Icc 1 n, 2 * A * (if j ≤ J then s148Q n k j * s148PB ℒ U j else 0) +
        2 * A * (U / 4 ^ J * ∑ j ∈ Icc 1 n, s148Q n k j) := by rw [mul_add, mul_sum]
    _ ≤ ∑ j ∈ Icc 1 n, (if j ≤ J then e else 0) + e :=
        add_le_add (sum_le_sum hpiece) htail
    _ ≤ J * e + e := by linarith
    _ = (J + 1) * e := by ring

end Window

/-! ## Small and large seeds, and the limit -/

section Limit

open Real

/-- `U ≤ 1`: `C(n,k) · Inner ≤ 2 U / k!`. -/
lemma s148_small {n k : ℕ} (hk : 1 ≤ k) (hU : (n : ℝ) * (1 / 2) ^ k ≤ 1) :
    (n.choose k : ℝ) * s148Inner n k ≤ 2 * ((n : ℝ) * (1 / 2) ^ k) / k ! := by
  have hin := s148_inner_le (n := n) hk (fun _ => 1) (fun _ => zero_le_one)
    (fun j _ h _ _ => s148_pool_le_one (s148_hp_nonneg _) (s148_hp_le_one _) _ _)
  simp only [mul_one] at hin
  have hs := s148_sumQ_le_one n k
  have hA := s148_A_le n k
  have hU0 : 0 ≤ (n : ℝ) * (1 / 2) ^ k := by positivity
  have hUk : ((n : ℝ) * (1 / 2) ^ k) ^ k ≤ (n : ℝ) * (1 / 2) ^ k := by
    calc ((n : ℝ) * (1 / 2) ^ k) ^ k ≤ ((n : ℝ) * (1 / 2) ^ k) ^ 1 :=
          pow_le_pow_of_le_one hU0 hU hk
      _ = _ := pow_one _
  have hc0 : (0 : ℝ) ≤ n.choose k := by positivity
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ (k * k) := by positivity
  calc (n.choose k : ℝ) * s148Inner n k
      ≤ (n.choose k : ℝ) * (2 * (1 / 2) ^ (k * k) * 1) := by
        gcongr; exact hin.trans (by gcongr)
    _ = 2 * ((n.choose k : ℝ) * (1 / 2) ^ (k * k)) := by ring
    _ ≤ 2 * (((n : ℝ) * (1 / 2) ^ k) ^ k / k !) := by gcongr
    _ ≤ 2 * ((n : ℝ) * (1 / 2) ^ k) / k ! := by
        rw [mul_div_assoc]; gcongr

/-- Any `k ≥ 1`: `C(n,k) · Inner ≤ 2 · 4^k · n · e^{-U/4}`. -/
lemma s148_large {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) * s148Inner n k ≤
      2 * 4 ^ k * n * exp (-((n : ℝ) * (1 / 2) ^ k / 4)) := by
  have hin := s148_inner_le (n := n) hk (fun _ => 1) (fun _ => zero_le_one)
    (fun j _ h _ _ => s148_pool_le_one (s148_hp_nonneg _) (s148_hp_le_one _) _ _)
  simp only [mul_one] at hin
  have hs := s148_sumQ_le_mean n k
  have hA := s148_A_le n k
  set U := (n : ℝ) * (1 / 2) ^ k with hU
  have hU0 : 0 ≤ U := by positivity
  have hUk : U ^ k / k ! ≤ 4 ^ k * exp (U / 4) := by
    have := pow_div_factorial_le_exp (U / 4) (by positivity) k
    rw [div_pow] at this
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    calc U ^ k / k ! = 4 ^ k * (U ^ k / 4 ^ k / k !) := by field_simp
      _ ≤ 4 ^ k * exp (U / 4) := by gcongr
  have hc0 : (0 : ℝ) ≤ n.choose k := by positivity
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ (k * k) := by positivity
  calc (n.choose k : ℝ) * s148Inner n k
      ≤ (n.choose k : ℝ) * (2 * (1 / 2) ^ (k * k) * (n * exp (-(U * (1 / 2))))) := by
        gcongr; exact hin.trans (by gcongr)
    _ = 2 * ((n.choose k : ℝ) * (1 / 2) ^ (k * k)) * (n * exp (-(U * (1 / 2)))) := by ring
    _ ≤ 2 * (4 ^ k * exp (U / 4)) * (n * exp (-(U * (1 / 2)))) := by
        have := hA.trans hUk
        gcongr
    _ = 2 * 4 ^ k * n * exp (-(U / 4)) := by
        rw [show -(U / 4) = U / 4 + -(U * (1 / 2)) by ring, exp_add]; ring

/-- The conditions on `n` used below. -/
lemma s148_eventually : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 24 ≤ log (n : ℝ) ∧
    25 * (log (log (n : ℝ)) + 1) ^ 2 ≤ log (n : ℝ) / 20 ∧
    2 * log (n : ℝ) + log (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) / 2 := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsq := (isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 / 2000 by norm_num)
  have hA : ∀ᶠ x : ℝ in atTop, 25 * (log x + 1) ^ 2 ≤ x / 20 := by
    filter_upwards [hsq, eventually_ge_atTop (4000 : ℝ)] with x hx hx4
    simp only [id, norm_pow, Real.norm_eq_abs, sq_abs] at hx
    rw [abs_of_pos (by linarith)] at hx
    nlinarith [sq_nonneg (log x - 1)]
  have hB : ∀ᶠ x : ℝ in atTop, 2 * log x + log x ^ 2 + 2 ≤ x / 2 := by
    filter_upwards [hsq, eventually_ge_atTop (4000 : ℝ)] with x hx hx4
    simp only [id, norm_pow, Real.norm_eq_abs, sq_abs] at hx
    rw [abs_of_pos (by linarith)] at hx
    nlinarith [sq_nonneg (log x - 1)]
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 24),
    hlog.eventually hA, tendsto_natCast_atTop_atTop.eventually hB] with n h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma s148_inner_zero (n : ℕ) : s148Inner n 0 = 0 := by
  unfold s148Inner s148G; simp

lemma s148_inner_nonneg (n k : ℕ) : 0 ≤ s148Inner n k := by
  unfold s148Inner s148G
  refine sum_nonneg fun h _ => mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
  refine mul_nonneg (by positivity) ?_
  split_ifs
  · unfold s148F
    have := s148_pool_nonneg (N := n - k - h - j) (M := n - k - j)
      (s148_hp_nonneg (k + 2 * j)) (s148_hp_le_one _)
    have := s148_one_sub_hp_nonneg k; have := s148_one_sub_hp_nonneg h
    have := s148_one_sub_hp_nonneg j
    positivity
  · exact le_refl 0

/-- The bound for one seed size `k`, for `n` satisfying `s148_eventually`. -/
lemma s148_term_bound {n k : ℕ} (hn : 2 ≤ n) (h24 : 24 ≤ log (n : ℝ))
    (hbud : 25 * (log (log (n : ℝ)) + 1) ^ 2 ≤ log (n : ℝ) / 20)
    (hroom : 2 * log (n : ℝ) + log (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) / 2) :
    (n.choose k : ℝ) * s148Inner n k ≤
      (if Nat.log 2 n ≤ k then 2 * ((n : ℝ) * (1 / 2) ^ k) / (Nat.log 2 n) ! else 0) +
      2 * (n : ℝ) ^ 3 * exp (-(log (n : ℝ) ^ 2 / 4)) +
      (if (k : ℝ) ≤ 1.5 * log (n : ℝ) then (log (n : ℝ) ^ 2 + 2) * exp (-(log (n : ℝ) / 10))
        else 0) := by
  set m := Nat.log 2 n with hm
  set ℒ := log (n : ℝ) with hℒ
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw1 : 0 ≤ (if m ≤ k then 2 * ((n : ℝ) * (1 / 2) ^ k) / m ! else 0) := by
    split_ifs <;> positivity
  have hw2 : 0 ≤ 2 * (n : ℝ) ^ 3 * exp (-(ℒ ^ 2 / 4)) := by positivity
  have hw3 : 0 ≤ (if (k : ℝ) ≤ 1.5 * ℒ then (ℒ ^ 2 + 2) * exp (-(ℒ / 10)) else 0) := by
    split_ifs <;> positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [s148_inner_zero, mul_zero]; linarith
  have hk1 : 1 ≤ k := hk
  set U := (n : ℝ) * (1 / 2) ^ k with hU
  have h2k : U = n / 2 ^ k := by rw [hU, one_div_pow, mul_one_div]
  by_cases hU1 : U ≤ 1
  · -- small: `2^k ≥ n`, so `k ≥ m`
    have hnk : n ≤ 2 ^ k := by
      have : (n : ℝ) ≤ 2 ^ k := by
        rw [h2k, div_le_one (by positivity)] at hU1; exact hU1
      exact_mod_cast this
    have hmk : m ≤ k := by
      have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (this.trans hnk)
    have hsm := s148_small hk1 hU1
    have hf : (2 * U / k ! : ℝ) ≤ 2 * U / m ! := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le hmk
    rw [if_pos hmk]
    linarith
  have hU1' : 1 < U := lt_of_not_ge hU1
  have hkn : 2 ^ k < n := by
    have : (2 : ℝ) ^ k < n := by
      rw [h2k, one_lt_div (by positivity)] at hU1'; exact hU1'
    exact_mod_cast this
  by_cases hU2 : ℒ ^ 2 ≤ U
  · have hl := s148_large (n := n) hk1
    have h4 : (4 : ℝ) ^ k ≤ (n : ℝ) ^ 2 := by
      have : ((2 ^ k) ^ 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        gcongr; exact_mod_cast hkn.le
      rw [← pow_mul, mul_comm, pow_mul] at this; norm_num at this; exact this
    have he : exp (-(U / 4)) ≤ exp (-(ℒ ^ 2 / 4)) := exp_le_exp.2 (by linarith)
    calc (n.choose k : ℝ) * s148Inner n k ≤ 2 * 4 ^ k * n * exp (-(U / 4)) := hl
      _ ≤ 2 * (n : ℝ) ^ 2 * n * exp (-(ℒ ^ 2 / 4)) := by gcongr
      _ = 2 * (n : ℝ) ^ 3 * exp (-(ℒ ^ 2 / 4)) := by ring
      _ ≤ _ := by linarith
  · have hU2' : U ≤ ℒ ^ 2 := (lt_of_not_ge hU2).le
    have hwin := s148_window hn hk1 hU1'.le hU2' hbud (by linarith) hroom
    have hk15 : (k : ℝ) ≤ 1.5 * ℒ := by
      obtain ⟨hl1, hl2⟩ := s148_log2
      have hlogU : log U = ℒ - k * log 2 := by
        rw [hU, log_mul (by positivity) (by positivity), log_pow, one_div, log_inv]; ring
      have : (k : ℝ) * log 2 ≤ ℒ := by have := log_nonneg hU1'.le; linarith
      nlinarith
    have hJ : (⌈ℒ ^ 2⌉₊ : ℝ) + 1 ≤ ℒ ^ 2 + 2 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ ℒ ^ 2 by positivity); linarith
    rw [if_pos hk15]
    have : (⌈ℒ ^ 2⌉₊ + 1 : ℝ) * exp (-(ℒ / 10)) ≤ (ℒ ^ 2 + 2) * exp (-(ℒ / 10)) := by
      gcongr
    linarith

/-- The sum of the bounds of `s148_term_bound`. -/
lemma s148_sum_le {n : ℕ} (hn : 2 ≤ n) (h24 : 24 ≤ log (n : ℝ))
    (hbud : 25 * (log (log (n : ℝ)) + 1) ^ 2 ≤ log (n : ℝ) / 20)
    (hroom : 2 * log (n : ℝ) + log (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) / 2) :
    s148Sum n ≤ 8 / (Nat.log 2 n) ! + 2 * ((n : ℝ) + 1) * (n : ℝ) ^ 3 *
      exp (-(log (n : ℝ) ^ 2 / 4)) +
      (1.5 * log (n : ℝ) + 1) * ((log (n : ℝ) ^ 2 + 2) * exp (-(log (n : ℝ) / 10))) := by
  set m := Nat.log 2 n with hm
  set ℒ := log (n : ℝ) with hℒ
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold s148Sum
  refine (sum_le_sum fun k _ => s148_term_bound hn h24 hbud hroom).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h1 : ∑ k ∈ range (n + 1),
      (if m ≤ k then 2 * ((n : ℝ) * (1 / 2) ^ k) / m ! else 0) ≤ 8 / m ! := by
    rw [← sum_filter]
    have hsub : (range (n + 1)).filter (m ≤ ·) ⊆ Ico m (n + 1) := by
      intro k hk; simp only [mem_filter, mem_range] at hk; simp only [mem_Ico]; omega
    have hgeom : ∑ k ∈ Ico m (n + 1), (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ m / (1 - 1 / 2) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    have hnm : (n : ℝ) * (1 / 2) ^ m ≤ 2 := by
      have := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) n
      have : (n : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast this.le
      rw [pow_succ] at this
      rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    calc ∑ k ∈ (range (n + 1)).filter (m ≤ ·), 2 * ((n : ℝ) * (1 / 2) ^ k) / m !
        = 2 * n / m ! * ∑ k ∈ (range (n + 1)).filter (m ≤ ·), (1 / 2 : ℝ) ^ k := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ 2 * n / m ! * ∑ k ∈ Ico m (n + 1), (1 / 2 : ℝ) ^ k := by
          gcongr
      _ ≤ 2 * n / m ! * ((1 / 2) ^ m / (1 - 1 / 2)) := by gcongr
      _ = 4 * ((n : ℝ) * (1 / 2) ^ m) / m ! := by ring
      _ ≤ 4 * 2 / m ! := by gcongr
      _ = 8 / m ! := by ring
  have h3 : ∑ k ∈ range (n + 1),
      (if (k : ℝ) ≤ 1.5 * ℒ then (ℒ ^ 2 + 2) * exp (-(ℒ / 10)) else 0) ≤
      (1.5 * ℒ + 1) * ((ℒ ^ 2 + 2) * exp (-(ℒ / 10))) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsub : (range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ 1.5 * ℒ) ⊆
        range (⌊1.5 * ℒ⌋₊ + 1) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      have := Nat.le_floor hk.2; omega
    calc (((range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ 1.5 * ℒ)).card : ℝ)
        ≤ ((range (⌊1.5 * ℒ⌋₊ + 1)).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ = ⌊1.5 * ℒ⌋₊ + 1 := by simp
      _ ≤ 1.5 * ℒ + 1 := by
          have := Nat.floor_le (show 0 ≤ 1.5 * ℒ by linarith); linarith
  have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [h2]
  linarith

/-- **An explicit bound**: for large `n`, with `ℒ = ln n` and `m = ⌊log₂ n⌋`,
`s148Sum n ≤ 8/m! + 4/n² + 4000 (ℒ/10)³ e^{-ℒ/10}`, that is `O((log n)³ n^{-1/10})`. -/
theorem s148_sum_eventually_le : ∀ᶠ n : ℕ in atTop, s148Sum n ≤
    8 / (Nat.log 2 n) ! + 4 / (n : ℝ) ^ 2 +
      4000 * ((log (n : ℝ) / 10) ^ 3 * exp (-(log (n : ℝ) / 10))) := by
  filter_upwards [s148_eventually] with n ⟨hn, h24, hbud, hroom⟩
  refine (s148_sum_le hn h24 hbud hroom).trans ?_
  set ℒ := log (n : ℝ) with hℒ
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : exp ℒ = n := exp_log (by positivity)
  -- the middle term
  have hmid : 2 * ((n : ℝ) + 1) * (n : ℝ) ^ 3 * exp (-(ℒ ^ 2 / 4)) ≤ 4 / (n : ℝ) ^ 2 := by
    have h6 : exp (-(ℒ ^ 2 / 4)) ≤ exp (-(6 * ℒ)) := exp_le_exp.2 (by nlinarith)
    have h6' : exp (-(6 * ℒ)) = 1 / (n : ℝ) ^ 6 := by
      rw [exp_neg, show 6 * ℒ = (6 : ℕ) * ℒ by norm_num, exp_natCast_mul, hne]; ring
    rw [h6'] at h6
    have hnp : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
    calc 2 * ((n : ℝ) + 1) * (n : ℝ) ^ 3 * exp (-(ℒ ^ 2 / 4))
        ≤ 2 * ((n : ℝ) + 1) * (n : ℝ) ^ 3 * (1 / (n : ℝ) ^ 6) := by gcongr
      _ ≤ 2 * (2 * n) * (n : ℝ) ^ 3 * (1 / (n : ℝ) ^ 6) := by gcongr; linarith
      _ = 4 / (n : ℝ) ^ 2 := by field_simp; ring
  have hlast : (1.5 * ℒ + 1) * ((ℒ ^ 2 + 2) * exp (-(ℒ / 10))) ≤
      4000 * ((ℒ / 10) ^ 3 * exp (-(ℒ / 10))) := by
    have he : 0 ≤ exp (-(ℒ / 10)) := (exp_pos _).le
    have : (1.5 * ℒ + 1) * (ℒ ^ 2 + 2) ≤ 4 * ℒ ^ 3 := by nlinarith
    calc (1.5 * ℒ + 1) * ((ℒ ^ 2 + 2) * exp (-(ℒ / 10)))
        = ((1.5 * ℒ + 1) * (ℒ ^ 2 + 2)) * exp (-(ℒ / 10)) := by ring
      _ ≤ (4 * ℒ ^ 3) * exp (-(ℒ / 10)) := by gcongr
      _ = 4000 * ((ℒ / 10) ^ 3 * exp (-(ℒ / 10))) := by ring
  linarith


/-- **The first-moment sum of Theorem 148 tends to zero.** -/
theorem s148_sum_tendsto_zero : Tendsto s148Sum atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- the three parts of the bound
  have hm : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (2 ^ M)] with n hn
    calc M = Nat.log 2 (2 ^ M) := (Nat.log_pow (by norm_num) M).symm
      _ ≤ Nat.log 2 n := Nat.log_mono_right hn
  have hA : Tendsto (fun n : ℕ => (8 : ℝ) / (Nat.log 2 n) !) atTop (𝓝 0) := by
    have hf : Tendsto (fun n : ℕ => ((Nat.log 2 n) ! : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact (tendsto_atTop_mono (fun m => Nat.self_le_factorial m) tendsto_id).comp hm
    exact tendsto_const_nhds.div_atTop hf
  have hB : Tendsto (fun n : ℕ => 4 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hC : Tendsto (fun n : ℕ => 4000 * ((log (n : ℝ) / 10) ^ 3 *
      exp (-(log (n : ℝ) / 10)))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (hlog.atTop_div_const (show (0 : ℝ) < 10 by norm_num))
    simpa using this.const_mul 4000
  have hsum := (hA.add hB).add hC
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (s148_inner_nonneg n k)) s148_sum_eventually_le

end Limit

end Modal.Random
