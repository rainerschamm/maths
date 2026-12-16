import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# S65 (monograph chapter 4, `lem:weighted-sums`): weighted sums over independent sets

Source: `thesis/statements/065-weighted-independent-sets.md` and the monograph, chapter 4,
Lemma `lem:weighted-sums`. Every `0 < p < 1`; `q = 1 - p`, `L = log n / log(1/q)` (`s065L`),
`a_k = C(n,k) q^{k²}`, `U_k = n q^k`.

## Statement (book)

If `ψ(γ) ≤ A + B ln⁺ γ - θγ` (`A, B ≥ 0`, `θ > 0`) and `sup_γ (1 + ln γ + ψ γ) > -∞`, then for
every `r ≥ 0`, `∑_k a_k (1+U_k)^r e^{L ψ(U_k/L)} ≤ exp(L sup(1 + ln γ + ψ γ) + O(log² L))`.
In particular, for `0 < θ ≤ 1`, `∑_k a_k (1+U_k)^r e^{-θ U_k} ≤ exp(L ln(1/θ) + O(log² L))`.

## What is verified

* `s065_sum_le` (**the "in particular" form, the one the theorems of the section use**), for
  every `n`, every integer `r ≥ 0`, `0 < θ ≤ 1`:
  `∑_{k=1}^{n} a_k (1+U_k)^r e^{-θ U_k} ≤ 2^r (L (L+r)^r e^{(L+r) ln(1/θ)} + e)`,
  that is `exp(L ln(1/θ) + O(log L))`: a better error term than the book's `O(log² L)`.
* `s065_general` (**the general form**), for every `ψ` with `ψ(γ) ≤ A + B ln⁺ γ - θγ` and every
  real `M ≥ sup_γ (1 + ln γ + ψ γ)`: the sum is at most `exp(L M + C (log(L+2))²)` for all large
  `n`, with `C` depending on `q, A, B, θ, r` and `M` (not on `n`). Taking `M` the supremum gives
  the book's statement.

## Proof

The special form: `a_k ≤ U_k^k / k!`; if `U_k ≥ 1` (so `k ≤ L`), `(1+U)^r ≤ 2^r U^r` and
`U^{k+r} e^{-θU} ≤ (k+r)!/θ^{k+r}` (from `(θU)^m/m! ≤ e^{θU}`), and `(k+r)!/k! ≤ (k+r)^r`; there
are at most `L` such `k`. If `U_k < 1`, the term is at most `2^r/k!`, and `∑ 1/k! ≤ e`. No
splitting at `L³` is needed.

The general form: `k! ≥ (k/e)^k` gives `a_k ≤ exp(k(1 + ln(U_k/k)))`, and by concavity of
`k ↦ k(1 + ln(U/k))` and `U_k = q^{k-L}` (as `n q^L = 1`) this is at most
`exp(L(1 + ln γ_k) + (ln L)²/(4 ln(1/q)))`, `γ_k = U_k/L`, for every `k ≥ 1`. The terms with
`γ_k` outside a fixed interval `[γ₀, γ₁]` decay geometrically in `k`, and only `O(1)` values of
`k` have `γ_k` inside.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real Filter Topology
open scoped Nat

/-- `L = log n / log(1/q)`. -/
noncomputable def s065L (q : ℝ) (n : ℕ) : ℝ := Real.log n / (-Real.log q)

section Basic

/-- `U^m e^{-θU} ≤ m!/θ^m`. -/
lemma s065_pow_exp_le {U θ : ℝ} (hU : 0 ≤ U) (hθ : 0 < θ) (m : ℕ) :
    U ^ m * exp (-(θ * U)) ≤ (m ! : ℝ) / θ ^ m := by
  have h := Real.pow_div_factorial_le_exp (θ * U) (by positivity) m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf] at h
  rw [mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc U ^ m * exp (-(θ * U)) * θ ^ m = (θ ^ m * U ^ m) * exp (-(θ * U)) := by ring
    _ ≤ (exp (θ * U) * m !) * exp (-(θ * U)) := by gcongr
    _ = m ! := by rw [mul_comm (exp _), mul_assoc, ← exp_add]; simp

/-- `(k+r)! ≤ k! (k+r)^r`. -/
lemma s065_fact_le (k r : ℕ) : ((k + r) ! : ℝ) ≤ (k ! : ℝ) * ((k : ℝ) + r) ^ r := by
  have h := Nat.factorial_mul_ascFactorial k r
  have h2 := Nat.ascFactorial_le_pow_add k r
  have : (k + r) ! ≤ k ! * (k + r) ^ r := by
    rw [← h]; exact Nat.mul_le_mul_left _ h2
  exact_mod_cast this

/-- `C(n,k) q^{k²} ≤ U^k / k!` with `U = n q^k`. -/
lemma s065_choose_le {q : ℝ} (hq0 : 0 ≤ q) (n k : ℕ) :
    (n.choose k : ℝ) * q ^ (k ^ 2) ≤ ((n : ℝ) * q ^ k) ^ k / (k ! : ℝ) := by
  have h := Nat.choose_le_pow_div (α := ℝ) k n
  have e : ((n : ℝ) * q ^ k) ^ k / (k ! : ℝ) = (n : ℝ) ^ k / (k ! : ℝ) * q ^ (k ^ 2) := by
    rw [mul_pow, ← pow_mul, sq]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hq0 _)

/-- If `n q^k ≥ 1` then `k ≤ L`. -/
lemma s065_le_L {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (h : 1 ≤ (n : ℝ) * q ^ k) :
    (k : ℝ) ≤ s065L q n := by
  have hn : (0 : ℝ) < n := by
    by_contra h0
    have : (n : ℝ) = 0 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith [not_lt.1 h0]
    rw [this, zero_mul] at h; linarith
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hn.ne' (pow_pos hq0 k).ne', Real.log_pow] at this
  unfold s065L
  rw [le_div_iff₀ hl]
  linarith

lemma s065_L_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 ≤ s065L q n := by
  unfold s065L
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  exact div_nonneg (Real.log_natCast_nonneg n) hl.le

/-- `∑_{k ∈ [1, n]} 1/k! ≤ e`. -/
lemma s065_sum_inv_fact (n : ℕ) : ∑ k ∈ Icc 1 n, (1 : ℝ) / (k ! : ℝ) ≤ exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (n + 1)
  simp only [one_pow] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity) h
  simp only [mem_Icc] at hk; simp only [mem_range]; omega

end Basic

/-! ## The special form -/

section Special

variable {q θ : ℝ}

/-- The term for one `k`, when `U_k ≥ 1`. -/
lemma s065_term_big (hq0 : 0 < q) (hq1 : q < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (r : ℕ) {n k : ℕ}
    (hU : 1 ≤ (n : ℝ) * q ^ k) :
    (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + n * q ^ k) ^ r * exp (-(θ * (n * q ^ k))) ≤
      2 ^ r * ((s065L q n + r) ^ r * exp ((s065L q n + r) * Real.log (1 / θ))) := by
  set U := (n : ℝ) * q ^ k with hUdef
  have hU0 : 0 ≤ U := by linarith
  have hkL := s065_le_L hq0 hq1 hU
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 := s065_choose_le hq0.le n k
  rw [← hUdef] at h1
  have h2 : (1 + U) ^ r ≤ 2 ^ r * U ^ r := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) r
  have h3 := s065_pow_exp_le hU0 hθ0 (k + r)
  have h4 := s065_fact_le k r
  have hlog : 0 ≤ Real.log (1 / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
  have h5 : (1 / θ) ^ (k + r) ≤ exp ((s065L q n + r) * Real.log (1 / θ)) := by
    rw [← Real.exp_log (show (0 : ℝ) < (1 / θ) ^ (k + r) by positivity), Real.log_pow]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hlog)
    push_cast; linarith
  have h6 : ((k : ℝ) + r) ^ r ≤ (s065L q n + r) ^ r :=
    pow_le_pow_left₀ (by positivity) (by linarith) r
  have hE : 0 ≤ exp (-(θ * U)) := (exp_pos _).le
  calc (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + U) ^ r * exp (-(θ * U))
      ≤ U ^ k / (k ! : ℝ) * (2 ^ r * U ^ r) * exp (-(θ * U)) := by gcongr
    _ = 2 ^ r * (U ^ (k + r) * exp (-(θ * U))) / (k ! : ℝ) := by rw [pow_add]; ring
    _ ≤ 2 ^ r * (((k + r) ! : ℝ) / θ ^ (k + r)) / (k ! : ℝ) := by gcongr
    _ ≤ 2 ^ r * ((k ! : ℝ) * ((k : ℝ) + r) ^ r / θ ^ (k + r)) / (k ! : ℝ) := by gcongr
    _ = 2 ^ r * (((k : ℝ) + r) ^ r * (1 / θ) ^ (k + r)) := by
        rw [one_div_pow]; field_simp
    _ ≤ 2 ^ r * ((s065L q n + r) ^ r * exp ((s065L q n + r) * Real.log (1 / θ))) := by
        have : 0 ≤ (s065L q n + r) ^ r := le_trans (by positivity) h6
        gcongr

/-- The term for one `k ≥ 1`, when `U_k < 1`. -/
lemma s065_term_small (hq0 : 0 < q) (hθ0 : 0 < θ) (r : ℕ) {n k : ℕ}
    (hU : (n : ℝ) * q ^ k < 1) :
    (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + n * q ^ k) ^ r * exp (-(θ * (n * q ^ k))) ≤
      2 ^ r * (1 / (k ! : ℝ)) := by
  set U := (n : ℝ) * q ^ k with hUdef
  have hU0 : 0 ≤ U := by positivity
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 := s065_choose_le hq0.le n k
  rw [← hUdef] at h1
  have h2 : (1 + U) ^ r ≤ 2 ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
  have h3 : exp (-(θ * U)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h4 : U ^ k / (k ! : ℝ) ≤ 1 / (k ! : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_one₀ hU0 hU.le) hf.le
  have h0 : 0 ≤ (n.choose k : ℝ) * q ^ (k ^ 2) := by positivity
  calc (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + U) ^ r * exp (-(θ * U))
      ≤ (n.choose k : ℝ) * q ^ (k ^ 2) * 2 ^ r * 1 := by gcongr
    _ ≤ 1 / (k ! : ℝ) * 2 ^ r * 1 := by gcongr; exact h1.trans h4
    _ = 2 ^ r * (1 / (k ! : ℝ)) := by ring

/-- **Lemma 65, the special form**: for every `n`, every integer `r ≥ 0` and `0 < θ ≤ 1`,
`∑_{k=1}^{n} C(n,k) q^{k²} (1+U_k)^r e^{-θU_k} ≤ 2^r (L (L+r)^r e^{(L+r) ln(1/θ)} + e)`. -/
theorem s065_sum_le (hq0 : 0 < q) (hq1 : q < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (r n : ℕ) :
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + n * q ^ k) ^ r *
        exp (-(θ * (n * q ^ k))) ≤
      2 ^ r * (s065L q n * ((s065L q n + r) ^ r * exp ((s065L q n + r) * Real.log (1 / θ))) +
        exp 1) := by
  classical
  set L := s065L q n with hLdef
  set M := (L + r) ^ r * exp ((L + r) * Real.log (1 / θ)) with hMdef
  have hL0 : 0 ≤ L := s065_L_nonneg hq0 hq1 n
  have hM0 : 0 ≤ M := by positivity
  have hterm : ∀ k ∈ Icc 1 n, (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + n * q ^ k) ^ r *
      exp (-(θ * (n * q ^ k))) ≤
        (if (k : ℝ) ≤ L then 2 ^ r * M else 0) + 2 ^ r * (1 / (k ! : ℝ)) := by
    intro k _
    have hf : (0 : ℝ) ≤ 2 ^ r * (1 / (k ! : ℝ)) := by positivity
    by_cases hU : 1 ≤ (n : ℝ) * q ^ k
    · have hk := s065_le_L hq0 hq1 hU
      rw [ite_eq_left_iff.2 (fun h => absurd hk h)]
      have := s065_term_big hq0 hq1 hθ0 hθ1 r hU
      linarith
    · have := s065_term_small hq0 hθ0 r (n := n) (k := k) (not_le.1 hU)
      have : (0 : ℝ) ≤ if (k : ℝ) ≤ L then 2 ^ r * M else 0 := by
        split_ifs <;> positivity
      linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter]
  have hcard : ((Icc 1 n).filter fun k : ℕ => (k : ℝ) ≤ L).card ≤ L := by
    have hsub : (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ L) ⊆ Icc 1 ⌊L⌋₊ := by
      intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      exact ⟨hk.1.1, Nat.le_floor hk.2⟩
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (((Icc 1 n).filter fun k : ℕ => (k : ℝ) ≤ L).card : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
          exact_mod_cast this
      _ ≤ L := Nat.floor_le hL0
  rw [sum_const, nsmul_eq_mul]
  have he := s065_sum_inv_fact n
  have h2 : (0 : ℝ) ≤ 2 ^ r := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg h2 hM0)]

end Special

/-! ## The general form -/

section General

variable {q : ℝ}

/-- The real inequality behind `a_k ≤ exp(L(1 + ln γ_k) + (ln L)²/(4λ))`: with `V = λ(L - k)`,
`k (1 + V - log k) ≤ L (1 + V - log L) + (log L)²/(4λ)`. -/
lemma s065_concave {k L lam : ℝ} (hk : 0 < k) (hL : 0 < L) (hlam : 0 < lam) :
    k * (1 + lam * (L - k) - Real.log k) ≤
      L * (1 + lam * (L - k) - Real.log L) + (Real.log L) ^ 2 / (4 * lam) := by
  -- convexity of `x log x`
  have hc : L * Real.log L + (1 + Real.log L) * (k - L) ≤ k * Real.log k := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk hL)
    rw [Real.log_div hk.ne' hL.ne', inv_div] at h1
    have : k * (1 - L / k) = k - L := by field_simp
    nlinarith
  have hsq : 0 ≤ (2 * lam * (L - k) - Real.log L) ^ 2 / (4 * lam) := by positivity
  have e : (2 * lam * (L - k) - Real.log L) ^ 2 / (4 * lam) =
      lam * (L - k) ^ 2 - (L - k) * Real.log L + (Real.log L) ^ 2 / (4 * lam) := by
    field_simp; ring
  nlinarith

/-- `a_k ≤ exp(L(1 + ln γ_k) + (ln L)²/(4λ))` for every `k ≥ 1`, `γ_k = U_k/L`. -/
lemma s065_ak_le (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (hk : 1 ≤ k) (hL : 0 < s065L q n) :
    (n.choose k : ℝ) * q ^ (k ^ 2) ≤ Real.exp (s065L q n * (1 + Real.log ((n : ℝ) * q ^ k /
      s065L q n)) + (Real.log (s065L q n)) ^ 2 / (4 * (-Real.log q))) := by
  set L := s065L q n with hLdef
  set lam := -Real.log q with hlam
  have hl : 0 < lam := by linarith [Real.log_neg hq0 hq1]
  have hn : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    have : L = 0 := by rw [hLdef]; unfold s065L; rw [this, Real.log_zero, zero_div]
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set U := (n : ℝ) * q ^ k with hU
  have hU0 : 0 < U := by positivity
  have hlogU : Real.log U = lam * (L - k) := by
    rw [hU, Real.log_mul hn.ne' (pow_pos hq0 k).ne', Real.log_pow, hLdef]
    unfold s065L; rw [← hlam]; field_simp; ring
  have h1 := s065_choose_le hq0.le n k
  rw [← hU] at h1
  -- `U^k/k! ≤ exp(k(1 + log U - log k))`
  have h2 : U ^ k / (k ! : ℝ) ≤ Real.exp (k * (1 + Real.log U - Real.log k)) := by
    have hf := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    have hfk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have e1 : Real.exp (k * (1 + Real.log U - Real.log k)) =
        (U / k) ^ k * Real.exp k := by
      rw [show (k : ℝ) * (1 + Real.log U - Real.log k) = k * Real.log (U / k) + k by
        rw [Real.log_div hU0.ne' hk0.ne']; ring, Real.exp_add, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [e1]
    calc U ^ k / (k ! : ℝ) = (U / k) ^ k * ((k : ℝ) ^ k / (k ! : ℝ)) := by
          rw [div_pow]; field_simp
      _ ≤ (U / k) ^ k * Real.exp k := by gcongr
  refine h1.trans (h2.trans (Real.exp_le_exp.2 ?_))
  rw [Real.log_div hU0.ne' hL.ne', hlogU]
  have := s065_concave hk0 hL hl
  linarith

/-- `log y ≤ 2 √y`. -/
lemma s065_log_le_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h
  linarith

/-- The threshold `γ₁` beyond which `1 + A + (1+B) log γ - θγ + r log(1+γ) ≤ M - λ`. -/
lemma s065_gamma1 {A B θ M lam : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (r : ℕ) :
    ∃ γ1 : ℝ, 1 ≤ γ1 ∧ ∀ γ, γ1 ≤ γ →
      1 + A + (1 + B) * Real.log γ - θ * γ + r * Real.log (1 + γ) ≤ M - lam := by
  set K := 1 + B + r with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max (max 1 ((8 * K / θ) ^ 2)) (2 * (1 + A + lam - M) / θ), le_max_of_le_left
    (le_max_left _ _), fun γ hγ => ?_⟩
  have hγ1 : 1 ≤ γ := le_trans (le_max_of_le_left (le_max_left _ _)) hγ
  have hγ2 : (8 * K / θ) ^ 2 ≤ γ := le_trans (le_max_of_le_left (le_max_right _ _)) hγ
  have hγ3 : 2 * (1 + A + lam - M) / θ ≤ γ := le_trans (le_max_right _ _) hγ
  have hγ0 : 0 < γ := by linarith
  have hl1 : Real.log γ ≤ Real.log (1 + γ) := Real.log_le_log hγ0 (by linarith)
  have hl2 := s065_log_le_sqrt (by linarith : (0 : ℝ) < 1 + γ)
  have hlg : 0 ≤ Real.log γ := Real.log_nonneg hγ1
  have hs : Real.sqrt (1 + γ) ≤ 2 * Real.sqrt γ := by
    rw [show 2 * Real.sqrt γ = Real.sqrt (4 * γ) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsg : 8 * K / θ ≤ Real.sqrt γ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * K / θ)]
    exact Real.sqrt_le_sqrt hγ2
  have hsqg : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ0.le
  have key : (1 + B) * Real.log γ + r * Real.log (1 + γ) ≤ θ / 2 * γ := by
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h3 : (1 + B) * Real.log γ + r * Real.log (1 + γ) ≤ K * Real.log (1 + γ) := by
      rw [hK]; nlinarith
    have h4 : K * Real.log (1 + γ) ≤ 4 * K * Real.sqrt γ := by nlinarith
    have h5 : 4 * K * Real.sqrt γ ≤ θ / 2 * γ := by
      have : 8 * K ≤ θ * Real.sqrt γ := by rw [div_le_iff₀ hθ] at hsg; linarith
      have hs0 := Real.sqrt_nonneg γ
      calc 4 * K * Real.sqrt γ = (8 * K) * Real.sqrt γ / 2 := by ring
        _ ≤ (θ * Real.sqrt γ) * Real.sqrt γ / 2 := by gcongr
        _ = θ / 2 * γ := by rw [mul_assoc, hsqg]; ring
    linarith
  have : 2 * (1 + A + lam - M) ≤ θ * γ := by rw [div_le_iff₀ hθ] at hγ3; linarith
  linarith

/-- The terms with `γ_k` in a fixed interval `(γ₀, γ₁)` are at most `log(γ₁/γ₀)/λ + 1` many. -/
lemma s065_card_mid (hq0 : 0 < q) (hq1 : q < 1) {γ0 γ1 c : ℝ} (hγ0 : 0 < γ0) (hγ01 : γ0 ≤ γ1)
    (n : ℕ) :
    (((Icc 1 n).filter fun k => γ0 < c * q ^ k ∧ c * q ^ k < γ1).card : ℝ) ≤
      Real.log (γ1 / γ0) / (-Real.log q) + 1 := by
  classical
  set S := (Icc 1 n).filter fun k => γ0 < c * q ^ k ∧ c * q ^ k < γ1
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  set D := Real.log (γ1 / γ0) / (-Real.log q) with hD
  have hD0 : 0 ≤ D := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hγ0]; linarith)) hl.le
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]; linarith
  · set k0 := S.min' h
    have hk0 : k0 ∈ S := S.min'_mem h
    have hsub : S ⊆ Icc k0 (k0 + ⌊D⌋₊) := by
      intro k hk
      have hle : k0 ≤ k := S.min'_le k hk
      simp only [S, mem_filter] at hk hk0
      rw [mem_Icc]
      refine ⟨hle, ?_⟩
      have hq : q ^ (k - k0) * (c * q ^ k0) = c * q ^ k := by
        rw [← mul_assoc, mul_comm (q ^ (k - k0)), mul_assoc, ← pow_add,
          Nat.sub_add_cancel hle]
      have h1 : γ0 < q ^ (k - k0) * γ1 := by
        calc γ0 < c * q ^ k := hk.2.1
          _ = q ^ (k - k0) * (c * q ^ k0) := hq.symm
          _ ≤ q ^ (k - k0) * γ1 := by gcongr; exact hk0.2.2.le
      have h2 : Real.log γ0 < Real.log (q ^ (k - k0) * γ1) := Real.log_lt_log hγ0 h1
      rw [Real.log_mul (pow_pos hq0 _).ne' (by linarith), Real.log_pow] at h2
      have h3 : ((k - k0 : ℕ) : ℝ) ≤ D := by
        rw [hD, le_div_iff₀ hl, Real.log_div (by linarith) hγ0.ne']
        linarith
      have := Nat.le_floor h3
      omega
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    calc (S.card : ℝ) ≤ ((k0 + ⌊D⌋₊ + 1 - k0 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (⌊D⌋₊ : ℝ) + 1 := by rw [show k0 + ⌊D⌋₊ + 1 - k0 = ⌊D⌋₊ + 1 by omega]; push_cast; ring
      _ ≤ D + 1 := by linarith [Nat.floor_le hD0]

lemma s065_poly_exp {a L : ℝ} (ha : 1 ≤ a) (hL : 1 ≤ L) (r : ℕ) :
    a * (L + 2) ^ r ≤ Real.exp ((Real.log a + r) * (Real.log (L + 2)) ^ 2) := by
  have hL2 : 1 ≤ Real.log (L + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [show a * (L + 2) ^ r = Real.exp (Real.log a + r * Real.log (L + 2)) by
    rw [Real.exp_add, Real.exp_log (by linarith), ← Real.log_pow,
      Real.exp_log (by positivity)]]
  refine Real.exp_le_exp.2 ?_
  have hc0 : 0 ≤ Real.log a := Real.log_nonneg ha
  have hsq : Real.log (L + 2) ≤ (Real.log (L + 2)) ^ 2 := by nlinarith
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 65, the general form**: if `ψ(γ) ≤ A + B ln⁺ γ - θγ` (`A, B ≥ 0`, `θ > 0`) and
`1 + ln γ + ψ(γ) ≤ M` for all `γ > 0`, then for every integer `r ≥ 0` there is `C` with
`∑_{k=1}^{n} a_k (1+U_k)^r e^{L ψ(U_k/L)} ≤ exp(L M + C (log(L+2))²)` for all large `n`. -/
theorem s065_general (hq0 : 0 < q) (hq1 : q < 1) {ψ : ℝ → ℝ} {A B θ M : ℝ} (_hA : 0 ≤ A)
    (hB : 0 ≤ B) (hθ : 0 < θ)
    (hψ : ∀ γ, 0 < γ → ψ γ ≤ A + B * max 0 (Real.log γ) - θ * γ)
    (hM : ∀ γ, 0 < γ → 1 + Real.log γ + ψ γ ≤ M) (r : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + n * q ^ k) ^ r *
          Real.exp (s065L q n * ψ ((n : ℝ) * q ^ k / s065L q n)) ≤
        Real.exp (s065L q n * M + C * (Real.log (s065L q n + 2)) ^ 2) := by
  set lam := -Real.log q with hlam
  have hl : 0 < lam := by linarith [Real.log_neg hq0 hq1]
  set γ0 := min 1 (Real.exp (M - 1 - A - lam)) with hγ0
  have hγ00 : 0 < γ0 := lt_min one_pos (Real.exp_pos _)
  have hγ01 : γ0 ≤ 1 := min_le_left _ _
  obtain ⟨γ1, hγ1, hγ1'⟩ := s065_gamma1 (A := A) (M := M) (lam := lam) hB hθ r
  set N1 := Real.log (γ1 / γ0) / lam + 1 with hN1
  have hN10 : 0 ≤ N1 := by
    have : 0 ≤ Real.log (γ1 / γ0) := Real.log_nonneg (by rw [le_div_iff₀ hγ00]; linarith)
    positivity
  refine ⟨1 / (4 * lam) + Real.log (N1 * γ1 ^ r + 1) + r, ?_⟩
  -- `L → ∞`
  have hLt : Tendsto (fun n : ℕ => s065L q n) atTop atTop := by
    unfold s065L
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hl
  filter_upwards [hLt.eventually_ge_atTop 1] with n hL1
  set L := s065L q n with hLdef
  have hL0 : 0 < L := by linarith
  have hn : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    have : L = 0 := by rw [hLdef]; unfold s065L; rw [this, Real.log_zero, zero_div]
    linarith
  have hnL : (n : ℝ) = Real.exp (lam * L) := by
    rw [hLdef]; unfold s065L; rw [← hlam, mul_div_cancel₀ _ hl.ne', Real.exp_log hn]
  set E := (Real.log L) ^ 2 / (4 * lam) with hE
  set Bmid := Real.exp (L * M + E) * (1 + L * γ1) ^ r
  set Bout := Real.exp (L * (M - lam) + E) * (1 + L) ^ r
  have hBmid : 0 ≤ Bmid := by positivity
  have hBout : 0 ≤ Bout := by positivity
  -- the bound for each `k`
  have hterm : ∀ k ∈ Icc 1 n, (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + n * q ^ k) ^ r *
      Real.exp (L * ψ ((n : ℝ) * q ^ k / L)) ≤
      (if γ0 < (n : ℝ) / L * q ^ k ∧ (n : ℝ) / L * q ^ k < γ1 then Bmid else 0) + Bout := by
    intro k hk
    simp only [mem_Icc] at hk
    set γ := (n : ℝ) * q ^ k / L with hγ
    have hγ0' : 0 < γ := by positivity
    have hUe : (n : ℝ) * q ^ k = L * γ := by rw [hγ]; field_simp
    have hγe : (n : ℝ) / L * q ^ k = γ := by rw [hγ]; ring
    have hak := s065_ak_le hq0 hq1 hk.1 hL0
    rw [← hLdef, ← hγ, ← hlam] at hak
    have hbase : (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + n * q ^ k) ^ r *
        Real.exp (L * ψ γ) ≤ Real.exp (L * (1 + Real.log γ + ψ γ) + E) * (1 + L * γ) ^ r := by
      rw [hUe]
      calc (n.choose k : ℝ) * q ^ (k ^ 2) * (1 + L * γ) ^ r * Real.exp (L * ψ γ)
          ≤ Real.exp (L * (1 + Real.log γ) + E) * (1 + L * γ) ^ r * Real.exp (L * ψ γ) := by
            gcongr
        _ = Real.exp (L * (1 + Real.log γ + ψ γ) + E) * (1 + L * γ) ^ r := by
            rw [mul_right_comm, ← Real.exp_add]; ring_nf
    rw [hγe]
    refine hbase.trans ?_
    by_cases hmid : γ0 < γ ∧ γ < γ1
    · rw [ite_eq_left_iff.2 fun h => absurd hmid h]
      have h1 := hM γ hγ0'
      have : Real.exp (L * (1 + Real.log γ + ψ γ) + E) * (1 + L * γ) ^ r ≤ Bmid := by
        simp only [Bmid]
        gcongr
        nlinarith
      linarith
    · rw [ite_eq_right_iff.2 fun h => absurd h hmid, zero_add]
      rcases not_and_or.1 hmid with h | h
      · -- `γ ≤ γ₀`
        have hγle : γ ≤ γ0 := not_lt.1 h
        have hγ1' : γ ≤ 1 := hγle.trans hγ01
        have hlg : Real.log γ ≤ 0 := Real.log_nonpos hγ0'.le hγ1'
        have hlg0 : Real.log γ ≤ M - 1 - A - lam := by
          calc Real.log γ ≤ Real.log γ0 := Real.log_le_log hγ0' hγle
            _ ≤ Real.log (Real.exp (M - 1 - A - lam)) :=
                Real.log_le_log hγ00 (min_le_right _ _)
            _ = M - 1 - A - lam := Real.log_exp _
        have hps := hψ γ hγ0'
        rw [max_eq_left hlg, mul_zero, add_zero] at hps
        have hk1 : 1 + Real.log γ + ψ γ ≤ M - lam := by nlinarith
        simp only [Bout]
        gcongr
        all_goals nlinarith
      · -- `γ ≥ γ₁`
        have hγge : γ1 ≤ γ := not_lt.1 h
        have hlg : 0 ≤ Real.log γ := Real.log_nonneg (by linarith)
        have hps := hψ γ hγ0'
        rw [max_eq_right hlg] at hps
        have hk1 := hγ1' γ hγge
        have hlog1 : 0 ≤ Real.log (1 + γ) := Real.log_nonneg (by linarith)
        have hpow : (1 + L * γ) ^ r ≤ (1 + L) ^ r * Real.exp (L * (r * Real.log (1 + γ))) := by
          have h1 : 1 + L * γ ≤ (1 + L) * (1 + γ) := by nlinarith
          calc (1 + L * γ) ^ r ≤ ((1 + L) * (1 + γ)) ^ r :=
                pow_le_pow_left₀ (by positivity) h1 r
            _ = (1 + L) ^ r * Real.exp (r * Real.log (1 + γ)) := by
                rw [mul_pow, ← Real.log_pow, Real.exp_log (by positivity)]
            _ ≤ (1 + L) ^ r * Real.exp (L * (r * Real.log (1 + γ))) := by
                have : 0 ≤ (r : ℝ) * Real.log (1 + γ) := by positivity
                have h2 := mul_le_mul_of_nonneg_right hL1 this
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
        simp only [Bout]
        calc Real.exp (L * (1 + Real.log γ + ψ γ) + E) * (1 + L * γ) ^ r
            ≤ Real.exp (L * (1 + Real.log γ + ψ γ) + E) *
              ((1 + L) ^ r * Real.exp (L * (r * Real.log (1 + γ)))) := by gcongr
          _ = Real.exp (L * (1 + Real.log γ + ψ γ + r * Real.log (1 + γ)) + E) * (1 + L) ^ r := by
              rw [mul_comm ((1 + L) ^ r), ← mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L * (M - lam) + E) * (1 + L) ^ r := by
              gcongr
              nlinarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel]
  have hcard := s065_card_mid hq0 hq1 (c := (n : ℝ) / L) hγ00 (hγ01.trans hγ1) n
  rw [← hN1] at hcard
  have hnB : (n : ℝ) * Bout = Real.exp (L * M + E) * (1 + L) ^ r := by
    simp only [Bout]
    rw [hnL, ← mul_assoc, ← Real.exp_add]; ring_nf
  rw [hnB]
  have hL2 : 1 ≤ Real.log (L + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogLL : Real.log L ≤ Real.log (L + 2) := Real.log_le_log hL0 (by linarith)
  have hEle : E ≤ 1 / (4 * lam) * (Real.log (L + 2)) ^ 2 := by
    rw [hE, div_eq_mul_one_div, mul_comm]
    gcongr
  have hpoly : N1 * (1 + L * γ1) ^ r + (1 + L) ^ r ≤
      (N1 * γ1 ^ r + 1) * (L + 2) ^ r := by
    have h1 : (1 + L * γ1) ^ r ≤ γ1 ^ r * (L + 2) ^ r := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) r
    have h2 : (1 + L) ^ r ≤ (L + 2) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
    nlinarith
  have hexp := s065_poly_exp (a := N1 * γ1 ^ r + 1)
    (by have := mul_nonneg hN10 (pow_nonneg (by linarith : (0 : ℝ) ≤ γ1) r); linarith) hL1 r
  calc (((Icc 1 n).filter fun k => γ0 < (n : ℝ) / L * q ^ k ∧ (n : ℝ) / L * q ^ k < γ1).card :
        ℝ) * Bmid + Real.exp (L * M + E) * (1 + L) ^ r
      ≤ N1 * Bmid + Real.exp (L * M + E) * (1 + L) ^ r := by gcongr
    _ = Real.exp (L * M + E) * (N1 * (1 + L * γ1) ^ r + (1 + L) ^ r) := by
        simp only [Bmid]; ring
    _ ≤ Real.exp (L * M + E) * Real.exp ((Real.log (N1 * γ1 ^ r + 1) + r) *
          (Real.log (L + 2)) ^ 2) := by
        gcongr; exact hpoly.trans hexp
    _ ≤ Real.exp (L * M + (1 / (4 * lam) + Real.log (N1 * γ1 ^ r + 1) + r) *
          (Real.log (L + 2)) ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith

end General

end Modal.Random
