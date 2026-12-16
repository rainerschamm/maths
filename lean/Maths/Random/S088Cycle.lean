import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# S87 (monograph Lemma 5.1, `lem:cycles-of-absent-arrows`): clusters on a cycle of absent arrows

Pure analysis. Write `q = 1 - p ∈ (0,1)`, `ω = ln(1/q)`, `L = log_{1/q} n`,
`K = ⌊L - log_{1/q} L⌋`, and for sizes `k_1, …, k_r ≥ 1` (indices mod `r`)

  `T(k) = ∏_i n^{k_i}/k_i! · e^{-ρ_i n q^{k_i}} · q^{k_1k_2 + ⋯ + k_r k_1}`.

**Lemma 87.** Let `a_0 = ⌈2 + 4/ω⌉`, `s ≥ 0` with `q^s ≤ ρ_i ≤ 1` for all `i`, `a_1 = a_0 + s`.
There is `n_0` (depending on `q`, `c_0`, `s`, not on `A`, `r`, the weights in `[q^s, 1]`) such
that for `n ≥ n_0` and every integer `A ∈ [0, c_0 log_{1/q} L]`

  `∑_{k_1,…,k_r ≥ K-A} T(k) ≤ ((a_1 (2/q)^{a_1} + 2) L^{2 c_0 a_1})^r ∏_i ρ_i^{-K}`.

The sum has no upper limit on the sizes; here it is stated for every finite box
`k_i ∈ [K - A, N]`, which is the same for a sum of non-negative terms.

The book takes `s` least; any `s` with `q^s ≤ min ρ_i` is allowed here (a larger `s` only
weakens the bound). Verified in full, with the book's constant (`S087`, and the form for a
cycle `Fin r`, `S087_cycle`). The proof is the book's, in the more general form of a
permutation `σ` of a finite index set in place of the cycle `i ↦ i + 1` (`s087_pointwise`):
Theorem 88 applies it to a disjoint union of cycles at once.
-/

namespace Modal.Random

open Real Finset Filter Topology
open scoped Nat

/-- `φ(x) = x - 1 - ln x` (the book's `φ`, written `χ` in the statement file). -/
noncomputable def s087phi (x : ℝ) : ℝ := x - 1 - Real.log x

lemma s087phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ s087phi x := by
  have := Real.log_le_sub_one_of_pos hx
  unfold s087phi; linarith

/-- `φ` is non-decreasing on `[1, ∞)`. -/
lemma s087phi_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : s087phi x ≤ s087phi y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h1
  have h2 : y / x - 1 ≤ y - x := by
    rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
    nlinarith
  unfold s087phi; linarith

/-- `log k! ≥ log K! + (k - K) log K`. -/
lemma s087_log_factorial {k K : ℕ} (hK : 1 ≤ K) :
    Real.log (K ! : ℝ) + ((k : ℝ) - K) * Real.log K ≤ Real.log (k ! : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hf : ∀ m : ℕ, (0 : ℝ) < (m ! : ℝ) := fun m => by exact_mod_cast Nat.factorial_pos m
  rcases le_or_gt K k with h | h
  · have h1 : (K ! * K ^ (k - K) : ℝ) ≤ (k ! : ℝ) := by
      exact_mod_cast Nat.factorial_mul_pow_sub_le_factorial h
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (hf K).ne' (by positivity), Real.log_pow] at h2
    have : ((k - K : ℕ) : ℝ) = (k : ℝ) - K := by push_cast [h]; ring
    rw [this] at h2
    linarith
  · have h1 := Nat.factorial_mul_descFactorial (n := K) (k := K - k) (by omega)
    rw [show K - (K - k) = k by omega] at h1
    have h3 : (K ! : ℝ) ≤ k ! * K ^ (K - k) := by
      rw [← h1]
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow K (K - k))
        (hf k).le
    have h2 := Real.log_le_log (hf K) h3
    rw [Real.log_mul (hf k).ne' (by positivity), Real.log_pow] at h2
    have : ((K - k : ℕ) : ℝ) = (K : ℝ) - k := by
      rw [Nat.cast_sub h.le]
    rw [this] at h2
    linarith

/-- `log K! ≥ K log K - K`. -/
lemma s087_log_factorial_ge (K : ℕ) :
    (K : ℝ) * Real.log K - K ≤ Real.log (K ! : ℝ) := by
  have hf : (0 : ℝ) < (K ! : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have h := Real.pow_div_factorial_le_exp (x := (K : ℝ)) (by positivity) K
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · subst h0; simp
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

/-- **One index** of Lemma 87. With `a = k - K`, `μ = n e^{-ωK}/K ≥ 1` and
`x = ρ μ e^{-ωa}`:
`n^k/k! · e^{-ρ n e^{-ωk}} · e^{-ω(K² + 2Ka - 2A|a|)}`
`≤ e^{K ln(1/ρ) - K φ(x) + (ln μ + 2ωA)|a|}`. -/
lemma s087_index {n K k : ℕ} (hK : 1 ≤ K) {ω ρ A μ : ℝ} (hρ : 0 < ρ) (hn : 0 < (n : ℝ))
    (hμ : μ = n * Real.exp (-ω * K) / K) (hμ1 : 1 ≤ μ) :
    (n : ℝ) ^ k / k ! * Real.exp (-(ρ * n * Real.exp (-ω * k))) *
        Real.exp (-ω * (K ^ 2 + 2 * K * ((k : ℝ) - K) - 2 * A * |(k : ℝ) - K|)) ≤
      Real.exp (K * Real.log (1 / ρ) -
        K * s087phi (ρ * μ * Real.exp (-ω * ((k : ℝ) - K))) +
        (Real.log μ + 2 * ω * A) * |(k : ℝ) - K|) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hf : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hμ0 : 0 < μ := by linarith
  set a : ℝ := (k : ℝ) - K with ha
  -- the logarithms
  have hlogμ : Real.log μ = Real.log n - ω * K - Real.log K := by
    rw [hμ, Real.log_div (by positivity) hKpos.ne', Real.log_mul hn.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  have hx0 : 0 < ρ * μ * Real.exp (-ω * a) := by positivity
  have hlogx : Real.log (ρ * μ * Real.exp (-ω * a)) = Real.log ρ + Real.log μ - ω * a := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hρ.ne' hμ0.ne',
      Real.log_exp]
    ring
  have hρn : ρ * n * Real.exp (-ω * k) = K * (ρ * μ * Real.exp (-ω * a)) := by
    rw [hμ, ha]
    have : Real.exp (-ω * k) = Real.exp (-ω * K) * Real.exp (-ω * ((k : ℝ) - K)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    field_simp
  -- `n^k / k! = exp (k log n - log k!)`
  have hnk : (n : ℝ) ^ k / k ! = Real.exp (k * Real.log n - Real.log (k ! : ℝ)) := by
    rw [Real.exp_sub, Real.exp_log hf, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [hnk, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hρn]
  have hfac := s087_log_factorial (k := k) hK
  have hfac2 := s087_log_factorial_ge K
  unfold s087phi
  rw [hlogx, show Real.log (1 / ρ) = - Real.log ρ by rw [one_div, Real.log_inv]]
  have hk : (k : ℝ) = K + a := by rw [ha]; ring
  rw [hk] at hfac ⊢
  have hlogn : Real.log n = Real.log μ + ω * K + Real.log K := by linarith
  rw [hlogn]
  have habs : (|a| - a) * Real.log μ ≥ 0 :=
    mul_nonneg (by linarith [le_abs_self a]) (Real.log_nonneg hμ1)
  nlinarith [habs]

/-! ## The cross terms -/

/-- A permutation that maps `I` into `I` permutes the terms of a sum over `I`. -/
lemma s087_sum_perm {ι : Type*} [DecidableEq ι] (I : Finset ι) (σ : Equiv.Perm ι)
    (hσ : ∀ x ∈ I, σ x ∈ I) (f : ι → ℝ) : ∑ x ∈ I, f (σ x) = ∑ x ∈ I, f x := by
  have hmap : I.map σ.toEmbedding = I := Finset.eq_of_subset_of_card_le
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact hσ x hx) (by simp)
  conv_rhs => rw [← hmap]
  rw [Finset.sum_map]
  rfl

/-- `a b ≥ -A (|a| + |b|)` for `a, b ≥ -A`. -/
lemma s087_cross_pair {a b A : ℝ} (hA : 0 ≤ A) (ha : -A ≤ a) (hb : -A ≤ b) :
    -A * (|a| + |b|) ≤ a * b := by
  rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 b with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]
    nlinarith [mul_nonneg h1 (by linarith : 0 ≤ b + A)]
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]
    nlinarith [mul_nonneg h2 (by linarith : 0 ≤ a + A)]
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]; nlinarith

/-- The cross terms around a permutation: with `a_x = k_x - K ≥ -A`,
`∑_x k_x k_{σx} ≥ ∑_x (K² + 2K a_x - 2A|a_x|)`. -/
lemma s087_cross {ι : Type*} [DecidableEq ι] (I : Finset ι) (σ : Equiv.Perm ι)
    (hσ : ∀ x ∈ I, σ x ∈ I) (k : ι → ℝ) {K A : ℝ} (hA : 0 ≤ A) (hk : ∀ x ∈ I, K - A ≤ k x) :
    ∑ x ∈ I, (K ^ 2 + 2 * K * (k x - K) - 2 * A * |k x - K|) ≤ ∑ x ∈ I, k x * k (σ x) := by
  have hp := s087_sum_perm I σ hσ (fun x => K * (k x - K) - A * |k x - K|)
  calc ∑ x ∈ I, (K ^ 2 + 2 * K * (k x - K) - 2 * A * |k x - K|)
      = ∑ x ∈ I, (K ^ 2 + K * (k x - K) - A * |k x - K|) +
          ∑ x ∈ I, (K * (k x - K) - A * |k x - K|) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x ∈ I, (K ^ 2 + K * (k x - K) - A * |k x - K| +
          (K * (k (σ x) - K) - A * |k (σ x) - K|)) := by
        rw [← hp, ← Finset.sum_add_distrib]
    _ ≤ ∑ x ∈ I, k x * k (σ x) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have h := s087_cross_pair hA (by linarith [hk x hx]) (by linarith [hk (σ x) (hσ x hx)])
          (a := k x - K) (b := k (σ x) - K)
        nlinarith [h]

/-- The function `g` of the proof of Lemma 87 (without the factor `ρ^{-K}`). -/
noncomputable def s087g (K ω A μ ρ a : ℝ) : ℝ :=
  Real.exp (-K * s087phi (ρ * μ * Real.exp (-ω * a)) + (Real.log μ + 2 * ω * A) * |a|)

/-- **The pointwise bound** of Lemma 87, for a permutation `σ` of a finite set `I` (a cycle in
the book; a disjoint union of cycles in Theorem 88): with `k_x ≥ K - A` on `I`,
`∏_x n^{k_x}/k_x! e^{-ρ_x n q^{k_x}} · q^{∑_x k_x k_{σx}} ≤ ∏_x ρ_x^{-K} g_x(k_x - K)`,
where `q = e^{-ω}`. -/
lemma s087_pointwise {ι : Type*} [DecidableEq ι] (I : Finset ι) (σ : Equiv.Perm ι)
    (hσ : ∀ x ∈ I, σ x ∈ I) {n K : ℕ} (hK : 1 ≤ K) {ω A μ : ℝ} (hω : 0 ≤ ω) (hA : 0 ≤ A)
    (hn : 0 < (n : ℝ)) (hμ : μ = n * Real.exp (-ω * K) / K) (hμ1 : 1 ≤ μ)
    (ρ : ι → ℝ) (hρ : ∀ x ∈ I, 0 < ρ x) (k : ι → ℕ) (hk : ∀ x ∈ I, (K : ℝ) - A ≤ k x) :
    (∏ x ∈ I, ((n : ℝ) ^ (k x) / (k x) ! * Real.exp (-(ρ x * n * Real.exp (-ω * k x))))) *
        Real.exp (-ω * ∑ x ∈ I, (k x : ℝ) * k (σ x)) ≤
      ∏ x ∈ I, (Real.exp (K * Real.log (1 / ρ x)) * s087g K ω A μ (ρ x) ((k x : ℝ) - K)) := by
  have hc := s087_cross I σ hσ (fun x => (k x : ℝ)) hA hk
  have h1 : Real.exp (-ω * ∑ x ∈ I, (k x : ℝ) * k (σ x)) ≤
      ∏ x ∈ I, Real.exp (-ω * (K ^ 2 + 2 * K * ((k x : ℝ) - K) - 2 * A * |(k x : ℝ) - K|)) := by
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left hc (by linarith)
  calc _ ≤ (∏ x ∈ I, ((n : ℝ) ^ (k x) / (k x) ! * Real.exp (-(ρ x * n * Real.exp (-ω * k x))))) *
        ∏ x ∈ I, Real.exp (-ω * (K ^ 2 + 2 * K * ((k x : ℝ) - K) - 2 * A * |(k x : ℝ) - K|)) :=
        mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun x _ => by positivity)
    _ = ∏ x ∈ I, ((n : ℝ) ^ (k x) / (k x) ! * Real.exp (-(ρ x * n * Real.exp (-ω * k x))) *
          Real.exp (-ω * (K ^ 2 + 2 * K * ((k x : ℝ) - K) - 2 * A * |(k x : ℝ) - K|))) := by
        rw [← Finset.prod_mul_distrib]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun x _ => by positivity) fun x hx => ?_
        have := s087_index (k := k x) hK (A := A) (hρ x hx) hn hμ hμ1 (ω := ω)
        unfold s087g
        rw [← Real.exp_add]
        convert this using 2
        ring

/-! ## The sum over one index -/

lemma s087_exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have h := Real.add_one_lt_exp (x := 1) one_ne_zero
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) two_pos]
  linarith

/-- `∑_{m < M} e^{-(m+1)} ≤ 1`. -/
lemma s087_geom (M : ℕ) : ∑ m ∈ range M, Real.exp (-((m : ℝ) + 1)) ≤ 1 := by
  set r := Real.exp (-1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 / 2 := s087_exp_neg_one_le
  have hpow : ∀ m : ℕ, Real.exp (-((m : ℝ) + 1)) = r ^ (m + 1) := by
    intro m
    rw [hr, ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  simp only [hpow]
  suffices h : ∑ m ∈ range M, r ^ (m + 1) ≤ 1 - r ^ M by
    linarith [pow_nonneg hr0 M]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have : 2 * r ^ (M + 1) ≤ r ^ M := by
      rw [pow_succ]; nlinarith [pow_nonneg hr0 M]
    linarith

/-- The terms away from `K`: `∑_{k ≠ K} e^{-|k - K|} ≤ 2`. -/
lemma s087_two_sided (K lo N : ℕ) :
    ∑ k ∈ Icc lo N, (if k = K then 0 else Real.exp (-|(k : ℝ) - K|)) ≤ 2 := by
  have hsplit : ∀ k ∈ Icc lo N, (if k = K then 0 else Real.exp (-|(k : ℝ) - K|)) ≤
      (if k < K then Real.exp (-((K : ℝ) - k)) else 0) +
        (if K < k then Real.exp (-((k : ℝ) - K)) else 0) := by
    intro k _
    rcases lt_trichotomy k K with h | h | h
    · have h' : (k : ℝ) < K := by exact_mod_cast h
      rw [if_neg h.ne, if_pos h, if_neg (by omega), abs_of_neg (by linarith)]
      simp
    · simp [h]
    · have h' : (K : ℝ) < k := by exact_mod_cast h
      rw [if_neg h.ne', if_neg (by omega), if_pos h, abs_of_pos (by linarith)]
      simp
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : ∑ k ∈ (Icc lo N).filter (· < K), Real.exp (-((K : ℝ) - k)) ≤ 1 := by
    calc _ ≤ ∑ k ∈ range K, Real.exp (-((K : ℝ) - k)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by simpa using (Finset.mem_filter.1 hk).2)
            (fun _ _ _ => (Real.exp_pos _).le)
      _ = ∑ m ∈ range K, Real.exp (-((m : ℝ) + 1)) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := Finset.mem_range.1 hm
          congr 1
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
      _ ≤ 1 := s087_geom K
  have h2 : ∑ k ∈ (Icc lo N).filter (K < ·), Real.exp (-((k : ℝ) - K)) ≤ 1 := by
    calc _ ≤ ∑ k ∈ Ico (K + 1) (N + 1), Real.exp (-((k : ℝ) - K)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => by
              obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
              simp only [Finset.mem_Icc] at hk1
              simp only [Finset.mem_Ico]; omega)
            (fun _ _ _ => (Real.exp_pos _).le)
      _ = ∑ m ∈ range (N + 1 - (K + 1)), Real.exp (-((m : ℝ) + 1)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1; push_cast; ring
      _ ≤ 1 := s087_geom _
  linarith

/-- `g ≤ e^{-Kφ(x) + B|a|}` with `B = ln E + 2ωA`, if `μ ≤ E`. -/
lemma s087_g_le {K ω A μ ρ a E : ℝ} (hμ0 : 0 < μ) (hμE : μ ≤ E) :
    s087g K ω A μ ρ a ≤
      Real.exp (-K * s087phi (ρ * μ * Real.exp (-ω * a)) + (Real.log E + 2 * ω * A) * |a|) := by
  unfold s087g
  rw [Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_right (Real.log_le_log hμ0 hμE) (abs_nonneg a)
  nlinarith

/-- Far from `K`: if `c|a| ≤ φ(x)` and `B + 1 ≤ cK`, the term is at most `e^{-|a|}`. -/
lemma s087_far {K ω A μ ρ a E c : ℝ} (hK : 0 ≤ K) (hμ0 : 0 < μ) (hμE : μ ≤ E)
    (hphi : c * |a| ≤ s087phi (ρ * μ * Real.exp (-ω * a)))
    (hKbig : Real.log E + 2 * ω * A + 1 ≤ c * K) :
    s087g K ω A μ ρ a ≤ Real.exp (-|a|) := by
  refine (s087_g_le hμ0 hμE).trans (Real.exp_le_exp.2 ?_)
  have h1 : (Real.log E + 2 * ω * A + 1) * |a| ≤ c * K * |a| :=
    mul_le_mul_of_nonneg_right hKbig (abs_nonneg a)
  have h2 : c * K * |a| ≤ K * s087phi (ρ * μ * Real.exp (-ω * a)) := by
    rw [mul_comm c, mul_assoc]; exact mul_le_mul_of_nonneg_left hphi hK
  nlinarith

/-- Below: for `a ≤ -s - 1`, `φ(ρμe^{-ωa}) ≥ ω²|a|/(2(s+1)) ≥ c|a|`. -/
lemma s087_phi_low {ω ρ μ a c : ℝ} (s : ℕ) (hω : 0 < ω) (hρ0 : Real.exp (-ω * s) ≤ ρ)
    (hμ1 : 1 ≤ μ) (ha : a + s + 1 ≤ 0) (hc : c ≤ ω ^ 2 / (2 * (s + 1))) :
    c * |a| ≤ s087phi (ρ * μ * Real.exp (-ω * a)) := by
  have haneg : a < 0 := by have : (0 : ℝ) ≤ s := by positivity
                           linarith
  rw [abs_of_neg haneg]
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hρ : 0 ≤ ρ := le_trans (Real.exp_pos _).le hρ0
  have hy1 : ω ≤ ω * (-a - s) := by nlinarith
  have hy0 : 0 ≤ ω * (-a - s) := by linarith
  have hxy : Real.exp (ω * (-a - s)) ≤ ρ * μ * Real.exp (-ω * a) := by
    calc Real.exp (ω * (-a - s)) = Real.exp (-ω * s) * 1 * Real.exp (-ω * a) := by
          rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ ρ * μ * Real.exp (-ω * a) := by gcongr
  have h1 := s087phi_mono (Real.one_le_exp hy0) hxy
  have h2 : (ω * (-a - s)) ^ 2 / 2 ≤ s087phi (Real.exp (ω * (-a - s))) := by
    unfold s087phi; rw [Real.log_exp]
    have := Real.quadratic_le_exp_of_nonneg hy0; linarith
  have hca : c * -a ≤ ω ^ 2 / (2 * (s + 1)) * -a :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have hdiv : ω ^ 2 / (2 * (s + 1)) * -a ≤ ω ^ 2 * (-a - s) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ -a - s - 1), sq_nonneg ω]
  have hsq : ω ^ 2 * (-a - s) / 2 ≤ (ω * (-a - s)) ^ 2 / 2 := by
    rw [mul_pow]
    have : (-a - s) ≤ (-a - s) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg ω)
    linarith
  linarith

/-- Above: for `a ≥ 2 + 4/ω`, `φ(ρμe^{-ωa}) ≥ ωa/2 ≥ c|a|`. -/
lemma s087_phi_high {ω ρ μ a c : ℝ} (hω : 0 < ω) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hμ0 : 0 < μ)
    (hμ2 : μ ≤ 2 * Real.exp ω) (ha : 2 + 4 / ω ≤ a) (hc : c ≤ ω / 2) :
    c * |a| ≤ s087phi (ρ * μ * Real.exp (-ω * a)) := by
  have hapos : 0 < a := by linarith [show (0 : ℝ) < 4 / ω by positivity]
  rw [abs_of_pos hapos]
  have hx0 : 0 < ρ * μ * Real.exp (-ω * a) := by positivity
  have hxle : ρ * μ * Real.exp (-ω * a) ≤ 2 * Real.exp ω * Real.exp (-ω * a) := by
    have : ρ * μ ≤ 2 * Real.exp ω := by nlinarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hlogx : Real.log (ρ * μ * Real.exp (-ω * a)) ≤ Real.log 2 + ω - ω * a := by
    have h1 := Real.log_le_log hx0 hxle
    have h2 : Real.log (2 * Real.exp ω * Real.exp (-ω * a)) = Real.log 2 + ω - ω * a := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      ring
    linarith
  have hωa : 2 * ω + 4 ≤ ω * a := by
    have := mul_le_mul_of_nonneg_left ha hω.le
    rw [mul_add, mul_div_cancel₀ _ hω.ne'] at this; linarith
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have : c * a ≤ ω / 2 * a := mul_le_mul_of_nonneg_right hc hapos.le
  unfold s087phi
  nlinarith [hx0]

/-- Near `K`: for `|a| ≤ a_1`, the term is at most `E^{a_1} L^{2 c_0 a_1}`. -/
lemma s087_mid {K ω A μ ρ a E c0 L : ℝ} (a1 : ℕ) (hK : 0 ≤ K) (hμ0 : 0 < μ) (hμE : μ ≤ E)
    (hE1 : 1 ≤ E) (hω : 0 ≤ ω) (hA : 0 ≤ A) (hx0 : 0 < ρ * μ * Real.exp (-ω * a))
    (habs : |a| ≤ a1) (hL : 1 ≤ L) (hAL : ω * A ≤ c0 * Real.log L) :
    s087g K ω A μ ρ a ≤ E ^ a1 * L ^ (2 * c0 * (a1 : ℝ)) := by
  have hB0 : 0 ≤ Real.log E + 2 * ω * A := by
    have := Real.log_nonneg hE1; positivity
  refine (s087_g_le hμ0 hμE).trans ?_
  have h1 : Real.exp (-K * s087phi (ρ * μ * Real.exp (-ω * a)) +
      (Real.log E + 2 * ω * A) * |a|) ≤ Real.exp ((Real.log E + 2 * ω * A) * a1) := by
    rw [Real.exp_le_exp]
    have := s087phi_nonneg hx0
    nlinarith [mul_le_mul_of_nonneg_left habs hB0, mul_nonneg hK this]
  have h2 : Real.exp ((Real.log E + 2 * ω * A) * a1) =
      Real.exp (a1 * Real.log E) * Real.exp (2 * ω * A * a1) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2, Real.exp_natCast_mul, Real.exp_log (by linarith)] at h1
  rw [Real.rpow_def_of_pos (by linarith)]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have : (0 : ℝ) ≤ a1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hAL this]

/-- **The sum over one index** of Lemma 87: with `a_0 = ⌈2 + 4/ω⌉`, `a_1 = a_0 + s`,
`ρ ∈ [e^{-ωs}, 1]`, `μ ∈ [1, 2e^ω]` and `cK ≥ ln(2e^ω) + 2ωA + 1` for
`c = min(ω²/(2(s+1)), ω/2)`, `∑_{k ∈ [K - A, N]} g(k - K) ≤ (a_1 (2e^ω)^{a_1} + 2) L^{2 c_0 a_1}`
whenever `ωA ≤ c_0 ln L`. (`2e^ω = 2/q`.) -/
lemma s087_single_sum {K A : ℕ} {ω μ ρ c0 L : ℝ} (s : ℕ) (hω : 0 < ω) (hK : 1 ≤ K)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2 * Real.exp ω) (hρ0 : Real.exp (-ω * s) ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c0) (hAL : ω * A ≤ c0 * Real.log L)
    (hKbig : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤
      min (ω ^ 2 / (2 * (s + 1))) (ω / 2) * K) (N : ℕ) :
    ∑ k ∈ Icc (K - A) N, s087g K ω A μ ρ ((k : ℝ) - K) ≤
      (((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (⌈2 + 4 / ω⌉₊ + s) + 2) *
        L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ)) := by
  have hE1 : 1 ≤ 2 * Real.exp ω := by have := Real.add_one_le_exp ω; linarith
  have ha0ge : 2 + 4 / ω ≤ ((⌈2 + 4 / ω⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hμ0 : 0 < μ := by linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le (Real.exp_pos _) hρ0
  have hLpow : 1 ≤ L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ)) :=
    Real.one_le_rpow hL (by positivity)
  generalize ⌈2 + 4 / ω⌉₊ = a0 at ha0ge hLpow ⊢
  have hterm : ∀ k : ℕ, s087g K ω A μ ρ ((k : ℝ) - K) ≤
      (if (-(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0) then
        (2 * Real.exp ω) ^ (a0 + s) * L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ)) else 0) +
        (if k = K then 0 else Real.exp (-|(k : ℝ) - K|)) := by
    intro k
    have hx0 : 0 < ρ * μ * Real.exp (-ω * ((k : ℝ) - K)) := by positivity
    by_cases hmid : -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0
    · rw [if_pos hmid]
      have hlast : 0 ≤ (if k = K then 0 else Real.exp (-|(k : ℝ) - K|)) := by
        split_ifs <;> positivity
      have habs : |(k : ℝ) - K| ≤ ((a0 + s : ℕ) : ℝ) := by
        rw [abs_le]; push_cast; constructor <;> linarith [hmid.1, hmid.2]
      have := s087_mid (K := K) (A := A) (a0 + s) (by positivity) hμ0 hμ2 hE1 hω.le
        (by positivity) hx0
        habs hL hAL
      linarith
    · rw [if_neg hmid]
      have hne : k ≠ K := by
        intro h; apply hmid; rw [h]; constructor
        · simp
        · have : (0 : ℝ) < a0 := by linarith [show (0 : ℝ) < 4 / ω by positivity]
          simpa using this
      rw [if_neg hne, zero_add]
      refine s087_far (by positivity) hμ0 hμ2 ?_ hKbig
      rcases not_and_or.1 hmid with hlow | hhigh
      · push Not at hlow
        have hlow' : (k : ℝ) - K + s + 1 ≤ 0 := by
          have : (k + s : ℝ) < K := by linarith
          have : k + s < K := by exact_mod_cast this
          have : (k : ℝ) + s + 1 ≤ K := by exact_mod_cast (show k + s + 1 ≤ K by omega)
          linarith
        exact s087_phi_low s hω hρ0 hμ1 hlow' (min_le_left _ _)
      · push Not at hhigh
        exact s087_phi_high hω hρpos hρ1 hμ0 hμ2 (ha0ge.trans hhigh) (min_le_right _ _)
  have hcard : ((Icc (K - A) N).filter
      (fun k : ℕ => -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0)).card ≤ a0 + s := by
    have hsub : (Icc (K - A) N).filter
        (fun k : ℕ => -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0) ⊆ Ico (K - s) (K + a0) := by
      intro k hk
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
      have h1' : K ≤ k + s := by
        have : (K : ℝ) ≤ k + s := by linarith
        exact_mod_cast this
      have h2' : k < K + a0 := by
        have : (k : ℝ) < K + a0 := by linarith
        exact_mod_cast this
      simp only [Finset.mem_Ico]; omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Icc (K - A) N) => hterm k
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have h2 := s087_two_sided K (K - A) N
  have hc : (((Icc (K - A) N).filter
      (fun k : ℕ => -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0)).card : ℝ) ≤ ((a0 + s : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hP0 : 0 ≤ (2 * Real.exp ω) ^ (a0 + s) * L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ)) := by positivity
  have := mul_le_mul_of_nonneg_right hc hP0
  set P := (2 * Real.exp ω) ^ (a0 + s) * L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ))
  set Lp := L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ))
  have hfin : ((a0 + s : ℕ) : ℝ) * P + 2 ≤
      (((a0 + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (a0 + s) + 2) * Lp := by
    simp only [P, Lp]; nlinarith
  linarith

/-! ## The quantities `L`, `K`, `μ` for large `n` -/

/-- `L = log_{1/q} n`. -/
noncomputable def s087L (q : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log (1 / q)

/-- `K = ⌊L - log_{1/q} L⌋`. -/
noncomputable def s087K (q : ℝ) (n : ℕ) : ℕ :=
  ⌊s087L q n - Real.logb (1 / q) (s087L q n)⌋₊

/-- `log x ≤ ε x` for large `x`. -/
lemma s087_log_le_eps {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * x := by
  have h := Real.isLittleO_log_id_atTop.bound hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg h0, id, Real.norm_of_nonneg (by linarith)] at hx
  exact hx

lemma s087_L_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (s087L q) atTop atTop := by
  have hω : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  unfold s087L
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hω

/-- The facts about `L`, `K` and `μ = n q^K / K` that the proof of Lemma 87 needs, for all
large `n`. Here `ω = ln(1/q)` and `q^K = e^{-ωK}`. -/
lemma s087_eventually {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c0 : ℝ} (hc0 : 0 ≤ c0) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ s087L q n ∧ 1 ≤ s087K q n ∧ s087L q n / 2 ≤ s087K q n ∧
      (s087K q n : ℝ) ≤ s087L q n ∧
      1 ≤ n * Real.exp (-Real.log (1 / q) * s087K q n) / s087K q n ∧
      n * Real.exp (-Real.log (1 / q) * s087K q n) / s087K q n ≤ 2 * Real.exp (Real.log (1 / q)) ∧
      Real.log (2 * Real.exp (Real.log (1 / q))) + 2 * c0 * Real.log (s087L q n) + 1 ≤
        min (Real.log (1 / q) ^ 2 / (2 * (s + 1))) (Real.log (1 / q) / 2) * s087K q n ∧
      c0 * Real.log (s087L q n) / Real.log (1 / q) + 1 ≤ s087K q n := by
  set ω := Real.log (1 / q) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  set c := min (ω ^ 2 / (2 * (s + 1))) (ω / 2) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  set D := Real.log (2 * Real.exp ω) with hD
  -- the facts for the real number `x = L`
  have hreal : ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ Real.log x / ω ≤ x / 4 ∧
      D + 2 * c0 * Real.log x + 1 ≤ c * (x / 2) ∧ c0 * Real.log x / ω + 1 ≤ x / 2 := by
    have e1 := s087_log_le_eps (ε := ω / 4) (by positivity)
    have e2 := s087_log_le_eps (ε := c / (8 * (c0 + 1))) (by positivity)
    have e3 := s087_log_le_eps (ε := ω / (8 * (c0 + 1))) (by positivity)
    filter_upwards [e1, e2, e3, eventually_ge_atTop (4 : ℝ),
      eventually_ge_atTop (4 * (D + 1) / c), eventually_ge_atTop (8 : ℝ)]
      with x h1 h2 h3 h4 h5 h6
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    refine ⟨h4, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hω]; nlinarith
    · have : 2 * c0 * Real.log x ≤ c * x / 4 := by
        have hc1 : 0 < c0 + 1 := by linarith
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * (c0 + 1))
        have h' : 2 * (c0 + 1) * (c / (8 * (c0 + 1)) * x) = c * x / 4 := by
          field_simp; ring
        nlinarith
      have : D + 1 ≤ c * x / 4 := by
        rw [div_le_iff₀ hcpos] at h5; linarith
      linarith
    · have hc1 : 0 < c0 + 1 := by linarith
      have : c0 * Real.log x / ω ≤ x / 8 := by
        rw [div_le_iff₀ hω]
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ c0 + 1)
        have h' : (c0 + 1) * (ω / (8 * (c0 + 1)) * x) = x / 8 * ω := by
          field_simp
        nlinarith
      linarith
  filter_upwards [(s087_L_tendsto hq0 hq1).eventually hreal, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨h4, hlogL, hbig, hA⟩ := hn
  set x := s087L q n with hx
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnx : (n : ℝ) = Real.exp (ω * x) := by
    rw [hx, s087L, ← hωdef, mul_div_cancel₀ _ hω.ne', Real.exp_log hnpos]
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogω : 0 ≤ Real.log x / ω := div_nonneg hlogx0 hω.le
  have hlogb : Real.logb (1 / q) x = Real.log x / ω := rfl
  have hKdef : s087K q n = ⌊x - Real.log x / ω⌋₊ := by rw [s087K, ← hx, hlogb]
  have harg : 0 ≤ x - Real.log x / ω := by linarith
  have hKle : (s087K q n : ℝ) ≤ x - Real.log x / ω := by rw [hKdef]; exact Nat.floor_le harg
  have hKgt : x - Real.log x / ω < s087K q n + 1 := by rw [hKdef]; exact Nat.lt_floor_add_one _
  have hKhalf : x / 2 ≤ s087K q n := by linarith
  have hK1 : (1 : ℝ) ≤ s087K q n := by linarith
  have hKpos : (0 : ℝ) < s087K q n := by linarith
  have hexp : (n : ℝ) * Real.exp (-ω * s087K q n) = Real.exp (ω * (x - s087K q n)) := by
    rw [hnx, ← Real.exp_add]; ring_nf
  have hlow : x ≤ Real.exp (ω * (x - s087K q n)) := by
    calc x = Real.exp (Real.log x) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (by
          have : Real.log x / ω ≤ x - s087K q n := by linarith
          rw [div_le_iff₀ hω] at this; linarith)
  have hhigh : Real.exp (ω * (x - s087K q n)) ≤ x * Real.exp ω := by
    calc Real.exp (ω * (x - s087K q n)) ≤ Real.exp (Real.log x + ω) := Real.exp_le_exp.2 (by
          have : x - s087K q n ≤ Real.log x / ω + 1 := by linarith
          have := mul_le_mul_of_nonneg_left this hω.le
          rw [mul_add, mul_div_cancel₀ _ hω.ne'] at this; linarith)
      _ = x * Real.exp ω := by rw [Real.exp_add, Real.exp_log (by linarith)]
  refine ⟨by linarith, by exact_mod_cast hK1, hKhalf, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [hexp, le_div_iff₀ hKpos]; linarith
  · rw [hexp, div_le_iff₀ hKpos]
    have := mul_le_mul_of_nonneg_right hKhalf (by positivity : (0 : ℝ) ≤ 2 * Real.exp ω)
    nlinarith [Real.exp_pos ω]
  · have := mul_le_mul_of_nonneg_left hKhalf hcpos.le
    linarith
  · linarith

/-! ## Lemma 87 -/

/-- **S87 (Lemma 87)**, for a permutation `σ` of a finite index type (a cycle in the book).
Let `0 < q < 1`, `c_0 > 0`, `s ≥ 0`, `a_1 = ⌈2 + 4/ω⌉ + s` (`ω = ln(1/q)`). For all large `n`,
every `A ∈ ℕ` with `A ≤ c_0 log_{1/q} L`, all weights `ρ_i ∈ [q^s, 1]` and every `N`:
`∑_{k_i ∈ [K-A, N]} ∏_i n^{k_i}/k_i! e^{-ρ_i n q^{k_i}} · q^{∑_i k_i k_{σ i}}
  ≤ ((a_1 (2/q)^{a_1} + 2) L^{2 c_0 a_1})^{|ι|} ∏_i ρ_i^{-K}`. -/
theorem S087 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c0 : ℝ} (hc0 : 0 < c0) (s : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ A : ℕ, (A : ℝ) ≤ c0 * Real.logb (1 / q) (s087L q n) →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (ρ : ι → ℝ),
        (∀ i, q ^ s ≤ ρ i ∧ ρ i ≤ 1) → ∀ N : ℕ,
          ∑ k ∈ Fintype.piFinset (fun _ : ι => Icc (s087K q n - A) N),
              (∏ i, ((n : ℝ) ^ (k i) / (k i) ! * Real.exp (-(ρ i * n * q ^ (k i))))) *
                q ^ (∑ i, k i * k (σ i)) ≤
            ((((⌈2 + 4 / Real.log (1 / q)⌉₊ + s : ℕ) : ℝ) *
                (2 / q) ^ (⌈2 + 4 / Real.log (1 / q)⌉₊ + s) + 2) *
              s087L q n ^ (2 * c0 * ((⌈2 + 4 / Real.log (1 / q)⌉₊ + s : ℕ) : ℝ))) ^
                Fintype.card ι * ∏ i, (1 / ρ i) ^ s087K q n := by
  set ω := Real.log (1 / q) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have hq : q = Real.exp (-ω) := by
    rw [hωdef, one_div, Real.log_inv, neg_neg, Real.exp_log hq0]
  have h2q : 2 / q = 2 * Real.exp ω := by
    rw [hq, Real.exp_neg, div_inv_eq_mul]
  have hqpow : ∀ m : ℕ, q ^ m = Real.exp (-ω * m) := by
    intro m; rw [hq, ← Real.exp_natCast_mul]; ring_nf
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (s087_eventually hq0 hq1 hc0.le s)
  refine ⟨max n0 1, fun n hn A hA ι _ _ σ ρ hρ N => ?_⟩
  obtain ⟨hL1, hK1, hKhalf, hKL, hμ1, hμ2, hbig, hKA⟩ := hn0 n (le_of_max_le_left hn)
  set K := s087K q n with hK
  set L := s087L q n with hL
  set μ := (n : ℝ) * Real.exp (-ω * K) / K with hμ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn)
  have hlogb : Real.logb (1 / q) L = Real.log L / ω := rfl
  have hAL : ω * A ≤ c0 * Real.log L := by
    rw [hlogb] at hA
    have h1 := mul_le_mul_of_nonneg_left hA hω.le
    have h2 : ω * (c0 * (Real.log L / ω)) = c0 * Real.log L := by field_simp
    linarith
  have hAK : (A : ℝ) + 1 ≤ K := by
    have : (A : ℝ) ≤ c0 * Real.log L / ω := by
      rw [hlogb] at hA; rw [mul_div_assoc]; exact hA
    linarith
  have hAK' : A + 1 ≤ K := by exact_mod_cast hAK
  have hbig' : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤
      min (ω ^ 2 / (2 * (s + 1))) (ω / 2) * K := by linarith
  have hρs : ∀ i, Real.exp (-ω * s) ≤ ρ i := fun i => by rw [← hqpow]; exact (hρ i).1
  have hρpos : ∀ i, 0 < ρ i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hρs i)
  -- pointwise
  have hpt : ∀ k ∈ Fintype.piFinset (fun _ : ι => Icc (K - A) N),
      (∏ i, ((n : ℝ) ^ (k i) / (k i) ! * Real.exp (-(ρ i * n * q ^ (k i))))) *
        q ^ (∑ i, k i * k (σ i)) ≤
      ∏ i, (Real.exp (K * Real.log (1 / ρ i)) * s087g K ω A μ (ρ i) ((k i : ℝ) - K)) := by
    intro k hk
    have hk' : ∀ i ∈ (univ : Finset ι), (K : ℝ) - A ≤ k i := by
      intro i _
      have := (Fintype.mem_piFinset.1 hk i)
      have h1 : K - A ≤ k i := (Finset.mem_Icc.1 this).1
      have h2 : ((K - A : ℕ) : ℝ) = (K : ℝ) - A := by rw [Nat.cast_sub (by omega)]
      rw [← h2]; exact_mod_cast h1
    have := s087_pointwise univ σ (fun x _ => Finset.mem_univ _) (n := n) (K := K)
      (by exact_mod_cast hK1) (ω := ω) (A := A) hω.le (by positivity) hnpos hμ hμ1 ρ
      (fun x _ => hρpos x) k hk'
    convert this using 2
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hqpow]
    · rw [hqpow]; push_cast; ring_nf
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.prod_univ_sum (fun _ : ι => Icc (K - A) N)
    (fun i k => Real.exp (K * Real.log (1 / ρ i)) * s087g K ω A μ (ρ i) ((k : ℝ) - K))]
  rw [Fintype.card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => by unfold s087g; positivity)
    fun i _ => ?_
  rw [← Finset.mul_sum, Real.exp_natCast_mul, Real.exp_log (by have := hρpos i; positivity),
    mul_comm _ ((1 / ρ i) ^ K), h2q]
  refine mul_le_mul_of_nonneg_left ?_ (by have := hρpos i; positivity)
  exact s087_single_sum s hω (by exact_mod_cast hK1) hμ1 hμ2 (hρs i) (hρ i).2 hL1 hc0.le hAL
    hbig' N

/-- **S87**, the book's form: a cycle `k_1, …, k_r` (`k_{r+1} = k_1`), i.e. `σ = finRotate r`. -/
theorem S087_cycle {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c0 : ℝ} (hc0 : 0 < c0) (s : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ A : ℕ, (A : ℝ) ≤ c0 * Real.logb (1 / q) (s087L q n) →
      ∀ (r : ℕ) (ρ : Fin r → ℝ), (∀ i, q ^ s ≤ ρ i ∧ ρ i ≤ 1) → ∀ N : ℕ,
          ∑ k ∈ Fintype.piFinset (fun _ : Fin r => Icc (s087K q n - A) N),
              (∏ i, ((n : ℝ) ^ (k i) / (k i) ! * Real.exp (-(ρ i * n * q ^ (k i))))) *
                q ^ (∑ i, k i * k (finRotate r i)) ≤
            ((((⌈2 + 4 / Real.log (1 / q)⌉₊ + s : ℕ) : ℝ) *
                (2 / q) ^ (⌈2 + 4 / Real.log (1 / q)⌉₊ + s) + 2) *
              s087L q n ^ (2 * c0 * ((⌈2 + 4 / Real.log (1 / q)⌉₊ + s : ℕ) : ℝ))) ^ r *
                ∏ i, (1 / ρ i) ^ s087K q n := by
  obtain ⟨n0, h⟩ := S087 hq0 hq1 hc0 s
  refine ⟨n0, fun n hn A hA r ρ hρ N => ?_⟩
  simpa using h n hn A hA (finRotate r) ρ hρ N

end Modal.Random
