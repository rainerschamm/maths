import Maths.Random.KernelSum

/-!
# Lemma S24 (monograph Lemma `lem:inner-sum`): the inner sum of the nested-kernel count

Pure analysis. Fix `0 < q < 1`, put `φ(r) = r - 1 - log r`, `δ = min(φ(q), φ(1/q))`,
`C₁ = 2 + 1/(e^δ - 1)`, `π(k; u) = u^k e^{-u}/k!` (`poissonWeight`) and, for `k ≥ 1`, `u > 0`,

  `a_w(k,u) = (u q^w)^w e^{-k q^w} / w!`,   `D(k,u) = π(k;u) ∑_{w ≥ 1} a_w(k,u)`.

**Lemma 24** (`S024`). There is `k_*` (depending only on `q`) such that for all `k ≥ k_*` and
`u > 0`, with `ρ = u/k`: (a) `ρ ≤ q → D ≤ C₁ e^{-δk}`; (b) `q < ρ < 1/q → D ≤ (2C₁+1)/√(2πk)`;
(c) `ρ ≥ 1/q → D ≤ e^{-δk/2}`.

Fully verified, constants as in the book. The proof follows the book with two simplifications
that only change the (existential) `k_*`:

* the lower bounds for `φ` come from `log r ≤ 2(√r - 1)`, i.e. `φ(r) ≥ (√r - 1)²`; this gives
  `φ(ρ) ≥ (q/4)(ρ-1)²` on `[1, 1/q]` (the book: `q/2`) and `φ(ρ) ≥ (1-√q)² ρ` for `ρ ≥ 1/q`
  (in place of the book's infimum `c'`);
* in (c) the sum is bounded by `(ℓ+1) e^{(ln u)²/(4λ)} + q/(1-q)` with `λ = ln(1/q)`,
  `ℓ = ln u / λ`, which is the book's `B(u)` up to `1/p ≥ q/(1-q)`.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-- `φ(r) = r - 1 - log r`. -/
noncomputable def s024Phi (r : ℝ) : ℝ := r - 1 - Real.log r

/-- `δ = min(φ(q), φ(1/q))`. -/
noncomputable def s024Delta (q : ℝ) : ℝ := min (s024Phi q) (s024Phi (1 / q))

/-- `C₁ = 2 + 1/(e^δ - 1)`. -/
noncomputable def s024C1 (q : ℝ) : ℝ := 2 + 1 / (Real.exp (s024Delta q) - 1)

/-- `a_w(k,u) = (u q^w)^w e^{-k q^w} / w!`. -/
noncomputable def s024A (q : ℝ) (k : ℕ) (u : ℝ) (w : ℕ) : ℝ :=
  (u * q ^ w) ^ w * Real.exp (-((k : ℝ) * q ^ w)) / (w ! : ℝ)

/-- `D(k,u) = π(k;u) ∑_{w ≥ 1} a_w(k,u)`. -/
noncomputable def s024D (q : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  poissonWeight k u * ∑' w : ℕ, s024A q k u (w + 1)

/-! ## The function `φ` -/

lemma s024_phi_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ s024Phi r := by
  unfold s024Phi; linarith [Real.log_le_sub_one_of_pos hr]

/-- `φ(r) ≥ (√r - 1)²`, from `log r = 2 log √r ≤ 2(√r - 1)`. -/
lemma s024_phi_ge_sqrt {r : ℝ} (hr : 0 < r) : (√r - 1) ^ 2 ≤ s024Phi r := by
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have hlog : Real.log r = 2 * Real.log √r := by
    rw [← Real.log_rpow hs]; norm_num [Real.sq_sqrt hr.le]
  have h1 := Real.log_le_sub_one_of_pos hs
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  unfold s024Phi; nlinarith

lemma s024_phi_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    s024Phi b ≤ s024Phi a := by
  have hb0 : 0 < b := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (show 0 < a / b by positivity)
  rw [Real.log_div ha.ne' hb0.ne'] at h
  have : b - a ≤ (b - a) / b := by
    rw [le_div_iff₀ hb0]; nlinarith
  have h2 : a / b - 1 = -((b - a) / b) := by field_simp; ring
  unfold s024Phi; linarith

lemma s024_phi_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : s024Phi a ≤ s024Phi b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
  rw [Real.log_div hb0.ne' ha0.ne'] at h
  have : b / a - 1 ≤ b - a := by
    rw [div_sub_one ha0.ne', div_le_iff₀ ha0]; nlinarith
  unfold s024Phi; linarith

lemma s024_phi_pos {r : ℝ} (hr : 0 < r) (h1 : r ≠ 1) : 0 < s024Phi r := by
  unfold s024Phi; linarith [Real.log_lt_sub_one_of_pos hr h1]

section Q

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma s024_delta_pos : 0 < s024Delta q := by
  have h1 : 0 < s024Phi q := s024_phi_pos hq0 hq1.ne
  have h2 : 0 < s024Phi (1 / q) :=
    s024_phi_pos (by positivity) (by rw [ne_eq, div_eq_one_iff_eq hq0.ne']; exact hq1.ne')
  exact lt_min h1 h2

lemma s024_one_lt_inv : 1 < 1 / q := by rw [lt_div_iff₀ hq0]; linarith

/-- Outside `(q, 1/q)`, `φ ≥ δ`. -/
lemma s024_phi_ge_delta {r : ℝ} (hr : 0 < r) (h : r ≤ q ∨ 1 / q ≤ r) :
    s024Delta q ≤ s024Phi r := by
  rcases h with h | h
  · exact (min_le_left _ _).trans (s024_phi_anti hr h hq1.le)
  · exact (min_le_right _ _).trans (s024_phi_mono (s024_one_lt_inv hq0 hq1).le h)

lemma s024_C1_pos : 0 < s024C1 q := by
  have := Real.one_lt_exp_iff.2 (s024_delta_pos hq0 hq1)
  unfold s024C1; have : 0 < 1 / (Real.exp (s024Delta q) - 1) := by
    apply div_pos one_pos; linarith
  linarith

end Q

/-! ## The Poisson bound (Stirling) -/

/-- `k! ≥ √(2πk) (k/e)^k`. -/
lemma s024_factorial_ge {k : ℕ} (hk : 1 ≤ k) :
    √(2 * π * k) * ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  have hs := Stirling.sqrt_pi_le_stirlingSeq (show k ≠ 0 by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Stirling.stirlingSeq, le_div_iff₀ (by positivity)] at hs
  have : √(2 * π * k) = √π * √(2 * k) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; ring_nf
  rw [this, mul_assoc]; exact hs

/-- `π(k; r k) ≤ e^{-k φ(r)} / √(2πk)`. -/
lemma s024_poisson_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    poissonWeight k (r * k) ≤ Real.exp (-(k * s024Phi r)) / √(2 * π * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf := s024_factorial_ge hk
  have hsq : 0 < √(2 * π * k) := Real.sqrt_pos.2 (by positivity)
  have hkk : 0 < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  unfold poissonWeight
  rw [div_le_div_iff₀ (by positivity) hsq]
  calc (r * k) ^ k * Real.exp (-(r * k)) * √(2 * π * k)
      = Real.exp (-(k * s024Phi r)) * (√(2 * π * k) * ((k : ℝ) / Real.exp 1) ^ k) := by
        have e1 : (r * k) ^ k = Real.exp (k * Real.log r) * (k : ℝ) ^ k := by
          rw [mul_pow, ← Real.exp_log hr, ← Real.exp_natCast_mul, Real.exp_log hr]
        have e2 : ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k * Real.exp (-k) := by
          rw [div_pow, Real.exp_one_pow, Real.exp_neg, div_eq_mul_inv]
        rw [e1, e2]
        have : Real.exp (k * Real.log r) * Real.exp (-(r * k)) =
            Real.exp (-(k * s024Phi r)) * Real.exp (-k) := by
          rw [← Real.exp_add, ← Real.exp_add]; unfold s024Phi; ring_nf
        calc _ = (Real.exp (k * Real.log r) * Real.exp (-(r * k))) * (k : ℝ) ^ k *
              √(2 * π * k) := by ring
          _ = _ := by rw [this]; ring
    _ ≤ Real.exp (-(k * s024Phi r)) * k ! := by gcongr

lemma s024_poisson_le_exp {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    poissonWeight k (r * k) ≤ Real.exp (-(k * s024Phi r)) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ √(2 * π * k) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.two_le_pi]
  refine (s024_poisson_le hk hr).trans ?_
  exact div_le_self (Real.exp_pos _).le h1

/-! ## At most two terms in the middle -/

lemma s024_card_le_two (s : Finset ℕ) (h : ∀ i ∈ s, ∀ j ∈ s, i < j → j = i + 1) :
    s.card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := s.min' hne
  have hsub : s ⊆ {m, m + 1} := by
    intro j hj
    rcases (s.min'_le j hj).lt_or_eq with hlt | heq
    · simp [h m (s.min'_mem hne) j hj hlt]
    · rw [mem_insert]; left; exact heq.symm
  exact (card_le_card hsub).trans (card_le_two)

/-- A sequence that drops at least by the factor `q` at each step is in `(q, 1/q)` at most at
two consecutive indices, so a sum over any finite set of indices is at most `2B` plus the sum of
the bounds `g` that hold outside `(q, 1/q)`. -/
lemma s024_middle_sum {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B) (s : Finset ℕ)
    (f g r : ℕ → ℝ) (_hr : ∀ i, 0 < r i) (hstep : ∀ i, r (i + 1) ≤ q * r i)
    (hmid : ∀ i ∈ s, q < r i → r i < 1 / q → f i ≤ B)
    (hout : ∀ i ∈ s, (r i ≤ q ∨ 1 / q ≤ r i) → f i ≤ g i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i ≤ 2 * B + ∑ i ∈ s, g i := by
  classical
  have hiter : ∀ i m, r (i + m) ≤ q ^ m * r i := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      calc r (i + (m + 1)) = r (i + m + 1) := by rw [Nat.add_succ]
        _ ≤ q * r (i + m) := hstep _
        _ ≤ q * (q ^ m * r i) := by gcongr
        _ = q ^ (m + 1) * r i := by ring
  set M := s.filter (fun i => q < r i ∧ r i < 1 / q)
  have hM : M.card ≤ 2 := by
    refine s024_card_le_two M fun i hi j hj hij => ?_
    simp only [M, mem_filter] at hi hj
    by_contra hne
    obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 2) := ⟨j - i - 2, by omega⟩
    have h1 := hiter i (m + 2)
    have hq2 : q ^ (m + 2) * r i ≤ q ^ (m + 2) * (1 / q) := by
      gcongr; exact hi.2.2.le
    have hq3 : q ^ (m + 2) * (1 / q) = q ^ (m + 1) := by
      field_simp; ring
    have hq4 : q ^ (m + 1) ≤ q := by
      simpa using pow_le_pow_of_le_one hq0.le hq1.le (show 1 ≤ m + 1 by omega)
    linarith [hj.2.1]
  rw [← sum_filter_add_sum_filter_not s (fun i => q < r i ∧ r i < 1 / q)]
  have h1 : ∑ i ∈ M, f i ≤ 2 * B := by
    calc ∑ i ∈ M, f i ≤ ∑ _i ∈ M, B := by
          refine sum_le_sum fun i hi => ?_
          simp only [M, mem_filter] at hi
          exact hmid i hi.1 hi.2.1 hi.2.2
      _ = M.card * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * B := by gcongr; exact_mod_cast hM
  have h2 : ∑ i ∈ s.filter (fun i => ¬ (q < r i ∧ r i < 1 / q)), f i ≤ ∑ i ∈ s, g i := by
    calc _ ≤ ∑ i ∈ s.filter (fun i => ¬ (q < r i ∧ r i < 1 / q)), g i := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_filter] at hi
          refine hout i hi.1 ?_
          by_contra hc
          push Not at hc
          exact hi.2 ⟨hc.1, hc.2⟩
      _ ≤ ∑ i ∈ s, g i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hg i hi
  exact add_le_add h1 h2

/-- `∑_{i < N} e^{-δ(i+1)} ≤ 1/(e^δ - 1)`. -/
lemma s024_geom_le {δ : ℝ} (hδ : 0 < δ) (s : Finset ℕ) :
    ∑ i ∈ s, Real.exp (-(δ * (i + 1))) ≤ 1 / (Real.exp δ - 1) := by
  set x := Real.exp (-δ) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ i : ℕ, Real.exp (-(δ * (i + 1))) = x * x ^ i := by
    intro i
    rw [hx, ← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
  simp_rw [hterm]
  have hsum : HasSum (fun i : ℕ => x * x ^ i) (x * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0.le hx1).mul_left x
  calc ∑ i ∈ s, x * x ^ i ≤ x * (1 - x)⁻¹ :=
        sum_le_hasSum s (fun i _ => by positivity) hsum
    _ = 1 / (Real.exp δ - 1) := by
        have he : Real.exp δ * x = 1 := by rw [hx, ← Real.exp_add]; simp
        have hed : 0 < Real.exp δ - 1 := by linarith [Real.add_one_lt_exp hδ.ne']
        field_simp
        nlinarith

/-- **The basic sum** (2): `∑_{w ≥ 1} π(w; z q^w) ≤ C₁` (over any finite set of `w = i + 1`). -/
lemma s024_basic_sum {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : 0 < z) (s : Finset ℕ) :
    ∑ i ∈ s, poissonWeight (i + 1) (z * q ^ (i + 1)) ≤ s024C1 q := by
  have hδ := s024_delta_pos hq0 hq1
  set r : ℕ → ℝ := fun i => z * q ^ (i + 1) / (i + 1) with hr
  have hr0 : ∀ i, 0 < r i := fun i => by simp only [hr]; positivity
  have hrw : ∀ i : ℕ, z * q ^ (i + 1) = r i * ((i + 1 : ℕ) : ℝ) := by
    intro i; simp only [hr]; push_cast; field_simp
  have hstep : ∀ i, r (i + 1) ≤ q * r i := by
    intro i; simp only [hr]; push_cast
    rw [div_le_iff₀ (by positivity)]
    have : q * (z * q ^ (i + 1) / (i + 1)) * (i + 1 + 1) =
        z * q ^ (i + 1 + 1) * ((i + 1 + 1) / (i + 1)) := by
      field_simp; ring
    rw [this]
    have h1 : (1 : ℝ) ≤ (i + 1 + 1) / (i + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have : 0 ≤ z * q ^ (i + 1 + 1) := by positivity
    nlinarith
  have h := s024_middle_sum hq0 hq1 zero_le_one s
    (fun i => poissonWeight (i + 1) (z * q ^ (i + 1)))
    (fun i => Real.exp (-(s024Delta q * (i + 1)))) r hr0 hstep
    (fun i _ _ _ => by
      rw [hrw]
      refine (s024_poisson_le_exp (by omega) (hr0 i)).trans ?_
      exact Real.exp_le_one_iff.2 (by
        have := s024_phi_nonneg (hr0 i); push_cast; nlinarith))
    (fun i _ hi => by
      rw [hrw]
      refine (s024_poisson_le_exp (by omega) (hr0 i)).trans ?_
      refine Real.exp_le_exp.2 ?_
      have := s024_phi_ge_delta hq0 hq1 (hr0 i) hi
      push_cast; nlinarith)
    (fun i _ => (Real.exp_pos _).le)
  refine h.trans ?_
  have := s024_geom_le hδ s
  unfold s024C1; linarith

/-! ## The terms `a_w` -/

lemma s024_geom_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (s : Finset ℕ) :
    ∑ i ∈ s, x ^ (i + 1) ≤ x / (1 - x) := by
  have hsum : HasSum (fun i : ℕ => x * x ^ i) (x * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left x
  calc ∑ i ∈ s, x ^ (i + 1) = ∑ i ∈ s, x * x ^ i := sum_congr rfl fun i _ => by ring
    _ ≤ x * (1 - x)⁻¹ := sum_le_hasSum s (fun i _ => by positivity) hsum
    _ = x / (1 - x) := by rw [div_eq_mul_inv]

section A

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma s024_A_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (w : ℕ) : 0 ≤ s024A q k u w := by
  unfold s024A; positivity

lemma s024_A_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (w : ℕ) : s024A q k u w ≤ u ^ w / (w ! : ℝ) := by
  unfold s024A
  have hqw : q ^ w ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have h1 : (u * q ^ w) ^ w ≤ u ^ w := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right hu hqw) w
  have h2 : Real.exp (-((k : ℝ) * q ^ w)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ (k : ℝ) * q ^ w := by positivity
    linarith)
  gcongr
  calc (u * q ^ w) ^ w * Real.exp (-((k : ℝ) * q ^ w)) ≤ u ^ w * 1 := by
        gcongr
    _ = u ^ w := mul_one _

lemma s024_summable (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun w : ℕ => s024A q k u (w + 1)) := by
  have hs : Summable (fun w : ℕ => u ^ (w + 1) / ((w + 1) ! : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial u)
  exact Summable.of_nonneg_of_le (fun w => s024_A_nonneg hq0 hq1 k hu _)
    (fun w => s024_A_le hq0 hq1 k hu _) hs

lemma s024_tsum_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ∑' w : ℕ, s024A q k u (w + 1) :=
  tsum_nonneg fun w => s024_A_nonneg hq0 hq1 k hu _

lemma s024_tsum_le (k : ℕ) {u c : ℝ} (hu : 0 ≤ u)
    (h : ∀ s : Finset ℕ, ∑ i ∈ s, s024A q k u (i + 1) ≤ c) :
    ∑' w : ℕ, s024A q k u (w + 1) ≤ c :=
  Real.tsum_le_of_sum_range_le (fun w => s024_A_nonneg hq0 hq1 k hu _) fun N => h _

/-- The case `u ≤ k`: `∑ a_w ≤ C₁`. -/
lemma s024_sum_small {k : ℕ} {u : ℝ} (hu : 0 < u) (huk : u ≤ k) :
    ∑' w : ℕ, s024A q k u (w + 1) ≤ s024C1 q := by
  refine s024_tsum_le hq0 hq1 k hu.le fun s => ?_
  refine le_trans (sum_le_sum fun i _ => ?_) (s024_basic_sum hq0 hq1 hu s)
  unfold s024A poissonWeight
  gcongr

/-- `w₁ = ⌈2 log k / λ⌉₊ + 1` with `λ = -log q`. -/
noncomputable def s024W1 (q : ℝ) (k : ℕ) : ℕ := ⌈2 * Real.log k / (-Real.log q)⌉₊ + 1

omit hq1 in
lemma s024_q_pow_W1 (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    q ^ s024W1 q k ≤ q / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  set x := 2 * Real.log k / (-Real.log q) with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ k by
    exact_mod_cast hk)]) hl.le
  have h1 : q ^ ⌈x⌉₊ ≤ q ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (Nat.le_ceil x)
  have h2 : q ^ x = 1 / (k : ℝ) ^ 2 := by
    rw [Real.rpow_def_of_pos hq0, hx]
    have hlq : Real.log q ≠ 0 := by linarith
    have : Real.log q * (2 * Real.log k / -Real.log q) = -(2 * Real.log k) := by
      field_simp
    have h2k : 2 * Real.log k = Real.log ((k : ℝ) ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [this, h2k, Real.exp_neg, Real.exp_log (by positivity), one_div]
  unfold s024W1
  rw [pow_succ]
  calc q ^ ⌈x⌉₊ * q ≤ 1 / (k : ℝ) ^ 2 * q := by rw [← h2]; gcongr
    _ = q / (k : ℝ) ^ 2 := by ring

/-- The case `k ≤ u ≤ k/q` (`1 ≤ ρ ≤ 1/q`): `∑ a_w ≤ C₁ ρ^{w₁} + 1`. -/
lemma s024_sum_mid {k : ℕ} (hk : 2 ≤ k) {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 1 / q) :
    ∑' w : ℕ, s024A q k (ρ * k) (w + 1) ≤ s024C1 q * ρ ^ s024W1 q k + 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ0 : 0 < ρ := by linarith
  refine s024_tsum_le hq0 hq1 k (by positivity) fun s => ?_
  set w1 := s024W1 q k
  have hterm : ∀ i : ℕ, s024A q k (ρ * k) (i + 1) ≤
      ρ ^ w1 * poissonWeight (i + 1) (k * q ^ (i + 1)) + (1 / (k : ℝ)) ^ (i + 1) := by
    intro i
    set w := i + 1
    have hpw : 0 ≤ poissonWeight w (k * q ^ w) := poissonWeight_nonneg _ (by positivity)
    by_cases hw : w < w1
    · have heq : s024A q k (ρ * k) w = ρ ^ w * poissonWeight w (k * q ^ w) := by
        unfold s024A poissonWeight; rw [mul_assoc, mul_pow]; ring
      have : ρ ^ w ≤ ρ ^ w1 := pow_le_pow_right₀ hρ1 hw.le
      rw [heq]
      have : 0 ≤ (1 / (k : ℝ)) ^ w := by positivity
      nlinarith
    · push Not at hw
      have hqw : q ^ w ≤ q ^ w1 := pow_le_pow_of_le_one hq0.le hq1.le hw
      have hW := s024_q_pow_W1 hq0 hq1 (show 1 ≤ k by omega)
      have hb : ρ * k * q ^ w ≤ 1 / k := by
        calc ρ * k * q ^ w ≤ (1 / q) * k * (q / (k : ℝ) ^ 2) := by
              gcongr; exact hqw.trans hW
          _ = 1 / k := by field_simp
      have h1 : s024A q k (ρ * k) w ≤ (1 / (k : ℝ)) ^ w := by
        unfold s024A
        have he : Real.exp (-((k : ℝ) * q ^ w)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by have : 0 ≤ (k : ℝ) * q ^ w := by positivity
                                    linarith)
        have hf : (1 : ℝ) ≤ (w ! : ℝ) := by exact_mod_cast Nat.factorial_pos w
        calc (ρ * k * q ^ w) ^ w * Real.exp (-((k : ℝ) * q ^ w)) / (w ! : ℝ)
            ≤ (ρ * k * q ^ w) ^ w * 1 / 1 := by gcongr
          _ ≤ (1 / (k : ℝ)) ^ w := by
              rw [mul_one, div_one]; exact pow_le_pow_left₀ (by positivity) hb w
      have : 0 ≤ ρ ^ w1 * poissonWeight w (k * q ^ w) := by positivity
      linarith
  calc ∑ i ∈ s, s024A q k (ρ * k) (i + 1)
      ≤ ∑ i ∈ s, (ρ ^ w1 * poissonWeight (i + 1) (k * q ^ (i + 1)) +
          (1 / (k : ℝ)) ^ (i + 1)) := sum_le_sum fun i _ => hterm i
    _ = ρ ^ w1 * ∑ i ∈ s, poissonWeight (i + 1) (k * q ^ (i + 1)) +
          ∑ i ∈ s, (1 / (k : ℝ)) ^ (i + 1) := by rw [sum_add_distrib, mul_sum]
    _ ≤ ρ ^ w1 * s024C1 q + (1 / (k : ℝ)) / (1 - 1 / k) := by
        gcongr
        · exact s024_basic_sum hq0 hq1 hk0 s
        · exact s024_geom_le' (by positivity) (by rw [div_lt_one hk0]; linarith) s
    _ ≤ s024C1 q * ρ ^ w1 + 1 := by
        have : (1 / (k : ℝ)) / (1 - 1 / k) ≤ 1 := by
          rw [div_le_one (by rw [sub_pos, div_lt_one hk0]; linarith)]
          rw [le_sub_iff_add_le, ← add_div, div_le_one hk0]; linarith
        linarith [mul_comm (ρ ^ w1) (s024C1 q)]

/-- The case `u ≥ 1` (used for `ρ ≥ 1/q`): with `t = log u`, `λ = -log q`,
`∑ a_w ≤ (t/λ + 1) e^{t²/(4λ)} + q/(1-q)`. -/
lemma s024_sum_large (k : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∑' w : ℕ, s024A q k u (w + 1) ≤
      (Real.log u / (-Real.log q) + 1) * Real.exp (Real.log u ^ 2 / (4 * (-Real.log q))) +
        q / (1 - q) := by
  have hu0 : 0 < u := by linarith
  set t := Real.log u with ht
  set l := -Real.log q with hl
  have hl0 : 0 < l := by linarith [Real.log_neg hq0 hq1]
  have ht0 : 0 ≤ t := Real.log_nonneg hu
  set M := Real.exp (t ^ 2 / (4 * l))
  have hM : 0 ≤ M := (Real.exp_pos _).le
  refine s024_tsum_le hq0 hq1 k hu0.le fun s => ?_
  have hterm : ∀ i : ℕ, s024A q k u (i + 1) ≤
      (if (i : ℝ) < t / l then M else 0) + q ^ (i + 1) := by
    intro i
    set w := i + 1
    have h1 : s024A q k u w ≤ Real.exp (w * t - l * w ^ 2) := by
      have hb := s024_A_le hq0 hq1 k hu0.le w
      unfold s024A
      have he : Real.exp (-((k : ℝ) * q ^ w)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have : 0 ≤ (k : ℝ) * q ^ w := by positivity
                                  linarith)
      have hf : (1 : ℝ) ≤ (w ! : ℝ) := by exact_mod_cast Nat.factorial_pos w
      have heq : (u * q ^ w) ^ w = Real.exp (w * t - l * w ^ 2) := by
        have e1 : Real.exp (w * t) = u ^ w := by
          rw [ht, Real.exp_natCast_mul, Real.exp_log hu0]
        have e2 : Real.exp (-(l * w ^ 2)) = q ^ (w * w) := by
          rw [show -(l * w ^ 2) = ((w * w : ℕ) : ℝ) * Real.log q by rw [hl]; push_cast; ring,
            Real.exp_natCast_mul, Real.exp_log hq0]
        rw [sub_eq_add_neg, Real.exp_add, e1, e2, mul_pow, ← pow_mul]
      calc (u * q ^ w) ^ w * Real.exp (-((k : ℝ) * q ^ w)) / (w ! : ℝ)
          ≤ (u * q ^ w) ^ w * 1 / 1 := by gcongr
        _ = Real.exp (w * t - l * w ^ 2) := by rw [mul_one, div_one, heq]
    refine h1.trans ?_
    have hq : 0 ≤ q ^ w := by positivity
    by_cases hc : (i : ℝ) < t / l
    · rw [ite_eq_left_iff.2 (fun h => absurd hc h)]
      have : Real.exp (w * t - l * w ^ 2) ≤ M := by
        refine Real.exp_le_exp.2 ?_
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * l * w - t)]
      linarith
    · rw [if_neg hc, zero_add]
      push Not at hc
      have hw : t + l ≤ l * w := by
        rw [div_le_iff₀ hl0] at hc; push_cast [w]; nlinarith
      have : Real.exp (w * t - l * w ^ 2) ≤ q ^ w := by
        have hqw : q ^ w = Real.exp (-(l * w)) := by
          rw [hl, neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hq0]
        rw [hqw]
        refine Real.exp_le_exp.2 ?_
        have hw0 : (0 : ℝ) ≤ w := by positivity
        nlinarith
      exact this
  calc ∑ i ∈ s, s024A q k u (i + 1)
      ≤ ∑ i ∈ s, ((if (i : ℝ) < t / l then M else 0) + q ^ (i + 1)) :=
        sum_le_sum fun i _ => hterm i
    _ = ∑ i ∈ s, (if (i : ℝ) < t / l then M else 0) + ∑ i ∈ s, q ^ (i + 1) :=
        sum_add_distrib
    _ ≤ (t / l + 1) * M + q / (1 - q) := by
        gcongr
        · rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hM
          have hsub : s.filter (fun i : ℕ => (i : ℝ) < t / l) ⊆ range ⌈t / l⌉₊ := by
            intro i hi
            rw [mem_filter] at hi
            rw [mem_range]; exact Nat.lt_ceil.2 hi.2
          calc ((s.filter (fun i : ℕ => (i : ℝ) < t / l)).card : ℝ) ≤ ⌈t / l⌉₊ := by
                exact_mod_cast (card_le_card hsub).trans (card_range _).le
            _ ≤ t / l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        · exact s024_geom_le' hq0.le hq1 s

end A

/-! ## The three cases and `k_*` -/

lemma s024_log_le_sqrt {r : ℝ} (hr : 0 < r) : Real.log r ≤ 2 * (√r - 1) := by
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have hlog : Real.log r = 2 * Real.log √r := by
    rw [← Real.log_rpow hs]; norm_num [Real.sq_sqrt hr.le]
  rw [hlog]; linarith [Real.log_le_sub_one_of_pos hs]

/-- `a (log k)² + b ≤ c k` for all large `k`. -/
lemma s024_ev (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, a * Real.log k ^ 2 + b ≤ c * k := by
  set a' := max a 0 + 1
  have ha' : 0 < a' := by positivity
  have ht : Tendsto (fun x : ℝ => Real.log x ^ 2 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 / (1 * x + 0) < c / (2 * a') :=
    (tendsto_order.1 ht).2 _ (by positivity)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * |b| / c + 1)
  filter_upwards [h2, h3] with k hk hk'
  have hk0 : (0 : ℝ) < k := by
    have : 0 ≤ 2 * |b| / c := by positivity
    linarith
  simp only [one_mul, add_zero] at hk
  rw [div_lt_div_iff₀ hk0 (by positivity)] at hk
  have hl : 0 ≤ Real.log k ^ 2 := sq_nonneg _
  have e1 : a * Real.log k ^ 2 ≤ a' * Real.log k ^ 2 := by
    gcongr; exact (le_max_left a 0).trans (by linarith)
  have e2 : b ≤ c * k / 2 := by
    rw [div_add_one hc.ne', div_le_iff₀ hc] at hk'
    have := le_abs_self b
    nlinarith
  nlinarith

/-- The conditions on `k` that define `k_*`. -/
def s024Good (q : ℝ) (k : ℕ) : Prop :=
  2 ≤ k ∧
  8 / (-Real.log q) ^ 2 * Real.log k ^ 2 + 8 ≤ q * Real.log 2 * k ∧
  0 * Real.log k ^ 2 + 8 / (-Real.log q) ≤ (1 - √q) ^ 2 / 4 * k ∧
  2 / (-Real.log q) * Real.log k ^ 2 + (q / (1 - q) + 1 / (-Real.log q)) ≤
    (1 - √q) ^ 2 / 4 * k

lemma s024_good_ev {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ∀ᶠ k : ℕ in atTop, s024Good q k := by
  have hsq : √q < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have he : 0 < (1 - √q) ^ 2 / 4 := by
    have : 0 < 1 - √q := by linarith
    positivity
  have hl2 : 0 < q * Real.log 2 := mul_pos hq0 (Real.log_pos one_lt_two)
  filter_upwards [eventually_ge_atTop 2, s024_ev _ _ hl2, s024_ev _ _ he, s024_ev _ _ he]
    with k h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

section Main

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

/-- (a) -/
lemma s024_case_a {k : ℕ} (hk : s024Good q k) {u : ℝ} (hu : 0 < u) (hρ : u / k ≤ q) :
    s024D q k u ≤ s024C1 q * Real.exp (-(s024Delta q * k)) := by
  have hk1 : 1 ≤ k := by have := hk.1; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set ρ := u / k
  have hρ0 : 0 < ρ := by positivity
  have hu' : u = ρ * k := by simp only [ρ]; field_simp
  have huk : u ≤ k := by rw [hu']; nlinarith
  have hT := s024_sum_small hq0 hq1 hu huk
  have hP : poissonWeight k u ≤ Real.exp (-(s024Delta q * k)) := by
    rw [hu']
    refine (s024_poisson_le_exp hk1 hρ0).trans (Real.exp_le_exp.2 ?_)
    have := s024_phi_ge_delta hq0 hq1 hρ0 (Or.inl hρ)
    nlinarith
  unfold s024D
  calc poissonWeight k u * ∑' w : ℕ, s024A q k u (w + 1)
      ≤ Real.exp (-(s024Delta q * k)) * s024C1 q :=
        mul_le_mul hP hT (s024_tsum_nonneg hq0 hq1 k hu.le) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- `e^{-kφ(ρ)} ρ^{w₁} ≤ 2` for `1 ≤ ρ ≤ 1/q`. -/
lemma s024_peak_factor {k : ℕ} (hk : s024Good q k) {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 1 / q) :
    Real.exp (-(k * s024Phi ρ)) * ρ ^ s024W1 q k ≤ 2 := by
  have hk1 : 1 ≤ k := by have := hk.1; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hρ0 : 0 < ρ := by linarith
  set l := -Real.log q with hl
  have hl0 : 0 < l := by linarith [Real.log_neg hq0 hq1]
  set y := ρ - 1 with hy
  set w1 := s024W1 q k
  -- φ(ρ) ≥ (q/4) y²
  have hphi : q / 4 * y ^ 2 ≤ s024Phi ρ := by
    refine le_trans ?_ (s024_phi_ge_sqrt hρ0)
    have hs := Real.sq_sqrt hρ0.le
    have hs0 := Real.sqrt_nonneg ρ
    have hfac' : (√ρ - 1) * (√ρ + 1) = ρ - 1 := by
      have : (√ρ - 1) * (√ρ + 1) = √ρ ^ 2 - 1 := by ring
      rw [this, hs]
    have hfac : y ^ 2 = (√ρ - 1) ^ 2 * (√ρ + 1) ^ 2 := by rw [hy, ← hfac']; ring
    have hb : (√ρ + 1) ^ 2 ≤ 4 / q := by
      have h1 : (√ρ + 1) ^ 2 ≤ 2 * ρ + 2 := by nlinarith [sq_nonneg (√ρ - 1)]
      have h2 : 2 * ρ + 2 ≤ 4 / q := by
        have : 1 ≤ 1 / q := (s024_one_lt_inv hq0 hq1).le
        rw [show (4 : ℝ) / q = 2 * (1 / q) + 2 * (1 / q) by ring]; linarith
      linarith
    rw [hfac]
    calc q / 4 * ((√ρ - 1) ^ 2 * (√ρ + 1) ^ 2) ≤ q / 4 * ((√ρ - 1) ^ 2 * (4 / q)) := by
          gcongr
      _ = (√ρ - 1) ^ 2 := by field_simp
  -- ρ^{w₁} ≤ e^{w₁ y}
  have hpow : ρ ^ w1 ≤ Real.exp (w1 * y) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hρ0.le (by linarith [Real.add_one_le_exp y]) _
  -- w₁ ≤ 2 log k / l + 2 and w₁² ≤ q k log 2
  have hw1 : (w1 : ℝ) ≤ 2 * Real.log k / l + 2 := by
    have hx0 : 0 ≤ 2 * Real.log k / l := div_nonneg (by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk1)]) hl0.le
    have := Nat.ceil_lt_add_one hx0
    simp only [w1, s024W1]; rw [← hl]; push_cast; linarith
  have hw1sq : (w1 : ℝ) ^ 2 ≤ q * k * Real.log 2 := by
    have h2 := hk.2.1
    have hx0 : 0 ≤ 2 * Real.log k / l := div_nonneg (by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk1)]) hl0.le
    have hw0 : (0 : ℝ) ≤ w1 := by positivity
    calc (w1 : ℝ) ^ 2 ≤ (2 * Real.log k / l + 2) ^ 2 := pow_le_pow_left₀ hw0 hw1 2
      _ ≤ 2 * (2 * Real.log k / l) ^ 2 + 2 * 2 ^ 2 := by
          nlinarith [sq_nonneg (2 * Real.log k / l - 2)]
      _ = 8 / l ^ 2 * Real.log k ^ 2 + 8 := by field_simp; ring
      _ ≤ q * Real.log 2 * k := h2
      _ = q * k * Real.log 2 := by ring
  have hqk : 0 < q * k := by positivity
  calc Real.exp (-(k * s024Phi ρ)) * ρ ^ w1
      ≤ Real.exp (-(k * (q / 4 * y ^ 2))) * Real.exp (w1 * y) := by
        gcongr
    _ = Real.exp (-(q * k) / 4 * y ^ 2 + w1 * y) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.log 2) := by
        refine Real.exp_le_exp.2 ?_
        have : -(q * k) / 4 * y ^ 2 + w1 * y ≤ (w1 : ℝ) ^ 2 / (q * k) := by
          rw [le_div_iff₀ hqk]
          nlinarith [sq_nonneg (q * k * y / 2 - w1)]
        refine this.trans ?_
        rw [div_le_iff₀ hqk]; linarith
    _ = 2 := Real.exp_log two_pos

/-- (b) -/
lemma s024_case_b {k : ℕ} (hk : s024Good q k) {u : ℝ} (hu : 0 < u) (hρ1 : q < u / k)
    (hρ2 : u / k < 1 / q) :
    s024D q k u ≤ (2 * s024C1 q + 1) / √(2 * π * k) := by
  have hk1 : 1 ≤ k := by have := hk.1; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set ρ := u / k
  have hρ0 : 0 < ρ := by positivity
  have hu' : u = ρ * k := by simp only [ρ]; field_simp
  have hC := s024_C1_pos hq0 hq1
  have hsq : 0 < √(2 * π * k) := Real.sqrt_pos.2 (by positivity)
  have hP := s024_poisson_le hk1 hρ0
  rw [← hu'] at hP
  have he1 : Real.exp (-(k * s024Phi ρ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := s024_phi_nonneg hρ0; nlinarith)
  have hT0 := s024_tsum_nonneg hq0 hq1 k hu.le
  unfold s024D
  rcases le_or_gt ρ 1 with h1 | h1
  · have huk : u ≤ k := by rw [hu']; nlinarith
    have hT := s024_sum_small hq0 hq1 hu huk
    calc poissonWeight k u * ∑' w : ℕ, s024A q k u (w + 1)
        ≤ (Real.exp (-(k * s024Phi ρ)) / √(2 * π * k)) * s024C1 q := by
          gcongr
      _ ≤ (1 / √(2 * π * k)) * s024C1 q := by gcongr
      _ ≤ (2 * s024C1 q + 1) / √(2 * π * k) := by
          rw [one_div_mul_eq_div]; gcongr; linarith
  · have hT := s024_sum_mid hq0 hq1 hk.1 h1.le hρ2.le
    rw [← hu'] at hT
    have hF := s024_peak_factor hq0 hq1 hk h1.le hρ2.le
    have hw : 0 ≤ ρ ^ s024W1 q k := by positivity
    calc poissonWeight k u * ∑' w : ℕ, s024A q k u (w + 1)
        ≤ (Real.exp (-(k * s024Phi ρ)) / √(2 * π * k)) *
            (s024C1 q * ρ ^ s024W1 q k + 1) := by
          gcongr
      _ = (s024C1 q * (Real.exp (-(k * s024Phi ρ)) * ρ ^ s024W1 q k) +
            Real.exp (-(k * s024Phi ρ))) / √(2 * π * k) := by ring
      _ ≤ (2 * s024C1 q + 1) / √(2 * π * k) := by
          refine div_le_div_of_nonneg_right ?_ hsq.le
          nlinarith

/-- (c) -/
lemma s024_case_c {k : ℕ} (hk : s024Good q k) {u : ℝ} (hu : 0 < u) (hρ : 1 / q ≤ u / k) :
    s024D q k u ≤ Real.exp (-(s024Delta q * k / 2)) := by
  have hk1 : 1 ≤ k := by have := hk.1; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set ρ := u / k
  have hρ1 : 1 ≤ ρ := (s024_one_lt_inv hq0 hq1).le.trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hu' : u = ρ * k := by simp only [ρ]; field_simp
  have hu1 : 1 ≤ u := by rw [hu']; nlinarith
  set l := -Real.log q with hl
  have hl0 : 0 < l := by linarith [Real.log_neg hq0 hq1]
  set c0 := q / (1 - q)
  have hc0 : 0 ≤ c0 := div_nonneg hq0.le (by linarith)
  set t := Real.log u with ht
  have ht0 : 0 ≤ t := Real.log_nonneg hu1
  set a := Real.log ρ
  set b := Real.log k
  have ha0 : 0 ≤ a := Real.log_nonneg hρ1
  have hb0 : 0 ≤ b := Real.log_nonneg hk1'
  have htab : t = a + b := by
    simp only [t, a, b]; rw [hu', Real.log_mul hρ0.ne' hk0.ne']
  -- the bound on the sum
  have hT := s024_sum_large hq0 hq1 k hu1
  rw [← ht, ← hl] at hT
  set M := Real.exp (t ^ 2 / (4 * l))
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hB : (t / l + 1) * M + c0 ≤ Real.exp (t / l + c0 + t ^ 2 / (4 * l)) := by
    have h1 : (t / l + 1) * M + c0 ≤ (t / l + c0 + 1) * M := by nlinarith
    have h2 : t / l + c0 + 1 ≤ Real.exp (t / l + c0) := by
      linarith [Real.add_one_le_exp (t / l + c0)]
    calc _ ≤ (t / l + c0 + 1) * M := h1
      _ ≤ Real.exp (t / l + c0) * M := by gcongr
      _ = _ := by rw [← Real.exp_add]
  -- the exponent
  set ε := (1 - √q) ^ 2
  have hphi : ε * ρ ≤ s024Phi ρ := by
    refine le_trans ?_ (s024_phi_ge_sqrt hρ0)
    have hsq : √q < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    have hs := Real.sq_sqrt hρ0.le
    have hsq0 := Real.sqrt_nonneg q
    have hprod : 1 ≤ √ρ * √q := by
      rw [← Real.sqrt_mul hρ0.le]
      rw [Real.one_le_sqrt]
      have := hρ; rw [div_le_iff₀ hq0] at this; nlinarith
    have h1 : √ρ * (1 - √q) ≤ √ρ - 1 := by nlinarith
    have h0 : 0 ≤ √ρ * (1 - √q) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    calc ε * ρ = (√ρ * (1 - √q)) ^ 2 := by simp only [ε]; rw [mul_pow, hs]; ring
      _ ≤ (√ρ - 1) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have ha2 : a ^ 2 ≤ 4 * ρ := by
    have h := s024_log_le_sqrt hρ0
    have hs := Real.sq_sqrt hρ0.le
    have : a ≤ 2 * √ρ := by simp only [a]; linarith
    calc a ^ 2 ≤ (2 * √ρ) ^ 2 := pow_le_pow_left₀ ha0 this 2
      _ = 4 * ρ := by rw [mul_pow, hs]; ring
  have hexp : t / l + c0 + t ^ 2 / (4 * l) ≤ k * s024Phi ρ / 2 := by
    have hk3 : 8 / l ≤ ε / 4 * k := by
      have h := hk.2.2.1; simp only [zero_mul, zero_add] at h; exact h
    have hk4 : 2 / l * b ^ 2 + (c0 + 1 / l) ≤ ε / 4 * k := hk.2.2.2
    have ht2 : t ^ 2 ≤ 8 * ρ + 2 * b ^ 2 := by rw [htab]; nlinarith [sq_nonneg (a - b)]
    have h1 : t / l + t ^ 2 / (4 * l) ≤ 1 / l + (8 * ρ + 2 * b ^ 2) / l := by
      have : t + t ^ 2 / 4 ≤ 1 + (8 * ρ + 2 * b ^ 2) := by nlinarith [sq_nonneg (t - 1)]
      calc t / l + t ^ 2 / (4 * l) = (t + t ^ 2 / 4) / l := by ring
        _ ≤ (1 + (8 * ρ + 2 * b ^ 2)) / l := by gcongr
        _ = _ := by ring
    have h2 : (8 / l) * ρ ≤ (ε / 4 * k) * ρ := by gcongr
    have h3 : 2 / l * b ^ 2 + (c0 + 1 / l) ≤ (ε / 4 * k) * ρ := by
      have : 0 ≤ ε / 4 * k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hρ1 this]
    have h4 : k * (ε * ρ) / 2 ≤ k * s024Phi ρ / 2 := by gcongr
    have e : 1 / l + (8 * ρ + 2 * b ^ 2) / l = (8 / l) * ρ + 2 / l * b ^ 2 + 1 / l := by ring
    nlinarith
  have hP : poissonWeight k u ≤ Real.exp (-(k * s024Phi ρ)) := by
    rw [hu']; exact s024_poisson_le_exp hk1 hρ0
  have hd := s024_phi_ge_delta hq0 hq1 hρ0 (Or.inr hρ)
  unfold s024D
  calc poissonWeight k u * ∑' w : ℕ, s024A q k u (w + 1)
      ≤ Real.exp (-(k * s024Phi ρ)) * Real.exp (t / l + c0 + t ^ 2 / (4 * l)) :=
        mul_le_mul hP (hT.trans hB) (s024_tsum_nonneg hq0 hq1 k hu.le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(k * s024Phi ρ)) * Real.exp (k * s024Phi ρ / 2) := by gcongr
    _ = Real.exp (-(k * s024Phi ρ / 2)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(s024Delta q * k / 2)) := by
        refine Real.exp_le_exp.2 ?_; nlinarith

end Main

/-- **Lemma 24** (S24, monograph Lemma `lem:inner-sum`). -/
theorem S024 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ kstar : ℕ, 1 ≤ kstar ∧ ∀ k : ℕ, kstar ≤ k → ∀ u : ℝ, 0 < u →
      (u / k ≤ q → s024D q k u ≤ s024C1 q * Real.exp (-(s024Delta q * k))) ∧
      (q < u / k → u / k < 1 / q → s024D q k u ≤ (2 * s024C1 q + 1) / √(2 * π * k)) ∧
      (1 / q ≤ u / k → s024D q k u ≤ Real.exp (-(s024Delta q * k / 2))) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((s024_good_ev hq0 hq1).and (eventually_ge_atTop 1))
  refine ⟨K, (hK K le_rfl).2, fun k hk u hu => ?_⟩
  have hg := (hK k hk).1
  exact ⟨s024_case_a hq0 hq1 hg hu, s024_case_b hq0 hq1 hg hu, s024_case_c hq0 hq1 hg hu⟩


end Modal.Random
