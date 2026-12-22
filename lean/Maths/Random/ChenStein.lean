import Maths.Random.Cover
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Chen–Stein bound for `P(W = 0)` with a dependency graph

A self-contained, elementary proof of the Chen–Stein bound (Arratia, Goldstein and Gordon,
*Two moments suffice for Poisson approximations*, Ann. Probab. 17 (1989), Theorem 1) for the
single set `{0}`, for a finite sum of indicators on a finite probability space. Mathlib has the
Poisson distribution (`Mathlib/Probability/Distributions/Poisson`) but no Chen–Stein theorem.

## Statement

`Ω` a finite type with weights `μ ≥ 0`, `∑ μ = 1`; `csP μ A = ∑_x μ x 1[A x]`. For a finite set
`I` of indices, events `X α`, and neighbourhoods `B α ∋ α`, let `W = csN I X` be the number of
`α ∈ I` whose event holds, `p_α = P(X_α)`, `V_α = csN (I \ B α) X`, and

* `b₁ = ∑_{α ∈ I} ∑_{β ∈ I ∩ B_α} p_α p_β` (`csB1`),
* `b₂ = ∑_{α ∈ I} ∑_{β ∈ I ∩ B_α, β ≠ α} P(X_α ∧ X_β)` (`csB2`),
* `b₃ = ∑_{α ∈ I} ∑_k |P(X_α ∧ V_α = k) - p_α P(V_α = k)|` (`csB3`).

Then (`chenStein_zero`) `|P(W = 0) - e^{-E W}| ≤ b₁ + b₂ + b₃`.

`b₃` here is at most the `b₃` of Arratia, Goldstein and Gordon (which conditions on all the
`X_β`, `β ∉ B_α`, not only on their number), and the constant is `1` (their Theorem 1 has the
factor `(1 - e^{-λ})/λ ≤ 1` for `b₁ + b₂`; only the trivial bound `0 ≤ g ≤ 1` on the Stein
solution is used here).

Versions for the product space `κ → Bool` of the project (`pr p`): `chenStein_zero_pr`,
`chenStein_zero_indep` (`b₃ = 0` when `X_α` is independent of the events `{V_α = k}`) and
`chenStein_zero_dep` (`b₃ = 0` when `X_α` depends only on a set `K α` of coordinates and the
`X_β`, `β ∈ I \ B α`, only on coordinates outside `K α`).

## Proof

The solution of the Stein equation `λ g(w+1) - w g(w) = 1[w = 0] - e^{-λ}` is explicit:
`g(k+1) = ∫_0^1 s^k e^{-λ s} ds` (`csG λ k`; `csH_eq` is the fundamental theorem of calculus
for `s^w e^{-λ s}`), and `0 ≤ g ≤ 1`. With `W = X_α + U_α + V_α`,
`p_α g(W+1) - X_α g(W) = p_α (g(W+1) - g(V_α+1)) + (p_α - X_α) g(V_α+1)
  + X_α (g(V_α+1) - g(U_α+V_α+1))`, and the three terms give `b₁`, `b₃`, `b₂`.

No `sorry`; AI session, 22 December 2026, not reviewed by a person.
-/

namespace Modal.Random

open Finset Real

/-! ## The Stein solution for the set `{0}` -/

/-- `g(k+1) = ∫_0^1 s^k e^{-λ s} ds`, the solution of the Stein equation for `{0}`. -/
noncomputable def csG (lam : ℝ) (k : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ k * exp (-lam * s)

lemma csG_nonneg (lam : ℝ) (k : ℕ) : 0 ≤ csG lam k :=
  intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
    mul_nonneg (pow_nonneg hs.1 k) (exp_pos _).le

lemma csG_le_one {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : csG lam k ≤ 1 := by
  have hc : Continuous fun s : ℝ => s ^ k * exp (-lam * s) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun s : ℝ => s ^ k * exp (-lam * s)) (g := fun _ : ℝ => (1 : ℝ)) (a := 0) (b := 1)
    zero_le_one (hc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) fun s hs => by
      have h1 : s ^ k ≤ 1 := pow_le_one₀ hs.1 hs.2
      have h2 : exp (-lam * s) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hs.1])
      calc s ^ k * exp (-lam * s) ≤ 1 * 1 :=
            mul_le_mul h1 h2 (exp_pos _).le (by norm_num)
        _ = 1 := by norm_num
  simpa [csG] using h

/-- **The Stein equation**: `λ g(w+1) - w g(w) = 1[w = 0] - e^{-λ}`. -/
lemma csH_eq (lam : ℝ) (w : ℕ) :
    lam * csG lam w - w * csG lam (w - 1) = (if w = 0 then 1 else 0) - exp (-lam) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ w * exp (-lam * s))
      (w * s ^ (w - 1) * exp (-lam * s) + s ^ w * (exp (-lam * s) * (-lam))) s := fun s => by
    have h1 := hasDerivAt_pow w s
    have h2 : HasDerivAt (fun s : ℝ => exp (-lam * s)) (exp (-lam * s) * (-lam)) s := by
      have := ((hasDerivAt_id s).const_mul (-lam)).exp
      simpa using this
    exact h1.mul h2
  have hc1 : Continuous fun s : ℝ => s ^ (w - 1) * exp (-lam * s) := by fun_prop
  have hc2 : Continuous fun s : ℝ => s ^ w * exp (-lam * s) := by fun_prop
  have hc : Continuous fun s : ℝ =>
      (w * s ^ (w - 1) * exp (-lam * s) + s ^ w * (exp (-lam * s) * (-lam))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) (hc.intervalIntegrable 0 1)
  have e : (∫ s in (0 : ℝ)..1,
      (w * s ^ (w - 1) * exp (-lam * s) + s ^ w * (exp (-lam * s) * (-lam)))) =
      w * csG lam (w - 1) - lam * csG lam w := by
    unfold csG
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hc1.const_mul _).intervalIntegrable 0 1)
        ((hc2.const_mul _).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [e] at h
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp at h ⊢
    linarith
  · have h0 : (0 : ℝ) ^ w = 0 := zero_pow (by omega)
    simp only [h0, one_pow, mul_zero, exp_zero, mul_one, one_mul, sub_zero] at h
    have hw0 : w ≠ 0 := by omega
    simp only [hw0, ite_false]
    linarith

lemma csG_abs_sub_le {lam : ℝ} (hlam : 0 ≤ lam) {j k : ℕ} (h : j ≤ k) :
    |csG lam k - csG lam j| ≤ (k : ℝ) - j := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · have h1 := csG_nonneg lam j
    have h2 := csG_le_one hlam j
    have h3 := csG_nonneg lam k
    have h4 := csG_le_one hlam k
    have h5 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith

/-! ## A finite probability space -/

section Abstract

open Classical

variable {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι]

/-- The indicator of a proposition. -/
noncomputable def csI (A : Prop) : ℝ := if A then 1 else 0

omit [Fintype Ω] [DecidableEq ι] in
lemma csI_nonneg (A : Prop) : 0 ≤ csI A := by unfold csI; split_ifs <;> norm_num

/-- The probability of an event for the weights `μ`. -/
noncomputable def csP (μ : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ x, μ x * csI (A x)

/-- The number of the events `X α`, `α ∈ I`, that hold. -/
noncomputable def csN (I : Finset ι) (X : ι → Ω → Prop) (x : Ω) : ℕ :=
  ∑ α ∈ I, if X α x then 1 else 0

/-- `b₁ = ∑_α ∑_{β ∈ B_α} p_α p_β`. -/
noncomputable def csB1 (μ : Ω → ℝ) (I : Finset ι) (X : ι → Ω → Prop) (B : ι → Finset ι) : ℝ :=
  ∑ α ∈ I, ∑ β ∈ I ∩ B α, csP μ (X α) * csP μ (X β)

/-- `b₂ = ∑_α ∑_{β ∈ B_α, β ≠ α} P(X_α ∧ X_β)`. -/
noncomputable def csB2 (μ : Ω → ℝ) (I : Finset ι) (X : ι → Ω → Prop) (B : ι → Finset ι) : ℝ :=
  ∑ α ∈ I, ∑ β ∈ (I ∩ B α).erase α, csP μ (fun x => X α x ∧ X β x)

/-- `b₃ = ∑_α ∑_k |P(X_α ∧ V_α = k) - p_α P(V_α = k)|`, `V_α` the number of the events outside
`B_α` that hold. -/
noncomputable def csB3 (μ : Ω → ℝ) (I : Finset ι) (X : ι → Ω → Prop) (B : ι → Finset ι) : ℝ :=
  ∑ α ∈ I, ∑ k ∈ range (I.card + 1),
    |csP μ (fun x => X α x ∧ csN (I \ B α) X x = k) -
      csP μ (X α) * csP μ (fun x => csN (I \ B α) X x = k)|

lemma csP_nonneg {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (A : Ω → Prop) : 0 ≤ csP μ A :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ0 x) (csI_nonneg _)

omit [Fintype Ω] [DecidableEq ι] in
lemma csN_cast (I : Finset ι) (X : ι → Ω → Prop) (x : Ω) :
    (csN I X x : ℝ) = ∑ α ∈ I, csI (X α x) := by
  unfold csN csI
  push_cast
  rfl

omit [Fintype Ω] [DecidableEq ι] in
lemma csN_le_card (I : Finset ι) (X : ι → Ω → Prop) (x : Ω) : csN I X x ≤ I.card := by
  unfold csN
  calc (∑ α ∈ I, if X α x then 1 else 0) ≤ ∑ _α ∈ I, 1 :=
        Finset.sum_le_sum fun α _ => by split_ifs <;> norm_num
    _ = I.card := by simp

omit [Fintype Ω] [DecidableEq ι] in
lemma csN_eq_zero_iff (I : Finset ι) (X : ι → Ω → Prop) (x : Ω) :
    csN I X x = 0 ↔ ∀ α ∈ I, ¬ X α x := by
  unfold csN
  rw [Finset.sum_eq_zero_iff]
  refine forall₂_congr fun α _ => ?_
  split_ifs with h <;> simp [h]

omit [Fintype Ω] in
lemma csN_split {I B : Finset ι} {α : ι} (hα : α ∈ I) (hB : α ∈ B) (X : ι → Ω → Prop) (x : Ω) :
    csN I X x = (if X α x then 1 else 0) + csN ((I ∩ B).erase α) X x + csN (I \ B) X x := by
  unfold csN
  rw [← Finset.sum_inter_add_sum_sdiff I B,
    ← Finset.add_sum_erase (I ∩ B) _ (Finset.mem_inter.2 ⟨hα, hB⟩)]

omit [Fintype Ω] in
lemma csN_sub (I B : Finset ι) (X : ι → Ω → Prop) (x : Ω) :
    (csN I X x : ℝ) - csN (I \ B) X x = ∑ β ∈ I ∩ B, csI (X β x) := by
  rw [csN_cast, csN_cast, ← Finset.sum_inter_add_sum_sdiff I B]
  ring

omit [Fintype Ω] in
lemma csN_diff_le (I B : Finset ι) (X : ι → Ω → Prop) (x : Ω) : csN (I \ B) X x ≤ csN I X x := by
  unfold csN
  exact Finset.sum_le_sum_of_subset (Finset.sdiff_subset)

/-- `E[1_A · 1_{A'}] = P(A ∧ A')`. -/
lemma csP_and (μ : Ω → ℝ) (A A' : Ω → Prop) :
    ∑ x, μ x * (csI (A x) * csI (A' x)) = csP μ (fun x => A x ∧ A' x) := by
  unfold csP csI
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : A x <;> by_cases h' : A' x <;> simp [h, h']

/-- **The Chen–Stein bound for `P(W = 0)`** on a finite probability space, with neighbourhoods
`B α ∋ α`: `|P(W = 0) - e^{-E W}| ≤ b₁ + b₂ + b₃`. -/
theorem chenStein_zero {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (I : Finset ι) (X : ι → Ω → Prop) (B : ι → Finset ι) (hB : ∀ α ∈ I, α ∈ B α) :
    |csP μ (fun x => csN I X x = 0) - exp (-(∑ α ∈ I, csP μ (X α)))| ≤
      csB1 μ I X B + csB2 μ I X B + csB3 μ I X B := by
  obtain ⟨p, hp⟩ : ∃ p : ι → ℝ, p = fun α => csP μ (X α) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = ∑ α ∈ I, p α := ⟨_, rfl⟩
  have hp0 : ∀ α, 0 ≤ p α := fun α => by rw [hp]; exact csP_nonneg hμ0 _
  have hlam : 0 ≤ lam := by rw [hlamdef]; exact Finset.sum_nonneg fun α _ => hp0 α
  obtain ⟨ind, hind⟩ : ∃ ind : ι → Ω → ℝ, ind = fun α x => csI (X α x) := ⟨_, rfl⟩
  have hind0 : ∀ α x, 0 ≤ ind α x := fun α x => by rw [hind]; exact csI_nonneg _
  have hpind : ∀ α, p α = ∑ x, μ x * ind α x := fun α => by rw [hp, hind]; rfl
  obtain ⟨N, hN⟩ : ∃ N : Ω → ℕ, N = csN I X := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ι → Ω → ℕ, V = fun α => csN (I \ B α) X := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ι → Ω → ℕ, U = fun α => csN ((I ∩ B α).erase α) X := ⟨_, rfl⟩
  have hG0 := csG_nonneg lam
  have hG1 := csG_le_one hlam
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = csG lam := ⟨_, rfl⟩
  rw [← hG] at hG0 hG1
  have hGd : ∀ {j k : ℕ}, j ≤ k → |G k - G j| ≤ (k : ℝ) - j := fun h => by
    rw [hG]; exact csG_abs_sub_le hlam h
  -- the Stein equation, in expectation
  have h1 : csP μ (fun x => csN I X x = 0) - exp (-lam) =
      ∑ x, μ x * (lam * G (N x) - N x * G (N x - 1)) := by
    have : ∀ x, lam * G (N x) - N x * G (N x - 1) =
        (if csN I X x = 0 then 1 else 0) - exp (-lam) := fun x => by
      rw [hG, csH_eq, hN]
    simp_rw [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
    unfold csP csI
    refine congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_) rfl
    by_cases h : csN I X x = 0 <;> simp [h]
  -- the decomposition
  have hsplit : ∀ α ∈ I, ∀ x, (N x : ℝ) = ind α x + U α x + V α x := fun α hα x => by
    have := csN_split hα (hB α hα) X x
    rw [hN, hU, hV, hind, this]
    unfold csI
    push_cast
    rfl
  have h2 : ∀ x, lam * G (N x) - N x * G (N x - 1) =
      ∑ α ∈ I, (p α * (G (N x) - G (V α x)) + (p α - ind α x) * G (V α x) +
        ind α x * (G (V α x) - G (U α x + V α x))) := fun x => by
    have e1 : ∀ α ∈ I, ind α x * G (U α x + V α x) = ind α x * G (N x - 1) := fun α hα => by
      by_cases hX : X α x
      · have := csN_split hα (hB α hα) X x
        simp only [hX, ↓reduceIte] at this
        have e : N x - 1 = U α x + V α x := by rw [hN, hU, hV]; dsimp only; omega
        rw [e]
      · have : ind α x = 0 := by rw [hind]; simp [csI, hX]
        rw [this, zero_mul, zero_mul]
    have e2 : ∀ α ∈ I, (p α * (G (N x) - G (V α x)) + (p α - ind α x) * G (V α x) +
        ind α x * (G (V α x) - G (U α x + V α x))) =
        p α * G (N x) - ind α x * G (N x - 1) := fun α hα => by
      rw [mul_sub (ind α x), e1 α hα]
      ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← hlamdef]
    congr 2
    rw [hN, csN_cast, hind]
  -- exchange the sums
  have h3 : csP μ (fun x => csN I X x = 0) - exp (-lam) =
      ∑ α ∈ I, ((∑ x, μ x * (p α * (G (N x) - G (V α x)))) +
        (∑ x, μ x * ((p α - ind α x) * G (V α x))) +
        ∑ x, μ x * (ind α x * (G (V α x) - G (U α x + V α x)))) := by
    rw [h1]
    simp_rw [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- the three bounds
  have hb1 : ∀ α ∈ I, |∑ x, μ x * (p α * (G (N x) - G (V α x)))| ≤
      ∑ β ∈ I ∩ B α, p α * p β := fun α _ => by
    calc |∑ x, μ x * (p α * (G (N x) - G (V α x)))|
        ≤ ∑ x, |μ x * (p α * (G (N x) - G (V α x)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, μ x * (p α * ∑ β ∈ I ∩ B α, ind β x) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hμ0 x), abs_of_nonneg (hp0 α)]
          have hle : V α x ≤ N x := by rw [hV, hN]; exact csN_diff_le I (B α) X x
          have := hGd hle
          have e : (N x : ℝ) - V α x = ∑ β ∈ I ∩ B α, ind β x := by
            rw [hN, hV, hind]; exact csN_sub I (B α) X x
          rw [e] at this
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (hp0 α)) (hμ0 x)
      _ = ∑ β ∈ I ∩ B α, p α * p β := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hpind β, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hb2 : ∀ α ∈ I, |∑ x, μ x * (ind α x * (G (V α x) - G (U α x + V α x)))| ≤
      ∑ β ∈ (I ∩ B α).erase α, csP μ (fun x => X α x ∧ X β x) := fun α _ => by
    calc |∑ x, μ x * (ind α x * (G (V α x) - G (U α x + V α x)))|
        ≤ ∑ x, |μ x * (ind α x * (G (V α x) - G (U α x + V α x)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, μ x * (ind α x * ∑ β ∈ (I ∩ B α).erase α, ind β x) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hμ0 x), abs_of_nonneg (hind0 α x)]
          have := hGd (Nat.le_add_left (V α x) (U α x))
          rw [abs_sub_comm] at this
          have e : ((U α x + V α x : ℕ) : ℝ) - V α x = ∑ β ∈ (I ∩ B α).erase α, ind β x := by
            rw [hU, hind]
            push_cast
            rw [csN_cast]
            ring
          rw [e] at this
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (hind0 α x)) (hμ0 x)
      _ = ∑ β ∈ (I ∩ B α).erase α, csP μ (fun x => X α x ∧ X β x) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← csP_and, hind]
  have hb3 : ∀ α ∈ I, |∑ x, μ x * ((p α - ind α x) * G (V α x))| ≤
      ∑ k ∈ range (I.card + 1), |csP μ (fun x => X α x ∧ csN (I \ B α) X x = k) -
        csP μ (X α) * csP μ (fun x => csN (I \ B α) X x = k)| := fun α _ => by
    have hVk : ∀ x, G (V α x) =
        ∑ k ∈ range (I.card + 1), G k * csI (V α x = k) := fun x => by
      have hmem : V α x ∈ range (I.card + 1) := by
        rw [Finset.mem_range, hV]
        exact Nat.lt_succ_of_le ((csN_le_card _ X x).trans (Finset.card_le_card sdiff_subset))
      rw [Finset.sum_eq_single (V α x) (fun k _ hk => by simp [csI, Ne.symm hk])
        (fun h => absurd hmem h)]
      simp [csI]
    have e : ∑ x, μ x * ((p α - ind α x) * G (V α x)) =
        ∑ k ∈ range (I.card + 1), G k *
          (csP μ (X α) * csP μ (fun x => csN (I \ B α) X x = k) -
            csP μ (fun x => X α x ∧ csN (I \ B α) X x = k)) := by
      simp_rw [hVk, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← csP_and]
      subst hV hind hp
      dsimp only
      generalize csP μ (X α) = c
      unfold csP
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hG0 k), abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (hG1 k)
  have hl : ∑ α ∈ I, csP μ (X α) = lam := by rw [hlamdef, hp]
  rw [hl, h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold csB1 csB2 csB3
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α hα => ?_
  have t1 := hb1 α hα
  have t2 := hb2 α hα
  have t3 := hb3 α hα
  have e1 : ∀ β, p α * p β = csP μ (X α) * csP μ (X β) := fun β => by rw [hp]
  simp_rw [e1] at t1
  refine (abs_add_three _ _ _).trans ?_
  linarith

end Abstract

/-! ## The product space of the project -/

section Product

open Classical

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : Type*} [DecidableEq ι] {p : ℝ}

lemma csP_wt (A : (κ → Bool) → Prop) : csP (wt p) A = pr p A := by
  unfold csP pr csI
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- **Chen–Stein on the product space**, with `b₃` in the form of `csB3`. -/
theorem chenStein_zero_pr (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (I : Finset ι)
    (X : ι → (κ → Bool) → Prop) (B : ι → Finset ι) (hB : ∀ α ∈ I, α ∈ B α) :
    |pr p (fun x => ∀ α ∈ I, ¬ X α x) - exp (-(∑ α ∈ I, pr p (X α)))| ≤
      (∑ α ∈ I, ∑ β ∈ I ∩ B α, pr p (X α) * pr p (X β)) +
        (∑ α ∈ I, ∑ β ∈ (I ∩ B α).erase α, pr p (fun x => X α x ∧ X β x)) +
        ∑ α ∈ I, ∑ k ∈ range (I.card + 1),
          |pr p (fun x => X α x ∧ csN (I \ B α) X x = k) -
            pr p (X α) * pr p (fun x => csN (I \ B α) X x = k)| := by
  have h := chenStein_zero (μ := wt p) (wt_nonneg hp0 hp1) sum_wt I X B hB
  unfold csB1 csB2 csB3 at h
  simp only [csP_wt] at h
  rwa [pr_congr (fun x => csN_eq_zero_iff I X x)] at h

/-- **Chen–Stein with `b₃ = 0`**: each `X α` is independent of the number of the events outside
its neighbourhood that hold. -/
theorem chenStein_zero_indep (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (I : Finset ι)
    (X : ι → (κ → Bool) → Prop) (B : ι → Finset ι) (hB : ∀ α ∈ I, α ∈ B α)
    (hind : ∀ α ∈ I, ∀ k : ℕ, pr p (fun x => X α x ∧ csN (I \ B α) X x = k) =
      pr p (X α) * pr p (fun x => csN (I \ B α) X x = k)) :
    |pr p (fun x => ∀ α ∈ I, ¬ X α x) - exp (-(∑ α ∈ I, pr p (X α)))| ≤
      (∑ α ∈ I, ∑ β ∈ I ∩ B α, pr p (X α) * pr p (X β)) +
        ∑ α ∈ I, ∑ β ∈ (I ∩ B α).erase α, pr p (fun x => X α x ∧ X β x) := by
  have h := chenStein_zero_pr hp0 hp1 I X B hB
  have h0 : (∑ α ∈ I, ∑ k ∈ range (I.card + 1),
      |pr p (fun x => X α x ∧ csN (I \ B α) X x = k) -
        pr p (X α) * pr p (fun x => csN (I \ B α) X x = k)|) = 0 :=
    Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun k _ => by
      rw [hind α hα k, sub_self, abs_zero]
  rw [h0, add_zero] at h
  exact h

/-- **Chen–Stein with a dependency graph on the product space**: `X α` depends only on the
coordinates in `K α`, and the events `X β`, `β ∈ I \ B α`, only on coordinates outside `K α`.
Then `|P(no X α holds) - e^{-∑ P(X α)}| ≤ b₁ + b₂`. -/
theorem chenStein_zero_dep (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (I : Finset ι)
    (X : ι → (κ → Bool) → Prop) (B : ι → Finset ι) (hB : ∀ α ∈ I, α ∈ B α) (K : ι → Set κ)
    (hK : ∀ α ∈ I, DependsOn (X α) (K α))
    (hout : ∀ α ∈ I, ∀ β ∈ I, β ∉ B α → DependsOn (X β) (K α)ᶜ) :
    |pr p (fun x => ∀ α ∈ I, ¬ X α x) - exp (-(∑ α ∈ I, pr p (X α)))| ≤
      (∑ α ∈ I, ∑ β ∈ I ∩ B α, pr p (X α) * pr p (X β)) +
        ∑ α ∈ I, ∑ β ∈ (I ∩ B α).erase α, pr p (fun x => X α x ∧ X β x) := by
  refine chenStein_zero_indep hp0 hp1 I X B hB fun α hα k => ?_
  refine pr_and (hK α hα) ?_ disjoint_compl_right
  intro x y hxy
  have : csN (I \ B α) X x = csN (I \ B α) X y := by
    unfold csN
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hβ' := Finset.mem_sdiff.1 hβ
    rw [if_congr (hout α hα β hβ'.1 hβ'.2 x y hxy) rfl rfl]
  change csN (I \ B α) X x = k ↔ csN (I \ B α) X y = k
  rw [this]

/-- With pairwise independence outside the neighbourhoods,
`b₂ = ∑_{α,β} P(X_α ∧ X_β) - λ - λ² + b₁` (the first sum is `E[W²]`, `chenStein_ex_sq`). -/
theorem chenStein_b2_eq (I : Finset ι) (X : ι → (κ → Bool) → Prop) (B : ι → Finset ι)
    (hB : ∀ α ∈ I, α ∈ B α)
    (hpair : ∀ α ∈ I, ∀ β ∈ I, β ∉ B α →
      pr p (fun x => X α x ∧ X β x) = pr p (X α) * pr p (X β)) :
    (∑ α ∈ I, ∑ β ∈ (I ∩ B α).erase α, pr p (fun x => X α x ∧ X β x)) =
      (∑ α ∈ I, ∑ β ∈ I, pr p (fun x => X α x ∧ X β x)) - (∑ α ∈ I, pr p (X α)) -
        (∑ α ∈ I, pr p (X α)) ^ 2 + ∑ α ∈ I, ∑ β ∈ I ∩ B α, pr p (X α) * pr p (X β) := by
  have key : ∀ α ∈ I, ∑ β ∈ (I ∩ B α).erase α, pr p (fun x => X α x ∧ X β x) =
      (∑ β ∈ I, pr p (fun x => X α x ∧ X β x)) - pr p (X α) -
        (∑ β ∈ I, pr p (X α) * pr p (X β)) + ∑ β ∈ I ∩ B α, pr p (X α) * pr p (X β) :=
    fun α hα => by
      have h1 := Finset.sum_inter_add_sum_sdiff I (B α) (fun β => pr p (fun x => X α x ∧ X β x))
      have h2 := Finset.sum_inter_add_sum_sdiff I (B α) (fun β => pr p (X α) * pr p (X β))
      have h3 := Finset.add_sum_erase (I ∩ B α) (fun β => pr p (fun x => X α x ∧ X β x))
        (Finset.mem_inter.2 ⟨hα, hB α hα⟩)
      have h4 : ∑ β ∈ I \ B α, pr p (fun x => X α x ∧ X β x) =
          ∑ β ∈ I \ B α, pr p (X α) * pr p (X β) :=
        Finset.sum_congr rfl fun β hβ => hpair α hα β (mem_sdiff.1 hβ).1 (mem_sdiff.1 hβ).2
      have h5 : pr p (fun x => X α x ∧ X α x) = pr p (X α) := pr_congr fun x => and_self_iff
      rw [h5] at h3
      linarith
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]

omit [DecidableEq ι] in
/-- `E[W²] = ∑_α ∑_β P(X_α ∧ X_β)` for `W = ∑_α 1[X_α]`. -/
lemma chenStein_ex_sq (I : Finset ι) (X : ι → (κ → Bool) → Prop) :
    ex p (fun x => (∑ α ∈ I, if X α x then (1 : ℝ) else 0) ^ 2) =
      ∑ α ∈ I, ∑ β ∈ I, pr p (fun x => X α x ∧ X β x) := by
  unfold ex
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold pr
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : X α x <;> by_cases h' : X β x <;> simp [h, h']

omit [DecidableEq ι] in
/-- `E[W] = ∑_α P(X_α)`. -/
lemma chenStein_ex (I : Finset ι) (X : ι → (κ → Bool) → Prop) :
    ex p (fun x => ∑ α ∈ I, if X α x then (1 : ℝ) else 0) = ∑ α ∈ I, pr p (X α) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold pr
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : X α x <;> simp [h]

/-- **Chen–Stein from two moments**: with a dependency graph on the product space (as in
`chenStein_zero_dep`), `|P(W = 0) - e^{-λ}| ≤ 2 b₁ + (E[W²] - λ - λ²)`, `λ = E[W]`. So a second
moment bound `E[W²] ≤ (1 + o(1)) λ + (1 + o(1)) λ²` and `b₁ → 0` give the Poisson value. -/
theorem chenStein_zero_moment (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (I : Finset ι)
    (X : ι → (κ → Bool) → Prop) (B : ι → Finset ι) (hB : ∀ α ∈ I, α ∈ B α) (K : ι → Set κ)
    (hK : ∀ α ∈ I, DependsOn (X α) (K α))
    (hout : ∀ α ∈ I, ∀ β ∈ I, β ∉ B α → DependsOn (X β) (K α)ᶜ) :
    |pr p (fun x => ∀ α ∈ I, ¬ X α x) - exp (-(∑ α ∈ I, pr p (X α)))| ≤
      2 * (∑ α ∈ I, ∑ β ∈ I ∩ B α, pr p (X α) * pr p (X β)) +
        ((∑ α ∈ I, ∑ β ∈ I, pr p (fun x => X α x ∧ X β x)) - (∑ α ∈ I, pr p (X α)) -
          (∑ α ∈ I, pr p (X α)) ^ 2) := by
  have h := chenStein_zero_dep hp0 hp1 I X B hB K hK hout
  rw [chenStein_b2_eq I X B hB fun α hα β hβ hβB =>
    pr_and (hK α hα) (hout α hα β hβ hβB) disjoint_compl_right] at h
  linarith

end Product

end Modal.Random
