import Maths.Random.PathStages

/-!
# Harris's inequality for product measures on `Bool^ι`

Used in step 2 of Lemma 100 (`100-join-lemma.md`, monograph chapter 7).

* `s100Incr K A`, `s100Decr K A`: `A` is increasing (decreasing) in each coordinate of `K`, for
  any fixed values of the other coordinates.
* `s100_pr_split`: `Pr(A) = p Pr(A[i := 1]) + (1 - p) Pr(A[i := 0])`.
* `s100_harris`: if `I` depends only on the coordinates in `K` and is increasing in them, and `J`
  is decreasing in the coordinates of `K` (it may depend on others too), then
  `Pr(I ∧ J) ≤ Pr(I) Pr(J)`. This contains the conditional form used by the book ("condition on
  the inner arrows; then `I` and `¬H_U` are increasing and decreasing in the independent cross
  arrows"): `J` need not be monotone in the coordinates outside `K`.
-/

namespace Modal.Random

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- `A` is increasing in each coordinate of `K`. -/
def s100Incr (K : Finset ι) (A : (ι → Bool) → Prop) : Prop :=
  ∀ x, ∀ i ∈ K, A (Function.update x i false) → A (Function.update x i true)

/-- `A` is decreasing in each coordinate of `K`. -/
def s100Decr (K : Finset ι) (A : (ι → Bool) → Prop) : Prop :=
  ∀ x, ∀ i ∈ K, A (Function.update x i true) → A (Function.update x i false)

lemma s100_pr_add_compl (C B : (ι → Bool) → Prop) :
    pr p (fun x => C x ∧ B x) + pr p (fun x => ¬ C x ∧ B x) = pr p B := by
  classical
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hC : C x <;> by_cases hB : B x <;> simp [hC, hB]

/-- Conditioning on one coordinate. -/
lemma s100_pr_split (i : ι) (A : (ι → Bool) → Prop) :
    pr p A = p * pr p (fun x => A (Function.update x i true)) +
      (1 - p) * pr p (fun x => A (Function.update x i false)) := by
  classical
  have hdep : ∀ b, DependsOn (fun x : ι → Bool => A (Function.update x i b)) ({i}ᶜ : Set ι) := by
    intro b x y hxy
    have : Function.update x i b = Function.update y i b := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hxy j hj]
    simp only [this]
  have hdi : ∀ b, DependsOn (fun x : ι → Bool => x i = b) ({i} : Set ι) := by
    intro b x y hxy
    simp only [hxy i rfl]
  have hd : Disjoint ({i} : Set ι) ({i}ᶜ : Set ι) := disjoint_compl_right
  have h1 : pr p (fun x => x i = true ∧ A (Function.update x i true)) =
      p * pr p (fun x => A (Function.update x i true)) := by
    rw [pr_and (hdi true) (hdep true) hd]
    congr 1
    have := pr_allTrue (p := p) ({i} : Finset ι)
    simpa using this
  have h0 : pr p (fun x => x i = false ∧ A (Function.update x i false)) =
      (1 - p) * pr p (fun x => A (Function.update x i false)) := by
    rw [pr_and (hdi false) (hdep false) hd]
    congr 1
    have := pr_allFalse (p := p) ({i} : Finset ι)
    simpa using this
  rw [← h1, ← h0, ← s100_pr_add_compl (fun x => x i = true) A]
  congr 1
  · refine pr_congr fun x => and_congr_right fun hx => ?_
    rw [← hx, Function.update_eq_self]
  · refine pr_congr fun x => ?_
    simp only [Bool.not_eq_true]
    refine and_congr_right fun hx => ?_
    rw [← hx, Function.update_eq_self]

/-- **Harris's inequality.** If `I` depends only on the coordinates of `K` and is increasing in
them, and `J` is decreasing in the coordinates of `K`, then `Pr(I ∧ J) ≤ Pr(I) Pr(J)`. -/
theorem s100_harris (hp : 0 ≤ p) (hp1 : p ≤ 1) (K : Finset ι) :
    ∀ I J : (ι → Bool) → Prop, DependsOn I ↑K → s100Incr K I → s100Decr K J →
      pr p (fun x => I x ∧ J x) ≤ pr p I * pr p J := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    intro I J hI _ _
    by_cases h : ∃ x, I x
    · obtain ⟨x₀, hx₀⟩ := h
      have hall : ∀ x, I x := fun x => (hI x x₀ (by simp)).2 hx₀
      have e1 : pr p I = 1 := (pr_congr fun x => iff_true_intro (hall x)).trans pr_true
      rw [e1, one_mul]
      exact le_of_eq (pr_congr fun x => by simp [hall x])
    · push Not at h
      have e : pr p (fun x => I x ∧ J x) = 0 :=
        (pr_congr fun x => iff_false_intro fun hx => h x hx.1).trans pr_false
      rw [e]
      exact mul_nonneg (pr_nonneg hp hp1 _) (pr_nonneg hp hp1 _)
  | insert i K hiK ih =>
    intro I J hI hInc hDec
    set I1 : (ι → Bool) → Prop := fun x => I (Function.update x i true)
    set I0 : (ι → Bool) → Prop := fun x => I (Function.update x i false)
    set J1 : (ι → Bool) → Prop := fun x => J (Function.update x i true)
    set J0 : (ι → Bool) → Prop := fun x => J (Function.update x i false)
    have hdepb : ∀ b, DependsOn (fun x => I (Function.update x i b)) ↑K := by
      intro b x y hxy
      refine hI _ _ fun j hj => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp
      · have hji : j ≠ i := fun e => hiK (e ▸ hj)
        simp [Function.update_of_ne hji, hxy j hj]
    have hcomm : ∀ (x : ι → Bool) (j : ι), j ∈ K → ∀ b c : Bool,
        Function.update (Function.update x j c) i b =
          Function.update (Function.update x i b) j c := by
      intro x j hj b c
      have hji : j ≠ i := fun e => hiK (e ▸ hj)
      exact (Function.update_comm hji.symm _ _ _).symm
    have hincb : ∀ b, s100Incr K (fun x => I (Function.update x i b)) := by
      intro b x j hj h
      change I _ at h
      rw [hcomm x j hj] at h ⊢
      exact hInc _ j (Finset.mem_insert_of_mem hj) h
    have hdecb : ∀ b, s100Decr K (fun x => J (Function.update x i b)) := by
      intro b x j hj h
      change J _ at h
      rw [hcomm x j hj] at h ⊢
      exact hDec _ j (Finset.mem_insert_of_mem hj) h
    have ih1 := ih I1 J1 (hdepb true) (hincb true) (hdecb true)
    have ih0 := ih I0 J0 (hdepb false) (hincb false) (hdecb false)
    have ha : pr p I0 ≤ pr p I1 := pr_mono hp hp1 fun x h => by
      have := hInc x i (Finset.mem_insert_self i K) h
      exact this
    have hc : pr p J1 ≤ pr p J0 := pr_mono hp hp1 fun x h => by
      have := hDec x i (Finset.mem_insert_self i K) h
      exact this
    have sIJ := s100_pr_split (p := p) i (fun x => I x ∧ J x)
    have sI := s100_pr_split (p := p) i I
    have sJ := s100_pr_split (p := p) i J
    rw [sIJ, sI, sJ]
    have e1 : pr p (fun x => I (Function.update x i true) ∧ J (Function.update x i true)) =
        pr p (fun x => I1 x ∧ J1 x) := rfl
    have e0 : pr p (fun x => I (Function.update x i false) ∧ J (Function.update x i false)) =
        pr p (fun x => I0 x ∧ J0 x) := rfl
    have f1 : pr p (fun x => I (Function.update x i true)) = pr p I1 := rfl
    have f0 : pr p (fun x => I (Function.update x i false)) = pr p I0 := rfl
    have g1 : pr p (fun x => J (Function.update x i true)) = pr p J1 := rfl
    have g0 : pr p (fun x => J (Function.update x i false)) = pr p J0 := rfl
    rw [e1, e0, f1, f0, g1, g0]
    set a1 := pr p I1
    set a0 := pr p I0
    set c1 := pr p J1
    set c0 := pr p J0
    have hq : 0 ≤ 1 - p := by linarith
    have k1 : p * pr p (fun x => I1 x ∧ J1 x) ≤ p * (a1 * c1) := mul_le_mul_of_nonneg_left ih1 hp
    have k0 : (1 - p) * pr p (fun x => I0 x ∧ J0 x) ≤ (1 - p) * (a0 * c0) :=
      mul_le_mul_of_nonneg_left ih0 hq
    have hpq : 0 ≤ p * (1 - p) := mul_nonneg hp hq
    have hprod : 0 ≤ (a1 - a0) * (c0 - c1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hpq hprod]

end Modal.Random
