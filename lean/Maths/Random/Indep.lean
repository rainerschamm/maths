import Maths.Random.Model
import Mathlib.Logic.Equiv.Prod

/-!
# Independence of events on disjoint sets of arrows

A general tool for first- and second-moment arguments. Coordinates are an arbitrary finite type `ι`
(for the random frame: the `n²` arrows); a state `x : ι → Bool` has the weight `∏ᵢ (p or 1 - p)`.

* `DependsOn A K`: the event `A` depends only on the coordinates in `K`.
* `pr_and`: events that depend on disjoint sets of coordinates are independent.
* `pr_allEq`: prescribing the states of the coordinates in a finite set `K` has probability
  `p^{#present} (1-p)^{#absent}`; in particular `pr_allFalse`, `pr_allTrue`.
* `prob_eq_pr`: the probability of the random frame (`prob`) is `pr` on the coordinates
  `Fin n × Fin n`.
-/

namespace Modal.Random

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)

/-- The weight of a state. -/
def wt (x : ι → Bool) : ℝ := ∏ i, af p (x i)

open Classical in
/-- The probability of an event on the states. -/
noncomputable def pr (A : (ι → Bool) → Prop) : ℝ := ∑ x, if A x then wt p x else 0

/-- The event `A` depends only on the coordinates in `K`. -/
def DependsOn (A : (ι → Bool) → Prop) (K : Set ι) : Prop :=
  ∀ x y, (∀ i ∈ K, x i = y i) → (A x ↔ A y)

variable {p}

omit [DecidableEq ι] in
lemma sum_wt_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] :
    ∑ y : κ → Bool, ∏ i, af p (y i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [af]

lemma pr_true : pr p (fun _ : ι → Bool => True) = 1 := by
  simp [pr, wt, sum_wt_eq_one]

omit [Fintype ι] [DecidableEq ι] in
lemma DependsOn.mono {A : (ι → Bool) → Prop} {K K' : Set ι} (h : DependsOn A K) (hK : K ⊆ K') :
    DependsOn A K' := fun x y hxy => h x y fun i hi => hxy i (hK hi)

omit [Fintype ι] [DecidableEq ι] in
lemma DependsOn.and {A B : (ι → Bool) → Prop} {K K' : Set ι} (hA : DependsOn A K)
    (hB : DependsOn B K') : DependsOn (fun x => A x ∧ B x) (K ∪ K') := fun x y hxy =>
  and_congr (hA x y fun i hi => hxy i (Or.inl hi)) (hB x y fun i hi => hxy i (Or.inr hi))

omit [Fintype ι] [DecidableEq ι] in
lemma DependsOn.not {A : (ι → Bool) → Prop} {K : Set ι} (hA : DependsOn A K) :
    DependsOn (fun x => ¬ A x) K := fun x y hxy => not_congr (hA x y hxy)

/-- **Independence.** Events that depend on disjoint sets of coordinates are independent. -/
theorem pr_and {A B : (ι → Bool) → Prop} {K K' : Set ι} (hA : DependsOn A K) (hB : DependsOn B K')
    (hd : Disjoint K K') : pr p (fun x => A x ∧ B x) = pr p A * pr p B := by
  classical
  -- split a state into its coordinates in `K` and the others
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ K) (fun _ : ι => Bool)
  let m : ({i // i ∈ K} → Bool) → ({i // i ∉ K} → Bool) → (ι → Bool) := fun a b => e.symm (a, b)
  have hm_in : ∀ a b (i : ι) (hi : i ∈ K), m a b i = a ⟨i, hi⟩ := fun a b i hi => by
    simp [m, e, Equiv.piEquivPiSubtypeProd, hi]
  have hm_out : ∀ a b (i : ι) (hi : i ∉ K), m a b i = b ⟨i, hi⟩ := fun a b i hi => by
    simp [m, e, Equiv.piEquivPiSubtypeProd, hi]
  let a₀ : {i // i ∈ K} → Bool := fun _ => false
  let b₀ : {i // i ∉ K} → Bool := fun _ => false
  let A' : ({i // i ∈ K} → Bool) → Prop := fun a => A (m a b₀)
  let B' : ({i // i ∉ K} → Bool) → Prop := fun b => B (m a₀ b)
  have hA' : ∀ a b, A (m a b) ↔ A' a := fun a b =>
    hA _ _ fun i hi => by rw [hm_in a b i hi, hm_in a b₀ i hi]
  have hB' : ∀ a b, B (m a b) ↔ B' b := fun a b =>
    hB _ _ fun i hi => by
      have hi' : i ∉ K := fun h => Set.disjoint_left.1 hd h hi
      rw [hm_out a b i hi', hm_out a₀ b i hi']
  let wa : ({i // i ∈ K} → Bool) → ℝ := fun a => ∏ i, af p (a i)
  let wb : ({i // i ∉ K} → Bool) → ℝ := fun b => ∏ i, af p (b i)
  have hw : ∀ a b, wt p (m a b) = wa a * wb b := fun a b => by
    rw [wt, ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ K)]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [hm_in a b i i.property]
    · exact Finset.prod_congr rfl fun i _ => by rw [hm_out a b i i.property]
  -- every sum over states becomes a double sum
  have hsum : ∀ f : (ι → Bool) → ℝ, ∑ x, f x = ∑ a, ∑ b, f (m a b) := fun f => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
  have ha1 : ∑ a, wa a = 1 := sum_wt_eq_one
  have hb1 : ∑ b, wb b = 1 := sum_wt_eq_one
  have hAB : pr p (fun x => A x ∧ B x) =
      (∑ a, if A' a then wa a else 0) * ∑ b, if B' b then wb b else 0 := by
    unfold pr
    rw [hsum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hA', hB', hw]
    split_ifs <;> simp_all
  have hAA : pr p A = ∑ a, if A' a then wa a else 0 := by
    unfold pr
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hA', hw]
    split_ifs
    · rw [← Finset.mul_sum, hb1, mul_one]
    · simp
  have hBB : pr p B = ∑ b, if B' b then wb b else 0 := by
    unfold pr
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hB', hw]
    split_ifs
    · rw [← Finset.sum_mul, ha1, one_mul]
    · simp
  rw [hAB, hAA, hBB]

/-- Prescribing the states of the coordinates in `K`. -/
theorem pr_allEq (K : Finset ι) (c : ι → Bool) :
    pr p (fun x => ∀ i ∈ K, x i = c i) = ∏ i ∈ K, af p (c i) := by
  classical
  unfold pr wt
  have h1 : ∀ i ∈ K, (∑ b : Bool, if (i ∈ K → b = c i) then af p b else 0) = af p (c i) := by
    intro i hi
    cases c i <;> simp [hi]
  have h2 : ∀ i ∈ Kᶜ, (∑ b : Bool, if (i ∈ K → b = c i) then af p b else 0) = 1 := by
    intro i hi
    have : i ∉ K := Finset.mem_compl.1 hi
    simp [this, af]
  calc _ = ∑ x : ι → Bool, ∏ i, (if (i ∈ K → x i = c i) then af p (x i) else 0) :=
        Finset.sum_congr rfl fun x _ => by rw [Fintype.prod_ite_zero]; split_ifs <;> simp_all
    _ = ∏ i, ∑ b : Bool, (if (i ∈ K → b = c i) then af p b else 0) :=
        (Fintype.prod_sum (fun i (b : Bool) => if (i ∈ K → b = c i) then af p b else 0)).symm
    _ = _ := by
        rw [← Finset.prod_mul_prod_compl K, Finset.prod_congr rfl h1, Finset.prod_congr rfl h2,
          Finset.prod_const_one, mul_one]

lemma pr_allFalse (K : Finset ι) : pr p (fun x => ∀ i ∈ K, x i = false) = (1 - p) ^ K.card := by
  rw [pr_allEq K (fun _ => false)]
  simp [af]

lemma pr_allTrue (K : Finset ι) : pr p (fun x => ∀ i ∈ K, x i = true) = p ^ K.card := by
  rw [pr_allEq K (fun _ => true)]
  simp [af]

lemma pr_congr {A B : (ι → Bool) → Prop} (h : ∀ x, A x ↔ B x) : pr p A = pr p B := by
  have : A = B := funext fun x => propext (h x)
  rw [this]

lemma pr_add_not (A : (ι → Bool) → Prop) : pr p A + pr p (fun x => ¬ A x) = 1 := by
  classical
  rw [← pr_true (p := p) (ι := ι)]
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : A x <;> simp [h]

/-- Some coordinate of `K` is present. -/
lemma pr_someTrue (K : Finset ι) :
    pr p (fun x => ∃ i ∈ K, x i = true) = 1 - (1 - p) ^ K.card := by
  have h := pr_add_not (p := p) (fun x => ∃ i ∈ K, x i = true)
  have h2 : pr p (fun x => ¬ ∃ i ∈ K, x i = true) = (1 - p) ^ K.card :=
    (pr_congr (p := p) fun x => (by simp : (¬ ∃ i ∈ K, x i = true) ↔ ∀ i ∈ K, x i = false)).trans
      (pr_allFalse K)
  linarith


omit [Fintype ι] [DecidableEq ι] in
lemma DependsOn.forall_finset {κ : Type*} (J : Finset κ) (B : κ → (ι → Bool) → Prop)
    (Ks : κ → Set ι) (hB : ∀ j ∈ J, DependsOn (B j) (Ks j)) :
    DependsOn (fun x => ∀ j ∈ J, B j x) (⋃ j ∈ J, Ks j) := fun x y hxy =>
  forall₂_congr fun j hj => hB j hj x y fun i hi => hxy i (Set.mem_biUnion hj hi)

/-- **Independence of a finite family** of events on pairwise disjoint sets of coordinates. -/
theorem pr_forall_finset {κ : Type*} (J : Finset κ)
    (B : κ → (ι → Bool) → Prop) (Ks : κ → Set ι) (hB : ∀ j ∈ J, DependsOn (B j) (Ks j))
    (hdisj : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (Ks j) (Ks j')) :
    pr p (fun x => ∀ j ∈ J, B j x) = ∏ j ∈ J, pr p (B j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using pr_true (p := p) (ι := ι)
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, ← ih (fun j' hj' => hB j' (Finset.mem_insert_of_mem hj'))
      (fun a ha b hb hab => hdisj a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb) hab)]
    rw [← pr_and (hB j (Finset.mem_insert_self j J))
      (DependsOn.forall_finset J B Ks fun j' hj' => hB j' (Finset.mem_insert_of_mem hj'))]
    · exact pr_congr fun x => by simp
    · refine Set.disjoint_iUnion₂_right.2 fun j' hj' => ?_
      exact hdisj j (Finset.mem_insert_self j J) j' (Finset.mem_insert_of_mem hj')
        fun h => hj (h ▸ hj')


lemma pr_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {A B : (ι → Bool) → Prop} (h : ∀ x, A x → B x) :
    pr p A ≤ pr p B := by
  classical
  unfold pr
  refine Finset.sum_le_sum fun x _ => ?_
  have hw : 0 ≤ wt p x := Finset.prod_nonneg fun i _ => af_nonneg hp hp1 _
  by_cases hA : A x
  · simp [hA, h x hA]
  · simp only [hA, ↓reduceIte]
    split_ifs <;> simp [hw]

/-! ## The random frame -/

/-- The probability of the random frame is `pr` on the coordinates `Fin n × Fin n`. -/
theorem prob_eq_pr {n : ℕ} (A : Config n → Prop) :
    prob p A = pr p (fun x : Fin n × Fin n → Bool => A (fun u v => x (u, v))) := by
  classical
  unfold prob pr
  refine Fintype.sum_equiv (Equiv.curry (Fin n) (Fin n) Bool).symm _ _ fun E => ?_
  have hw : weight p E = wt p ((Equiv.curry (Fin n) (Fin n) Bool).symm E) := by
    unfold weight rowW wt
    rw [← Fintype.prod_prod_type']
    rfl
  simp only [hw]
  rfl

end Modal.Random
