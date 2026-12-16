import Maths.Random.S062Pair

/-!
# GenSM, part 1: arrow events (prescribed arrows and requirements on arbitrary sets)

The building block of the general second-moment framework (`Maths/Random/GenSM.lean`, which
has the guide). A *specification* `σ : Spec n` consists of

* a support `U` (a finite set of points),
* prescribed present arrows `Pos` and prescribed absent arrows `Neg` (both inside `U × U`),
* finitely many requirements `req r` (`r : Fin R`): "every point `v ∉ O` has an arrow into `X`"
  (`out = true`) or "… receives an arrow from `X`" (`out = false`), with `X ⊆ U` and `O`
  an *arbitrary* set (it may contain points outside `U`, and points of `U` may have
  requirements).

`σ.Holds x`: all prescriptions and all requirements hold. `σ.Core x`: the prescriptions and the
requirements of the points outside `U` (these depend on disjoint sets of arrows).

Main results (all at a fixed `n`, every `0 ≤ p ≤ 1`, `q = 1 - p`):

* `gsm_pr_core`: `Pr(Core σ) = p^{|Pos|} q^{|Neg|} ∏_{v ∉ U} Pr(E_v)`.
* `gsm_pr_holds_ge`: `Pr(Holds σ) ≥ Pr(Core σ) (1 - ∑_{v ∈ U} ∑_{r active at v}
  q^{|H_r(v) \ (Pos ∪ Neg)|})` (requirements of points of the support by a union bound; no
  disjointness of the requirement sets needed).
* `gsm_pr_E_ge`, `gsm_pr_E_eq`: `Pr(E_v) ≥ 1 - ∑_r q^{|X_r|}`, and the exact product when the
  arrow sets of the requirements at `v` are pairwise disjoint.
* `gsm_pr_pair_le`: `Pr(Holds σ ∧ Holds σ') ≤ Pr(Pre σ ∧ Pre σ') ∏_{v ∉ U ∪ U'}
  (Pr(E_v) Pr(E'_v) + ∑_{r, r'} q^{|H_r(v) ∪ H'_{r'}(v)|})`, with
  `gsm_pr_pre_pair`: `Pr(Pre σ ∧ Pre σ') = p^{|Pos ∪ Pos'|} q^{|Neg ∪ Neg'|}` when
  `Pos ∪ Pos'` and `Neg ∪ Neg'` are disjoint (and `0` otherwise, `gsm_pr_pre_pair_zero`).
  A specification without requirements is just a set of prescribed arrows, so the same bound
  covers "`G_ω` and `S'` independent" (`gsm_pr_holds_pre_le`).
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {n : ℕ} {p : ℝ}

local notation "Dep" => Modal.Random.DependsOn

/-- A requirement: every point `v ∉ O` has an arrow into `X` (`out`) or from `X` (`¬ out`). -/
structure Req (n : ℕ) where
  out : Bool
  X : Finset (Fin n)
  O : Finset (Fin n)

/-- The arrows that serve requirement `ρ` at the point `v`. -/
def Req.H (ρ : Req n) (v : Fin n) : Finset (Fin n × Fin n) :=
  if ρ.out then {v} ×ˢ ρ.X else ρ.X ×ˢ {v}

lemma Req.card_H (ρ : Req n) (v : Fin n) : (ρ.H v).card = ρ.X.card := by
  unfold Req.H; split_ifs <;> simp

/-- A specification of a good event. -/
structure Spec (n : ℕ) where
  U : Finset (Fin n)
  Pos : Finset (Fin n × Fin n)
  Neg : Finset (Fin n × Fin n)
  R : ℕ
  req : Fin R → Req n

/-- The structural conditions: prescriptions and requirement sets inside the support, and no
arrow both prescribed present and absent. -/
structure Spec.Valid (σ : Spec n) : Prop where
  pos_sub : σ.Pos ⊆ σ.U ×ˢ σ.U
  neg_sub : σ.Neg ⊆ σ.U ×ˢ σ.U
  X_sub : ∀ r, (σ.req r).X ⊆ σ.U
  disj : Disjoint σ.Pos σ.Neg

/-- The requirements active at `v`. -/
def Spec.act (σ : Spec n) (v : Fin n) : Finset (Fin σ.R) :=
  univ.filter fun r => v ∉ (σ.req r).O

/-- `E_v`: the requirements of the point `v`. -/
def Spec.E (σ : Spec n) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ r ∈ σ.act v, ∃ i ∈ (σ.req r).H v, x i = true

/-- The prescriptions. -/
def Spec.Pre (σ : Spec n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ σ.Pos, x i = true) ∧ ∀ i ∈ σ.Neg, x i = false

/-- The good event of the specification. -/
def Spec.Holds (σ : Spec n) (x : Fin n × Fin n → Bool) : Prop :=
  σ.Pre x ∧ ∀ v, σ.E v x

/-- The prescriptions and the requirements of the points outside the support. -/
def Spec.Core (σ : Spec n) (x : Fin n × Fin n → Bool) : Prop :=
  σ.Pre x ∧ ∀ v ∈ univ \ σ.U, σ.E v x

lemma Spec.holds_core {σ : Spec n} {x} (h : σ.Holds x) : σ.Core x :=
  ⟨h.1, fun v _ => h.2 v⟩

/-! ## Dependence -/

lemma gsm_dep_allTrue {ι : Type*} (K : Finset ι) :
    Dep (fun x : ι → Bool => ∀ i ∈ K, x i = true) ↑K := fun x y h => by
  constructor
  · intro hx i hi; rw [← h i (Finset.mem_coe.2 hi)]; exact hx i hi
  · intro hy i hi; rw [h i (Finset.mem_coe.2 hi)]; exact hy i hi

lemma gsm_H_sub_KK (ρ : Req n) {V : Finset (Fin n)} (hX : ρ.X ⊆ V) (v : Fin n) :
    ρ.H v ⊆ s062KK V v := by
  intro i hi
  unfold Req.H at hi; unfold s062KK
  split_ifs at hi
  · exact mem_union_left _ ((product_subset_product_right hX) hi)
  · exact mem_union_right _ ((product_subset_product_left hX) hi)

lemma gsm_dep_E (σ : Spec n) {V : Finset (Fin n)} (hX : ∀ r, (σ.req r).X ⊆ V) (v : Fin n) :
    Dep (σ.E v) ↑(s062KK V v) := by
  have := DependsOn.forall_finset (σ.act v)
    (fun r x => ∃ i ∈ (σ.req r).H v, x i = true) (fun r => ↑((σ.req r).H v))
    fun r _ => dep_someTrue _
  refine fun x y hxy => ?_
  have h := (this.mono (by
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨r, -, hr⟩ := hi
    exact Finset.mem_coe.2 (gsm_H_sub_KK _ (hX r) v hr))) x y hxy
  simpa [Spec.E] using h

lemma gsm_dep_pre (σ : Spec n) : Dep σ.Pre ↑(σ.Pos ∪ σ.Neg) := by
  have := (gsm_dep_allTrue σ.Pos).and (dep_allFalse σ.Neg)
  rw [Finset.coe_union]; exact this

/-! ## Prescribed arrows -/

/-- `Pr(all of P present, all of N absent) = p^{|P|} q^{|N|}` for disjoint `P`, `N`. -/
lemma gsm_pr_posneg (P N : Finset (Fin n × Fin n)) (h : Disjoint P N) :
    pr p (fun x => (∀ i ∈ P, x i = true) ∧ ∀ i ∈ N, x i = false) =
      p ^ P.card * (1 - p) ^ N.card := by
  rw [pr_and (gsm_dep_allTrue P) (dep_allFalse N) (Finset.disjoint_coe.2 h), pr_allTrue,
    pr_allFalse]

lemma gsm_pr_posneg_zero (P N : Finset (Fin n × Fin n)) (h : ¬ Disjoint P N) :
    pr p (fun x => (∀ i ∈ P, x i = true) ∧ ∀ i ∈ N, x i = false) = 0 := by
  classical
  obtain ⟨i, hiP, hiN⟩ := Finset.not_disjoint_iff.1 h
  have : ∀ x : Fin n × Fin n → Bool,
      ¬ ((∀ i ∈ P, x i = true) ∧ ∀ i ∈ N, x i = false) := fun x ⟨h1, h2⟩ => by
    have := h1 i hiP; rw [h2 i hiN] at this; exact Bool.noConfusion this
  rw [pr_congr fun x => iff_false_intro (this x)]; exact pr_false

lemma gsm_pr_pre (σ : Spec n) (hv : σ.Valid) :
    pr p σ.Pre = p ^ σ.Pos.card * (1 - p) ^ σ.Neg.card :=
  gsm_pr_posneg _ _ hv.disj

/-- The prescriptions of two specifications together. -/
lemma gsm_pr_pre_pair (σ σ' : Spec n) (h : Disjoint (σ.Pos ∪ σ'.Pos) (σ.Neg ∪ σ'.Neg)) :
    pr p (fun x => σ.Pre x ∧ σ'.Pre x) =
      p ^ (σ.Pos ∪ σ'.Pos).card * (1 - p) ^ (σ.Neg ∪ σ'.Neg).card := by
  rw [← gsm_pr_posneg _ _ h]
  exact pr_congr fun x => by
    simp only [Spec.Pre, mem_union]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨fun i hi => hi.elim (a i) (c i), fun i hi => hi.elim (b i) (d i)⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨fun i hi => a i (Or.inl hi), fun i hi => b i (Or.inl hi)⟩,
        fun i hi => a i (Or.inr hi), fun i hi => b i (Or.inr hi)⟩

lemma gsm_pr_pre_pair_zero (σ σ' : Spec n) (h : ¬ Disjoint (σ.Pos ∪ σ'.Pos) (σ.Neg ∪ σ'.Neg)) :
    pr p (fun x => σ.Pre x ∧ σ'.Pre x) = 0 := by
  rw [← gsm_pr_posneg_zero (p := p) _ _ h]
  exact pr_congr fun x => by
    simp only [Spec.Pre, mem_union]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨fun i hi => hi.elim (a i) (c i), fun i hi => hi.elim (b i) (d i)⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨fun i hi => a i (Or.inl hi), fun i hi => b i (Or.inl hi)⟩,
        fun i hi => a i (Or.inr hi), fun i hi => b i (Or.inr hi)⟩

/-! ## Inside and outside -/

/-- **Inside and outside are independent**: an event on the arrows inside `V` and events `B v`
on the arrows at the points `v ∉ V`. -/
theorem gsm_pr_in_out {V : Finset (Fin n)} {A : (Fin n × Fin n → Bool) → Prop}
    (hA : Dep A ↑(V ×ˢ V)) (B : Fin n → (Fin n × Fin n → Bool) → Prop)
    (hB : ∀ v ∉ V, Dep (B v) ↑(s062KK V v)) :
    pr p (fun x => A x ∧ ∀ v ∈ univ \ V, B v x) = pr p A * ∏ v ∈ univ \ V, pr p (B v) := by
  have hVc : ∀ v ∈ univ \ V, v ∉ V := fun v hv => (mem_sdiff.1 hv).2
  have hdep1 : ∀ v ∈ univ \ V, Dep (B v) ↑(s062KK V v) := fun v hv => hB v (hVc v hv)
  have hdep := DependsOn.forall_finset (univ \ V) B (fun v => ↑(s062KK V v)) hdep1
  rw [pr_and hA hdep, pr_forall_finset (univ \ V) B (fun v => ↑(s062KK V v)) hdep1
    (fun v hv w hw h => Finset.disjoint_coe.2 (s062_KK_disj (hVc v hv) (hVc w hw) h))]
  exact Set.disjoint_iUnion₂_right.2 fun v hv =>
    Finset.disjoint_coe.2 (s062_KK_disj_A subset_rfl (hVc v hv))

lemma gsm_pre_sub (σ : Spec n) (hv : σ.Valid) : σ.Pos ∪ σ.Neg ⊆ σ.U ×ˢ σ.U :=
  union_subset hv.pos_sub hv.neg_sub

/-- **The core**: `Pr(Core σ) = p^{|Pos|} q^{|Neg|} ∏_{v ∉ U} Pr(E_v)`. -/
theorem gsm_pr_core (σ : Spec n) (hv : σ.Valid) :
    pr p σ.Core = p ^ σ.Pos.card * (1 - p) ^ σ.Neg.card * ∏ v ∈ univ \ σ.U, pr p (σ.E v) := by
  rw [← gsm_pr_pre σ hv]
  exact gsm_pr_in_out ((gsm_dep_pre σ).mono (Finset.coe_subset.2 (gsm_pre_sub σ hv))) _
    fun v _ => gsm_dep_E σ hv.X_sub v

/-- The core together with prescribed absent arrows `K ⊆ U × U` disjoint from the prescriptions:
`Pr(Core σ ∧ K absent) = Pr(Core σ) q^{|K|}`. -/
theorem gsm_pr_core_absent (σ : Spec n) (hv : σ.Valid) {K : Finset (Fin n × Fin n)}
    (hK : K ⊆ σ.U ×ˢ σ.U) (hKd : Disjoint K (σ.Pos ∪ σ.Neg)) :
    pr p (fun x => σ.Core x ∧ ∀ i ∈ K, x i = false) = pr p σ.Core * (1 - p) ^ K.card := by
  have hdepA : Dep (fun x => σ.Pre x ∧ ∀ i ∈ K, x i = false) ↑(σ.U ×ˢ σ.U) :=
    ((gsm_dep_pre σ).and (dep_allFalse K)).mono (by
      rw [← Finset.coe_union]; exact Finset.coe_subset.2 (union_subset (gsm_pre_sub σ hv) hK))
  have e1 := gsm_pr_in_out (p := p) hdepA σ.E fun v _ => gsm_dep_E σ hv.X_sub v
  have e2 := gsm_pr_in_out (p := p) ((gsm_dep_pre σ).mono
    (Finset.coe_subset.2 (gsm_pre_sub σ hv))) σ.E fun v _ => gsm_dep_E σ hv.X_sub v
  have e3 : pr p (fun x => σ.Pre x ∧ ∀ i ∈ K, x i = false) = pr p σ.Pre * (1 - p) ^ K.card := by
    rw [pr_and (gsm_dep_pre σ) (dep_allFalse K) (Finset.disjoint_coe.2 hKd.symm), pr_allFalse]
  have e4 : pr p (fun x => σ.Core x ∧ ∀ i ∈ K, x i = false) =
      pr p (fun x => (σ.Pre x ∧ ∀ i ∈ K, x i = false) ∧ ∀ v ∈ univ \ σ.U, σ.E v x) :=
    pr_congr fun x => by unfold Spec.Core; tauto
  have e5 : pr p σ.Core = pr p σ.Pre * ∏ v ∈ univ \ σ.U, pr p (σ.E v) := e2
  rw [e4, e1, e3, e5]; ring

/-! ## The probability of one specification -/

/-- **One specification, from below.** -/
theorem gsm_pr_holds_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) (σ : Spec n) (hv : σ.Valid) :
    pr p σ.Core * (1 - ∑ v ∈ σ.U, ∑ r ∈ σ.act v,
      (1 - p) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card) ≤ pr p σ.Holds := by
  classical
  set J := σ.U ×ˢ (univ : Finset (Fin σ.R)) |>.filter fun vr => vr.2 ∈ σ.act vr.1
  set K : Fin n × Fin σ.R → Finset (Fin n × Fin n) :=
    fun vr => (σ.req vr.2).H vr.1 \ (σ.Pos ∪ σ.Neg)
  have hsplit : pr p σ.Core ≤ pr p σ.Holds +
      pr p (fun x => ∃ vr ∈ J, σ.Core x ∧ ∀ i ∈ K vr, x i = false) := by
    refine (pr_mono hp hp1 (B := fun x => σ.Holds x ∨
      ∃ vr ∈ J, σ.Core x ∧ ∀ i ∈ K vr, x i = false) fun x hc => ?_).trans
      (pr_or_le hp hp1 _ _)
    by_cases hall : ∀ v, σ.E v x
    · exact Or.inl ⟨hc.1, hall⟩
    · right
      push Not at hall
      obtain ⟨v, hvE⟩ := hall
      have hvU : v ∈ σ.U := by
        by_contra h; exact hvE (hc.2 v (mem_sdiff.2 ⟨mem_univ _, h⟩))
      simp only [Spec.E, not_forall, not_exists, not_and] at hvE
      obtain ⟨r, hr, hno⟩ := hvE
      refine ⟨(v, r), ?_, hc, fun i hi => ?_⟩
      · simp only [J, mem_filter, mem_product, mem_univ, and_true]; exact ⟨hvU, hr⟩
      · have := hno i (mem_sdiff.1 hi).1; simpa using this
  have hU : pr p (fun x => ∃ vr ∈ J, σ.Core x ∧ ∀ i ∈ K vr, x i = false) ≤
      ∑ vr ∈ J, pr p σ.Core * (1 - p) ^ (K vr).card := by
    refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun vr hvr => le_of_eq ?_)
    refine gsm_pr_core_absent σ hv ?_ sdiff_disjoint
    intro i hi
    have hvr := (mem_filter.1 hvr).1
    have hv1 : vr.1 ∈ σ.U := (mem_product.1 hvr).1
    have hi' := (mem_sdiff.1 hi).1
    unfold Req.H at hi'
    have hX := hv.X_sub vr.2
    split_ifs at hi' <;> simp only [mem_product, mem_singleton] at hi' ⊢
    · exact ⟨hi'.1 ▸ hv1, hX hi'.2⟩
    · exact ⟨hX hi'.1, hi'.2 ▸ hv1⟩
  have hsum : ∑ vr ∈ J, pr p σ.Core * (1 - p) ^ (K vr).card =
      pr p σ.Core * ∑ v ∈ σ.U, ∑ r ∈ σ.act v,
        (1 - p) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card := by
    rw [← Finset.mul_sum]; congr 1
    simp only [J, K]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Spec.act]; rw [Finset.sum_filter]; simp
  rw [mul_sub, mul_one]
  linarith

/-! ## The requirements of one point -/

/-- `Pr(E_v) ≥ 1 - ∑_r q^{|X_r|}` (union bound). -/
theorem gsm_pr_E_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) (σ : Spec n) (v : Fin n) :
    1 - ∑ r ∈ σ.act v, (1 - p) ^ (σ.req r).X.card ≤ pr p (σ.E v) := by
  have h := pr_add_not (p := p) (σ.E v)
  have h2 : pr p (fun x => ¬ σ.E v x) ≤ ∑ r ∈ σ.act v, (1 - p) ^ (σ.req r).X.card := by
    calc pr p (fun x => ¬ σ.E v x)
        ≤ pr p (fun x => ∃ r ∈ σ.act v, ∀ i ∈ (σ.req r).H v, x i = false) :=
          pr_mono hp hp1 fun x hx => by
            simp only [Spec.E, not_forall, not_exists, not_and] at hx
            obtain ⟨r, hr, h⟩ := hx
            exact ⟨r, hr, fun i hi => by simpa using h i hi⟩
      _ ≤ ∑ r ∈ σ.act v, pr p (fun x => ∀ i ∈ (σ.req r).H v, x i = false) :=
          pr_exists_le hp hp1 _ _
      _ = _ := Finset.sum_congr rfl fun r _ => by rw [pr_allFalse, Req.card_H]
  linarith

/-- `Pr(E_v) = ∏_r (1 - q^{|X_r|})` when the arrow sets of the active requirements at `v` are
pairwise disjoint. -/
theorem gsm_pr_E_eq (σ : Spec n) (v : Fin n)
    (hd : ∀ r ∈ σ.act v, ∀ r' ∈ σ.act v, r ≠ r' → Disjoint ((σ.req r).H v) ((σ.req r').H v)) :
    pr p (σ.E v) = ∏ r ∈ σ.act v, (1 - (1 - p) ^ (σ.req r).X.card) := by
  have := pr_req (p := p) (∅ : Finset (Fin n × Fin n)) (σ.act v) (fun r => (σ.req r).H v)
    (fun r _ => disjoint_empty_left _) hd
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, true_and, card_empty, pow_zero,
    one_mul, Req.card_H] at this
  exact this

/-- Two requirements at an outside point `v ∉ V` with `X ⊆ V`, in the same direction and on
disjoint sets, use disjoint arrows; in opposite directions they always do. -/
lemma gsm_H_disj (ρ ρ' : Req n) {v : Fin n} (hv : v ∉ ρ.X)
    (h : ρ.out = ρ'.out → Disjoint ρ.X ρ'.X) : Disjoint (ρ.H v) (ρ'.H v) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  unfold Req.H at h1 h2
  cases ho : ρ.out <;> cases ho' : ρ'.out <;> rw [ho] at h1 <;> rw [ho'] at h2 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, mem_product, mem_singleton] at h1 h2
  · exact Finset.disjoint_left.1 (h (by rw [ho, ho'])) h1.1 h2.1
  · exact hv (h2.1 ▸ h1.1)
  · exact hv (h2.2 ▸ h1.2)
  · exact Finset.disjoint_left.1 (h (by rw [ho, ho'])) h1.2 h2.2

/-! ## Two specifications -/

/-- **One point, two specifications**:
`Pr(E_v ∧ E'_v) ≤ Pr(E_v) Pr(E'_v) + ∑_{r, r'} q^{|H_r(v) ∪ H'_{r'}(v)|}`. -/
theorem gsm_pr_EE_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (σ σ' : Spec n) (v : Fin n) :
    pr p (fun x => σ.E v x ∧ σ'.E v x) ≤ pr p (σ.E v) * pr p (σ'.E v) +
      ∑ r ∈ σ.act v, ∑ r' ∈ σ'.act v,
        (1 - p) ^ ((σ.req r).H v ∪ (σ'.req r').H v).card := by
  have h3 := pr_and_add_or (p := p) (σ.E v) (σ'.E v)
  have h4 := pr_add_not (p := p) (fun x => σ.E v x ∨ σ'.E v x)
  have h5 : pr p (fun x => ¬ (σ.E v x ∨ σ'.E v x)) ≤ ∑ r ∈ σ.act v, ∑ r' ∈ σ'.act v,
      (1 - p) ^ ((σ.req r).H v ∪ (σ'.req r').H v).card := by
    calc pr p (fun x => ¬ (σ.E v x ∨ σ'.E v x))
        ≤ pr p (fun x => ∃ rs ∈ σ.act v ×ˢ σ'.act v,
            ∀ i ∈ (σ.req rs.1).H v ∪ (σ'.req rs.2).H v, x i = false) := by
          refine pr_mono hp hp1 fun x hx => ?_
          simp only [Spec.E, not_or, not_forall, not_exists, not_and] at hx
          obtain ⟨⟨r, hr, h⟩, ⟨r', hr', h'⟩⟩ := hx
          refine ⟨(r, r'), mem_product.2 ⟨hr, hr'⟩, fun i hi => ?_⟩
          rcases mem_union.1 hi with hi | hi
          · simpa using h i hi
          · simpa using h' i hi
      _ ≤ ∑ rs ∈ σ.act v ×ˢ σ'.act v,
            pr p (fun x => ∀ i ∈ (σ.req rs.1).H v ∪ (σ'.req rs.2).H v, x i = false) :=
          pr_exists_le hp hp1 _ _
      _ = _ := by rw [Finset.sum_product]; simp_rw [pr_allFalse]
  have ha := pr_le_one' hp hp1 (σ.E v)
  have hb := pr_le_one' hp hp1 (σ'.E v)
  have ha0 := pr_nonneg hp hp1 (σ.E v)
  have hb0 := pr_nonneg hp hp1 (σ'.E v)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
where
  pr_le_one' (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : (Fin n × Fin n → Bool) → Prop) : pr p A ≤ 1 := by
    have := pr_add_not (p := p) A
    have := pr_nonneg hp hp1 (fun x => ¬ A x)
    linarith

/-- **Two specifications** (the book's Step 1): keep the prescriptions of both and the
requirements of the points outside both supports. -/
theorem gsm_pr_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (σ σ' : Spec n) (hv : σ.Valid)
    (hv' : σ'.Valid) :
    pr p (fun x => σ.Holds x ∧ σ'.Holds x) ≤
      pr p (fun x => σ.Pre x ∧ σ'.Pre x) *
        ∏ v ∈ univ \ (σ.U ∪ σ'.U), (pr p (σ.E v) * pr p (σ'.E v) +
          ∑ r ∈ σ.act v, ∑ r' ∈ σ'.act v,
            (1 - p) ^ ((σ.req r).H v ∪ (σ'.req r').H v).card) := by
  set V := σ.U ∪ σ'.U
  have hmono : pr p (fun x => σ.Holds x ∧ σ'.Holds x) ≤
      pr p (fun x => (σ.Pre x ∧ σ'.Pre x) ∧ ∀ v ∈ univ \ V, σ.E v x ∧ σ'.E v x) :=
    pr_mono hp hp1 fun x ⟨h, h'⟩ => ⟨⟨h.1, h'.1⟩, fun v _ => ⟨h.2 v, h'.2 v⟩⟩
  have hA : Dep (fun x => σ.Pre x ∧ σ'.Pre x) ↑(V ×ˢ V) :=
    ((gsm_dep_pre σ).and (gsm_dep_pre σ')).mono (by
      rw [← Finset.coe_union]
      refine Finset.coe_subset.2 (union_subset ((gsm_pre_sub σ hv).trans ?_)
        ((gsm_pre_sub σ' hv').trans ?_))
      · exact product_subset_product subset_union_left subset_union_left
      · exact product_subset_product subset_union_right subset_union_right)
  have hB : ∀ v ∉ V, Dep (fun x => σ.E v x ∧ σ'.E v x) ↑(s062KK V v) := fun v _ =>
    ((gsm_dep_E σ (fun r => (hv.X_sub r).trans subset_union_left) v).and
      (gsm_dep_E σ' (fun r => (hv'.X_sub r).trans subset_union_right) v)).mono
      (Set.union_subset subset_rfl subset_rfl)
  refine hmono.trans ?_
  rw [gsm_pr_in_out hA _ hB]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
    fun v _ => gsm_pr_EE_le hp hp1 σ σ' v) (pr_nonneg hp hp1 _)

/-- **A specification and prescribed arrows** (for example "`S'` independent"): the special
case of `gsm_pr_pair_le` where the second specification has no requirements. -/
theorem gsm_pr_holds_pre_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (σ σ' : Spec n) (hv : σ.Valid)
    (hv' : σ'.Valid) :
    pr p (fun x => σ.Holds x ∧ σ'.Pre x) ≤
      pr p (fun x => σ.Pre x ∧ σ'.Pre x) * ∏ v ∈ univ \ (σ.U ∪ σ'.U), pr p (σ.E v) := by
  set V := σ.U ∪ σ'.U
  have hmono : pr p (fun x => σ.Holds x ∧ σ'.Pre x) ≤
      pr p (fun x => (σ.Pre x ∧ σ'.Pre x) ∧ ∀ v ∈ univ \ V, σ.E v x) :=
    pr_mono hp hp1 fun x ⟨h, h'⟩ => ⟨⟨h.1, h'⟩, fun v _ => h.2 v⟩
  have hA : Dep (fun x => σ.Pre x ∧ σ'.Pre x) ↑(V ×ˢ V) :=
    ((gsm_dep_pre σ).and (gsm_dep_pre σ')).mono (by
      rw [← Finset.coe_union]
      refine Finset.coe_subset.2 (union_subset ((gsm_pre_sub σ hv).trans ?_)
        ((gsm_pre_sub σ' hv').trans ?_))
      · exact product_subset_product subset_union_left subset_union_left
      · exact product_subset_product subset_union_right subset_union_right)
  refine hmono.trans (le_of_eq ?_)
  exact gsm_pr_in_out hA _ fun v _ =>
    gsm_dep_E σ (fun r => (hv.X_sub r).trans subset_union_left) v

end Modal.GenSM
