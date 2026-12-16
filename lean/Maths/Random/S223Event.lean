import Maths.Random.S223Dat

/-!
# S223: the configuration `(S, ρ)`, the event `D_Z`, and the product formula

A configuration is a set `S` of `k` points and an injective map `ρ : ι → Fin n` of the roles,
avoiding `S` (`Valid`); `Z = S ∪ ρ(ι)` (`Zs`) and `O = Zᶜ` the outside points. For a state
`x` (`x (u, v)`: the arrow `u → v`):

* `Pre`: the prescribed arrows (the book's (Z1) to (Z4)) on the set `PreSet`, values `pv`;
  `Pre_iff` unfolds it;
* the pattern of an outside point `v`: `bulk v` (an arrow into `S`), `ob v` (arrows to the roles),
  `ib v` (arrows from the roles), on the arrows `Kp v`;
* `ok v`: `v` is bulk or its pattern is not forbidden (the book's (Z5)); `inE v`: not bulk and
  `e₀`-like;
* `D = Pre ∧ ∀ v ∈ O, ok v`.

Results: `card_PreSet` (`|PreSet| = k² + k·(#cin + #cout) + s²`), `pr_Pre`, `pr_pat` (the
probability of a pattern event `(bulk or not) ∧ F (ob, ib)`), `pr_ok`, and the **product
formula** `pr_prod`: `P(Pre ∧ ∀ v ∈ O, F v) = P(Pre) ∏_{v ∈ O} P(F v)` for events `F v` on
`Kp v ∪ Kx v`, with the extra arrows `Kx v` in a column region (arrows into `v` from non-roles)
or a row region (arrows from `v` to outside points).
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Finset

abbrev St (n : ℕ) := Modal.S207.St n

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Dat ι) {n : ℕ}

section defs

variable (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- A configuration. -/
def Valid (k : ℕ) : Prop := S.card = k ∧ Function.Injective ρ ∧ ∀ j, ρ j ∉ S

/-- `Z = S ∪ ρ(ι)`. -/
def Zs : Finset (Fin n) := S ∪ univ.image ρ

/-- The prescribed arrows. -/
def PreSet : Finset (Fin n × Fin n) :=
  S ×ˢ S ∪ (univ.filter fun j => d.cin j = true).biUnion (fun j => S ×ˢ {ρ j}) ∪
    (univ.filter fun j => d.cout j = true).biUnion (fun j => {ρ j} ×ˢ S) ∪
    (univ : Finset (ι × ι)).image (fun p => (ρ p.1, ρ p.2))

/-- The prescribed values. -/
def pv (a : Fin n × Fin n) : Bool :=
  decide (∃ j j', ρ j = a.1 ∧ ρ j' = a.2 ∧ d.A j j' = true)

/-- The prescribed arrows have their prescribed values. -/
def Pre (x : St n) : Prop := ∀ a ∈ PreSet d S ρ, x a = pv d ρ a

/-- Arrows to the roles. -/
def ob (v : Fin n) (x : St n) : ι → Bool := fun j => x (v, ρ j)

/-- Arrows from the roles. -/
def ib (v : Fin n) (x : St n) : ι → Bool := fun j => x (ρ j, v)

/-- An arrow into `S`. -/
def bulk (v : Fin n) (x : St n) : Prop := ∃ a ∈ S, x (v, a) = true

/-- Not forbidden. -/
def ok (v : Fin n) (x : St n) : Prop := bulk S v x ∨ d.forb (ob ρ v x) (ib ρ v x) = false

/-- In `E`: not bulk, `e₀`-like. -/
def inE (v : Fin n) (x : St n) : Prop := ¬ bulk S v x ∧ d.e0like (ob ρ v x)

/-- `D_Z`. -/
def D (x : St n) : Prop := Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok d S ρ v x

/-- The arrows of the pattern of `v`. -/
def Kp (v : Fin n) : Finset (Fin n × Fin n) :=
  ({v} ×ˢ S) ∪ univ.image (fun j => (v, ρ j)) ∪ univ.image (fun j => (ρ j, v))

/-- Column region: arrows into `v` from points that are not roles. -/
def Col (v : Fin n) : Set (Fin n × Fin n) := {a | a.2 = v ∧ a.1 ∉ univ.image ρ}

/-- Row region: arrows from `v` to outside points. -/
def Row (v : Fin n) : Set (Fin n × Fin n) := {a | a.1 = v ∧ a.2 ∉ Zs S ρ}

end defs

variable {d} {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

lemma mem_Zs {u : Fin n} : u ∈ Zs S ρ ↔ u ∈ S ∨ ∃ j, ρ j = u := by
  simp [Zs]

lemma notMem_Zs {u : Fin n} : u ∉ Zs S ρ ↔ u ∉ S ∧ ∀ j, ρ j ≠ u := by
  simp [Zs]

lemma rho_mem_Zs (j : ι) : ρ j ∈ Zs S ρ := mem_Zs.2 (Or.inr ⟨j, rfl⟩)

lemma S_sub_Zs : S ⊆ Zs S ρ := subset_union_left

/-! ## The prescribed arrows -/

section pre

variable (hv : Valid S ρ k)
include hv

lemma pv_rho (j j' : ι) : pv d ρ (ρ j, ρ j') = d.A j j' := by
  unfold pv
  rcases hA : d.A j j' with _ | _
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro a b ha hb
    rw [hv.2.1 ha, hv.2.1 hb, hA]; simp
  · simp only [decide_eq_true_eq]
    exact ⟨j, j', rfl, rfl, hA⟩

lemma pv_of_S1 {a b : Fin n} (ha : a ∈ S) : pv d ρ (a, b) = false := by
  unfold pv
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro j _ h; exact absurd (h ▸ ha) (hv.2.2 j)

lemma pv_of_S2 {a b : Fin n} (hb : b ∈ S) : pv d ρ (a, b) = false := by
  unfold pv
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro _ j' _ h; exact absurd (h ▸ hb) (hv.2.2 j')

/-- The prescribed arrows, unfolded. -/
lemma Pre_iff (x : St n) : Pre d S ρ x ↔
    (∀ a ∈ S, ∀ b ∈ S, x (a, b) = false) ∧
    (∀ j, d.cin j = true → ∀ a ∈ S, x (a, ρ j) = false) ∧
    (∀ j, d.cout j = true → ∀ a ∈ S, x (ρ j, a) = false) ∧
    (∀ j j', x (ρ j, ρ j') = d.A j j') := by
  unfold Pre PreSet
  simp only [mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and, mem_singleton,
    mem_image]
  constructor
  · intro h
    refine ⟨fun a ha b hb => ?_, fun j hj a ha => ?_, fun j hj a ha => ?_, fun j j' => ?_⟩
    · rw [h (a, b) (Or.inl (Or.inl (Or.inl ⟨ha, hb⟩))), pv_of_S1 hv ha]
    · rw [h (a, ρ j) (Or.inl (Or.inl (Or.inr ⟨j, hj, ha, rfl⟩))), pv_of_S1 hv ha]
    · rw [h (ρ j, a) (Or.inl (Or.inr ⟨j, hj, rfl, ha⟩)), pv_of_S2 hv ha]
    · rw [h (ρ j, ρ j') (Or.inr ⟨(j, j'), rfl⟩), pv_rho hv]
  · rintro ⟨h1, h2, h3, h4⟩ ⟨a, b⟩ hab
    rcases hab with ((⟨ha, hb⟩ | ⟨j, hj, ha, hb⟩) | ⟨j, hj, ha, hb⟩) | ⟨⟨j, j'⟩, he⟩
    · rw [h1 a ha b hb, pv_of_S1 hv ha]
    · simp only at hb; subst hb; rw [h2 j hj a ha, pv_of_S1 hv ha]
    · simp only at ha; subst ha; rw [h3 j hj b hb, pv_of_S2 hv hb]
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      rw [h4, pv_rho hv]

omit hv in
lemma PreSet_sub (a : Fin n × Fin n) (ha : a ∈ PreSet d S ρ) : a.1 ∈ Zs S ρ ∧ a.2 ∈ Zs S ρ := by
  unfold PreSet at ha
  simp only [mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and, mem_singleton,
    mem_image] at ha
  rcases ha with ((⟨ha, hb⟩ | ⟨j, -, ha, hb⟩) | ⟨j, -, ha, hb⟩) | ⟨⟨j, j'⟩, he⟩
  · exact ⟨S_sub_Zs ha, S_sub_Zs hb⟩
  · exact ⟨S_sub_Zs ha, hb ▸ rho_mem_Zs j⟩
  · exact ⟨ha ▸ rho_mem_Zs j, S_sub_Zs hb⟩
  · rw [← he]; exact ⟨rho_mem_Zs j, rho_mem_Zs j'⟩

/-- `|PreSet| = k² + k (#cin + #cout) + s²`. -/
lemma card_PreSet : (PreSet d S ρ).card = k ^ 2 +
    k * ((univ.filter fun j => d.cin j = true).card +
      (univ.filter fun j => d.cout j = true).card) + Fintype.card ι ^ 2 := by
  obtain ⟨hk, hinj, hS⟩ := hv
  have hρ : ∀ j, ∀ a ∈ S, ρ j ≠ a := fun j a ha h => hS j (h ▸ ha)
  unfold PreSet
  have d12 : Disjoint (S ×ˢ S) ((univ.filter fun j => d.cin j = true).biUnion
      (fun j => S ×ˢ {ρ j})) := by
    rw [disjoint_left]; intro a h1 h2
    simp only [mem_product, mem_biUnion, mem_singleton] at h1 h2
    obtain ⟨j, -, -, h⟩ := h2
    exact hρ j _ h1.2 h.symm
  have d3 : Disjoint (S ×ˢ S ∪ (univ.filter fun j => d.cin j = true).biUnion
      (fun j => S ×ˢ {ρ j})) ((univ.filter fun j => d.cout j = true).biUnion
      (fun j => {ρ j} ×ˢ S)) := by
    rw [disjoint_left]; intro a h1 h2
    simp only [mem_union, mem_product, mem_biUnion, mem_singleton] at h1 h2
    obtain ⟨j, -, h, -⟩ := h2
    rcases h1 with h1 | ⟨j', -, h1, -⟩
    · exact hρ j _ h1.1 h.symm
    · exact hρ j _ h1 h.symm
  have d4 : Disjoint (S ×ˢ S ∪ (univ.filter fun j => d.cin j = true).biUnion
      (fun j => S ×ˢ {ρ j}) ∪ (univ.filter fun j => d.cout j = true).biUnion
      (fun j => {ρ j} ×ˢ S)) ((univ : Finset (ι × ι)).image (fun p => (ρ p.1, ρ p.2))) := by
    rw [disjoint_left]; intro a h1 h2
    simp only [mem_union, mem_product, mem_biUnion, mem_singleton, mem_image] at h1 h2
    obtain ⟨⟨j, j'⟩, -, rfl⟩ := h2
    rcases h1 with (h1 | ⟨i, -, h1, -⟩) | ⟨i, -, -, h1⟩
    · exact hS j h1.1
    · exact hS j h1
    · exact hS j' h1
  rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d12,
    card_product, card_biUnion, card_biUnion, card_image_of_injective]
  · simp only [card_product, card_singleton, mul_one, one_mul, sum_const, smul_eq_mul, hk,
      card_univ, Fintype.card_prod]
    ring
  · intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hinj h.1) (hinj h.2)
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]; intro a h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hij (hinj (h1.1.symm.trans h2.1))
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]; intro a h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hij (hinj (h1.2.symm.trans h2.2))

end pre

lemma af_half (b : Bool) : af (1 / 2 : ℝ) b = 1 / 2 := by cases b <;> simp [af]; norm_num

lemma pr_Pre : pr (1 / 2) (Pre d S ρ) = (1 / 2) ^ (PreSet d S ρ).card := by
  unfold Pre
  rw [pr_allEq, Finset.prod_congr rfl fun a _ => af_half _, prod_const]

/-! ## Dependence and disjointness -/

lemma dep_Pre : Modal.Random.DependsOn (Pre d S ρ) ↑(PreSet d S ρ) := fun x y h =>
  forall₂_congr fun a ha => by rw [h a ha]

lemma mem_Kp {v : Fin n} {a : Fin n × Fin n} : a ∈ Kp S ρ v ↔
    (a.1 = v ∧ a.2 ∈ S) ∨ (∃ j, a = (v, ρ j)) ∨ ∃ j, a = (ρ j, v) := by
  unfold Kp
  simp only [mem_union, mem_product, mem_singleton, mem_image, mem_univ, true_and]
  constructor
  · rintro ((h | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
  · rintro (h | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩

lemma dep_bulk (v : Fin n) : Modal.Random.DependsOn (bulk S v) ↑(Kp S ρ v) := fun x y h => by
  unfold bulk
  refine exists_congr fun a => and_congr_right fun ha => ?_
  rw [h _ (mem_coe.2 (mem_Kp.2 (Or.inl ⟨rfl, ha⟩)))]

lemma ob_eq {v : Fin n} {x y : St n} (h : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a) :
    ob ρ v x = ob ρ v y := funext fun j => h _ (mem_coe.2 (mem_Kp.2 (Or.inr (Or.inl ⟨j, rfl⟩))))

lemma ib_eq {v : Fin n} {x y : St n} (h : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a) :
    ib ρ v x = ib ρ v y := funext fun j => h _ (mem_coe.2 (mem_Kp.2 (Or.inr (Or.inr ⟨j, rfl⟩))))

lemma dep_ok (v : Fin n) : Modal.Random.DependsOn (ok d S ρ v) ↑(Kp S ρ v) := fun x y h => by
  unfold ok
  rw [ob_eq h, ib_eq h, dep_bulk v x y h]

lemma dep_inE (v : Fin n) : Modal.Random.DependsOn (inE d S ρ v) ↑(Kp S ρ v) := fun x y h => by
  unfold inE
  rw [ob_eq h, dep_bulk v x y h]

/-- A pattern event depends on `Kp v`. -/
lemma dep_pat (v : Fin n) (B : Prop → (ι → Bool) → (ι → Bool) → Prop) :
    Modal.Random.DependsOn (fun x => B (bulk S v x) (ob ρ v x) (ib ρ v x)) ↑(Kp S ρ v) :=
    fun x y h => by
  simp only
  rw [ob_eq h, ib_eq h, propext (dep_bulk v x y h)]

lemma Kp_cases {v : Fin n} {a : Fin n × Fin n} (h : a ∈ Kp S ρ v) :
    (a.1 = v ∧ a.2 ∈ Zs S ρ) ∨ (a.2 = v ∧ a.1 ∈ univ.image ρ) := by
  rcases mem_Kp.1 h with ⟨h1, h2⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨h1, S_sub_Zs h2⟩
  · exact Or.inl ⟨rfl, rho_mem_Zs j⟩
  · exact Or.inr ⟨rfl, mem_image_of_mem ρ (mem_univ j)⟩

lemma image_sub_Zs : univ.image ρ ⊆ Zs S ρ := subset_union_right

lemma disj_Kp_Pre {v : Fin n} (hv : v ∉ Zs S ρ) : Disjoint (Kp S ρ v) (PreSet d S ρ) := by
  rw [disjoint_left]; intro a h1 h2
  have h2' := PreSet_sub a h2
  rcases Kp_cases h1 with ⟨h, -⟩ | ⟨h, -⟩
  · exact hv (h ▸ h2'.1)
  · exact hv (h ▸ h2'.2)

lemma disj_Kp {v v' : Fin n} (hv : v ∉ Zs S ρ) (hv' : v' ∉ Zs S ρ) (h : v ≠ v') :
    Disjoint (Kp S ρ v) (Kp S ρ v') := by
  rw [disjoint_left]; intro a h1 h2
  rcases Kp_cases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases Kp_cases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact h (e1.symm.trans f1)
  · exact hv (e1 ▸ image_sub_Zs f2)
  · exact hv' (f1 ▸ image_sub_Zs e2)
  · exact h (e1.symm.trans f1)

/-- The extra arrows lie in a column region or in a row region. -/
def RegOK (S : Finset (Fin n)) (ρ : ι → Fin n) (Kx : Fin n → Finset (Fin n × Fin n)) : Prop :=
  (∀ v ∉ Zs S ρ, ∀ a ∈ Kx v, a ∈ Col ρ v) ∨ (∀ v ∉ Zs S ρ, ∀ a ∈ Kx v, a ∈ Row S ρ v)

lemma disj_block {Kx : Fin n → Finset (Fin n × Fin n)} (hK : RegOK S ρ Kx) {v v' : Fin n}
    (hv : v ∉ Zs S ρ) (hv' : v' ∉ Zs S ρ) (h : v ≠ v') :
    Disjoint (Kp S ρ v ∪ Kx v) (Kp S ρ v' ∪ Kx v') := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  -- `Kx v` against `Kp v'`
  have hxp : ∀ {w w' : Fin n}, w ∉ Zs S ρ → w' ∉ Zs S ρ → w ≠ w' →
      Disjoint (Kx w) (Kp S ρ w') := by
    intro w w' hw hw' hww
    rw [disjoint_left]; intro a h1 h2
    rcases hK with hK | hK
    · obtain ⟨e1, e2⟩ := hK w hw a h1
      rcases Kp_cases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact hw (e1 ▸ f2)
      · exact hww (e1.symm.trans f1)
    · obtain ⟨e1, e2⟩ := hK w hw a h1
      rcases Kp_cases h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact hww (e1.symm.trans f1)
      · exact hw (e1 ▸ image_sub_Zs f2)
  refine ⟨⟨disj_Kp hv hv' h, (hxp hv' hv h.symm).symm⟩, hxp hv hv' h, ?_⟩
  rw [disjoint_left]; intro a h1 h2
  rcases hK with hK | hK
  · exact h ((hK v hv a h1).1.symm.trans (hK v' hv' a h2).1)
  · exact h ((hK v hv a h1).1.symm.trans (hK v' hv' a h2).1)

lemma disj_block_Pre {Kx : Fin n → Finset (Fin n × Fin n)} (hK : RegOK S ρ Kx) {v : Fin n}
    (hv : v ∉ Zs S ρ) : Disjoint (Kp S ρ v ∪ Kx v) (PreSet d S ρ) := by
  rw [disjoint_union_left]
  refine ⟨disj_Kp_Pre hv, ?_⟩
  rw [disjoint_left]; intro a h1 h2
  have h2' := PreSet_sub a h2
  rcases hK with hK | hK
  · exact hv ((hK v hv a h1).1 ▸ h2'.2)
  · exact hv ((hK v hv a h1).1 ▸ h2'.1)

/-- **The product formula.** -/
theorem pr_prod (F : Fin n → St n → Prop) (Kx : Fin n → Finset (Fin n × Fin n))
    (hK : RegOK S ρ Kx) (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v ∪ Kx v)) :
    pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) =
      pr (1 / 2) (Pre d S ρ) * ∏ v ∈ (Zs S ρ)ᶜ, pr (1 / 2) (F v) := by
  have hall := pr_forall_finset (p := (1 / 2 : ℝ)) (Zs S ρ)ᶜ F (fun v => ↑(Kp S ρ v ∪ Kx v))
    (fun v hv => hF v (mem_compl.1 hv)) (fun v hv v' hv' h => by
      rw [Finset.disjoint_coe]; exact disj_block hK (mem_compl.1 hv) (mem_compl.1 hv') h)
  rw [← hall]
  refine pr_and dep_Pre
    (Modal.Random.DependsOn.forall_finset _ F _ fun v hv => hF v (mem_compl.1 hv)) ?_
  refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
  rw [Finset.disjoint_coe]; exact (disj_block_Pre hK (mem_compl.1 hv)).symm

lemma regOK_empty : RegOK S ρ (fun _ => ∅) := Or.inl fun _ _ a ha => absurd ha (notMem_empty a)

/-! ## Pattern probabilities -/

/-- Prescribing the arrows at distinct coordinates. -/
lemma pr_coords {κ : Type*} [Fintype κ] (e : κ → Fin n × Fin n) (he : Function.Injective e)
    (y : κ → Bool) :
    pr (1 / 2) (fun x : St n => ∀ c, x (e c) = y c) = (1 / 2) ^ Fintype.card κ := by
  classical
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) (univ : Finset κ) (fun c x => x (e c) = y c)
    (fun c => {e c}) (fun c _ x z h => by
      simp only; rw [h (e c) (Set.mem_singleton _)])
    (fun c _ c' _ hcc => Set.disjoint_singleton.2 fun h => hcc (he h))
  rw [pr_congr (B := fun x => ∀ c ∈ (univ : Finset κ), x (e c) = y c) (fun x => by simp), h]
  have h1 : ∀ c, pr (1 / 2) (fun x : St n => x (e c) = y c) = 1 / 2 := by
    intro c
    rw [pr_congr (B := fun x : St n => ∀ a ∈ ({e c} : Finset _), x a = y c) (fun x => by simp),
      pr_allEq, prod_singleton, af_half]
  rw [Finset.prod_congr rfl fun c _ => h1 c, prod_const, card_univ]

/-- The law of the coordinates at distinct places. -/
lemma pr_comp {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → Fin n × Fin n)
    (he : Function.Injective e) (F : (κ → Bool) → Prop) [DecidablePred F] :
    pr (1 / 2) (fun x : St n => F (fun c => x (e c))) =
      (univ.filter F).card * (1 / 2) ^ Fintype.card κ := by
  classical
  have hsplit : pr (1 / 2) (fun x : St n => F (fun c => x (e c))) =
      ∑ y ∈ univ.filter F, pr (1 / 2) (fun x : St n => ∀ c, x (e c) = y c) := by
    unfold pr
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hF : F (fun c => x (e c))
    · rw [Finset.sum_eq_single_of_mem (fun c => x (e c)) (by simpa using hF)]
      · simp [hF]
      · intro y _ hy
        have : ¬ ∀ c, x (e c) = y c := fun h => hy (funext fun c => (h c).symm)
        simp [this]
    · simp only [hF, ↓reduceIte]
      refine (Finset.sum_eq_zero fun y hy => ?_).symm
      have : ¬ ∀ c, x (e c) = y c := fun h => by
        have hy' := (mem_filter.1 hy).2
        have : y = fun c => x (e c) := funext fun c => (h c).symm
        exact hF (this ▸ hy')
      simp [this]
  rw [hsplit, Finset.sum_congr rfl fun y _ => pr_coords e he y, sum_const, nsmul_eq_mul]

end Modal.S223
