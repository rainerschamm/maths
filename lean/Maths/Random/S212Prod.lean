import Maths.Random.S212Part
import Maths.Random.S207Bad

/-!
# S212: the product structure of `D_σ`

For a configuration `σ = (S, x₀, r)` (`x₀, r ∉ S`, `x₀ ≠ r`) the event `D_σ` is
`Core ∧ cond x₀ ∧ ∀ v ∈ Out, cond v` (`dev_iff`), where `Core` (`A_S`, `R`, `X`) depends on the
arrows `CoreC`, `cond x₀` on `Tx = {x₀ → x₀} ∪ {x₀} × S`, and `cond v` (`v` outside
`S ∪ {x₀, r}`) on the *tile* `Tile v = {x₀ → v, v → x₀, v → r} ∪ {v} × S ∪ S × {v}`. These sets
are pairwise disjoint, so (`pr_split`)

  `P(Core ∧ Ex ∧ ∀ v ∈ Out, E v) = P(Core) P(Ex) ∏_v P(E v)`

for any `Ex` on a set `Jc` of arrows disjoint from `CoreC` and the tiles and any `E v` on
`Tile v`. This gives every computation "given `D_σ`" of the book (the conditional law of
Theorem 211) as an exact identity.
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ}

section defs

variable (S : Finset (Fin n)) (x0 r : Fin n)

open Classical in
/-- The points outside `S ∪ {x₀, r}`. -/
noncomputable def OutF : Finset (Fin n) := univ.filter fun v => Out S x0 r v

/-- The arrows of `Core`. -/
def CoreC : Finset (Fin n × Fin n) := S ×ˢ S ∪ {r} ×ˢ S ∪ S ×ˢ {r} ∪ {(x0, r)}

/-- The arrows of `cond x₀`. -/
def Tx : Finset (Fin n × Fin n) := {(x0, x0)} ∪ {x0} ×ˢ S

/-- The tile of a point outside. -/
def Tile (v : Fin n) : Finset (Fin n × Fin n) :=
  {(x0, v), (v, x0), (v, r)} ∪ {v} ×ˢ S ∪ S ×ˢ {v}

/-- `A_S ∧ R ∧ X`. -/
def Core (x : St n) : Prop :=
  (∀ s ∈ S, ∀ s' ∈ S, x (s, s') = false) ∧ (∀ s ∈ S, x (r, s) = false ∧ x (s, r) = false) ∧
    x (x0, r) = true

/-- The condition of `B` at `v`. -/
def cond (v : Fin n) (x : St n) : Prop := ¬ (x (x0, v) = true ∧ ∀ s ∈ S, x (v, s) = false)

end defs

variable {S : Finset (Fin n)} {x0 r : Fin n}

lemma mem_OutF {v : Fin n} : v ∈ OutF S x0 r ↔ v ∉ S ∧ v ≠ x0 ∧ v ≠ r := by
  classical
  unfold OutF
  rw [Finset.mem_filter]
  simp [Out]

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

include hS0 hxr in
lemma dev_iff (x : St n) :
    Dev S x0 r x ↔ Core S x0 r x ∧ cond S x0 x0 x ∧ ∀ v ∈ OutF S x0 r, cond S x0 v x := by
  unfold Dev Core cond
  constructor
  · rintro ⟨hA, hR, hX, hB⟩
    refine ⟨⟨hA, hR, hX⟩, ?_, fun v hv => ?_⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs, hxs⟩ := hB x0 hS0 hxr h1
      simp [h2 s hs] at hxs
    · rintro ⟨h1, h2⟩
      obtain ⟨hvS, -, hvr⟩ := mem_OutF.1 hv
      obtain ⟨s, hs, hxs⟩ := hB v hvS hvr h1
      simp [h2 s hs] at hxs
  · rintro ⟨⟨hA, hR, hX⟩, h0, hO⟩
    refine ⟨hA, hR, hX, fun v hvS hvr hxv => ?_⟩
    by_contra hc
    push Not at hc
    by_cases hv0 : v = x0
    · subst hv0; exact h0 ⟨hxv, fun s hs => by simpa using hc s hs⟩
    · exact hO v (mem_OutF.2 ⟨hvS, hv0, hvr⟩) ⟨hxv, fun s hs => by simpa using hc s hs⟩

/-! ## Disjointness -/

include hS0 hSr hxr in
lemma disj_Core_Tx : Disjoint (CoreC S x0 r) (Tx S x0) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [CoreC, Tx, mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
  grind

include hS0 hSr hxr in
lemma disj_Core_Tile {v : Fin n} (hv : v ∈ OutF S x0 r) :
    Disjoint (CoreC S x0 r) (Tile S x0 r v) := by
  obtain ⟨h1, h2, h3⟩ := mem_OutF.1 hv
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [CoreC, Tile, mem_union, mem_product, mem_singleton, mem_insert,
    Prod.mk.injEq] at h1 h2
  grind

include hS0 in
lemma disj_Tx_Tile {v : Fin n} (hv : v ∈ OutF S x0 r) : Disjoint (Tx S x0) (Tile S x0 r v) := by
  obtain ⟨h1, h2, h3⟩ := mem_OutF.1 hv
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Tx, Tile, mem_union, mem_product, mem_singleton, mem_insert,
    Prod.mk.injEq] at h1 h2
  grind

lemma disj_Tile {v w : Fin n} (hv : v ∈ OutF S x0 r) (hw : w ∈ OutF S x0 r) (hvw : v ≠ w) :
    Disjoint (Tile S x0 r v) (Tile S x0 r w) := by
  obtain ⟨h1, h2, h3⟩ := mem_OutF.1 hv
  obtain ⟨h4, h5, h6⟩ := mem_OutF.1 hw
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Tile, mem_union, mem_product, mem_singleton, mem_insert,
    Prod.mk.injEq] at h1 h2
  grind

/-! ## Dependence -/

omit hS0 hSr hxr in
lemma dep_Core : Random.DependsOn (Core S x0 r) ↑(CoreC S x0 r) := by
  intro x y h
  have e : ∀ a b, (a, b) ∈ CoreC S x0 r → x (a, b) = y (a, b) := fun a b hab => h _ hab
  unfold Core
  refine and_congr (forall₂_congr fun s hs => forall₂_congr fun s' hs' => ?_)
    (and_congr (forall₂_congr fun s hs => ?_) ?_)
  · rw [e s s' (by simp [CoreC, hs, hs'])]
  · rw [e r s (by simp [CoreC, hs]), e s r (by simp [CoreC, hs])]
  · rw [e x0 r (by simp [CoreC])]

omit hS0 hSr hxr in
lemma dep_cond_x0 : Random.DependsOn (cond S x0 x0) ↑(Tx S x0) := by
  intro x y h
  unfold cond
  rw [h (x0, x0) (by simp [Tx])]
  exact not_congr (and_congr_right fun _ =>
    forall₂_congr fun s hs => by rw [h (x0, s) (by simp [Tx, hs])])

omit hS0 hSr hxr in
lemma dep_cond (v : Fin n) : Random.DependsOn (cond S x0 v) ↑(Tile S x0 r v) := by
  intro x y h
  unfold cond
  rw [h (x0, v) (by simp [Tile])]
  exact not_congr (and_congr_right fun _ =>
    forall₂_congr fun s hs => by rw [h (v, s) (by simp [Tile, hs])])

/-! ## The product formula -/

include hS0 hSr hxr in
/-- **The product formula.** -/
theorem pr_split (Jc : Finset (Fin n × Fin n)) (hJC : Disjoint Jc (CoreC S x0 r))
    (hJT : ∀ v ∈ OutF S x0 r, Disjoint Jc (Tile S x0 r v)) (Ex : St n → Prop)
    (hEx : Random.DependsOn Ex ↑Jc) (E : Fin n → St n → Prop)
    (hE : ∀ v ∈ OutF S x0 r, Random.DependsOn (E v) ↑(Tile S x0 r v)) :
    pr (1 / 2) (fun x => Core S x0 r x ∧ Ex x ∧ ∀ v ∈ OutF S x0 r, E v x) =
      pr (1 / 2) (Core S x0 r) * pr (1 / 2) Ex * ∏ v ∈ OutF S x0 r, pr (1 / 2) (E v) := by
  have hT := Random.DependsOn.forall_finset (OutF S x0 r) E (fun v => ↑(Tile S x0 r v)) hE
  have hprod := pr_forall_finset (p := (1 / 2 : ℝ)) (OutF S x0 r) E (fun v => ↑(Tile S x0 r v)) hE
    (fun v hv w hw h => by rw [Finset.disjoint_coe]; exact disj_Tile hv hw h)
  have d1 : Disjoint (↑(CoreC S x0 r) : Set (Fin n × Fin n))
      (↑Jc ∪ ⋃ v ∈ OutF S x0 r, ↑(Tile S x0 r v)) := by
    refine Set.disjoint_union_right.2 ⟨?_, Set.disjoint_iUnion₂_right.2 fun v hv => ?_⟩
    · rw [Finset.disjoint_coe]; exact hJC.symm
    · rw [Finset.disjoint_coe]; exact disj_Core_Tile hS0 hSr hxr hv
  have d2 : Disjoint (↑Jc : Set (Fin n × Fin n)) (⋃ v ∈ OutF S x0 r, ↑(Tile S x0 r v)) :=
    Set.disjoint_iUnion₂_right.2 fun v hv => by rw [Finset.disjoint_coe]; exact hJT v hv
  rw [pr_and dep_Core (Random.DependsOn.and hEx hT) d1, pr_and hEx hT d2, hprod]
  ring

omit hS0 hSr hxr in
/-- Prescribing a finite set of arrows at `p = 1/2`. -/
lemma pr_presc {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι) (c : ι → Bool) :
    pr (1 / 2) (fun x : ι → Bool => ∀ i ∈ K, x i = c i) = (1 / 2) ^ K.card := by
  rw [pr_allEq]
  have : ∀ i ∈ K, af (1 / 2 : ℝ) (c i) = 1 / 2 := fun i _ => by
    unfold af; cases c i <;> norm_num
  rw [Finset.prod_congr rfl this, Finset.prod_const]

omit hS0 hSr hxr in
lemma dep_presc {ι : Type*} (K : Finset ι) (c : ι → Bool) :
    Random.DependsOn (fun x : ι → Bool => ∀ i ∈ K, x i = c i) ↑K := fun x y h =>
  forall₂_congr fun i hi => by rw [h i hi]

include hS0 hSr hxr in
lemma card_CoreC : (CoreC S x0 r).card = S.card ^ 2 + 2 * S.card + 1 := by
  unfold CoreC
  have h1 : Disjoint (S ×ˢ S) ({r} ×ˢ S) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h h'
    simp only [mem_product, mem_singleton] at h h'; exact hSr (h'.1 ▸ h.1)
  have h2 : Disjoint (S ×ˢ S ∪ {r} ×ˢ S) (S ×ˢ {r}) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h h'
    simp only [mem_union, mem_product, mem_singleton] at h h'
    rcases h with h | h
    · exact hSr (h'.2 ▸ h.2)
    · exact hSr (h.1 ▸ h'.1)
  have h3 : Disjoint (S ×ˢ S ∪ {r} ×ˢ S ∪ S ×ˢ {r}) {(x0, r)} := by
    rw [Finset.disjoint_singleton_right]
    simp only [mem_union, mem_product, mem_singleton, not_or, not_and]
    exact ⟨⟨fun h => absurd h hS0, fun h => absurd h hxr⟩, fun h => absurd h hS0⟩
  rw [card_union_of_disjoint h3, card_union_of_disjoint h2, card_union_of_disjoint h1]
  simp only [card_product, card_singleton]
  ring

include hS0 hSr hxr in
/-- `P(Core) = 2^{-(k² + 2k + 1)}`. -/
lemma pr_Core : pr (1 / 2) (Core S x0 r) = (1 / 2) ^ (S.card ^ 2 + 2 * S.card + 1) := by
  rw [← card_CoreC hS0 hSr hxr, ← pr_presc (CoreC S x0 r) (fun i => decide (i = (x0, r)))]
  refine pr_congr fun x => ?_
  unfold Core CoreC
  simp only [mem_union, mem_product, mem_singleton]
  constructor
  · rintro ⟨hA, hR, hX⟩ ⟨a, b⟩ h
    rcases h with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | h
    · have : (a, b) ≠ (x0, r) := fun h' => hS0 (by simp only [Prod.mk.injEq] at h'; exact h'.1 ▸ ha)
      simp [hA a ha b hb, this]
    · subst ha
      have : (a, b) ≠ (x0, a) := fun h' => hxr (by simp only [Prod.mk.injEq] at h'; exact h'.1.symm)
      simp [(hR b hb).1, this]
    · subst hb
      have : (a, b) ≠ (x0, b) := fun h' => hS0 (by simp only [Prod.mk.injEq] at h'; exact h'.1 ▸ ha)
      simp [(hR a ha).2, this]
    · rw [h]; simp [hX]
  · intro h
    refine ⟨fun s hs s' hs' => ?_, fun s hs => ⟨?_, ?_⟩, ?_⟩
    · have := h (s, s') (Or.inl (Or.inl (Or.inl ⟨hs, hs'⟩)))
      have hne : (s, s') ≠ (x0, r) := fun h' =>
        hS0 (by simp only [Prod.mk.injEq] at h'; exact h'.1 ▸ hs)
      simpa [hne] using this
    · have := h (r, s) (Or.inl (Or.inl (Or.inr ⟨rfl, hs⟩)))
      have hne : (r, s) ≠ (x0, r) := fun h' =>
        hxr (by simp only [Prod.mk.injEq] at h'; exact h'.1.symm)
      simpa [hne] using this
    · have := h (s, r) (Or.inl (Or.inr ⟨hs, rfl⟩))
      have hne : (s, r) ≠ (x0, r) := fun h' =>
        hS0 (by simp only [Prod.mk.injEq] at h'; exact h'.1 ▸ hs)
      simpa [hne] using this
    · simpa using h (x0, r) (Or.inr rfl)

omit hSr hxr in
/-- `P(cond v) = β = 1 - 2^{-k-1}` for `v ∉ S`. -/
lemma pr_cond {v : Fin n} (hv : v ∉ S) : pr (1 / 2) (cond S x0 v) = Modal.S207.beta S.card := by
  set K : Finset (Fin n × Fin n) := {(x0, v)} ∪ {v} ×ˢ S
  have hK : K.card = S.card + 1 := by
    have : Disjoint ({(x0, v)} : Finset (Fin n × Fin n)) ({v} ×ˢ S) := by
      rw [Finset.disjoint_singleton_left]; simp [hv]
    rw [card_union_of_disjoint this]; simp [add_comm]
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St n => ∀ i ∈ K, x i = decide (i = (x0, v)))
  rw [pr_presc, hK] at h
  have e : pr (1 / 2) (cond S x0 v) =
      pr (1 / 2) (fun x : St n => ¬ ∀ i ∈ K, x i = decide (i = (x0, v))) := by
    refine pr_congr fun x => not_congr ?_
    simp only [K, mem_union, mem_singleton, mem_product]
    constructor
    · rintro ⟨h1, h2⟩ i (rfl | ⟨rfl, hs⟩)
      · simp [h1]
      · have : (i.1, i.2) ≠ (x0, i.1) := fun h' => hv (by
          simp only [Prod.mk.injEq] at h'; rw [← h'.2]; exact hs)
        simp [h2 _ hs, this]
    · intro h
      refine ⟨by simpa using h (x0, v) (Or.inl rfl), fun s hs => ?_⟩
      have := h (v, s) (Or.inr ⟨rfl, hs⟩)
      have hne : (v, s) ≠ (x0, v) := fun h' => hv (by
        simp only [Prod.mk.injEq] at h'; rw [← h'.2]; exact hs)
      simpa [hne] using this
  rw [e, Modal.S207.beta]
  linarith

local notation "β" => Modal.S207.beta

include hS0 hSr hxr in
/-- `P(D_σ) = P(Core) β^{1 + |Out|}`. -/
theorem pr_Dev : pr (1 / 2) (Dev S x0 r) =
    pr (1 / 2) (Core S x0 r) * β S.card * β S.card ^ (OutF S x0 r).card := by
  rw [pr_congr (dev_iff hS0 hxr), pr_split hS0 hSr hxr (Tx S x0) (disj_Core_Tx hS0 hSr hxr).symm
    (fun v hv => disj_Tx_Tile hS0 hv) _ dep_cond_x0 _ (fun v _ => dep_cond v), pr_cond hS0,
    Finset.prod_congr rfl fun v hv => pr_cond (mem_OutF.1 hv).1, Finset.prod_const]

include hS0 hSr hxr in
/-- `P(D_σ ∧ M) = P(Core) P(cond x₀ ∧ M) β^{|Out|}` for `M` on `Tx ∪ Jc`. -/
theorem pr_D_x0 (Jc : Finset (Fin n × Fin n)) (hJC : Disjoint Jc (CoreC S x0 r))
    (hJT : ∀ v ∈ OutF S x0 r, Disjoint Jc (Tile S x0 r v)) (M : St n → Prop)
    (hM : Random.DependsOn M ↑(Tx S x0 ∪ Jc)) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ M x) =
      pr (1 / 2) (Core S x0 r) * pr (1 / 2) (fun x => cond S x0 x0 x ∧ M x) *
        β S.card ^ (OutF S x0 r).card := by
  have e : ∀ x, (Dev S x0 r x ∧ M x) ↔ Core S x0 r x ∧ (cond S x0 x0 x ∧ M x) ∧
      ∀ v ∈ OutF S x0 r, cond S x0 v x := fun x => by rw [dev_iff hS0 hxr]; tauto
  have hJ' : Disjoint (Tx S x0 ∪ Jc) (CoreC S x0 r) :=
    Finset.disjoint_union_left.2 ⟨(disj_Core_Tx hS0 hSr hxr).symm, hJC⟩
  rw [pr_congr e, pr_split hS0 hSr hxr (Tx S x0 ∪ Jc) hJ'
    (fun v hv => Finset.disjoint_union_left.2 ⟨disj_Tx_Tile hS0 hv, hJT v hv⟩) _
    (fun x y h => and_congr (dep_cond_x0 x y fun i hi =>
      h i (Finset.mem_coe.2 (Finset.mem_union_left _ hi))) (hM x y h)) _ (fun v _ => dep_cond v),
    Finset.prod_congr rfl fun v hv => pr_cond (mem_OutF.1 hv).1, Finset.prod_const]

lemma beta_pos' (k : ℕ) : 0 < β k := Modal.S207.beta_pos k

include hS0 hSr hxr in
/-- **Tile events given `D_σ`**:
`P(D ∧ J ∧ ∀ v ∈ Y, L v) = P(D) P(J) ∏_{v ∈ Y} P(cond v ∧ L v)/β`. -/
theorem pr_D_tiles (Jc : Finset (Fin n × Fin n)) (hJC : Disjoint Jc (CoreC S x0 r))
    (hJT : ∀ v ∈ OutF S x0 r, Disjoint Jc (Tile S x0 r v)) (hJx : Disjoint (Tx S x0) Jc)
    (J : St n → Prop) (hJ : Random.DependsOn J ↑Jc) (Y : Finset (Fin n))
    (hY : Y ⊆ OutF S x0 r) (L : Fin n → St n → Prop)
    (hL : ∀ v ∈ Y, Random.DependsOn (L v) ↑(Tile S x0 r v)) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ J x ∧ ∀ v ∈ Y, L v x) =
      pr (1 / 2) (Dev S x0 r) * pr (1 / 2) J *
        ∏ v ∈ Y, (pr (1 / 2) (fun x => cond S x0 v x ∧ L v x) / β S.card) := by
  classical
  have e : ∀ x, (Dev S x0 r x ∧ J x ∧ ∀ v ∈ Y, L v x) ↔ Core S x0 r x ∧
      (cond S x0 x0 x ∧ J x) ∧ ∀ v ∈ OutF S x0 r, (cond S x0 v x ∧ (v ∈ Y → L v x)) := by
    intro x
    rw [dev_iff hS0 hxr]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hJ, hL⟩
      exact ⟨h1, ⟨h2, hJ⟩, fun v hv => ⟨h3 v hv, fun hvY => hL v hvY⟩⟩
    · rintro ⟨h1, ⟨h2, hJ⟩, h3⟩
      exact ⟨⟨h1, h2, fun v hv => (h3 v hv).1⟩, hJ, fun v hv => (h3 v (hY hv)).2 hv⟩
  have hJ' : Disjoint (Tx S x0 ∪ Jc) (CoreC S x0 r) :=
    Finset.disjoint_union_left.2 ⟨(disj_Core_Tx hS0 hSr hxr).symm, hJC⟩
  have hE : ∀ v ∈ OutF S x0 r, Random.DependsOn (fun x => cond S x0 v x ∧ (v ∈ Y → L v x))
      ↑(Tile S x0 r v) := by
    intro v hv
    by_cases hvY : v ∈ Y
    · exact fun x y h => and_congr (dep_cond v x y h) (imp_congr_right fun _ => hL v hvY x y h)
    · exact fun x y h => and_congr (dep_cond v x y h) (by simp [hvY])
  rw [pr_congr e, pr_split hS0 hSr hxr (Tx S x0 ∪ Jc) hJ'
    (fun v hv => Finset.disjoint_union_left.2 ⟨disj_Tx_Tile hS0 hv, hJT v hv⟩) _
    (fun x y h => and_congr (dep_cond_x0 x y fun i hi =>
      h i (Finset.mem_coe.2 (Finset.mem_union_left _ hi)))
      (hJ x y fun i hi => h i (Finset.mem_coe.2 (Finset.mem_union_right _ hi)))) _ hE]
  rw [pr_and dep_cond_x0 hJ (by rw [Finset.disjoint_coe]; exact hJx), pr_cond hS0,
    pr_Dev hS0 hSr hxr]
  rw [← Finset.prod_filter_mul_prod_filter_not (OutF S x0 r) (fun v => v ∈ Y)]
  have h1 : (OutF S x0 r).filter (fun v => v ∈ Y) = Y := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hY h, h⟩⟩
  have h2 : ((OutF S x0 r).filter (fun v => v ∉ Y)).card = (OutF S x0 r).card - Y.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hY]
  have e1 : ∏ v ∈ (OutF S x0 r).filter (fun v => v ∈ Y),
      pr (1 / 2) (fun x => cond S x0 v x ∧ (v ∈ Y → L v x)) =
        ∏ v ∈ Y, pr (1 / 2) (fun x => cond S x0 v x ∧ L v x) := by
    rw [h1]
    exact Finset.prod_congr rfl fun v hv => pr_congr fun x => by simp [hv]
  have e2 : ∏ v ∈ (OutF S x0 r).filter (fun v => v ∉ Y),
      pr (1 / 2) (fun x => cond S x0 v x ∧ (v ∈ Y → L v x)) =
        β S.card ^ ((OutF S x0 r).card - Y.card) := by
    rw [← h2, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvY : v ∉ Y := (mem_filter.1 hv).2
    rw [← pr_cond (x0 := x0) (mem_OutF.1 (mem_filter.1 hv).1).1]
    exact pr_congr fun x => by simp [hvY]
  rw [e1, e2, Finset.prod_div_distrib, Finset.prod_const]
  have hβ := beta_pos' S.card
  have hcard : Y.card ≤ (OutF S x0 r).card := Finset.card_le_card hY
  have hpow : β S.card ^ (OutF S x0 r).card =
      β S.card ^ ((OutF S x0 r).card - Y.card) * β S.card ^ Y.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow]
  field_simp

end Modal.S212
