import Maths.Random.S227CKey

/-!
# S227C: the failures of `HevC` given the key

Given `D_Z ∧ keyC x = Y` (`CndC Y`), `¬ HevC` implies one of six failures written with the key
(`fail_of_not_HevC`):

1. a point of a class `N_π` or `W_o` misses a class `W_o` (`bndC1`: `2^{-|W_o|}` each);
2. a point of `W` misses a class `N_π` (`bndC2`: `2^{-|N_π|}`);
3. a point of `W` misses a part (`bndC3`: `2 · 2^{-|S_I|}`);
4. no free point of an admissible label that all roles see; 5. none that a given point that is
   not a role sees; 6. a free point with a label with `δ ≥ 1` (`S227CFail2.lean`).

Here also: the event `HMC` (hit the parts in `K`, the classes `N_π`, `π ∉ M`, and `W_o`,
`o ∉ N`; miss all other points of `S` and the classes in `M`, `N`) and its probability
(`pr_HMC_roles_ge`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- The bulk labels `(K, o, M, N)`. -/
abbrev LabC (ι : Type*) :=
  Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool)

variable (S ρ) in
/-- The class `W_o` of a key. -/
noncomputable def Wc0 (Y : KeyC ι n) (o : ι → Bool) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => Y.2 v = some o

variable (S ρ) in
/-- The points of `W` of a key. -/
noncomputable def Wb (Y : KeyC ι n) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => Y.2 v ≠ none

variable (S ρ) in
/-- The free points of a key: an arrow into `S`, not in `W`. -/
noncomputable def Uf (Y : KeyC ι n) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => Y.1.1 v = none ∧ Y.2 v = none

variable (S ρ) in
/-- The points of the classes `W_o`, `o ∈ N`. -/
noncomputable def WB (Y : KeyC ι n) (N : Finset (ι → Bool)) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun c => ∃ o ∈ N, Y.2 c = some o

variable (S ρ) in
/-- `Wmiss` from the key. -/
noncomputable def N0W (Y : KeyC ι n) (v : Fin n) (x : St n) : Finset (ι → Bool) := by
  classical exact univ.filter fun o => ∀ c ∈ Wc0 S ρ Y o, x (v, c) = false

variable (e) in
/-- The admissible bulk labels. -/
noncomputable def TriC (θ : ℝ) : Finset (LabC ι) := by
  classical exact univ.filter fun t => vBlkC e θ t.1 t.2.2.1 t.2.2.2

variable (e) in
/-- The labels `(K, M, N)` with `δ ≥ 1`. -/
noncomputable def BadC (θ : ℝ) :
    Finset (Finset (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool)) := by
  classical exact univ.filter fun t =>
    t.1.Nonempty ∧ t.1 ⊆ parts e.d ∧ t.2.1 ⊆ Pi e.d ∧ 1 ≤ delC e θ t.1 t.2.1 t.2.2

/-- The free points: an arrow into `S`, not in `W`. -/
def freeP (e : Dat7 ι) (S : Finset (Fin n)) (ρ : ι → Fin n) (v : Fin n) (x : St n) : Prop :=
  bulk S v x ∧ ¬ inW e S ρ v x

variable (e S ρ) in
/-- The event of failure 4. -/
def Q5C (Y : KeyC ι n) (t : LabC ι) (v : Fin n) (x : St n) : Prop :=
  freeP e S ρ v x ∧ K0 S Y.1 v x = t.1 ∧ ob ρ v x = t.2.1 ∧ M0 e.d S ρ Y.1 v x = t.2.2.1 ∧
    N0W S ρ Y v x = t.2.2.2 ∧ ∀ j, x (ρ j, v) = true

variable (e S ρ) in
/-- The event of failure 5. -/
def Q6C (Y : KeyC ι n) (w : Fin n) (t : LabC ι) (v : Fin n) (x : St n) : Prop :=
  v ≠ w ∧ freeP e S ρ v x ∧ K0 S Y.1 v x = t.1 ∧ ob ρ v x = t.2.1 ∧
    M0 e.d S ρ Y.1 v x = t.2.2.1 ∧ N0W S ρ Y v x = t.2.2.2 ∧ x (w, v) = true

variable (e S ρ) in
/-- The event of failure 6. -/
def B7C (Y : KeyC ι n) (t : Finset (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool))
    (v : Fin n) (x : St n) : Prop :=
  freeP e S ρ v x ∧ K0 S Y.1 v x = t.1 ∧ M0 e.d S ρ Y.1 v x = t.2.1 ∧ N0W S ρ Y v x = t.2.2

lemma mem_Wc0 {Y : KeyC ι n} {o : ι → Bool} {v : Fin n} :
    v ∈ Wc0 S ρ Y o ↔ v ∉ Zs S ρ ∧ Y.2 v = some o := by
  classical unfold Wc0; simp

lemma mem_Wb {Y : KeyC ι n} {v : Fin n} : v ∈ Wb S ρ Y ↔ v ∉ Zs S ρ ∧ Y.2 v ≠ none := by
  classical unfold Wb; simp

lemma mem_Uf {Y : KeyC ι n} {v : Fin n} :
    v ∈ Uf S ρ Y ↔ v ∉ Zs S ρ ∧ Y.1.1 v = none ∧ Y.2 v = none := by
  classical unfold Uf; simp

lemma mem_WB {Y : KeyC ι n} {N : Finset (ι → Bool)} {c : Fin n} :
    c ∈ WB S ρ Y N ↔ c ∉ Zs S ρ ∧ ∃ o ∈ N, Y.2 c = some o := by
  classical unfold WB; simp

lemma mem_N0W {Y : KeyC ι n} {v : Fin n} {x : St n} {o : ι → Bool} :
    o ∈ N0W S ρ Y v x ↔ ∀ c ∈ Wc0 S ρ Y o, x (v, c) = false := by
  classical unfold N0W; simp

lemma mem_TriC {θ : ℝ} {t : LabC ι} : t ∈ TriC e θ ↔ vBlkC e θ t.1 t.2.2.1 t.2.2.2 := by
  classical unfold TriC; simp

lemma mem_BadC {θ : ℝ} {t : Finset (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool)} :
    t ∈ BadC e θ ↔
      t.1.Nonempty ∧ t.1 ⊆ parts e.d ∧ t.2.1 ⊆ Pi e.d ∧ 1 ≤ delC e θ t.1 t.2.1 t.2.2 := by
  classical unfold BadC; simp

/-! ## The key of a state -/

section keyfacts

variable {Y : KeyC ι n} {x : St n} (hk : keyC e S ρ x = Y)
include hk

lemma key1 : key e.d S ρ x = Y.1 := congrArg Prod.fst hk

lemma Y2_eq {v : Fin n} (hv : v ∉ Zs S ρ) : Y.2 v = wc e S ρ v x := by
  classical
  have : wk e S ρ x = Y.2 := congrArg Prod.snd hk
  rw [← this]; simp [wk, hv]

lemma Y1_eq {v : Fin n} (hv : v ∉ Zs S ρ) : Y.1.1 v = cls S ρ v x := by
  classical
  rw [← key1 hk]; simp [key, Ncls, hv]

lemma Wcl_eq (o : ι → Bool) : Wcl e S ρ o x = Wc0 S ρ Y o := by
  ext v
  rw [mem_Wcl, mem_Wc0]
  constructor
  · rintro ⟨hv, hb, hw, ho⟩
    exact ⟨hv, by rw [Y2_eq hk hv]; exact wc_eq_some.2 ⟨hb, hw, ho⟩⟩
  · rintro ⟨hv, h⟩
    rw [Y2_eq hk hv] at h
    exact ⟨hv, wc_eq_some.1 h⟩

lemma Wmiss_eq (v : Fin n) : Wmiss e S ρ v x = N0W S ρ Y v x := by
  ext o; rw [mem_Wmiss, mem_N0W, Wcl_eq hk]

/-- The keys of a state are consistent: a point of a class `N_π` is in no class `W_o`. -/
lemma key_cons {v : Fin n} (hv : v ∉ Zs S ρ) (h : Y.1.1 v ≠ none) : Y.2 v = none := by
  rw [Y2_eq hk hv, wc_eq_none]
  rw [Y1_eq hk hv, Ne, cls_eq_none] at h
  exact fun h' => h h'.1

lemma mem_Uf_iff {v : Fin n} (hv : v ∉ Zs S ρ) : v ∈ Uf S ρ Y ↔ freeP e S ρ v x := by
  rw [mem_Uf, Y1_eq hk hv, Y2_eq hk hv, cls_eq_none, wc_eq_none]
  unfold freeP
  constructor
  · rintro ⟨-, hb, hw⟩; exact ⟨hb, fun h => hw ⟨hb, h⟩⟩
  · rintro ⟨hb, hw⟩; exact ⟨hv, hb, fun h => hw h.2⟩

end keyfacts

/-! ## The reduction -/

/-- **`¬ HevC` gives one of six failures.** -/
theorem fail_of_not_HevC {θ : ℝ} {Y : KeyC ι n} {x : St n}
    (hC : CndC e S ρ Y x) (hH : ¬ HevC e S ρ θ x) :
    (∃ u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y, ∃ o ∈ (univ : Finset (ι → Bool)),
      ∀ c ∈ Wc0 S ρ Y o, x (u, c) = false) ∨
    (∃ u ∈ Wb S ρ Y, ∃ π ∈ Pi e.d, ∀ c ∈ N0 S ρ Y.1 π, x (u, c) = false) ∨
    (∃ u ∈ Wb S ρ Y, ∃ I ∈ parts e.d, ∀ a ∈ S0 S Y.1 I, x (u, a) = false) ∨
    (∃ t ∈ TriC e θ, ¬ ∃ v ∉ Zs S ρ, Q5C e S ρ Y t v x) ∨
    (∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∃ t ∈ TriC e θ,
      ¬ ∃ v ∉ Zs S ρ, Q6C e S ρ Y w t v x) ∨
    (∃ v ∈ (Zs S ρ)ᶜ, ∃ t ∈ BadC e θ, B7C e S ρ Y t v x) := by
  classical
  obtain ⟨hD, hk⟩ := hC
  have hk1 := key1 hk
  by_contra hno
  simp only [not_or, not_exists, not_and, not_not, not_forall] at hno
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hno
  have inWb : ∀ u ∉ Zs S ρ, bulk S u x → inW e S ρ u x → u ∈ Wb S ρ Y := fun u hu hb hw => by
    rw [mem_Wb, Y2_eq hk hu]
    refine ⟨hu, fun h => ?_⟩
    exact (wc_eq_none.1 h) ⟨hb, hw⟩
  apply hH
  refine ⟨fun u hu h o => ?_, fun u hu hb hw π hπ => ?_, fun u hu hb hw I hI => ?_,
    fun K o M N hKM => ?_, fun w hw K o M N hKM => ?_, fun v hv' hb hw => ?_⟩
  · have hu' : u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y := by
      by_cases hb : bulk S u x
      · rcases h with h | h
        · exact absurd hb h
        · exact mem_union_right _ (inWb u hu hb h)
      · refine mem_union_left _ (mem_Nb.2 ⟨hu, ?_⟩)
        rw [Y1_eq hk hu, Ne, cls_eq_none]; exact hb
    obtain ⟨c, hc, hx⟩ := n1 u hu' o (mem_univ o)
    exact ⟨c, by rw [Wcl_eq hk]; exact hc, by simpa using hx⟩
  · obtain ⟨c, hc, hx⟩ := n2 u (inWb u hu hb hw) π hπ
    exact ⟨c, by rw [Nset_eq hk1]; exact hc, by simpa using hx⟩
  · obtain ⟨a, ha, hx⟩ := n3 u (inWb u hu hb hw) I hI
    obtain ⟨haS, e'⟩ := mem_S0.1 ha
    exact ⟨a, haS, by rw [Spart_eq hk1 haS, e'], by simpa using hx⟩
  · obtain ⟨v, hvZ, hf, hK, ho, hM, hN, hx⟩ := n4 (K, o, M, N) (mem_TriC.2 hKM)
    exact ⟨v, hvZ, hf.1, hf.2, by rw [Kset_eq hk1]; exact hK, ho, by rw [Mset_eq hk1]; exact hM,
      by rw [Wmiss_eq hk]; exact hN, hx⟩
  · obtain ⟨v, hvZ, -, hf, hK, ho, hM, hN, hx⟩ := n5 w (by simpa using hw) (K, o, M, N)
      (mem_TriC.2 hKM)
    exact ⟨v, hvZ, hf.1, hf.2, by rw [Kset_eq hk1]; exact hK, ho, by rw [Mset_eq hk1]; exact hM,
      by rw [Wmiss_eq hk]; exact hN, hx⟩
  · by_contra hlt
    push Not at hlt
    have hmem : (Kset e.d S ρ v x, Mset e.d S ρ v x, Wmiss e S ρ v x) ∈ BadC e θ := by
      rw [mem_BadC]
      refine ⟨?_, fun I hI => ?_, fun π hπ => (mem_Mset.1 hπ).1, hlt⟩
      · obtain ⟨a, ha, hx⟩ := hb
        exact ⟨Spart e.d ρ x a, mem_Kset.2 ⟨a, ha, hx, rfl⟩⟩
      obtain ⟨a, -, -, rfl⟩ := mem_Kset.1 hI
      exact mem_parts.2 (vPart_Spart a)
    have := n6 v (mem_compl.2 hv') _ hmem
    exact this ⟨⟨hb, hw⟩, by rw [← Kset_eq hk1], by rw [← Mset_eq hk1], by rw [← Wmiss_eq hk]⟩

/-! ## The bounds 1 to 3 -/

/-- Failure 1: a point of a class misses a class `W_o`. -/
lemma bndC1 {Y : KeyC ι n} {x₀ : St n} (hy : keyC e S ρ x₀ = Y) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ∃ u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y,
      ∃ o ∈ (univ : Finset (ι → Bool)), ∀ c ∈ Wc0 S ρ Y o, x (u, c) = false) ≤
      pr (1 / 2) (CndC e S ρ Y) * ∑ _u ∈ Nb S ρ Y.1 ∪ Wb S ρ Y,
        ∑ o ∈ (univ : Finset (ι → Bool)), (1 / 2) ^ (Wc0 S ρ Y o).card := by
  refine pr_cndC_exists_le _ _ _ fun u hu => pr_cndC_exists_le _ _ _ fun o _ => ?_
  have hu' : u ∉ Zs S ρ := by
    rcases mem_union.1 hu with h | h
    · exact (mem_Nb.1 h).1
    · exact (mem_Wb.1 h).1
  have h := pr_cndC_miss hy ({u} ×ˢ Wc0 S ρ Y o) (fun c hc => by
    obtain ⟨h1, h2⟩ := mem_product.1 hc
    rw [mem_singleton] at h1
    obtain ⟨c1, c2⟩ := c
    simp only at h1 h2
    subst h1
    exact free_OO hu' (mem_Wc0.1 h2).1)
  rw [card_product, card_singleton, one_mul] at h
  rw [← h]
  exact le_of_eq (pr_congr fun x => by simp)

/-- Failure 2: a point of `W` misses a class `N_π`. -/
lemma bndC2 {Y : KeyC ι n} {x₀ : St n} (hy : keyC e S ρ x₀ = Y) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ∃ u ∈ Wb S ρ Y,
      ∃ π ∈ Pi e.d, ∀ c ∈ N0 S ρ Y.1 π, x (u, c) = false) ≤
      pr (1 / 2) (CndC e S ρ Y) * ∑ _u ∈ Wb S ρ Y,
        ∑ π ∈ Pi e.d, (1 / 2) ^ (N0 S ρ Y.1 π).card := by
  refine pr_cndC_exists_le _ _ _ fun u hu => pr_cndC_exists_le _ _ _ fun π _ => ?_
  have hu' : u ∉ Zs S ρ := (mem_Wb.1 hu).1
  have h := pr_cndC_miss hy ({u} ×ˢ N0 S ρ Y.1 π) (fun c hc => by
    obtain ⟨h1, h2⟩ := mem_product.1 hc
    rw [mem_singleton] at h1
    obtain ⟨c1, c2⟩ := c
    simp only at h1 h2
    subst h1
    exact free_OO hu' (mem_N0.1 h2).1)
  rw [card_product, card_singleton, one_mul] at h
  rw [← h]
  exact le_of_eq (pr_congr fun x => by simp)

lemma GkC_false_of {Y : KeyC ι n} {v : Fin n} (h1 : Y.1.1 v ≠ none) (h2 : Y.2 v ≠ none)
    {x : St n} : ¬ GkC e S ρ Y v x := fun h => by
  have hb := GkC_nb h1 h
  have hw : wc e S ρ v x ≠ none := h.2 ▸ h2
  rw [Ne, wc_eq_none, not_not] at hw
  exact hb hw.1

/-- Failure 3: a point of `W` misses a part. -/
lemma bndC3 (hv : Valid S ρ k) (hk : 1 ≤ k) {Y : KeyC ι n} {x₀ : St n}
    (hy : keyC e S ρ x₀ = Y) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ∃ u ∈ Wb S ρ Y,
      ∃ I ∈ parts e.d, ∀ a ∈ S0 S Y.1 I, x (u, a) = false) ≤
      pr (1 / 2) (CndC e S ρ Y) * ∑ _u ∈ Wb S ρ Y,
        ∑ I ∈ parts e.d, 2 * (1 / 2) ^ (S0 S Y.1 I).card := by
  classical
  refine pr_cndC_exists_le _ _ _ fun u hu => pr_cndC_exists_le _ _ _ fun I _ => ?_
  obtain ⟨hu', hn⟩ := mem_Wb.1 hu
  have hsub : S0 S Y.1 I ⊆ S := fun a ha => (mem_S0.1 ha).1
  refine pr_cndC_pt hv hy hu' (fun x => ∀ a ∈ S0 S Y.1 I, x (u, a) = false) ∅
    (fun a ha => absurd ha (notMem_empty a)) (fun x z h => forall₂_congr fun a ha => by
      rw [h (u, a) (by
        simp only [coe_union, Set.mem_union, mem_coe]
        exact Or.inl (mem_Kp.2 (Or.inl ⟨rfl, hsub ha⟩)))]) ?_
  by_cases h1 : Y.1.1 u = none
  · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hn
    rw [pr_congr (A := fun x => GkC e S ρ Y u x ∧ ∀ a ∈ S0 S Y.1 I, x (u, a) = false)
      (B := fun x => (bulk S u x ∧ inW e S ρ u x ∧ ob ρ u x = o) ∧
        ∀ a ∈ S0 S Y.1 I, x (u, a) = false) (fun x => by rw [GkC_W_iff h1 ho]),
      pr_congr (A := GkC e S ρ Y u) (B := fun x => bulk S u x ∧ inW e S ρ u x ∧ ob ρ u x = o)
        (fun x => GkC_W_iff h1 ho)]
    exact pr_W_miss hv hk hu' o hsub
  · rw [pr_congr (A := fun x => GkC e S ρ Y u x ∧ ∀ a ∈ S0 S Y.1 I, x (u, a) = false)
      (B := fun _ => False) (fun x => ⟨fun h => GkC_false_of h1 hn h.1, False.elim⟩), pr_false]
    exact mul_nonneg (by positivity) (pr_nonneg' _)

/-! ## Hitting the cells of a label and missing the others -/

/-- The index of a cell: a part, a class `N_π` or a class `W_o`. -/
abbrev CellI (ι : Type*) := (ι → Bool) ⊕ (ι → Bool) ⊕ (ι → Bool)

variable (S ρ) in
/-- The cells. -/
noncomputable def cellC (Y : KeyC ι n) : CellI ι → Finset (Fin n)
  | .inl I => S0 S Y.1 I
  | .inr (.inl π) => N0 S ρ Y.1 π
  | .inr (.inr o) => Wc0 S ρ Y o

variable (e) in
/-- The cells that a label hits. -/
def TT (K M N : Finset (ι → Bool)) : Finset (CellI ι) :=
  K.disjSum ((Pi e.d \ M).disjSum (univ \ N))

variable (S ρ) in
/-- The points that a label misses. -/
noncomputable def ZZ (Y : KeyC ι n) (K M N : Finset (ι → Bool)) : Finset (Fin n) :=
  SA S Y.1 K ∪ NB S ρ Y.1 M ∪ WB S ρ Y N

variable (e S ρ) in
/-- Hit the cells of `(K, M, N)`, miss the other points of `S` and the classes in `M`, `N`. -/
def HMC (Y : KeyC ι n) (K M N : Finset (ι → Bool)) (v : Fin n) (x : St n) : Prop :=
  (∀ t ∈ TT e K M N, ∃ c ∈ cellC S ρ Y t, x (v, c) = true) ∧
  ∀ c ∈ ZZ S ρ Y K M N, x (v, c) = false

variable (S ρ) in
/-- The tag of a point: its cell. -/
noncomputable def tagC (Y : KeyC ι n) (c : Fin n) : Option (CellI ι) := by
  classical exact
    if c ∈ S then some (.inl (Y.1.2 c))
    else match Y.1.1 c with
      | some π => some (.inr (.inl π))
      | none => (Y.2 c).map fun o => .inr (.inr o)

/-- The keys in which no point of a class `N_π` lies in a class `W_o`. -/
def ConsK (S : Finset (Fin n)) (ρ : ι → Fin n) (Y : KeyC ι n) : Prop :=
  ∀ v ∉ Zs S ρ, Y.1.1 v ≠ none → Y.2 v = none

lemma tag_of_cell {Y : KeyC ι n} (hc : ConsK S ρ Y) {t : CellI ι} {c : Fin n}
    (h : c ∈ cellC S ρ Y t) : tagC S Y c = some t := by
  classical
  rcases t with I | π | o
  · obtain ⟨h1, h2⟩ := mem_S0.1 h
    simp [tagC, h1, h2]
  · obtain ⟨h1, h2⟩ := mem_N0.1 h
    have h3 : c ∉ S := fun h3 => h1 (S_sub_Zs h3)
    simp [tagC, h3, h2]
  · obtain ⟨h1, h2⟩ := mem_Wc0.1 h
    have h3 : c ∉ S := fun h3 => h1 (S_sub_Zs h3)
    have h4 : Y.1.1 c = none := by
      by_contra h4
      rw [hc c h1 h4] at h2; exact absurd h2 (by simp)
    simp [tagC, h3, h4, h2]

lemma tag_of_ZZ {Y : KeyC ι n} (hc : ConsK S ρ Y) {K M N : Finset (ι → Bool)} {c : Fin n}
    (h : c ∈ ZZ S ρ Y K M N) {t : CellI ι} (ht : t ∈ TT e K M N) : tagC S Y c ≠ some t := by
  classical
  unfold ZZ at h
  rcases mem_union.1 h with h | h
  · rcases mem_union.1 h with h | h
    · obtain ⟨h1, h2⟩ := mem_SA.1 h
      intro h'
      simp only [tagC, h1, if_true, Option.some.injEq] at h'
      subst h'
      exact h2 (inl_mem_disjSum.1 ht)
    · obtain ⟨h1, π, hπ, h2⟩ := mem_NB.1 h
      have h3 : c ∉ S := fun h3 => h1 (S_sub_Zs h3)
      intro h'
      simp only [tagC, h3, if_false, h2, Option.some.injEq] at h'
      subst h'
      exact (mem_sdiff.1 (inl_mem_disjSum.1 (inr_mem_disjSum.1 ht))).2 hπ
  · obtain ⟨h1, o, ho, h2⟩ := mem_WB.1 h
    have h3 : c ∉ S := fun h3 => h1 (S_sub_Zs h3)
    have h4 : Y.1.1 c = none := by
      by_contra h4
      rw [hc c h1 h4] at h2; exact absurd h2 (by simp)
    intro h'
    simp only [tagC, h3, if_false, h4, h2, Option.map_some, Option.some.injEq] at h'
    subst h'
    exact (mem_sdiff.1 (inr_mem_disjSum.1 (inr_mem_disjSum.1 ht))).2 ho

lemma cell_sub {Y : KeyC ι n} {t : CellI ι} {c : Fin n} (h : c ∈ cellC S ρ Y t) :
    c ∈ S ∪ (Zs S ρ)ᶜ := by
  rcases t with I | π | o
  · exact mem_union_left _ (mem_S0.1 h).1
  · exact mem_union_right _ (mem_compl.2 (mem_N0.1 h).1)
  · exact mem_union_right _ (mem_compl.2 (mem_Wc0.1 h).1)

lemma ZZ_sub {Y : KeyC ι n} {K M N : Finset (ι → Bool)} {c : Fin n}
    (h : c ∈ ZZ S ρ Y K M N) : c ∈ S ∪ (Zs S ρ)ᶜ := by
  unfold ZZ at h
  rcases mem_union.1 h with h | h
  · rcases mem_union.1 h with h | h
    · exact mem_union_left _ (mem_SA.1 h).1
    · exact mem_union_right _ (mem_compl.2 (mem_NB.1 h).1)
  · exact mem_union_right _ (mem_compl.2 (mem_WB.1 h).1)

lemma dep_HMC (Y : KeyC ι n) (K M N : Finset (ι → Bool)) (v : Fin n) :
    Modal.Random.DependsOn (HMC e S ρ Y K M N v) ↑(Rv S ρ v) := by
  intro x z h
  have e' : ∀ c ∈ S ∪ (Zs S ρ)ᶜ, x (v, c) = z (v, c) := fun c hc =>
    h (v, c) (mem_coe.2 (mem_product.2 ⟨mem_singleton_self v, hc⟩))
  unfold HMC
  refine and_congr (forall₂_congr fun t _ => exists_congr fun c => and_congr_right fun hc => by
    rw [e' c (cell_sub hc)]) (forall₂_congr fun c hc => by rw [e' c (ZZ_sub hc)])

lemma HMC_imp {Y : KeyC ι n} {K M N : Finset (ι → Bool)} (hK : K.Nonempty) (hM : M ⊆ Pi e.d)
    {v : Fin n} {x : St n} (h : HMC e S ρ Y K M N v x) :
    bulk S v x ∧ K0 S Y.1 v x = K ∧ M0 e.d S ρ Y.1 v x = M ∧ N0W S ρ Y v x = N := by
  obtain ⟨h1, h2⟩ := h
  have hHM : HM (d := e.d) S ρ Y.1 K M v x :=
    ⟨fun I hI => h1 (.inl I) (inl_mem_disjSum.2 hI),
      fun π hπ => h1 (.inr (.inl π)) (inr_mem_disjSum.2 (inl_mem_disjSum.2 hπ)),
      fun c hc => h2 c (mem_union_left _ hc)⟩
  obtain ⟨hb, hK0, hM0⟩ := HM_imp hK hM hHM
  refine ⟨hb, hK0, hM0, ?_⟩
  ext o
  rw [mem_N0W]
  constructor
  · intro hm
    by_contra hoN
    obtain ⟨c, hc, hx⟩ := h1 (.inr (.inr o))
      (inr_mem_disjSum.2 (inr_mem_disjSum.2 (mem_sdiff.2 ⟨mem_univ o, hoN⟩)))
    rw [hm c hc] at hx; exact absurd hx (by simp)
  · intro ho c hc
    exact h2 c (mem_union_right _ (mem_WB.2 ⟨(mem_Wc0.1 hc).1, o, ho, (mem_Wc0.1 hc).2⟩))

variable (e S ρ) in
/-- The lower bound for the probability of a label. -/
noncomputable def c5C (Y : KeyC ι n) (K M N : Finset (ι → Bool)) : ℝ :=
  (1 / 4 : ℝ) ^ Fintype.card ι * ((1 / 2) ^ (TT e K M N).card *
    (1 / 2) ^ (ZZ S ρ Y K M N).card)

lemma c5C_nonneg (Y : KeyC ι n) (K M N : Finset (ι → Bool)) : 0 ≤ c5C e S ρ Y K M N := by
  unfold c5C; positivity

lemma c5C_le_one (Y : KeyC ι n) (K M N : Finset (ι → Bool)) : c5C e S ρ Y K M N ≤ 1 := by
  unfold c5C
  have h1 : (1 / 4 : ℝ) ^ Fintype.card ι ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ (TT e K M N).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (1 / 2 : ℝ) ^ (ZZ S ρ Y K M N).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc _ ≤ (1 : ℝ) * (1 * 1) := by gcongr
    _ = 1 := by ring

/-- **The probability of a label with a given pattern.** -/
lemma pr_HMC_roles_ge (hv : Valid S ρ k) {Y : KeyC ι n} (hc : ConsK S ρ Y)
    {K M N : Finset (ι → Bool)} (hK : K ⊆ parts e.d)
    (hS0 : ∀ I ∈ parts e.d, (S0 S Y.1 I).Nonempty)
    (hN0 : ∀ π ∈ Pi e.d, (N0 S ρ Y.1 π).Nonempty) (hW0 : ∀ o, (Wc0 S ρ Y o).Nonempty)
    {v : Fin n} (hvZ : v ∉ Zs S ρ) (o i : ι → Bool) :
    c5C e S ρ Y K M N ≤
      pr (1 / 2) (fun x => HMC e S ρ Y K M N v x ∧ (ob ρ v x = o ∧ ib ρ v x = i)) := by
  classical
  rw [pr_and (dep_HMC Y K M N v) (dep_roles v (fun o' i' => o' = o ∧ i' = i))
    (Rv_disj_roles hv hvZ), pr_roles hv hvZ (fun o' i' => o' = o ∧ i' = i), shareP_single,
    mul_comm]
  unfold c5C
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := pr_hit_miss_ge (n := n) (TT e K M N) (fun t => {v} ×ˢ cellC S ρ Y t)
    ({v} ×ˢ ZZ S ρ Y K M N)
    (fun t ht => by
      refine (singleton_nonempty v).product ?_
      rcases t with I | π | o'
      · exact hS0 I (hK (inl_mem_disjSum.1 ht))
      · exact hN0 π (mem_sdiff.1 (inl_mem_disjSum.1 (inr_mem_disjSum.1 ht))).1
      · exact hW0 o')
    (fun t _ t' _ htt => by
      rw [disjoint_left]
      intro c h1 h2
      have e1 := tag_of_cell hc (mem_product.1 h1).2
      have e2 := tag_of_cell hc (mem_product.1 h2).2
      exact htt (Option.some.inj (e1.symm.trans e2)))
    (fun t ht => by
      rw [disjoint_left]
      intro c h1 h2
      exact tag_of_ZZ hc (mem_product.1 h2).2 ht (tag_of_cell hc (mem_product.1 h1).2))
  rw [card_product, card_singleton, one_mul] at h
  refine h.trans (pr_mono half_pos' half_le_one' fun x hx => ?_)
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun t ht => ?_, fun c hc' => h2 (v, c) (mem_product.2 ⟨mem_singleton_self v, hc'⟩)⟩
  obtain ⟨c, hc', hx⟩ := h1 t ht
  obtain ⟨c1, c2⟩ := c
  obtain ⟨e1, e2⟩ := mem_product.1 hc'
  rw [mem_singleton] at e1
  simp only at e1 e2
  exact ⟨c2, e2, e1 ▸ hx⟩

end Modal.S227C
