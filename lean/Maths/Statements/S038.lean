import Maths.Modal.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# S38 (monograph Lemma 2.10, `lem:set-equations`): a partition is a solution of set equations

**Statement (book).** For a set `S` of points of `𝒢` let `Z(S)` be the set of points with no
arrow into `S`; for a point `t` of `ℱ` let `N_t` be the set of points of `ℱ` with no arrow to `t`.
A family of non-empty disjoint sets `(P_t)_{t ∈ ℱ}` that covers `𝒢` is an `ℱ`-partition iff
`Z(P_t) = ⋃_{c ∈ N_t} P_c` for every point `t` of `ℱ`.

An `ℱ`-partition is the family of fibres of a (surjective) p-morphism `𝒢 ↠ ℱ` (monograph §2.2).

**Formal statement.** `S038`: for any frames `(W, R)` and `(F, RF)` (no finiteness, no central
point: the book's evidence note says the central point plays no role) and `P : F → Set W`
pairwise disjoint and covering `W`,
`(∃ f, IsPMorphism R RF f ∧ ∀ t, P t = f ⁻¹' {t}) ↔ ∀ t, s038Z R (P t) = ⋃ c ∈ N_t, P c`.
Non-emptiness of the parts is not needed for the equivalence; with it the p-morphism is onto
(`S038_mapsOnto`). `S038_mapsOnto_iff` is the form "the cover is a partition iff (1)" with
`MapsOnto`-style surjectivity. The Lean version is proved directly (four lines of set reasoning,
as in the book); the earlier cluster form `s059_mapsOnto` (`Maths/Random/S059Tools.lean`) is the
"if" direction for `Fin n` and configurations, and is not needed here.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

variable {W F : Type*}

/-- `Z(S)`: the points with no arrow into `S`. -/
def s038Z (R : W → W → Prop) (S : Set W) : Set W := {u | ∀ v ∈ S, ¬ R u v}

/-- `N_t`: the points of `ℱ` with no arrow to `t`. -/
def s038N (RF : F → F → Prop) (t : F) : Set F := {c | ¬ RF c t}

/-- The partition conditions of Definition 3.31 (forth and back on clusters): if `c → t`, every
point of `P_c` sees `P_t`; if `c ↛ t`, no point of `P_c` does. -/
def s038PartCond (R : W → W → Prop) (RF : F → F → Prop) (P : F → Set W) : Prop :=
  ∀ c t, (RF c t → ∀ u ∈ P c, ∃ v ∈ P t, R u v) ∧ (¬ RF c t → ∀ u ∈ P c, ∀ v ∈ P t, ¬ R u v)

section

variable {R : W → W → Prop} {RF : F → F → Prop} {P : F → Set W}

/-- For a disjoint cover, the family is the family of fibres of a p-morphism iff the partition
conditions hold. -/
lemma s038_pmorphism_iff (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (hcov : ∀ u, ∃ t, u ∈ P t) :
    (∃ f : W → F, IsPMorphism R RF f ∧ ∀ t, P t = f ⁻¹' {t}) ↔ s038PartCond R RF P := by
  have huniq : ∀ u a b, u ∈ P a → u ∈ P b → a = b := fun u a b ha hb => by
    by_contra h; exact Set.disjoint_left.1 (hdisj a b h) ha hb
  constructor
  · rintro ⟨f, hf, hP⟩ c t
    refine ⟨fun hct u hu => ?_, fun hct u hu v hv huv => ?_⟩
    · rw [hP] at hu
      have hu' : f u = c := hu
      obtain ⟨v, huv, hv⟩ := hf.back u t (hu' ▸ hct)
      exact ⟨v, by rw [hP]; exact hv, huv⟩
    · rw [hP] at hu hv
      have := hf.forth u v huv
      rw [show f u = c from hu, show f v = t from hv] at this
      exact hct this
  · intro hc
    choose f hf using hcov
    have hP : ∀ t, P t = f ⁻¹' {t} := fun t => by
      ext u
      exact ⟨fun h => huniq u _ _ (hf u) h, fun h => (show f u = t from h) ▸ hf u⟩
    refine ⟨f, ⟨fun u v huv => ?_, fun u t ht => ?_⟩, hP⟩
    · by_contra h
      exact (hc (f u) (f v)).2 h u (hf u) v (hf v) huv
    · obtain ⟨v, hv, huv⟩ := (hc (f u) t).1 ht u (hf u)
      exact ⟨v, huv, huniq v _ _ (hf v) hv⟩

/-- For a disjoint cover, the partition conditions are the set equations (1). -/
lemma s038_cond_iff (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (hcov : ∀ u, ∃ t, u ∈ P t) :
    s038PartCond R RF P ↔ ∀ t, s038Z R (P t) = ⋃ c ∈ s038N RF t, P c := by
  have huniq : ∀ u a b, u ∈ P a → u ∈ P b → a = b := fun u a b ha hb => by
    by_contra h; exact Set.disjoint_left.1 (hdisj a b h) ha hb
  constructor
  · intro hc t
    ext u
    obtain ⟨c, hu⟩ := hcov u
    simp only [s038Z, s038N, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hZ
      refine ⟨c, fun hct => ?_, hu⟩
      obtain ⟨v, hv, huv⟩ := (hc c t).1 hct u hu
      exact hZ v hv huv
    · rintro ⟨c', hc't, hu'⟩
      exact (hc c' t).2 hc't u hu'
  · intro hZ c t
    have key : ∀ u ∈ P c, (u ∈ s038Z R (P t) ↔ ¬ RF c t) := by
      intro u hu
      rw [hZ t]
      simp only [s038N, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨c', h1, h2⟩ => huniq u _ _ hu h2 ▸ h1, fun h => ⟨c, h, hu⟩⟩
    refine ⟨fun hct u hu => ?_, fun hct u hu v hv huv => ?_⟩
    · by_contra h
      push Not at h
      exact ((key u hu).1 fun v hv huv => h v hv huv) hct
    · exact ((key u hu).2 hct) v hv huv

/-- **S38 = Lemma 2.10.** A disjoint cover `(P_t)` of `𝒢` is the family of fibres of a p-morphism
`𝒢 → ℱ` iff `Z(P_t) = ⋃_{c ∈ N_t} P_c` for every point `t` of `ℱ`. -/
theorem S038 (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b)) (hcov : ∀ u, ∃ t, u ∈ P t) :
    (∃ f : W → F, IsPMorphism R RF f ∧ ∀ t, P t = f ⁻¹' {t}) ↔
      ∀ t, s038Z R (P t) = ⋃ c ∈ s038N RF t, P c :=
  (s038_pmorphism_iff hdisj hcov).trans (s038_cond_iff hdisj hcov)

/-- With non-empty parts the p-morphism of S38 is onto: a family of non-empty disjoint sets
covering `𝒢` that solves (1) gives `𝒢 ↠ ℱ`. -/
theorem S038_mapsOnto (hne : ∀ t, (P t).Nonempty) (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (hcov : ∀ u, ∃ t, u ∈ P t) (h : ∀ t, s038Z R (P t) = ⋃ c ∈ s038N RF t, P c) :
    MapsOnto R RF := by
  obtain ⟨f, hf, hP⟩ := (S038 hdisj hcov).2 h
  refine ⟨f, fun t => ?_, hf⟩
  obtain ⟨u, hu⟩ := hne t
  rw [hP] at hu
  exact ⟨u, hu⟩

/-- **S38**, the book's form: a family of non-empty disjoint sets covering `𝒢` is an
`ℱ`-partition (the fibres of a surjective p-morphism) iff it solves (1). -/
theorem S038_partition_iff (hne : ∀ t, (P t).Nonempty)
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b)) (hcov : ∀ u, ∃ t, u ∈ P t) :
    (∃ f : W → F, Function.Surjective f ∧ IsPMorphism R RF f ∧ ∀ t, P t = f ⁻¹' {t}) ↔
      ∀ t, s038Z R (P t) = ⋃ c ∈ s038N RF t, P c := by
  rw [← S038 hdisj hcov]
  refine ⟨fun ⟨f, _, hf, hP⟩ => ⟨f, hf, hP⟩, fun ⟨f, hf, hP⟩ => ⟨f, fun t => ?_, hf, hP⟩⟩
  obtain ⟨u, hu⟩ := hne t
  rw [hP] at hu
  exact ⟨u, hu⟩

end

end Modal
