import Maths.Statements.S099
import Maths.Statements.S001
import Maths.Modal.RandomFrame

/-!
# S102 (monograph Theorem 4.35, `thm:initial-components`) and S4 (Corollary 4.4,
`cor:kernel-axioms`)

Source: `thesis/statements/102-*.md`, `thesis/statements/004-*.md` and the monograph, chapter 4
(Definition `def:sink`, Theorem `thm:initial-components`, Corollary `cor:converses`,
Corollary `cor:kernel-axioms`).

**Definitions (as in `def:sink`).** Let `ℱ` have a central point `x`. The *absent graph* `D` is
the digraph on the non-central points whose arcs are the absent arrows `a ↛ b` with `a ≠ b`
(`s102Arc`). Reachability in `D` is `Relation.ReflTransGen s102Arc` (`s102Reach`). A *strong
component* is a set `{y ≠ x | c ⇝ y ∧ y ⇝ c}` for a non-central `c` (`IsStrongComponent`); it is
*initial* if no arc of `D` enters it from outside (`IsInitialComponent`) and *terminal* if no arc
leaves it (`IsTerminalComponent`). A *sink* is `IsSink` of S99; a *source* is a non-central point
that sees every non-central point, itself included (`IsSource`).

**S102 (`S102`, `S102_chi`).** If `x` is central and some initial strong component `C` of `D` is
not a single sink (`¬ ∃ s, C = {s} ∧ IsSink RF x s`), then `ℱ` is absent for every `0 < p < 1`,
and `χ_ℱ ∈ ML^as`. `S102_equiv` is the "equivalently" form.

**Proof (verified here).** As in the book: collapsing the non-central points outside `C` to `x` is
an onto p-morphism `ℱ ↠ ℱ_C` (`s102_mapsOnto`), and `ℱ ↠ ℱ_C` with `ℱ_C` absent gives `ℱ` absent
(transfer, here by monotonicity of the probability and `MapsOnto.trans`). The book splits
`|C| ≥ 2` (no sink in `ℱ_C`, S99) and `C = {c}` (`ℱ_C = K₂`, S3). Here both cases go through S99:
no point of `C` is a sink of `ℱ` (`s102_no_sink_in_C`: for `|C| ≥ 2` a point `c ∈ C` is reached by
some other point of `C`, so an arc ends at `c`; for `C = {c}` this is the hypothesis), so by
initiality every `c ∈ C` is missed by some point of `C`, and `ℱ_C` has no sink. (For `C = {c}`,
`ℱ_C` is `K₂` and S99's critical case is S173 with `ℓ = 1`, i.e. `Z_1 = K₂`; so this is the
book's argument up to which theorem is cited.)

**Also verified.**
* `exists_initialComponent`: every frame with a non-central point has an initial strong component
  (a point `c` minimising the number of points that reach it). With it, `S099_of_S102` re-derives
  S99 from S102, confirming the remark that S102 contains the statement of S99 (S102's proof uses
  S99, so this is not a new proof of S99).
* `cor_converses` (`cor:converses`): if some terminal strong component of `D` is not a single
  source, the converse frame `flip RF` is absent; `cor_converses_noSource`: in particular if `ℱ`
  has no source (via `exists_terminalComponent`).
* **S4 (`S004`)**: if `ℱ` has a central point and a kernel, then `χ_ℱ ∈ ML^as \ ML^r`
  (S3 and Corollary 2.4 `chi_notMem_MLr_iff`). Every `0 < p < 1`.

**Not verified:** the counts of `rem:initial-components` and the remark on collapsing sources.
No finding against the source: the book's proof is correct as written.
-/

namespace Modal

open Modal.Random Filter Topology

section graph

variable {S : Type*}

/-- An arc of the **absent graph**: `a`, `b` distinct non-central points with `a ↛ b`. -/
def s102Arc (RF : S → S → Prop) (x : S) (a b : S) : Prop :=
  a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ ¬ RF a b

/-- Reachability in the absent graph (reflexive). -/
def s102Reach (RF : S → S → Prop) (x : S) : S → S → Prop :=
  Relation.ReflTransGen (s102Arc RF x)

/-- A **strong component** of the absent graph: the non-central points mutually reachable with a
non-central `c`. -/
def IsStrongComponent (RF : S → S → Prop) (x : S) (C : Set S) : Prop :=
  ∃ c, c ≠ x ∧ C = {y | y ≠ x ∧ s102Reach RF x c y ∧ s102Reach RF x y c}

/-- An **initial** strong component: no arc of the absent graph enters it from outside. -/
def IsInitialComponent (RF : S → S → Prop) (x : S) (C : Set S) : Prop :=
  IsStrongComponent RF x C ∧ ∀ a b, s102Arc RF x a b → b ∈ C → a ∈ C

/-- A **terminal** strong component: no arc of the absent graph leaves it. -/
def IsTerminalComponent (RF : S → S → Prop) (x : S) (C : Set S) : Prop :=
  IsStrongComponent RF x C ∧ ∀ a b, s102Arc RF x a b → a ∈ C → b ∈ C

/-- A **source**: a non-central point that sees every non-central point, itself included. -/
def IsSource (RF : S → S → Prop) (x s : S) : Prop := s ≠ x ∧ ∀ y, y ≠ x → RF s y

lemma s102_reach_ne {RF : S → S → Prop} {x a b : S} (h : s102Reach RF x a b) (hb : b ≠ x) :
    a ≠ x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head h _ _ => exact h.1

/-- No point of an initial component that is not a single sink is a sink. -/
lemma s102_no_sink_in_C {RF : S → S → Prop} {x : S} {C : Set S}
    (hC : IsInitialComponent RF x C) (hns : ¬ ∃ s, C = {s} ∧ IsSink RF x s) :
    ∀ c ∈ C, ¬ IsSink RF x c := by
  obtain ⟨⟨c0, hc0, rfl⟩, -⟩ := hC
  intro c hc hsink
  by_cases hall : ∀ d, d ≠ x ∧ s102Reach RF x c0 d ∧ s102Reach RF x d c0 → d = c
  · refine hns ⟨c, Set.ext fun d => ⟨fun hd => hall d hd, ?_⟩, hsink⟩
    rintro rfl; exact hc
  · push Not at hall
    obtain ⟨d, ⟨hdx, hd1, hd2⟩, hdc⟩ := hall
    -- `d ⇝ c` with `d ≠ c`: an arc ends at `c`
    have hdc' : s102Reach RF x d c := hd2.trans hc.2.1
    rcases hdc'.cases_tail with h | ⟨a, -, ha⟩
    · exact hdc h.symm
    · exact ha.2.2.2 (hsink.2 a ha.1)

end graph

section transfer

variable {S : Type*}

/-- The frame `ℱ_C`: the central point and the points of `C`. -/
abbrev s102Sub (x : S) (C : Set S) : Type _ := {s : S // s = x ∨ s ∈ C}

/-- Collapsing the non-central points outside an initial component to `x` is an onto
p-morphism `ℱ ↠ ℱ_C`. -/
theorem s102_mapsOnto {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) {C : Set S}
    (hC : IsInitialComponent RF x C) :
    MapsOnto RF (fun a b : s102Sub x C => RF a.val b.val) := by
  classical
  have hCx : ∀ c ∈ C, c ≠ x := by
    obtain ⟨⟨c0, -, rfl⟩, -⟩ := hC
    exact fun c hc => hc.1
  let f : S → s102Sub x C := fun s => if h : s ∈ C then ⟨s, Or.inr h⟩ else ⟨x, Or.inl rfl⟩
  have hf_in : ∀ s (h : s ∈ C), f s = ⟨s, Or.inr h⟩ := fun s h => dite_eq_left h
  have hf_out : ∀ s, s ∉ C → f s = ⟨x, Or.inl rfl⟩ := fun s h => dite_eq_right h
  have hfx : f x = ⟨x, Or.inl rfl⟩ := hf_out x fun h => hCx x h rfl
  refine ⟨f, ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · rintro ⟨t, ht | ht⟩
    · subst ht; exact ⟨t, hfx⟩
    · exact ⟨t, hf_in t ht⟩
  · by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · rw [hf_in u hu, hf_in v hv]; exact huv
      · rw [hf_out v hv]; exact (hx.2 _).2
    · rw [hf_out u hu]; exact (hx.2 _).1
  · obtain ⟨t, ht'⟩ := t
    rcases ht' with htx | htC
    · exact ⟨x, (hx.2 u).2, hfx.trans (Subtype.ext htx.symm)⟩
    · refine ⟨t, ?_, hf_in t htC⟩
      by_cases hu : u ∈ C
      · rw [hf_in u hu] at ht; exact ht
      · by_contra hno
        by_cases hux : u = x
        · exact hno (hux ▸ (hx.2 t).1)
        · have hut : u ≠ t := fun h => hu (h ▸ htC)
          exact hu (hC.2 u t ⟨hux, hCx t htC, hut, hno⟩ htC)

end transfer

section main

variable {S : Type*} [Fintype S]

/-- **S102** (Theorem 4.35): if some initial strong component of the absent graph is not a single
sink, then `ℱ` is absent, for every `0 < p < 1`. -/
theorem S102 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) {C : Set S} (hC : IsInitialComponent RF x C)
    (hns : ¬ ∃ s, C = {s} ∧ IsSink RF x s) : Absent p RF := by
  classical
  obtain ⟨c0, hc0x, hCeq⟩ := hC.1
  have hCx : ∀ c ∈ C, c ≠ x := fun c hc => by rw [hCeq] at hc; exact hc.1
  have hc0C : c0 ∈ C := by rw [hCeq]; exact ⟨hc0x, .refl, .refl⟩
  let T := s102Sub x C
  let RT : T → T → Prop := fun a b => RF a.val b.val
  let xT : T := ⟨x, Or.inl rfl⟩
  have hxT : IsCentral RT xT := ⟨hx.1, fun u => hx.2 u.val⟩
  have hneT : ∃ y : T, y ≠ xT := ⟨⟨c0, Or.inr hc0C⟩, fun h => hc0x (congrArg Subtype.val h)⟩
  have hsinkT : ∀ s : T, ¬ IsSink RT xT s := by
    rintro ⟨s, hs⟩ ⟨hsx, hall⟩
    have hsx' : s ≠ x := fun h => hsx (Subtype.ext h)
    have hsC : s ∈ C := hs.resolve_left hsx'
    -- `s` is not a sink of `ℱ`: some non-central `a` misses it
    have hnot := s102_no_sink_in_C hC hns s hsC
    simp only [IsSink, not_and, not_forall] at hnot
    obtain ⟨a, hax, hna⟩ := hnot hsx'
    -- `a ∈ C`: either `a = s`, or `a ↛ s` is an arc into `C`
    have haC : a ∈ C := by
      by_cases has : a = s
      · exact has ▸ hsC
      · exact hC.2 a s ⟨hax, hsx', has, hna⟩ hsC
    exact hna (hall ⟨a, Or.inr haC⟩ fun h => hax (congrArg Subtype.val h))
  have habsT : Absent p RT := S099 hp0 hp1 hxT hneT hsinkT
  have hon := s102_mapsOnto hx hC
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habsT
    (fun n => prob_nonneg hp0.le hp1.le _)
    (fun n => prob_mono hp0.le hp1.le fun E h => MapsOnto.trans h hon)

/-- **S102**, with `(2.2)`: `χ_ℱ ∈ ML^as`. -/
theorem S102_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) {C : Set S} (hC : IsInitialComponent RF x C)
    (hns : ¬ ∃ s, C = {s} ∧ IsSink RF x s) : chi RF ∈ MLas p S :=
  (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (S102 hp0 hp1 hx hC hns)

/-- **S102**, "equivalently": in a frame that is not absent, every initial strong component of
the absent graph is a single sink. -/
theorem S102_equiv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) (hna : ¬ Absent p RF) {C : Set S} (hC : IsInitialComponent RF x C) :
    ∃ s, C = {s} ∧ IsSink RF x s := by
  by_contra h
  exact hna (S102 hp0 hp1 hx hC h)

omit [Fintype S] in
/-- The component of `c` is initial when `c` minimises the number of points that reach it. -/
lemma s102_initial_of_min [Finite S] {RF : S → S → Prop} {x c : S} (hcx : c ≠ x)
    (hmin : ∀ a, a ≠ x → Set.ncard {z | s102Reach RF x z c} ≤
      Set.ncard {z | s102Reach RF x z a}) :
    IsInitialComponent RF x {y | y ≠ x ∧ s102Reach RF x c y ∧ s102Reach RF x y c} := by
  refine ⟨⟨c, hcx, rfl⟩, fun a b hab hb => ⟨hab.1, ?_, ?_⟩⟩
  · -- `a ⇝ c`, so everything reaching `a` reaches `c`; by minimality the sets are equal
    have hac : s102Reach RF x a c := Relation.ReflTransGen.head hab hb.2.2
    have hsub : {z | s102Reach RF x z a} ⊆ {z | s102Reach RF x z c} :=
      fun z hz => Relation.ReflTransGen.trans hz hac
    have heq := Set.eq_of_subset_of_ncard_le hsub (hmin a hab.1) (Set.toFinite _)
    have : c ∈ {z | s102Reach RF x z c} := Relation.ReflTransGen.refl
    rw [← heq] at this
    exact this
  · exact Relation.ReflTransGen.head hab hb.2.2

omit [Fintype S] in
/-- Every frame with a non-central point has an initial strong component of its absent graph. -/
theorem exists_initialComponent [Finite S] (RF : S → S → Prop) {x : S} (hne : ∃ y, y ≠ x) :
    ∃ C, IsInitialComponent RF x C := by
  classical
  have : Nonempty {y // y ≠ x} := let ⟨y, hy⟩ := hne; ⟨⟨y, hy⟩⟩
  obtain ⟨⟨c, hcx⟩, hc⟩ := Finite.exists_min
    (fun a : {y // y ≠ x} => Set.ncard {z | s102Reach RF x z a.val})
  have hmin : ∀ a, a ≠ x → Set.ncard {z | s102Reach RF x z c} ≤
      Set.ncard {z | s102Reach RF x z a} := fun a hax => hc ⟨a, hax⟩
  exact ⟨_, s102_initial_of_min hcx hmin⟩

/-- S102 contains the statement of S99 (frames without a sink are absent). -/
theorem S099_of_S102 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) (hne : ∃ y, y ≠ x) (hsink : ∀ s, ¬ IsSink RF x s) :
    Absent p RF := by
  obtain ⟨C, hC⟩ := exists_initialComponent RF hne
  exact S102 hp0 hp1 hx hC fun ⟨s, _, hs⟩ => hsink s hs

omit [Fintype S] in
lemma s102_arc_flip {RF : S → S → Prop} {x a b : S} :
    s102Arc (flip RF) x a b ↔ s102Arc RF x b a := by
  simp only [s102Arc, flip]; tauto

omit [Fintype S] in
lemma s102_reach_flip {RF : S → S → Prop} {x a b : S} :
    s102Reach (flip RF) x a b ↔ s102Reach RF x b a := by
  have h : s102Arc (flip RF) x = flip (s102Arc RF x) := by
    ext a b; exact s102_arc_flip
  simp only [s102Reach, h]
  exact Relation.reflTransGen_swap

omit [Fintype S] in
lemma s102_initial_flip {RF : S → S → Prop} {x : S} {C : Set S}
    (hC : IsTerminalComponent RF x C) : IsInitialComponent (flip RF) x C := by
  obtain ⟨⟨c, hcx, rfl⟩, hterm⟩ := hC
  refine ⟨⟨c, hcx, Set.ext fun y => ?_⟩, fun a b hab hb => hterm b a (s102_arc_flip.1 hab) hb⟩
  simp only [Set.mem_ofPred_eq, s102_reach_flip]
  tauto

/-- `cor:converses`: if some terminal strong component of the absent graph of `ℱ` is not a single
source, the converse `ℱ⁻¹ = flip RF` is absent. -/
theorem cor_converses {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) {C : Set S} (hC : IsTerminalComponent RF x C)
    (hns : ¬ ∃ s, C = {s} ∧ IsSource RF x s) : Absent p (flip RF) := by
  refine S102 hp0 hp1 ⟨hx.1, fun u => (hx.2 u).symm⟩ (s102_initial_flip hC) ?_
  rintro ⟨s, hCs, hsx, hall⟩
  exact hns ⟨s, hCs, hsx, hall⟩

omit [Fintype S] in
/-- Every frame with a non-central point has a terminal strong component. -/
theorem exists_terminalComponent [Finite S] (RF : S → S → Prop) {x : S} (hne : ∃ y, y ≠ x) :
    ∃ C, IsTerminalComponent RF x C := by
  obtain ⟨C, ⟨c, hcx, hCeq⟩, hinit⟩ := exists_initialComponent (flip RF) hne
  refine ⟨C, ⟨c, hcx, ?_⟩, fun a b hab ha => hinit b a (s102_arc_flip.2 hab) ha⟩
  rw [hCeq]; ext y
  simp only [Set.mem_ofPred_eq, s102_reach_flip]
  tauto

/-- `cor:converses`, "in particular": if `ℱ` has no source, `ℱ⁻¹` is absent. -/
theorem cor_converses_noSource {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop}
    {x : S} (hx : IsCentral RF x) (hne : ∃ y, y ≠ x) (hsrc : ∀ s, ¬ IsSource RF x s) :
    Absent p (flip RF) := by
  obtain ⟨C, hC⟩ := exists_terminalComponent RF hne
  exact cor_converses hp0 hp1 hx hC fun ⟨s, _, hs⟩ => hsrc s hs

/-- **S4** (Corollary 4.4): if `ℱ ∈ 𝒞` (a finite frame with a central point) has a kernel, then
`χ_ℱ ∈ ML^as \ ML^r`, for every `0 < p < 1`. -/
theorem S004 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) {K : Set S} (hK : IsKernel RF K) :
    chi RF ∈ MLas p S ∧ chi RF ∉ MLr S :=
  ⟨(Random.S003 hp0 hp1 hK).2, (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

end main

end Modal
