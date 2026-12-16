import Maths.Modal.Congruence
import Maths.Statements.S001
import Maths.Statements.S008
import Maths.Statements.S097
import Maths.Statements.S099

/-!
# S167 (monograph Proposition 2.1, `prop:congruences`): images are quotients by congruences

**Statement (book).** Let `ℱ ∈ 𝒞`.
* (a) The p-morphic images of `ℱ` are, up to isomorphism, the quotients of `ℱ` by its
  congruences, and the block `A` of `x` is a central point of the quotient. In particular every
  p-morphic image of `ℱ` is in `𝒞`.
* (b) A division into blocks `A ∋ x`, `B_1, …, B_r` is a congruence iff (i) every point of `A`
  sees every `B_j`, and (ii) for all `i, j` either every point of `B_i` sees `B_j` or none does.
* (c) For a non-central block `C`, the set `M(C)` of points that do not see `C` is, in a
  congruence, a union of non-central blocks.
* (d) A p-morphic image of `ℱ` with as many points as `ℱ` is isomorphic to `ℱ`.

The statement file adds (d') (the book puts it after Corollary 2.8): `ℱ` is an axiom frame (absent,
with no smaller absent image) iff it is absent and no quotient by a proper congruence (at least
two blocks, fewer blocks than points) is absent; the two special cases (collapsing a set `T` into
`x`; a division into `A` and one block `C`); and a corollary with three necessary conditions for
axiom frames.

**Formal statements.** Congruences are setoids (`IsCongruence`, `Maths/Modal/Congruence.lean`,
where (a)–(d) were already proved in M1; they are restated here under the book's labels).
* (a) `S167a_image` (an onto p-morphism gives a congruence whose quotient is isomorphic to the
  image), `S167a_quotient` (a quotient map is an onto p-morphism and the block of `x` is
  central), `S167a_central` (every image of `ℱ` has a central point).
* (b) `S167b` (`IsCentral.isCongruence_iff`); (c) `S167c`; (d) `S167d` (`iso_of_card`).
* (d') `S167d_axiom`: for `ℱ` on `Fin n` with a central point and `0 < p < 1`,
  `s167Axiom p ℱ ↔ Absent p ℱ ∧ ∀ congruences θ with 2 ≤ |ℱ/θ| < n, ¬ Absent p (ℱ/θ)`.
  The one-block quotient is excluded by `S010` with `S = ∅` (the one-point reflexive frame is
  present), exactly as in the book.
* Special cases: `S167_collapse` (the setoid that collapses `T ∪ {x}` and keeps the other points
  apart is a congruence iff every point of `T` sees every point outside `T`), `S167_twoBlocks`
  (the division into `C` and its complement, `x ∉ C`, is a congruence iff every point outside
  `C` sees `C` and either every point of `C` sees `C` or none does).
* Corollary (axiom frames with `k ≥ 2` non-central points, i.e. `n ≥ 3`): `S167_cor1` (no
  kernel); `S167_cor2` (for a non-empty set `U` of non-central points that misses some
  non-central point and that no absent arrow enters from outside, the frame `ℱ_U` on `{x} ∪ U`
  is not absent; `S167_cor2_sink`: it has a sink, by S99); `S167_cor3` (merging two twins
  `y ≠ y'` gives a frame that is not absent).

**Differences from the book.** Frames for (d') and the corollary are on `Fin n`; `0 < p < 1`
(S1/S3 and S10 are proved there). Not formalised: the "in particular" of corollary item 2 about
initial components (Theorem 102), and the counts.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Filter Topology

section general

variable {W F : Type*} {R : W → W → Prop} {RF : F → F → Prop}

/-- **S167(a)**, images: an onto p-morphism gives a congruence (its fibres) whose quotient is
isomorphic to the image. -/
theorem S167a_image {f : W → F} (hf : IsPMorphism R RF f) (hs : Function.Surjective f) :
    ∃ s : Setoid W, IsCongruence R s ∧ ∃ e : Quotient s ≃ F, FrameIso (quotRel R s) RF e :=
  ⟨Setoid.ker f, hf.ker_congruence, hf.quotient_iso hs⟩

/-- **S167(a)**, quotients: the quotient map of a congruence is an onto p-morphism, and the block
of a central point is a central point of the quotient. -/
theorem S167a_quotient {s : Setoid W} (hc : IsCongruence R s) {x : W} (hx : IsCentral R x) :
    MapsOnto R (quotRel R s) ∧ IsCentral (quotRel R s) (Quotient.mk s x) :=
  ⟨hc.mapsOnto, hx.quotient⟩

/-- **S167(a)**, last sentence: every p-morphic image of a frame with a central point has one. -/
theorem S167a_central {x : W} (hx : IsCentral R x) (h : MapsOnto R RF) : ∃ c, IsCentral RF c := by
  obtain ⟨f, hs, hf⟩ := h
  exact ⟨f x, hx.image hf hs⟩

/-- **S167(b)**. -/
theorem S167b {s : Setoid W} {x : W} (hx : IsCentral R x) :
    IsCongruence R s ↔
      (∀ a v, s a x → ¬ s v x → ∃ v', R a v' ∧ s v v') ∧
      (∀ u u' v, s u u' → ¬ s u x → ¬ s v x → R u v → ∃ v', R u' v' ∧ s v v') :=
  hx.isCongruence_iff

/-- **S167(c)**. -/
theorem S167c {s : Setoid W} {x : W} (hx : IsCentral R x) (hc : IsCongruence R s) (c : W) :
    let M := {u | ¬ ∃ v, R u v ∧ s v c}
    (∀ u u', s u u' → (u ∈ M ↔ u' ∈ M)) ∧ (¬ s c x → ∀ u ∈ M, ¬ s u x) :=
  hx.missers_union_of_blocks hc c

/-- **S167(d)**. -/
theorem S167d [Fintype W] [Fintype F] {f : W → F} (hf : IsPMorphism R RF f)
    (hs : Function.Surjective f) (hcard : Fintype.card W = Fintype.card F) :
    ∃ e : W ≃ F, ⇑e = f ∧ FrameIso R RF e :=
  hf.iso_of_card hs hcard

/-- An isomorphism is an onto p-morphism. -/
lemma s167_iso_mapsOnto (e : W ≃ F) (h : FrameIso R RF e) : MapsOnto R RF :=
  ⟨e, e.surjective, ⟨fun u v huv => (h u v).1 huv, fun u t ht =>
    ⟨e.symm t, (h u (e.symm t)).2 (by simpa using ht), by simp⟩⟩⟩

/-- The inverse of an isomorphism is an isomorphism. -/
lemma s167_iso_symm (e : W ≃ F) (h : FrameIso R RF e) : FrameIso RF R e.symm := fun a b => by
  rw [h]; simp

end general

/-! ## (d'): axiom frames and proper congruences -/

section axiomFrames

variable {p : ℝ}

/-- An axiom frame (monograph §2.3): absent, with no smaller absent p-morphic image. Images are
taken on `Fin k` (every finite frame is isomorphic to one of these). -/
def s167Axiom (p : ℝ) {n : ℕ} (RF : Fin n → Fin n → Prop) : Prop :=
  Absent p RF ∧ ∀ (k : ℕ) (G : Fin k → Fin k → Prop), k < n → MapsOnto RF G → ¬ Absent p G

/-- An axiom frame has no absent image on any finite type with fewer points. -/
lemma s167Axiom.not_absent {n : ℕ} {RF : Fin n → Fin n → Prop} (h : s167Axiom p RF)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {β : Type*} [Finite β] {G : β → β → Prop}
    (hcard : Nat.card β < n) (hon : MapsOnto RF G) : ¬ Absent p G := by
  intro hA
  let e := Finite.equivFin β
  let G' : Fin (Nat.card β) → Fin (Nat.card β) → Prop := fun i j => G (e.symm i) (e.symm j)
  have hiso : FrameIso G G' e := fun u v => by simp [G']
  refine h.2 _ G' hcard (hon.trans (s167_iso_mapsOnto e hiso)) ?_
  exact s097_absent_of_mapsOnto hp0 hp1 (s167_iso_mapsOnto e.symm (s167_iso_symm e hiso)) hA

/-- The frame with one point and a loop (on `Fin 1`) is present, by S10 with `S = ∅`. -/
lemma s167_one_present (hp0 : 0 < p) (hp1 : p < 1) {G : Fin 1 → Fin 1 → Prop} (h : G 0 0) :
    Present p G := by
  classical
  refine Modal.S008.S010 (S := ∅) hp0 hp1 ⟨fun c d _ _ => ?_, fun α _ => ⟨0, by simp, ?_, ?_⟩⟩
  · rwa [Subsingleton.elim c 0, Subsingleton.elim d 0]
  · simp
  · simp

/-- **S167(d')**: `ℱ` is an axiom frame iff it is absent and no quotient by a proper congruence
is absent. -/
theorem S167d_axiom (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} {RF : Fin n → Fin n → Prop} {x : Fin n}
    (hx : IsCentral RF x) :
    s167Axiom p RF ↔ Absent p RF ∧ ∀ s : Setoid (Fin n), IsCongruence RF s →
      2 ≤ Nat.card (Quotient s) → Nat.card (Quotient s) < n → ¬ Absent p (quotRel RF s) := by
  constructor
  · rintro h
    exact ⟨h.1, fun s hs _ hlt => h.not_absent hp0.le hp1.le hlt hs.mapsOnto⟩
  · rintro ⟨hA, hq⟩
    refine ⟨hA, fun k G hk hon hAG => ?_⟩
    obtain ⟨f, hs, hf⟩ := hon
    have hc := hx.image hf hs
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · exact (f x).elim0
      · have hpres := s167_one_present hp0 hp1 (G := G) (by
          rw [Subsingleton.elim (0 : Fin 1) (f x)]; exact hc.1)
        have := tendsto_nhds_unique hpres hAG
        norm_num at this
    · obtain ⟨e, he⟩ := hf.quotient_iso hs
      have hcard : Nat.card (Quotient (Setoid.ker f)) = k := by
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
      refine hq (Setoid.ker f) hf.ker_congruence (by rw [hcard]; exact hk2)
        (by rw [hcard]; exact hk) ?_
      exact s097_absent_of_mapsOnto hp0.le hp1.le (s167_iso_mapsOnto e he) hAG

end axiomFrames

/-! ## The two special cases -/

section special

variable {W : Type*} {R : W → W → Prop} {x : W}

/-- The setoid that collapses `T ∪ {x}` into one block and keeps the other points apart. -/
def s167Collapse (x : W) (T : Set W) : Setoid W where
  r u v := u = v ∨ ((u = x ∨ u ∈ T) ∧ (v = x ∨ v ∈ T))
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩,
    fun h1 h2 => by
      rcases h1 with rfl | ⟨a1, b1⟩
      · exact h2
      · rcases h2 with rfl | ⟨_, b2⟩
        · exact Or.inr ⟨a1, b1⟩
        · exact Or.inr ⟨a1, b2⟩⟩

/-- **Special case 1.** Collapsing a set `T` of points into the block of the central point `x`,
every other point a block of its own, is a congruence iff every point of `T` sees every point
outside `T`. -/
theorem S167_collapse (hx : IsCentral R x) (T : Set W) :
    IsCongruence R (s167Collapse x T) ↔ ∀ a ∈ T, ∀ v ∉ T, R a v := by
  constructor
  · intro hc a ha v hv
    by_cases hvx : v = x
    · subst hvx; exact (hx.2 a).2
    obtain ⟨v', hv', hvv'⟩ := hc x a v (Or.inr ⟨Or.inl rfl, Or.inr ha⟩) (hx.2 v).1
    rcases hvv' with rfl | ⟨h1, _⟩
    · exact hv'
    · exact absurd (h1.resolve_left hvx) hv
  · intro h u u' v huu' huv
    rcases huu' with rfl | ⟨hu, hu'⟩
    · exact ⟨v, huv, Or.inl rfl⟩
    by_cases hvA : v = x ∨ v ∈ T
    · exact ⟨x, (hx.2 u').2, Or.inr ⟨hvA, Or.inl rfl⟩⟩
    push Not at hvA
    refine ⟨v, ?_, Or.inl rfl⟩
    rcases hu' with rfl | hu'
    · exact (hx.2 v).1
    · exact h u' hu' v hvA.2

/-- The division into a set `C` and its complement. -/
def s167Two (C : Set W) : Setoid W where
  r u v := (u ∈ C ↔ v ∈ C)
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- **Special case 2.** For a frame with a central point `x ∉ C`, `C` non-empty, the division
into `C` and its complement `A` is a congruence iff every point of `A` sees `C`, and either
every point of `C` sees `C` or none does. -/
theorem S167_twoBlocks (hx : IsCentral R x) {C : Set W} (hCne : C.Nonempty) (hxC : x ∉ C) :
    IsCongruence R (s167Two C) ↔ (∀ a ∉ C, ∃ c ∈ C, R a c) ∧
      ((∀ c ∈ C, ∃ c' ∈ C, R c c') ∨ (∀ c ∈ C, ∀ c' ∈ C, ¬ R c c')) := by
  constructor
  · intro hc
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨c, hcC⟩ := hCne
      obtain ⟨v', hv', hcv'⟩ := hc x a c (show x ∈ C ↔ a ∈ C by simp [hxC, ha]) (hx.2 c).1
      exact ⟨v', (hcv' : c ∈ C ↔ v' ∈ C).1 hcC, hv'⟩
    · by_cases hall : ∀ c ∈ C, ∀ c' ∈ C, ¬ R c c'
      · exact Or.inr hall
      push Not at hall
      obtain ⟨c, hcC, c', hc'C, hcc'⟩ := hall
      refine Or.inl fun d hd => ?_
      obtain ⟨v', hv', hcv'⟩ := hc c d c' (show c ∈ C ↔ d ∈ C by simp [hcC, hd]) hcc'
      exact ⟨v', (hcv' : c' ∈ C ↔ v' ∈ C).1 hc'C, hv'⟩
  · rintro ⟨hA, hC⟩ u u' v (huu' : u ∈ C ↔ u' ∈ C) huv
    by_cases hv : v ∈ C
    · by_cases hu' : u' ∈ C
      · rcases hC with hC | hC
        · obtain ⟨c', hc', h⟩ := hC u' hu'
          exact ⟨c', h, show v ∈ C ↔ c' ∈ C by simp [hv, hc']⟩
        · exact absurd huv (hC u (huu'.2 hu') v hv)
      · obtain ⟨c, hc, h⟩ := hA u' hu'
        exact ⟨c, h, show v ∈ C ↔ c ∈ C by simp [hv, hc]⟩
    · exact ⟨x, (hx.2 u').2, show v ∈ C ↔ x ∈ C by simp [hv, hxC]⟩

end special

/-! ## The corollary: necessary conditions for axiom frames -/

section corollary

variable {p : ℝ} {n : ℕ} {RF : Fin n → Fin n → Prop} {x : Fin n}

/-- **Corollary, item 1**: an axiom frame with at least two non-central points has no kernel. -/
theorem S167_cor1 (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral RF x) (hn : 3 ≤ n)
    (h : s167Axiom p RF) : ¬ ∃ C, IsKernel RF C := by
  rintro ⟨C, hC⟩
  have hon : MapsOnto RF K2 := (mapsOnto_K2_iff hx.twoStepComplete).2 ⟨C, hC⟩
  have hK : IsKernel K2 {false} := ⟨⟨false, rfl⟩, by simp [K2], fun u hu => ⟨false, rfl, by
    simp only [Set.mem_singleton_iff] at hu; simp [K2, Bool.eq_true_of_ne_false hu]⟩⟩
  refine h.not_absent hp0.le hp1.le (by simp; omega) hon (S003 hp0 hp1 hK).1

/-- The frame `ℱ_U`: the central point with the points of `U`. -/
def s167Sub (RF : Fin n → Fin n → Prop) (x : Fin n) (U : Set (Fin n)) :
    {u // u = x ∨ u ∈ U} → {u // u = x ∨ u ∈ U} → Prop :=
  fun a b => RF a.val b.val

/-- If no absent arrow enters `U` from a non-central point outside `U`, then `ℱ ↠ ℱ_U`. -/
lemma s167_mapsOnto_sub (hx : IsCentral RF x) {U : Set (Fin n)} (hxU : x ∉ U)
    (hU : ∀ a, a ≠ x → a ∉ U → ∀ v ∈ U, RF a v) : MapsOnto RF (s167Sub RF x U) := by
  classical
  let h : Fin n → {u // u = x ∨ u ∈ U} := fun u => if hu : u ∈ U then ⟨u, Or.inr hu⟩
    else ⟨x, Or.inl rfl⟩
  have hin : ∀ u (hu : u ∈ U), h u = ⟨u, Or.inr hu⟩ := fun u hu => by simp [h, hu]
  have hout : ∀ u, u ∉ U → h u = ⟨x, Or.inl rfl⟩ := fun u hu => by simp [h, hu]
  refine ⟨h, fun ⟨t, ht⟩ => ?_, ⟨fun u v huv => ?_, fun u ⟨t, ht⟩ hut => ?_⟩⟩
  · rcases ht with rfl | ht
    · exact ⟨t, hout t hxU⟩
    · exact ⟨t, hin t ht⟩
  · by_cases hv : v ∈ U
    · rw [hin v hv]
      by_cases hu : u ∈ U
      · rw [hin u hu]; exact huv
      · rw [hout u hu]; exact (hx.2 v).1
    · rw [hout v hv]; exact (hx.2 _).2
  · rcases ht with rfl | ht
    · exact ⟨t, (hx.2 u).2, hout t hxU⟩
    · refine ⟨t, ?_, hin t ht⟩
      by_cases hu : u ∈ U
      · rw [hin u hu] at hut; exact hut
      · by_cases hux : u = x
        · subst hux; exact (hx.2 t).1
        · exact hU u hux hu t ht

/-- **Corollary, item 2**: in an axiom frame, for a non-empty set `U` of non-central points that
misses some non-central point and that no absent arrow enters from outside, `ℱ_U` is not
absent. -/
theorem S167_cor2 (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral RF x) (h : s167Axiom p RF)
    {U : Set (Fin n)} (hxU : x ∉ U) (hproper : ∃ y, y ≠ x ∧ y ∉ U)
    (hU : ∀ a, a ≠ x → a ∉ U → ∀ v ∈ U, RF a v) : ¬ Absent p (s167Sub RF x U) := by
  classical
  refine h.not_absent hp0.le hp1.le ?_ (s167_mapsOnto_sub hx hxU hU)
  obtain ⟨y, hyx, hyU⟩ := hproper
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card {u // u = x ∨ u ∈ U} < Fintype.card (Fin n) :=
        Fintype.card_subtype_lt (p := fun u => u = x ∨ u ∈ U) (x := y) (by tauto)
    _ = n := Fintype.card_fin n

/-- **Corollary, item 2, "in particular"** (with S99): `ℱ_U` has a sink. -/
theorem S167_cor2_sink (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral RF x) (h : s167Axiom p RF)
    {U : Set (Fin n)} (hxU : x ∉ U) (hUne : U.Nonempty) (hproper : ∃ y, y ≠ x ∧ y ∉ U)
    (hU : ∀ a, a ≠ x → a ∉ U → ∀ v ∈ U, RF a v) :
    ∃ s, IsSink (s167Sub RF x U) ⟨x, Or.inl rfl⟩ s := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨u, hu⟩ := hUne
  refine S167_cor2 hp0 hp1 hx h hxU hproper hU (S099 hp0 hp1 (x := ⟨x, Or.inl rfl⟩)
    ⟨hx.1, fun a => hx.2 a.val⟩ ⟨⟨u, Or.inr hu⟩, fun h => hxU (by
      have : u = x := congrArg Subtype.val h
      exact this ▸ hu)⟩ hno)

/-- The setoid merging two points `y, y'`. -/
def s167Merge (y y' : Fin n) : Setoid (Fin n) where
  r u v := u = v ∨ ((u = y ∨ u = y') ∧ (v = y ∨ v = y'))
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩,
    fun h1 h2 => by
      rcases h1 with rfl | ⟨a1, b1⟩
      · exact h2
      · rcases h2 with rfl | ⟨_, b2⟩
        · exact Or.inr ⟨a1, b1⟩
        · exact Or.inr ⟨a1, b2⟩⟩

/-- **Corollary, item 3**: in an axiom frame, if two non-central points `y ≠ y'` have the same
arrows to every third non-central point, and `y` sees `{y, y'}` iff `y'` does, then the frame in
which they are merged is not absent. -/
theorem S167_cor3 (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral RF x) (h : s167Axiom p RF)
    {y y' : Fin n} (hyy' : y ≠ y') (hy : y ≠ x) (hy' : y' ≠ x)
    (htwin : ∀ z, z ≠ x → z ≠ y → z ≠ y' → (RF y z ↔ RF y' z))
    (hself : (RF y y ∨ RF y y') ↔ (RF y' y ∨ RF y' y')) :
    ¬ Absent p (quotRel RF (s167Merge y y')) := by
  classical
  set s := s167Merge y y'
  have hc : IsCongruence RF s := by
    intro u u' v huu' huv
    rcases huu' with rfl | ⟨hu, hu'⟩
    · exact ⟨v, huv, Or.inl rfl⟩
    -- `u, u' ∈ {y, y'}`
    by_cases hvx : v = x
    · subst hvx; exact ⟨v, (hx.2 u').2, Or.inl rfl⟩
    by_cases hvB : v = y ∨ v = y'
    · -- target the merged block
      have : RF u y ∨ RF u y' := by rcases hvB with rfl | rfl <;> tauto
      have h' : RF u' y ∨ RF u' y' := by
        rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> tauto
      rcases h' with h' | h'
      · exact ⟨y, h', Or.inr ⟨hvB, Or.inl rfl⟩⟩
      · exact ⟨y', h', Or.inr ⟨hvB, Or.inr rfl⟩⟩
    · push Not at hvB
      refine ⟨v, ?_, Or.inl rfl⟩
      have ht := htwin v hvx hvB.1 hvB.2
      rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> tauto
  refine h.not_absent hp0.le hp1.le ?_ hc.mapsOnto
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card (Quotient s) < Fintype.card (Fin n) :=
        Fintype.card_lt_of_surjective_not_injective _ Quotient.mk_surjective
          fun hinj => hyy' (hinj (Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)))
    _ = n := Fintype.card_fin n

end corollary

end Modal
