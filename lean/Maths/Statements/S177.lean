import Maths.Statements.S177Data
import Maths.Statements.S177Present
import Maths.Statements.S036
import Maths.Statements.S045
import Maths.Statements.S008

/-!
# S177 (monograph Proposition 10.15, `prop:no-axiom-extension`): frame 29951 has no one-point
extension that is an axiom frame

Statement file `177-frame-29951-has-no-axiom-extension.md`.

**Statement (book).** Let `p = 1/2`. No one-point extension of frame 29951 is an axiom frame. Of
its 512 labelled extensions, in 317 classes, 3 classes are present (16056303 by Theorem 58,
16056311 by Theorem 185 (statement file: or Corollary 105), 16056315 by Theorem 143), and the
other 314 have a proper p-morphic image that is absent. (Before it: 29951 is an axiom frame.)

**Formal statements.** Frames by code (`s017codeFrame m c`, central point `none`); "axiom
frame" is `s168Axiom` (absent, and no image with fewer points absent).
* `S177`: a frame `RF` on `Option (Fin 5)` with central point `none` whose restriction to
  `y₁ … y₄` (`Fin.castSucc`) is frame 29951 is not an axiom frame at `p = 1/2`. This is every
  one-point extension (the new point `w` is `Fin.last 4`; its arrows and loop are arbitrary).
* `S177_codes`: the same for the 512 codes `s177Code e`, `e < 512` (`S177Data.lean`).
* `S177_absent_image`: for the 508 extensions `e < 512` with `e ∉ s177PresExt =
  {503, 507, 509, 510}`, a surjective p-morphism onto a frame with at most four non-central
  points that is absent at `p = 1/2` (one of the 37 frames `s177Targets`: `K₂`, `K₅`, `K₉`,
  17 frames with three and 17 with four non-central points, among them 29951 itself; by
  Theorems 3, 5, 7, 17, 25, 27, 76).
* `S177_present`: the 4 extensions `e ∈ s177PresExt` are present at `p = 1/2`; each is the
  image of (isomorphic to) one of `s017codeFrame 5 16056303` (Theorem 58), `… 16056311`
  (Theorem 185), `… 16056315` (Theorem 143) (`S177Present.lean`).
* `S177_29951_axiom` (the positive part): `s168Axiom (1/2) (s017codeFrame 4 29951)`: absent by
  Theorem 76 (`S076_frame`), and every image on `Fin k`, `k < 5`, is not absent, because it is
  an image of one of the present frames: the complete frames with one and two points (S10),
  the three-point frames 5 and 11 (S8), frame 215 (S45, `p = 1/2`) and frame 319 (S36).

**Proof.** The book's (a computation): the certificates of `S177Data.lean` are checked by
`decide +kernel` against `s177MapOK`, a test proved correct in `S177Check.lean`. For the positive
part, the kernel of a surjective p-morphism `f` from 29951 onto `G` on `Fin k` is read as a list
of five values `< 4`; it is a congruence, so the table has a map `g` onto a present frame with
the same kernel, and then that frame maps onto `G` (`s177_mapsOnto_of_ker`).

**Differences from the book.** The book sorts the 317 classes by their smallest absent image;
here each labelled extension gets one absent image from a cover of 37 frames chosen by a script
(not the smallest), and the 4 labelled extensions in the 3 present classes are identified by an
explicit relabelling. 16056311 is proved present by Theorem 185 in all regimes (`S185P`) with
the checker's windows `5/8`, `1/2` (the book cites Theorem 185; the statement file also
Corollary 105, which is not in Lean).

**Not formalised.** The count of 317 classes and the counts by size of the smallest absent image
(32, 18 + 18, 192, 54) and by theorem: they need the classification of the classes (isomorphism
of extensions, and that the smaller images are not absent), which is not in Lean. A scratch
enumeration (independent of the Java program) reproduced 317 classes, exactly the three present
ones, the counts 32, 18 + 18 (`K₅`, `K₉`), 192, 54 by size of the smallest image absent by one
of the theorems above, and the 4 classes whose only smallest absent image is 29951. The
survey of the remarks (other frames, 16241663, 18841591) is not formalised.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-! ## The extensions -/

/-- The three present frames are present at `p = 1/2`. -/
theorem s177_pres_present : ∀ c ∈ s177Pres, Present (1 / 2) (s017codeFrame 5 c) := by
  intro c hc
  simp only [s177Pres, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact s177_present16056303 (by norm_num) (by norm_num)
  · exact s177_present16056311
  · exact s177_present16056315

/-- What the table gives for one extension. -/
theorem s177_entry {e : ℕ} (he : e < 512) :
    (e ∉ s177PresExt → ∃ t ∈ s177Targets, t.1 < 5 ∧
      MapsOnto (s017codeFrame 5 (s177Code e)) (s017codeFrame t.1 t.2)) ∧
    (e ∈ s177PresExt → ∃ c ∈ s177Pres,
      MapsOnto (s017codeFrame 5 c) (s017codeFrame 5 (s177Code e))) := by
  have h := s177_allOK
  simp only [s177AllOK, List.all_eq_true, List.mem_range] at h
  have h := h e he
  rcases hT : s177Table[e]? with _ | ⟨code, tag, k, f⟩
  · rw [hT] at h; exact absurd h (by simp)
  rw [hT] at h
  simp only [s177EntryOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hcode, htag⟩, hrest⟩ := h
  subst hcode
  by_cases h0 : tag = 0
  · subst h0
    have hnot : e ∉ s177PresExt := by
      intro hm
      have : s177PresExt.contains e = true := List.elem_eq_true_of_mem hm
      rw [this] at htag; simp at htag
    simp only [↓reduceIte] at hrest
    refine ⟨fun _ => ?_, fun hm => absurd hm hnot⟩
    rcases ht : s177Targets[k]? with _ | t
    · rw [ht] at hrest; exact absurd hrest (by simp)
    rw [ht] at hrest
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
    exact ⟨t, List.mem_of_getElem? ht, hrest.1, s177_mapsOnto hrest.2⟩
  · have hin : e ∈ s177PresExt := by
      by_contra hm
      have : s177PresExt.contains e = false := by simpa using hm
      rw [this] at htag; simp [h0] at htag
    simp only [h0, ↓reduceIte] at hrest
    refine ⟨fun hm => absurd hin hm, fun _ => ?_⟩
    rcases hc : s177Pres[k]? with _ | c
    · rw [hc] at hrest; exact absurd hrest (by simp)
    rw [hc] at hrest
    exact ⟨c, List.mem_of_getElem? hc, s177_mapsOnto hrest⟩

/-- **The 508 extensions outside the present classes have an absent image with fewer
points.** -/
theorem S177_absent_image : ∀ e < 512, e ∉ s177PresExt → ∃ t ∈ s177Targets, t.1 < 5 ∧
    Absent (1 / 2 : ℝ) (s017codeFrame t.1 t.2) ∧
      MapsOnto (s017codeFrame 5 (s177Code e)) (s017codeFrame t.1 t.2) := by
  intro e he hp
  obtain ⟨t, ht, h5, hm⟩ := (s177_entry he).1 hp
  exact ⟨t, ht, h5, s177_targets_absent t ht, hm⟩

/-- **The 4 extensions in the present classes are present** (each is an image of one of
16056303, 16056311, 16056315, with five non-central points, so isomorphic to it). -/
theorem S177_present : ∀ e ∈ s177PresExt, ∃ c ∈ s177Pres,
    MapsOnto (s017codeFrame 5 c) (s017codeFrame 5 (s177Code e)) ∧
      Present (1 / 2) (s017codeFrame 5 (s177Code e)) := by
  intro e he
  have he' : e < 512 := by
    simp only [s177PresExt, List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  obtain ⟨c, hc, hm⟩ := (s177_entry he').2 he
  exact ⟨c, hc, hm, s177_present_of_mapsOnto (by norm_num) (by norm_num)
    (s177_pres_present c hc) hm⟩

/-- **S177 for the codes.** -/
theorem S177_codes : ∀ e < 512, ¬ s168Axiom (1 / 2) (s017codeFrame 5 (s177Code e)) := by
  intro e he hax
  by_cases hp : e ∈ s177PresExt
  · obtain ⟨c, -, -, hP⟩ := S177_present e hp
    exact s168_not_absent_of_present hP hax.1
  · obtain ⟨t, -, h5, hA, hm⟩ := S177_absent_image e he hp
    refine hax.not_absent (by norm_num) (by norm_num) (β := Option (Fin t.1)) ?_ hm hA
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    omega

/-- **S177 = Proposition 10.15**: at `p = 1/2`, no one-point extension of frame 29951 is an
axiom frame. `RF` has the central point `none`, its restriction to `y₁ … y₄` is frame 29951,
and the arrows between the new point `w = Fin.last 4` and the others and its loop are
arbitrary. -/
theorem S177 (RF : Option (Fin 5) → Option (Fin 5) → Prop) (hx : IsCentral RF none)
    (hres : ∀ i j : Fin 4,
      RF (some i.castSucc) (some j.castSucc) ↔ s017codeFrame 4 29951 (some i) (some j)) :
    ¬ s168Axiom (1 / 2) RF := by
  classical
  let g : ℕ → Bool := fun k =>
    if h : k < 5 then decide (RF (some (Fin.last 4)) (some ⟨k, h⟩))
    else if h' : k < 9 then decide (RF (some (Fin.castSucc ⟨k - 5, by omega⟩)) (some (Fin.last 4)))
    else false
  set e := s183Bits g 9 0 with he_def
  have hbit : ∀ k, e.testBit k = (decide (k < 9) && g k) := fun k => by
    rw [he_def, s183_testBit_bits, zero_add]
  have he : e < 512 := by
    have : e < 2 ^ 9 := Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [hbit]; simp; omega
    simpa using this
  have hRF : RF = s017codeFrame 5 (s177Code e) := by
    funext a b
    apply propext
    rcases a with _ | i
    · simp only [s017codeFrame, s017codeB, iff_true]; exact (hx.2 b).1
    rcases b with _ | j
    · simp only [s017codeFrame, s017codeB, iff_true]; exact (hx.2 _).2
    induction i using Fin.lastCases with
    | last =>
      rw [s177_code_w e he j, hbit]
      simp only [show j.val < 9 by omega, decide_true, Bool.true_and, g, j.isLt, ↓reduceDIte,
        decide_eq_true_eq]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [s177_code_to_w e he i, hbit]
        have h1 : ¬ 5 + i.val < 5 := by omega
        have h2 : 5 + i.val < 9 := by omega
        have h3 : (⟨5 + i.val - 5, by omega⟩ : Fin 4) = i := Fin.ext (by simp)
        simp only [h2, decide_true, Bool.true_and, g, h1, ↓reduceDIte, h3, decide_eq_true_eq]
      | cast j => rw [s177_code_old e he, hres]
  rw [hRF]
  exact S177_codes e he

/-! ## The positive part: 29951 is an axiom frame -/

/-- The present images of 29951 are present at `p = 1/2`. -/
theorem s177_axPres_present : ∀ H ∈ s177AxPres, Present (1 / 2) (s017codeFrame H.1 H.2) := by
  intro H hH
  simp only [s177AxPres, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s168_complete_present (by norm_num) (by norm_num) (by decide)
  · exact s168_complete_present (by norm_num) (by norm_num) (by decide)
  · exact S008.S008 (by norm_num) (by norm_num) 5 (by decide)
  · exact S008.S008 (by norm_num) (by norm_num) 11 (by decide)
  · exact S045.S045_present
  · exact S036_present (by norm_num) (by norm_num)

lemma s177_mem_lists : ∀ l : List ℕ, (∀ x ∈ l, x < 4) → l ∈ s177Lists l.length
  | [], _ => by simp [s177Lists]
  | a :: l, h => by
    simp only [s177Lists, List.length_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨a, h a (by simp), l, s177_mem_lists l fun x hx => h x (by simp [hx]), rfl⟩

/-- **The positive part**: frame 29951 is an axiom frame at `p = 1/2`. -/
theorem S177_29951_axiom : s168Axiom (1 / 2) (s017codeFrame 4 29951) := by
  refine ⟨S076_frame, fun k G hk hon hA => ?_⟩
  obtain ⟨f, hfs, hf⟩ := hon
  have hk5 : k < 5 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] using hk
  set r : List ℕ := (List.range 5).map fun u => (f (s183Pt 4 u)).val with hr
  have hrF : ∀ a : Option (Fin 4), s177F r (s183Idx a) = (f a).val := fun a => by
    simp [hr, s177F, s183_idx_lt a, s183_pt_idx]
  have hmem : r ∈ s177Lists 5 := by
    have := s177_mem_lists r (by simp only [hr, List.mem_map]; rintro _ ⟨u, -, rfl⟩; omega)
    simpa [hr] using this
  have hcong : s177Cong 4 29951 r = true := by
    simp only [s177Cong, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    intro u hu u' hu' v hv
    by_cases huu : s177F r u = s177F r u'
    · by_cases hab : s183Arr 4 29951 u v = true
      · right
        have hu0 := s177_idx_pt (m := 4) hu
        have hu0' := s177_idx_pt (m := 4) hu'
        have hv0 := s177_idx_pt (m := 4) hv
        have hfu : f (s183Pt 4 u) = f (s183Pt 4 u') := by
          apply Fin.ext
          rw [← hrF, ← hrF, hu0, hu0']; exact huu
        have hR : s017codeFrame 4 29951 (s183Pt 4 u) (s183Pt 4 v) := by
          rw [s183_arr, hu0, hv0]; exact hab
        have h1 := hf.forth _ _ hR
        rw [hfu] at h1
        obtain ⟨b, hb, hfb⟩ := hf.back _ _ h1
        refine ⟨s183Idx b, s183_idx_lt b, ?_, ?_⟩
        · rw [s183_arr, hu0'] at hb; exact hb
        · rw [hrF, hfb, ← hrF, hv0]
      · left; right; simpa using hab
    · left; left; exact huu
  have h := s177_axOK
  simp only [s177AxOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := h2 r hmem
  rw [hcong] at h3
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at h3
  obtain ⟨ent, hent, hsk⟩ := h3
  have hm := h1 ent hent
  rcases hH : s177AxPres[ent.1]? with _ | H
  · rw [hH] at hm; exact absurd hm (by simp)
  rw [hH] at hm
  obtain ⟨hgs, hg⟩ := s177_pmorph hm
  have hker : ∀ a b, s177Map 4 H.1 ent.2 a = s177Map 4 H.1 ent.2 b ↔ f a = f b := by
    intro a b
    simp only [s177SameKer, List.all_eq_true, List.mem_range, beq_iff_eq] at hsk
    have hs := hsk _ (s183_idx_lt a) _ (s183_idx_lt b)
    rw [hrF, hrF] at hs
    constructor
    · intro hab
      have := congrArg s183Idx hab
      rw [s177_idx_map hm, s177_idx_map hm] at this
      have h' : (s177F ent.2 (s183Idx a) == s177F ent.2 (s183Idx b)) = true := by simpa using this
      rw [hs] at h'
      exact Fin.ext (by simpa using h')
    · intro hab
      apply s183_idx_inj
      rw [s177_idx_map hm, s177_idx_map hm]
      have h' : ((f a).val == (f b).val) = true := by simp [hab]
      rw [← hs] at h'
      simpa using h'
  have hMO := s177_mapsOnto_of_ker hfs hf hgs hg hker
  have hP := s177_axPres_present H (List.mem_of_getElem? hH)
  exact s168_not_absent_of_present (s177_present_of_mapsOnto (by norm_num) (by norm_num) hP hMO)
    hA

end Modal
