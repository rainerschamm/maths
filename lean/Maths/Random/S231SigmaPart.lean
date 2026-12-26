import Maths.Random.S231SigmaFrame

/-!
# S231σ, part 2: the partition lemma for the book's frames `𝓗^τ_σ`

Source: the monograph, chapter 14, proof of Theorem 14.40(b), "Partition" (`\stno{231}`).

For a frame `x` on `Fin n`, points `o` (`o*`), `d` (`d*`), `rr` (the point `r`: `rr = d` for
`τ₂''`, `rr = o` for `τ₂'`) and disjoint sets `D0` (`D \ {d*}`) and `E0` (`E⁻`) not containing
`o`, `d` (`s231sg_Cf`), put `Q = {o, d} ∪ D0 ∪ E0`:

* the classes on `Q` (`s231sg_cls`): `ô`, `d̂`, and `D̂_i`, `Ê_i` for the points of `D0`, `E0`
  with `[u → o] = i`;
* the label of a point `v ∉ Q` (`s231sg_lab`): `c = [rr → v]`, `α = [v → o]`, `β = [v → d]`,
  `M_D`, `M_E` the classes of `D0`, `E0` that `v` has no arrow into, and `M_K` the classes
  `K_{c',α'}` (`s231sg_inK`: the points outside `Q` with `[rr → w] = c'`, `[w → o] = α'`, `w → d`,
  no arrow into `D0` and an arrow into both `E`-classes) that `v` has no arrow into;
* `s231sg_SL`: the set of the labels that occur.

`s231sg_partition` (**Lemma**, the book's "Partition"): if every `D`- and `E`-class is non-empty,
the arrows among the classes on `Q` are as the table `s231sg_A f fy` says, every point of `Q`
other than `rr` has an arrow to a point of every label that occurs, and every point outside `Q`
has an arrow to a point of every label that occurs and that the frame lets it see, then the frame
maps onto `s231sg_RF f fy (s231sg_SL …)`. The remaining arrows (into `ô`, `d̂` and the classes,
out of `rr` into the bulk, and the absent arrows into the `K`-classes) hold by the definition of
the labels.
-/

namespace Modal.S231

open Finset Modal.S234

variable {n : ℕ} (D0 E0 : Finset (Fin n)) (o d rr : Fin n) (x : s234_St n)

/-- `Q = {o, d} ∪ D0 ∪ E0`. -/
def s231sg_Q : Finset (Fin n) := insert o (insert d (D0 ∪ E0))

/-- The classes on `Q`. -/
def s231sg_cls (u : Fin n) : s231sg_C :=
  if u = o then .o else if u = d then .d else if u ∈ D0 then .D (x (u, o)) else .E (x (u, o))

/-- The `D`-classes that `v` misses. -/
def s231sg_MD (v : Fin n) (i : Bool) : Bool :=
  decide (∀ w ∈ D0, x (w, o) = i → x (v, w) = false)

/-- The `E`-classes that `v` misses. -/
def s231sg_ME (v : Fin n) (i : Bool) : Bool :=
  decide (∀ w ∈ E0, x (w, o) = i → x (v, w) = false)

/-- The points of the class `K_{c,α}`. -/
def s231sg_inK (c a : Bool) (w : Fin n) : Prop :=
  w ∉ s231sg_Q D0 E0 o d ∧ x (rr, w) = c ∧ x (w, o) = a ∧ x (w, d) = true ∧
    (∀ i, s231sg_MD D0 o x w i = true) ∧ ∀ i, s231sg_ME E0 o x w i = false

instance (c a : Bool) (w : Fin n) : Decidable (s231sg_inK D0 E0 o d rr x c a w) := by
  unfold s231sg_inK; infer_instance

/-- The label of a bulk point. -/
def s231sg_lab (v : Fin n) : s231sg_Lab :=
  ((x (rr, v), x (v, o), x (v, d)), (s231sg_MD D0 o x v, s231sg_ME E0 o x v,
    fun p => decide (∀ w, s231sg_inK D0 E0 o d rr x p.1 p.2 w → x (v, w) = false)))

/-- The labels that occur. -/
def s231sg_SL : Finset s231sg_Lab := (s231sg_Q D0 E0 o d)ᶜ.image (s231sg_lab D0 E0 o d rr x)

/-- The map onto the frame. -/
def s231sg_fmap (u : Fin n) : s231sg_Pt (s231sg_SL D0 E0 o d rr x) :=
  if h : u ∈ s231sg_Q D0 E0 o d then .inl (s231sg_cls D0 o d x u)
  else .inr ⟨s231sg_lab D0 E0 o d rr x u, mem_image_of_mem _ (mem_compl.2 h)⟩

/-- The configuration is well formed. -/
structure s231sg_Cf : Prop where
  hod : o ≠ d
  hoD : o ∉ D0
  hoE : o ∉ E0
  hdD : d ∉ D0
  hdE : d ∉ E0
  hDE : Disjoint D0 E0

variable {D0 E0 o d rr x}

lemma s231sg_isK_lab {w : Fin n} (hw : w ∉ s231sg_Q D0 E0 o d) :
    s231sg_isK (s231sg_lab D0 E0 o d rr x w) ↔
      s231sg_inK D0 E0 o d rr x (x (rr, w)) (x (w, o)) w := by
  unfold s231sg_isK s231sg_inK s231sg_lab
  simp only [hw, not_false_eq_true, true_and]

lemma s231sg_mem_Q {u : Fin n} : u ∈ s231sg_Q D0 E0 o d ↔ u = o ∨ u = d ∨ u ∈ D0 ∨ u ∈ E0 := by
  simp [s231sg_Q]

section cf

variable (hc : s231sg_Cf D0 E0 o d)
include hc

omit hc in
lemma s231sg_cls_o : s231sg_cls D0 o d x o = .o := by simp [s231sg_cls]

lemma s231sg_cls_d : s231sg_cls D0 o d x d = .d := by simp [s231sg_cls, hc.hod.symm]

lemma s231sg_cls_D {u : Fin n} (hu : u ∈ D0) : s231sg_cls D0 o d x u = .D (x (u, o)) := by
  have h1 : u ≠ o := fun h => hc.hoD (h ▸ hu)
  have h2 : u ≠ d := fun h => hc.hdD (h ▸ hu)
  simp [s231sg_cls, h1, h2, hu]

lemma s231sg_cls_E {u : Fin n} (hu : u ∈ E0) : s231sg_cls D0 o d x u = .E (x (u, o)) := by
  have h1 : u ≠ o := fun h => hc.hoE (h ▸ hu)
  have h2 : u ≠ d := fun h => hc.hdE (h ▸ hu)
  have h3 : u ∉ D0 := fun h => Finset.disjoint_left.1 hc.hDE h hu
  simp [s231sg_cls, h1, h2, h3]

/-- The point of `Q` in a class. -/
lemma s231sg_of_cls {u : Fin n} (hu : u ∈ s231sg_Q D0 E0 o d) :
    (s231sg_cls D0 o d x u = .o → u = o) ∧ (s231sg_cls D0 o d x u = .d → u = d) ∧
      (∀ i, s231sg_cls D0 o d x u = .D i → u ∈ D0 ∧ x (u, o) = i) ∧
      (∀ i, s231sg_cls D0 o d x u = .E i → u ∈ E0 ∧ x (u, o) = i) := by
  rcases s231sg_mem_Q.1 hu with rfl | rfl | h | h
  · rw [s231sg_cls_o]
    refine ⟨fun _ => rfl, ?_, ?_, ?_⟩ <;> intros <;> simp_all
  · rw [s231sg_cls_d hc]
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩ <;> intros <;> simp_all
  · rw [s231sg_cls_D hc h]
    refine ⟨?_, ?_, fun i hi => ⟨h, s231sg_C.D.inj hi⟩, ?_⟩ <;> intros <;> simp_all
  · rw [s231sg_cls_E hc h]
    refine ⟨?_, ?_, ?_, fun i hi => ⟨h, s231sg_C.E.inj hi⟩⟩ <;> intros <;> simp_all

end cf

/-- **The partition lemma** (the book's "Partition"): the frame maps onto the book's frame with
the labels that occur. -/
theorem s231sg_partition {f fy : Bool} (hc : s231sg_Cf D0 E0 o d)
    (hrr : rr = if f then d else o)
    (h1 : ∀ i, (∃ u ∈ D0, x (u, o) = i) ∧ ∃ u ∈ E0, x (u, o) = i)
    (h2 : ∀ u ∈ s231sg_Q D0 E0 o d, ∀ j,
      (s231sg_A f fy (s231sg_cls D0 o d x u) j = true →
        ∃ w ∈ s231sg_Q D0 E0 o d, s231sg_cls D0 o d x w = j ∧ x (u, w) = true) ∧
      (s231sg_A f fy (s231sg_cls D0 o d x u) j = false →
        ∀ w ∈ s231sg_Q D0 E0 o d, s231sg_cls D0 o d x w = j → x (u, w) = false))
    (h3 : ∀ u ∈ s231sg_Q D0 E0 o d, u ≠ rr → ∀ v, v ∉ s231sg_Q D0 E0 o d →
      ∃ v', v' ∉ s231sg_Q D0 E0 o d ∧
        s231sg_lab D0 E0 o d rr x v' = s231sg_lab D0 E0 o d rr x v ∧ x (u, v') = true)
    (h5 : ∀ v, v ∉ s231sg_Q D0 E0 o d → ∀ v', v' ∉ s231sg_Q D0 E0 o d →
      ¬ (s231sg_isK (s231sg_lab D0 E0 o d rr x v') ∧
        (s231sg_lab D0 E0 o d rr x v).2.2.2 ((s231sg_lab D0 E0 o d rr x v').1.1,
          (s231sg_lab D0 E0 o d rr x v').1.2.1) = true) →
      ∃ v'', v'' ∉ s231sg_Q D0 E0 o d ∧
        s231sg_lab D0 E0 o d rr x v'' = s231sg_lab D0 E0 o d rr x v' ∧ x (v, v'') = true) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (s231sg_RF f fy (s231sg_SL D0 E0 o d rr x)) := by
  set Q := s231sg_Q D0 E0 o d with hQ
  set π := s231sg_cls D0 o d x with hπ
  set lab := s231sg_lab D0 E0 o d rr x with hlab
  have fQ : ∀ {u}, u ∈ Q → s231sg_fmap D0 E0 o d rr x u = .inl (π u) := fun h => by
    unfold s231sg_fmap; rw [hQ] at h; simp [h, hπ]
  have fB : ∀ {u} (h : u ∉ Q), s231sg_fmap D0 E0 o d rr x u =
      .inr ⟨lab u, mem_image_of_mem _ (mem_compl.2 h)⟩ := fun h => by
    unfold s231sg_fmap; rw [hQ] at h; simp [h, hlab]
  have hoQ : o ∈ Q := s231sg_mem_Q.2 (Or.inl rfl)
  have hdQ : d ∈ Q := s231sg_mem_Q.2 (Or.inr (Or.inl rfl))
  have hDQ : ∀ {u}, u ∈ D0 → u ∈ Q := fun h => s231sg_mem_Q.2 (Or.inr (Or.inr (Or.inl h)))
  have hEQ : ∀ {u}, u ∈ E0 → u ∈ Q := fun h => s231sg_mem_Q.2 (Or.inr (Or.inr (Or.inr h)))
  -- the class of `rr`
  have hrrQ : rr ∈ Q := by rw [hrr]; cases f <;> simp [hoQ, hdQ]
  have hrc : π rr = s231sg_rc f := by
    rw [hrr]; cases f
    · exact s231sg_cls_o
    · exact s231sg_cls_d hc
  have hrc' : ∀ u ∈ Q, π u = s231sg_rc f → u = rr := by
    intro u hu h
    rw [hrr]
    cases f
    · exact (s231sg_of_cls hc hu).1 h
    · exact (s231sg_of_cls hc hu).2.1 h
  refine ⟨s231sg_fmap D0 E0 o d rr x, ?_, ?_, ?_⟩
  · -- onto
    rintro ((_ | _ | i | i) | ⟨l, hl⟩)
    · exact ⟨o, by rw [fQ hoQ, hπ, s231sg_cls_o]⟩
    · exact ⟨d, by rw [fQ hdQ, hπ, s231sg_cls_d hc]⟩
    · obtain ⟨u, hu, hi⟩ := (h1 i).1
      exact ⟨u, by rw [fQ (hDQ hu), hπ, s231sg_cls_D hc hu, hi]⟩
    · obtain ⟨u, hu, hi⟩ := (h1 i).2
      exact ⟨u, by rw [fQ (hEQ hu), hπ, s231sg_cls_E hc hu, hi]⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
      exact ⟨v, by rw [fB (mem_compl.1 hv)]⟩
  · -- forth
    intro u w huw
    have hx : x (u, w) = true := huw
    by_cases hu : u ∈ Q <;> by_cases hw : w ∈ Q
    · rw [fQ hu, fQ hw]
      change s231sg_A f fy (π u) (π w) = true
      by_contra hA
      have := (h2 u hu (π w)).2 (by simpa using hA) w hw rfl
      rw [this] at hx; exact Bool.false_ne_true hx
    · rw [fQ hu, fB hw]
      intro h
      change x (rr, w) = true
      rw [← hrc' u hu h]; exact hx
    · rw [fB hu, fQ hw]
      change s231sg_see (lab u) (π w) = true
      obtain ⟨ho, hd, hD, hE⟩ := s231sg_of_cls (x := x) hc hw
      rcases hcl : π w with _ | _ | i | i
      · rw [ho hcl] at hx; exact hx
      · rw [hd hcl] at hx; exact hx
      · obtain ⟨hwD, hi⟩ := hD i hcl
        simp only [s231sg_see, hlab, s231sg_lab, s231sg_MD, Bool.not_eq_true',
          decide_eq_false_iff_not, not_forall]
        exact ⟨w, hwD, hi, by simp [hx]⟩
      · obtain ⟨hwE, hi⟩ := hE i hcl
        simp only [s231sg_see, hlab, s231sg_lab, s231sg_ME, Bool.not_eq_true',
          decide_eq_false_iff_not, not_forall]
        exact ⟨w, hwE, hi, by simp [hx]⟩
    · rw [fB hu, fB hw]
      rintro ⟨hK, hM⟩
      have hin := (s231sg_isK_lab hw).1 hK
      simp only [hlab, s231sg_lab, decide_eq_true_eq] at hM
      rw [hM w hin] at hx
      exact Bool.false_ne_true hx
  · -- back
    intro u t hut
    by_cases hu : u ∈ Q
    · rw [fQ hu] at hut
      rcases t with j | ⟨l, hl⟩
      · obtain ⟨w, hw, hj, hx⟩ := (h2 u hu j).1 hut
        exact ⟨w, hx, by rw [fQ hw, hj]⟩
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
        have hv' := mem_compl.1 hv
        by_cases hur : u = rr
        · subst hur
          have : x (u, v) = true := hut hrc
          exact ⟨v, this, by rw [fB hv']⟩
        · obtain ⟨v', hv'', hl', hx⟩ := h3 u hu hur v hv'
          refine ⟨v', hx, ?_⟩
          rw [fB hv'']
          congr 1
          exact Subtype.ext hl'
    · rw [fB hu] at hut
      rcases t with j | ⟨l, hl⟩
      · change s231sg_see (lab u) j = true at hut
        rcases j with _ | _ | i | i
        · exact ⟨o, hut, by rw [fQ hoQ, hπ, s231sg_cls_o]⟩
        · exact ⟨d, hut, by rw [fQ hdQ, hπ, s231sg_cls_d hc]⟩
        · simp only [s231sg_see, hlab, s231sg_lab, s231sg_MD, Bool.not_eq_true',
            decide_eq_false_iff_not, not_forall] at hut
          obtain ⟨w, hw, hi, hx⟩ := hut
          refine ⟨w, by simpa using hx, ?_⟩
          rw [fQ (hDQ hw), hπ, s231sg_cls_D hc hw, hi]
        · simp only [s231sg_see, hlab, s231sg_lab, s231sg_ME, Bool.not_eq_true',
            decide_eq_false_iff_not, not_forall] at hut
          obtain ⟨w, hw, hi, hx⟩ := hut
          refine ⟨w, by simpa using hx, ?_⟩
          rw [fQ (hEQ hw), hπ, s231sg_cls_E hc hw, hi]
      · obtain ⟨v', hv, rfl⟩ := mem_image.1 hl
        obtain ⟨v'', hv'', hl', hx⟩ := h5 u hu v' (mem_compl.1 hv) hut
        refine ⟨v'', hx, ?_⟩
        rw [fB hv'']
        congr 1
        exact Subtype.ext hl'

end Modal.S231
