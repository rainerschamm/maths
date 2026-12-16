import Maths.Statements.S168
import Maths.Statements.S025
import Maths.Statements.S076

/-!
# S202 (monograph Proposition 10.8, `prop:attached-sink`): an attached sink that sees only itself

For a frame `ℋ` with central point `x` let `ℋ + s` add one non-central point `s` with a loop, an
arrow from every non-central point of `ℋ` to `s`, and no arrow from `s` to a non-central point of
`ℋ` (`x` and `s` see each other). Here `ℋ + s` is `s202Plus RH x` on `Option W`, `none = s`.

**Statement (book).**
* (a) If `k ≥ 2` and at least two arrows among the non-central points of `ℋ` are absent, then
  `ℋ + s` is absent, for every `p`.
* (b) `ℋ + s ↠ ℋ' + s` for every quotient `ℋ'` of `ℋ` by a congruence with at least two blocks,
  and `ℋ + s ↠ (ℋ - P) + s` for every non-empty proper set `P` of non-central points without
  arrows to the other non-central points.
* (c) If `ℋ` has exactly one absent arrow among its non-central points, `ℋ + s` is absent: for
  every `p` if it is `u → v`, `u ≠ v`; at `p = 1/2` if it is a loop and `k ≥ 3`. So for `k ≥ 3`,
  `ℋ + s` is absent whenever `ℋ` is not complete (every `p`, except a lone missing loop: `1/2`).
* (d) an observation from the classifier (not formalised).

**Formal statements.**
* `S202a` (by S17 on `ℋ + s`, (S1) and (S2) checked as in the book).
* `S202b_map` (more general than the book: any onto p-morphism `f : ℋ ↠ ℋ'` with `f x = x'`
  gives `ℋ + s ↠ ℋ' + s`), `S202b_quot` (for every congruence, also with one block: then both
  sides are complete two-point frames), `S202b_P` (for any set `P ∌ x` without arrows to the
  non-central points outside `P`; non-empty and proper not needed).
* `S202c_arrow` (every `0 < p < 1`; via `ℋ ↠` frame 11, (b), `11 + s ↠` frame 311, S28 = S27),
  `S202c_loop` (`p = 1/2`; via `ℋ ↠` frame 255, (b), `255 + s` satisfies the hypotheses of S76,
  checked by `decide`).
* `S202_notComplete` (`p = 1/2`, `k ≥ 3`, some absent arrow) and `S202_notComplete_every_p`
  (every `p`, `k ≥ 2`, unless the absent arrows are exactly one loop): the summary of (c).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Finset

variable {p : ℝ} {W : Type*}

/-- `ℋ + s` on `Option W` (`none` is the new point `s`). -/
def s202Plus (RH : W → W → Prop) (x : W) : Option W → Option W → Prop
  | some a, some b => RH a b
  | some _, none => True
  | none, some b => b = x
  | none, none => True

instance [DecidableEq W] (RH : W → W → Prop) [DecidableRel RH] (x : W) :
    DecidableRel (s202Plus RH x) := fun a b => by
  cases a <;> cases b <;> unfold s202Plus <;> infer_instance

lemma s202_central {RH : W → W → Prop} {x : W} (hx : IsCentral RH x) :
    IsCentral (s202Plus RH x) (some x) :=
  ⟨hx.1, fun u => by cases u <;> simp [s202Plus, hx.2]⟩

/-! ## (b) -/

/-- **S202(b)**, images: an onto p-morphism `ℋ ↠ ℋ'` with `f x = x'` gives `ℋ + s ↠ ℋ' + s`. -/
theorem S202b_map {W' : Type*} {RH : W → W → Prop} {RH' : W' → W' → Prop} {x : W} {x' : W'}
    {f : W → W'} (hs : Function.Surjective f) (hf : IsPMorphism RH RH' f) (hfx : f x = x') :
    MapsOnto (s202Plus RH x) (s202Plus RH' x') := by
  refine ⟨Option.map f, fun t => ?_, ⟨fun u v h => ?_, fun u t h => ?_⟩⟩
  · rcases t with _ | t
    · exact ⟨none, rfl⟩
    · obtain ⟨a, rfl⟩ := hs t; exact ⟨some a, rfl⟩
  · rcases u with _ | a <;> rcases v with _ | b <;> simp only [s202Plus, Option.map] at h ⊢
    · rw [h, hfx]
    · exact hf.forth a b h
  · rcases u with _ | a <;> rcases t with _ | t <;> simp only [s202Plus, Option.map] at h ⊢
    · exact ⟨none, trivial, rfl⟩
    · exact ⟨some x, rfl, by simp [hfx, h]⟩
    · exact ⟨none, trivial, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := hf.back a t h
      exact ⟨some b, hb, rfl⟩

/-- **S202(b)**, quotients: `ℋ + s ↠ ℋ/θ + s` for every congruence `θ` of `ℋ`. -/
theorem S202b_quot {RH : W → W → Prop} {x : W} {θ : Setoid W} (hc : IsCongruence RH θ) :
    MapsOnto (s202Plus RH x) (s202Plus (quotRel RH θ) (Quotient.mk θ x)) :=
  S202b_map hc.mk_pmorphism.1 hc.mk_pmorphism.2 rfl

/-- `ℋ - P`: the frame induced on the points outside `P`. -/
def s202Minus (RH : W → W → Prop) (P : Set W) : {u // u ∉ P} → {u // u ∉ P} → Prop :=
  fun a b => RH a.val b.val

/-- **S202(b)**, the second map: for a set `P ∌ x` of points without arrows to the non-central
points outside `P`, `ℋ + s ↠ (ℋ - P) + s` (the block `P ∪ {s}`). -/
theorem S202b_P {RH : W → W → Prop} {x : W} (hx : IsCentral RH x) {P : Set W} (hxP : x ∉ P)
    (hP : ∀ a ∈ P, ∀ b, b ≠ x → b ∉ P → ¬ RH a b) :
    MapsOnto (s202Plus RH x) (s202Plus (s202Minus RH P) ⟨x, hxP⟩) := by
  classical
  let f : Option W → Option {u // u ∉ P} := fun u => match u with
    | none => none
    | some a => if ha : a ∈ P then none else some ⟨a, ha⟩
  have fin : ∀ a (ha : a ∉ P), f (some a) = some ⟨a, ha⟩ := fun a ha => by simp [f, ha]
  have fP : ∀ a, a ∈ P → f (some a) = none := fun a ha => by simp [f, ha]
  refine ⟨f, fun t => ?_, ⟨fun u v h => ?_, fun u t h => ?_⟩⟩
  · rcases t with _ | ⟨a, ha⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some a, fin a ha⟩
  · rcases u with _ | a <;> rcases v with _ | b
    · trivial
    · simp only [s202Plus] at h; subst h; rw [fin b hxP]; simp [f, s202Plus]
    · by_cases ha : a ∈ P
      · rw [fP a ha]; trivial
      · rw [fin a ha]; trivial
    · simp only [s202Plus] at h
      by_cases hb : b ∈ P
      · rw [fP b hb]
        by_cases ha : a ∈ P
        · rw [fP a ha]; trivial
        · rw [fin a ha]; trivial
      · rw [fin b hb]
        by_cases ha : a ∈ P
        · rw [fP a ha]
          by_cases hbx : b = x
          · subst hbx; simp [s202Plus]
          · exact absurd h (hP a ha b hbx hb)
        · rw [fin a ha]; exact h
  · -- back
    have hnone : ∀ u, ∃ v, s202Plus RH x u v ∧ f v = none := fun u =>
      ⟨none, by cases u <;> trivial, rfl⟩
    have hxx : ∀ u, s202Plus RH x u (some x) := fun u => by
      cases u <;> simp [s202Plus, hx.2]
    rcases t with _ | ⟨b, hb⟩
    · exact hnone u
    · rcases u with _ | a
      · simp only [f, s202Plus] at h
        have : b = x := congrArg Subtype.val h
        subst this
        exact ⟨some b, rfl, fin b hb⟩
      · by_cases ha : a ∈ P
        · rw [fP a ha] at h
          simp only [s202Plus] at h
          have : b = x := congrArg Subtype.val h
          subst this
          exact ⟨some b, hxx _, fin b hb⟩
        · rw [fin a ha] at h
          exact ⟨some b, h, fin b hb⟩

/-- Transfer (Lemma 9) along `MapsOnto`. -/
lemma s202_transfer {S S' : Type*} {RF : S → S → Prop} {RF' : S' → S' → Prop} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (h : MapsOnto RF RF') (hA : Absent p RF') : Absent p RF :=
  s097_absent_of_mapsOnto hp0 hp1 h hA

/-! ## (a) -/

/-- **S202(a)**: with `k ≥ 2` and two absent arrows among the non-central points of `ℋ`,
`ℋ + s` is absent, for every `0 < p < 1`. -/
theorem S202a [Fintype W] [DecidableEq W] {RH : W → W → Prop} [DecidableRel RH] {x : W}
    (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral RH x)
    {y1 y2 : W} (hy1 : y1 ≠ x) (hy2 : y2 ≠ x) (hy12 : y1 ≠ y2)
    {a1 b1 a2 b2 : W} (ha1 : a1 ≠ x) (hb1 : b1 ≠ x) (ha2 : a2 ≠ x) (hb2 : b2 ≠ x)
    (hne : (a1, b1) ≠ (a2, b2)) (h1 : ¬ RH a1 b1) (h2 : ¬ RH a2 b2) :
    Absent p (s202Plus RH x) := by
  set R := s202Plus RH x
  refine S017 hp0 hp1 (s202_central hx) ?_ ?_
  · set NW := (univ : Finset W).filter fun y => y ≠ x
    set N := (univ : Finset (Option W)).filter fun y => y ≠ some x
    have hN : N = insert none (NW.map Function.Embedding.some) := by
      ext u; rcases u with _ | u <;> simp [N, NW]
    have hNc : N.card = NW.card + 1 := by
      rw [hN, card_insert_of_notMem (by simp), card_map]
    let e : W ↪ Option W × Option W := ⟨fun y => (none, some y), fun a b h => by
      simpa using h⟩
    have he : ∀ y, e y = (none, some y) := fun _ => rfl
    set T1 := NW.map e
    set T2 : Finset (Option W × Option W) := {(some a1, some b1), (some a2, some b2)}
    have hT2 : T2.card = 2 := by
      rw [card_pair]; intro h; apply hne; simpa using h
    have hdis : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hq1
      rw [he] at hq2
      simp [T2] at hq2
    have hsub : T1 ∪ T2 ⊆ (N ×ˢ N).filter fun ab => ¬ R ab.1 ab.2 := by
      intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hq
        have hy' : y ≠ x := (Finset.mem_filter.1 hy).2
        rw [he]
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨by simp [N], by simp [N, hy']⟩, hy'⟩
      · simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨by simp [N, ha1], by simp [N, hb1]⟩, h1⟩
        · exact Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨by simp [N, ha2], by simp [N, hb2]⟩, h2⟩
    calc N.card + 1 = T1.card + T2.card := by rw [hNc, hT2, card_map]
      _ = (T1 ∪ T2).card := (card_union_of_disjoint hdis).symm
      _ ≤ _ := card_le_card hsub
  · rintro c j ⟨hcx, hjx, hcj, -, hci, hic⟩
    rcases c with _ | a
    · have : ∃ y, y ≠ x ∧ some y ≠ j := by
        by_cases h : some y1 = j
        · exact ⟨y2, hy2, fun h' => hy12 (Option.some_injective _ (h.trans h'.symm))⟩
        · exact ⟨y1, hy1, h⟩
      obtain ⟨y, hyx, hyj⟩ := this
      exact hyx (hci (some y) (by simpa using hyx) hyj)
    · have := hic none (by simp)
      simp only [R, s202Plus] at this
      exact hcx (by rw [this])

/-! ## (c) -/

/-- `ℋ ↠` frame 11 when the only absent arrow among the non-central points is `u → v`. -/
lemma s202_onto11 [DecidableEq W] {RH : W → W → Prop} {x : W} (hx : IsCentral RH x)
    {u v : W} (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v) (habs : ¬ RH u v)
    (honly : ∀ a b, a ≠ x → b ≠ x → ¬ RH a b → a = u ∧ b = v) :
    ∃ g : W → Option (Fin 2), Function.Surjective g ∧ IsPMorphism RH (s017codeFrame 2 11) g ∧
      g x = none := by
  let g : W → Option (Fin 2) := fun a => if a = u then some 1 else if a = v then some 0 else none
  have h11 : ∀ c d : Option (Fin 2), s017codeFrame 2 11 c d ↔ ¬ (c = some 1 ∧ d = some 0) := by
    decide
  have gu : g u = some 1 := by simp [g]
  have gv : g v = some 0 := by simp [g, huv.symm]
  have gx : g x = none := by simp [g, hux.symm, hvx.symm]
  have g1 : ∀ a, g a = some 1 → a = u := fun a h => by
    by_contra hau; by_cases hav : a = v
    · subst hav; simp [g, hau] at h
    · simp [g, hau, hav] at h
  have g0 : ∀ a, g a = some 0 → a = v := fun a h => by
    by_contra hav; by_cases hau : a = u
    · subst hau; simp [g] at h
    · simp [g, hau, hav] at h
  have hsee : ∀ a b, a ≠ u ∨ b ≠ v → RH a b := fun a b hab => by
    by_contra h
    by_cases hax : a = x
    · subst hax; exact h (hx.2 b).1
    by_cases hbx : b = x
    · subst hbx; exact h (hx.2 a).2
    obtain ⟨rfl, rfl⟩ := honly a b hax hbx h
    tauto
  refine ⟨g, fun t => ?_, ⟨fun a b h => ?_, fun a t h => ?_⟩, gx⟩
  · rcases t with _ | t
    · exact ⟨x, gx⟩
    · fin_cases t
      · exact ⟨v, gv⟩
      · exact ⟨u, gu⟩
  · rw [h11]
    rintro ⟨ha, hb⟩
    rw [g1 a ha, g0 b hb] at h
    exact habs h
  · rw [h11] at h
    rcases t with _ | t
    · exact ⟨x, (hx.2 a).2, gx⟩
    · fin_cases t
      · refine ⟨v, hsee a v ?_, gv⟩
        left; rintro rfl; exact h ⟨gu, rfl⟩
      · exact ⟨u, hsee a u (Or.inr huv), gu⟩

/-- `11 + s ↠` frame 311 (`decide`). -/
lemma s202_11s_onto311 : MapsOnto (s202Plus (s017codeFrame 2 11) none) (pattern3 311) := by
  let h : Option (Option (Fin 2)) → Option (Fin 3) := fun u => match u with
    | none => some 2
    | some none => none
    | some (some i) => some ⟨i.val, by omega⟩
  refine ⟨h, ?_, ⟨?_, ?_⟩⟩ <;> decide

/-- **S202(c)**, one absent arrow `u → v`, `u ≠ v`: `ℋ + s` is absent, for every `0 < p < 1`. -/
theorem S202c_arrow [DecidableEq W] {RH : W → W → Prop} {x : W} (hp0 : 0 < p) (hp1 : p < 1)
    (hx : IsCentral RH x) {u v : W} (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v)
    (habs : ¬ RH u v) (honly : ∀ a b, a ≠ x → b ≠ x → ¬ RH a b → a = u ∧ b = v) :
    Absent p (s202Plus RH x) := by
  obtain ⟨g, hs, hg, hgx⟩ := s202_onto11 hx hux hvx huv habs honly
  exact s202_transfer hp0.le hp1.le ((S202b_map hs hg hgx).trans s202_11s_onto311)
    (S028 hp0 hp1 311 (Or.inl rfl)).1

/-- `ℋ ↠` frame 255 when the only absent arrow among the non-central points is the loop at `u`
and `w₁, w₂` are two other non-central points. -/
lemma s202_onto255 [DecidableEq W] {RH : W → W → Prop} {x : W} (hx : IsCentral RH x)
    {u w1 w2 : W} (hux : u ≠ x) (h1x : w1 ≠ x) (h2x : w2 ≠ x) (hu1 : u ≠ w1) (hu2 : u ≠ w2)
    (h12 : w1 ≠ w2) (habs : ¬ RH u u)
    (honly : ∀ a b, a ≠ x → b ≠ x → ¬ RH a b → a = u ∧ b = u) :
    ∃ g : W → Option (Fin 3), Function.Surjective g ∧ IsPMorphism RH (s017codeFrame 3 255) g ∧
      g x = none := by
  let g : W → Option (Fin 3) := fun a =>
    if a = u then some 2 else if a = w1 then some 0 else if a = w2 then some 1 else none
  have h255 : ∀ c d : Option (Fin 3), s017codeFrame 3 255 c d ↔ ¬ (c = some 2 ∧ d = some 2) := by
    decide
  have gu : g u = some 2 := by simp [g]
  have g1 : g w1 = some 0 := by simp [g, hu1.symm]
  have g2 : g w2 = some 1 := by simp [g, hu2.symm, h12.symm]
  have gx : g x = none := by simp [g, hux.symm, h1x.symm, h2x.symm]
  have gu' : ∀ a, g a = some 2 → a = u := fun a h => by
    by_contra hau
    by_cases ha1 : a = w1
    · subst ha1; simp [g, hau] at h
    by_cases ha2 : a = w2
    · subst ha2; simp [g, hau, ha1] at h
    · simp [g, hau, ha1, ha2] at h
  have hsee : ∀ a b, a ≠ u ∨ b ≠ u → RH a b := fun a b hab => by
    by_contra h
    by_cases hax : a = x
    · subst hax; exact h (hx.2 b).1
    by_cases hbx : b = x
    · subst hbx; exact h (hx.2 a).2
    obtain ⟨rfl, rfl⟩ := honly a b hax hbx h
    tauto
  refine ⟨g, fun t => ?_, ⟨fun a b h => ?_, fun a t h => ?_⟩, gx⟩
  · rcases t with _ | t
    · exact ⟨x, gx⟩
    · fin_cases t
      · exact ⟨w1, g1⟩
      · exact ⟨w2, g2⟩
      · exact ⟨u, gu⟩
  · rw [h255]
    rintro ⟨ha, hb⟩
    rw [gu' a ha, gu' b hb] at h
    exact habs h
  · rw [h255] at h
    rcases t with _ | t
    · exact ⟨x, (hx.2 a).2, gx⟩
    · fin_cases t
      · exact ⟨w1, hsee a w1 (Or.inr hu1.symm), g1⟩
      · exact ⟨w2, hsee a w2 (Or.inr hu2.symm), g2⟩
      · refine ⟨u, hsee a u ?_, gu⟩
        left; rintro rfl; exact h ⟨gu, rfl⟩

/-- `255 + s` satisfies the hypotheses of S76 (`decide`). -/
lemma s202_255s_hyp : S076Hyp (s202Plus (s017codeFrame 3 255) none) (some (some 2)) none
    (some (some 0)) (some (some 1)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- **S202(c)**, one absent arrow, a loop, `k ≥ 3`: `ℋ + s` is absent at `p = 1/2`. -/
theorem S202c_loop [DecidableEq W] {RH : W → W → Prop} {x : W} (hx : IsCentral RH x)
    {u w1 w2 : W} (hux : u ≠ x) (h1x : w1 ≠ x) (h2x : w2 ≠ x) (hu1 : u ≠ w1) (hu2 : u ≠ w2)
    (h12 : w1 ≠ w2) (habs : ¬ RH u u)
    (honly : ∀ a b, a ≠ x → b ≠ x → ¬ RH a b → a = u ∧ b = u) :
    Absent (1 / 2 : ℝ) (s202Plus RH x) := by
  obtain ⟨g, hs, hg, hgx⟩ := s202_onto255 hx hux h1x h2x hu1 hu2 h12 habs honly
  exact s202_transfer (by norm_num) (by norm_num) (S202b_map hs hg hgx) (S076 s202_255s_hyp)

/-! ## The summary of (c) -/

/-- Three distinct non-central points give, for any `u`, two others. -/
lemma s202_two_others {x y1 y2 y3 u : W} (h1 : y1 ≠ x) (h2 : y2 ≠ x) (h3 : y3 ≠ x)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3) :
    ∃ w1 w2, w1 ≠ x ∧ w2 ≠ x ∧ u ≠ w1 ∧ u ≠ w2 ∧ w1 ≠ w2 := by
  by_cases hu1 : u = y1
  · subst hu1; exact ⟨y2, y3, h2, h3, h12, h13, h23⟩
  by_cases hu2 : u = y2
  · subst hu2; exact ⟨y1, y3, h1, h3, Ne.symm h12, h23, h13⟩
  · exact ⟨y1, y2, h1, h2, hu1, hu2, h12⟩

/-- **S202(c)**, summary, every `0 < p < 1`: with `k ≥ 2` non-central points, `ℋ + s` is absent
whenever some arrow among the non-central points is absent, unless the absent arrows are exactly
one loop. -/
theorem S202_notComplete_every_p [Fintype W] [DecidableEq W] {RH : W → W → Prop}
    [DecidableRel RH] {x : W} (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral RH x)
    {y1 y2 : W} (h1 : y1 ≠ x) (h2 : y2 ≠ x) (h12 : y1 ≠ y2)
    {a b : W} (hax : a ≠ x) (hbx : b ≠ x) (hab : ¬ RH a b)
    (hnotLoop : ¬ ∃ u, ∀ a b, a ≠ x → b ≠ x → (¬ RH a b ↔ a = u ∧ b = u)) :
    Absent p (s202Plus RH x) := by
  by_cases htwo : ∃ a' b', a' ≠ x ∧ b' ≠ x ∧ ¬ RH a' b' ∧ (a, b) ≠ (a', b')
  · obtain ⟨a', b', ha', hb', hab', hne⟩ := htwo
    exact S202a hp0 hp1 hx h1 h2 h12 hax hbx ha' hb' hne hab hab'
  push Not at htwo
  have honly : ∀ c d, c ≠ x → d ≠ x → ¬ RH c d → c = a ∧ d = b := fun c d hc hd h => by
    have := htwo c d hc hd h; simp only [Prod.mk.injEq] at this; exact ⟨this.1.symm, this.2.symm⟩
  by_cases hab' : a = b
  · subst hab'
    exact absurd ⟨a, fun c d hc hd => ⟨honly c d hc hd, by rintro ⟨rfl, rfl⟩; exact hab⟩⟩ hnotLoop
  · exact S202c_arrow hp0 hp1 hx hax hbx hab' hab honly

/-- **S202(c)**, summary at `p = 1/2`: with `k ≥ 3` non-central points, `ℋ + s` is absent
whenever `ℋ` is not complete. -/
theorem S202_notComplete [Fintype W] [DecidableEq W] {RH : W → W → Prop} [DecidableRel RH]
    {x : W} (hx : IsCentral RH x)
    {y1 y2 y3 : W} (h1 : y1 ≠ x) (h2 : y2 ≠ x) (h3 : y3 ≠ x) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3)
    (h23 : y2 ≠ y3) {a b : W} (hax : a ≠ x) (hbx : b ≠ x) (hab : ¬ RH a b) :
    Absent (1 / 2 : ℝ) (s202Plus RH x) := by
  by_cases hloop : ∃ u, ∀ a b, a ≠ x → b ≠ x → (¬ RH a b ↔ a = u ∧ b = u)
  · obtain ⟨u, hu⟩ := hloop
    obtain ⟨ha, hb⟩ := (hu a b hax hbx).1 hab
    rw [ha, hb] at hab
    rw [ha] at hax
    obtain ⟨w1, w2, hw1, hw2, hu1, hu2, hw12⟩ := s202_two_others (u := u) h1 h2 h3 h12 h13 h23
    exact S202c_loop hx hax hw1 hw2 hu1 hu2 hw12 hab fun c d hc hd => (hu c d hc hd).1
  · exact S202_notComplete_every_p (by norm_num) (by norm_num) hx h1 h2 h12 hax hbx hab hloop

end Modal
