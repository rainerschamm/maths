import Maths.Statements.S176
import Maths.Random.S225Simple

/-!
# S197 (monograph Theorem 10.47, `thm:one-more-arrow`): one more arrow in a simple frame

Notation (statement 197 and §10 of the monograph). A frame has a central point `x`; the other points
are its *non-central points*. A *sink* is a non-central point that every non-central point sees
(itself included). A congruence is *proper* if it has at least two blocks and fewer blocks than the
frame has points (`s197Proper`: not the congruence with one block and not the one whose blocks are
single points; for finite frames this is the same, `s197_proper_of_card`, `s197_card_of_proper`).
A frame is **simple** (`S225Simple`, Theorem 175) if it has no sink and no proper congruence, and
**rigid** (`s197Rigid`) if it has no sink and the quotient by every proper congruence is complete
(every block sees every block). `s197Add R z t` is `R` with the arrow `z → t` added.

**Lemma 10.38 (`lem:point-z`), `s197_point_z`.** A simple frame with at least two non-central points
has exactly one non-central point `z` without arrows to non-central points.

**Theorem 197.**
(a) `S197a`: let `ℱ` be simple with `k ≥ 3` non-central points (here: a third non-central point
  besides `z` and `t`), `z` its point without arrows to non-central points, and `t ≠ z`
  non-central with (N) `t → y` for every non-central `y ∉ {z, t}`. Then `𝒢 = ℱ + (z → t)` has no
  sink, the division `{x}`, `V` is a proper congruence of `𝒢`, and every proper congruence of `𝒢`
  has exactly the two blocks of `x` and of `t` and a complete quotient. `S197a_rigid`: `𝒢` is
  rigid and not simple; `S197a_two`: such a quotient has exactly two points; `S197a_axiom`: `𝒢` is
  an axiom frame for every `0 < p < 1` (`s197_axiom_of_rigid`: rigid frames are axiom frames).
  The consequences (N′) and (M) of (N) are `s197_N'` and `s197_M`.
(b) `S197b`, `S197b_axiom`: for a simple frame `ℱ₀` on `W0` with a point `z` without arrows to
  non-central points, another non-central point, and (H) no non-central point has arrows to
  exactly the non-central points other than `z`, the frame `s197B` on `Option W0` (`none` is the new
  point `t`: `x ↔ t`, `t → y` for every `y ≠ z`, a loop iff `ℓ`, and `z → t`) is rigid, not simple,
  and an axiom frame for every `0 < p < 1`.

**Not formalised.** (c), the count `2^{k²-9.82k}` (superseded in the book by Theorem 200): it rests
on the construction and the probability estimates of the proof of Theorem 195(b), which are not in
Lean. What is left for (c) is exactly that input: at least `2^{κ²-7.82κ}` labelled simple frames with
`κ = k-1` non-central points satisfy (H); given that, (b) and the injectivity of the construction
(the frame determines `ℱ₀` and the loop) give the count.

**Proof.** The book's, with these changes. The division of Case 3b (`A ∪ T`, `B`, the other
blocks) is the pull-back of `θ` along the map sending the block of `t` to `x`. The four cases are
ordered: `t ∈ A` and `B = {z}` (both by `s197_transfer`: a congruence of `𝒢` in which no point of
the block of `z` has an arrow of `ℱ` into the block of `t`, unless `t ∈ A`, is one of `ℱ`), then
`B = A`, `t ∈ B`, and 3b. "Exactly two blocks" is stated as: every point is in the block of `x` or
in that of `t`, and `t` is not in the block of `x`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

variable {W : Type*}

/-! ## General notions -/

/-- A proper congruence: neither one block nor all blocks single points. -/
def s197Proper (s : Setoid W) : Prop := ¬ (∀ u v, s u v) ∧ ¬ (∀ u v, s u v → u = v)

/-- **Rigid**: no sink, and the quotient by every proper congruence is complete. -/
def s197Rigid (R : W → W → Prop) (x : W) : Prop :=
  (∀ y, y ≠ x → ∃ y', y' ≠ x ∧ ¬ R y' y) ∧
    ∀ s : Setoid W, IsCongruence R s → s197Proper s → ∀ a b, quotRel R s a b

/-- The frame `R` with the arrow `z → t` added. -/
def s197Add (R : W → W → Prop) (z t : W) : W → W → Prop := fun a b => R a b ∨ (a = z ∧ b = t)

/-- The division into the fibres of a map. -/
def s197Div {α : Type*} (f : W → α) : Setoid W where
  r a b := f a = f b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The pull-back of a setoid along a map. -/
def s197Pull (s : Setoid W) (g : W → W) : Setoid W where
  r a b := s (g a) (g b)
  iseqv := ⟨fun _ => s.refl _, fun h => s.symm h, fun h1 h2 => s.trans h1 h2⟩

/-- The division into `{x}` and the non-central points. -/
def s197XV (x : W) : Setoid W where
  r a b := (a = x ↔ b = x)
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

lemma s197XV_iff {x a b : W} : s197XV x a b ↔ (a = x ↔ b = x) := Iff.rfl

lemma s197Div_iff {α : Type*} {f : W → α} {a b : W} : s197Div f a b ↔ f a = f b := Iff.rfl

lemma s197Pull_iff {s : Setoid W} {g : W → W} {a b : W} : s197Pull s g a b ↔ s (g a) (g b) :=
  Iff.rfl

/-- In a simple frame every congruence is trivial. -/
lemma s197_not_proper {R : W → W → Prop} {x : W} (hs : S225Simple R x) {s : Setoid W}
    (hc : IsCongruence R s) (hp : s197Proper s) : False := by
  rcases hs.2 s hc with h | h
  · exact hp.1 h
  · exact hp.2 h

lemma s197_quotRel_mk {R : W → W → Prop} {s : Setoid W} {a b u v : W} (hu : s u a) (hv : s v b)
    (h : R u v) : quotRel R s (Quotient.mk s a) (Quotient.mk s b) :=
  ⟨u, v, Quotient.sound hu, Quotient.sound hv, h⟩

/-- A quotient in which every point is in the block of `x` or of `t`, and some point of the block
of `t` sees that block, is complete (`x` central). -/
lemma s197_complete_of {R : W → W → Prop} {x t : W} (hx : IsCentral R x) {s : Setoid W}
    (hall : ∀ u, s u x ∨ s u t) (hTT : ∃ u v, s u t ∧ s v t ∧ R u v) :
    ∀ a b, quotRel R s a b := by
  intro a b
  induction a using Quotient.ind with | _ a => ?_
  induction b using Quotient.ind with | _ b => ?_
  rcases hall a with ha | ha
  · exact s197_quotRel_mk (s.symm ha) (s.refl b) (hx.2 b).1
  rcases hall b with hb | hb
  · exact s197_quotRel_mk (s.refl a) (s.symm hb) (hx.2 a).2
  obtain ⟨u, v, hu, hv, huv⟩ := hTT
  exact s197_quotRel_mk (s.trans hu (s.symm ha)) (s.trans hv (s.symm hb)) huv

/-! ## Proper congruences of finite frames -/

lemma s197_proper_of_card [Finite W] {s : Setoid W} (h2 : 2 ≤ Nat.card (Quotient s))
    (hlt : Nat.card (Quotient s) < Nat.card W) : s197Proper s := by
  refine ⟨fun hall => ?_, fun hdis => ?_⟩
  · have : Subsingleton (Quotient s) := ⟨fun a b => by
      induction a using Quotient.ind with | _ a => ?_
      induction b using Quotient.ind with | _ b => ?_
      exact Quotient.sound (hall a b)⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  · have hinj : Function.Injective (Quotient.mk s) := fun a b h => hdis a b (Quotient.exact h)
    have := hinj.bijective_of_nat_card_le hlt.le
    have := Nat.card_le_card_of_injective _ hinj
    omega

lemma s197_card_of_proper [Finite W] {s : Setoid W} (hp : s197Proper s) :
    2 ≤ Nat.card (Quotient s) ∧ Nat.card (Quotient s) < Nat.card W := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have h1 : Nat.card (Quotient s) ≤ 1 := by omega
    have := Finite.card_le_one_iff_subsingleton.1 h1
    exact hp.1 fun a b => Quotient.exact (Subsingleton.elim (Quotient.mk s a) (Quotient.mk s b))
  · have hsurj : Function.Surjective (Quotient.mk s) := Quotient.mk_surjective
    have hle := Nat.card_le_card_of_surjective _ hsurj
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hb := hsurj.bijective_of_nat_card_le heq.ge
      exact hp.2 fun a b h => hb.1 (Quotient.sound h)

/-- **Rigid frames are axiom frames**, for every `0 < p < 1` (S99; complete frames are present). -/
theorem s197_axiom_of_rigid [Finite W] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {R : W → W → Prop}
    {x : W} (hx : IsCentral R x) (hne : ∃ y, y ≠ x) (hr : s197Rigid R x) : s168Axiom p R := by
  classical
  have := Fintype.ofFinite W
  have hsink : ∀ s, ¬ IsSink R x s := fun s ⟨hsx, hs⟩ => by
    obtain ⟨y', hy', hn⟩ := hr.1 s hsx
    exact hn (hs y' hy')
  refine s168_axiom_of hp0 hp1 hx (S099 hp0 hp1 hx hne hsink) fun s hc h2 hlt => ?_
  have hcomp := hr.2 s hc (s197_proper_of_card h2 hlt)
  have : Nonempty (Quotient s) := ⟨Quotient.mk s x⟩
  exact s168_not_absent_of_present (s168_complete_present hp0 hp1 hcomp)

/-! ## The point without arrows (Lemma 10.38) -/

section pointZ

variable {R : W → W → Prop} {x : W}

/-- At least one point without arrows to non-central points. -/
theorem s197_point_z_exists (hx : IsCentral R x) (hs : S225Simple R x) {y1 y2 : W} (h1 : y1 ≠ x)
    (h2 : y2 ≠ x) (h12 : y1 ≠ y2) : ∃ z, z ≠ x ∧ ∀ y, y ≠ x → ¬ R z y := by
  classical
  by_contra hno
  push Not at hno
  refine s197_not_proper hs (s := s197XV x) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    simp only [s197XV_iff] at huu' ⊢
    by_cases hv : v = x
    · exact ⟨x, (hx.2 u').2, by simp [hv]⟩
    by_cases hu' : u' = x
    · exact ⟨v, hu' ▸ (hx.2 v).1, Iff.rfl⟩
    obtain ⟨w, hw, hR⟩ := hno u' hu'
    exact ⟨w, hR, by simp [hv, hw]⟩
  · have := h x y1
    simp [s197XV_iff, h1] at this
  · exact h12 (h y1 y2 (by simp [s197XV_iff, h1, h2]))

/-- At most one point without arrows to non-central points. -/
theorem s197_point_z_unique (hx : IsCentral R x) (hs : S225Simple R x) {z1 z2 : W} (h1 : z1 ≠ x)
    (h2 : z2 ≠ x) (hz1 : ∀ y, y ≠ x → ¬ R z1 y) (hz2 : ∀ y, y ≠ x → ¬ R z2 y) : z1 = z2 := by
  classical
  by_contra hne
  let f : W → W := fun u => if u = z2 then z1 else u
  have hfx : f x = x := by simp [f, Ne.symm h2]
  refine s197_not_proper hs (s := s197Div f) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    simp only [s197Div_iff] at huu' ⊢
    by_cases huu : u = u'
    · exact ⟨v, huu ▸ huv, rfl⟩
    -- `u` and `u'` are `z1` and `z2`
    have hu : u = z1 ∨ u = z2 := by
      simp only [f] at huu'; split_ifs at huu' <;> simp_all
    have hv : v = x := by
      by_contra hv
      rcases hu with rfl | rfl
      · exact hz1 v hv huv
      · exact hz2 v hv huv
    exact ⟨x, (hx.2 u').2, by rw [hv]⟩
  · have := h z1 x
    simp only [s197Div_iff, hfx, f, hne] at this
    exact h1 this
  · have := h z2 z1 (by simp [s197Div_iff, f])
    exact hne this.symm

/-- **Lemma 10.38**: a simple frame with two non-central points has exactly one non-central point
without arrows to non-central points. -/
theorem s197_point_z (hx : IsCentral R x) (hs : S225Simple R x) {y1 y2 : W} (h1 : y1 ≠ x)
    (h2 : y2 ≠ x) (h12 : y1 ≠ y2) : ∃! z, z ≠ x ∧ ∀ y, y ≠ x → ¬ R z y := by
  obtain ⟨z, hz⟩ := s197_point_z_exists hx hs h1 h2 h12
  exact ⟨z, hz, fun z' hz' => s197_point_z_unique hx hs hz'.1 hz.1 hz'.2 hz.2⟩

/-- Every non-central point other than `z` has an arrow to a non-central point. -/
lemma s197_others_see (hx : IsCentral R x) (hs : S225Simple R x) {z : W} (hzx : z ≠ x)
    (hz : ∀ y, y ≠ x → ¬ R z y) {y : W} (hyx : y ≠ x) (hyz : y ≠ z) : ∃ v, v ≠ x ∧ R y v := by
  by_contra h
  push Not at h
  exact hyz (s197_point_z_unique hx hs hyx hzx (fun v hv hR => h v hv hR) hz)

end pointZ

/-! ## One more arrow: the common part of Theorem 197(a) and Proposition 198(c) -/

section addArrow

variable {R : W → W → Prop} {x z t : W}

lemma s197Add_central (hx : IsCentral R x) : IsCentral (s197Add R z t) x :=
  ⟨Or.inl hx.1, fun u => ⟨Or.inl (hx.2 u).1, Or.inl (hx.2 u).2⟩⟩

lemma s197Add_of_ne {a b : W} (ha : a ≠ z) : s197Add R z t a b ↔ R a b := by
  simp [s197Add, ha]

lemma s197Add_z (hz : ∀ y, y ≠ x → ¬ R z y) {v : W} (h : s197Add R z t z v) : v = x ∨ v = t := by
  rcases h with h | ⟨_, h⟩
  · by_contra hv
    push Not at hv
    exact hz v hv.1 h
  · exact Or.inr h

/-- **Transfer.** A congruence of `𝒢` is one of `ℱ` if no point of the block of `z` has an arrow of
`ℱ` into the block of `t`, unless `t` lies in the block of `x`. -/
lemma s197_transfer (hx : IsCentral R x) {s : Setoid W}
    (hc : IsCongruence (s197Add R z t) s)
    (h : ∀ u v, s u z → R u v → s v t → s t x) : IsCongruence R s := by
  intro u u' v huu' huv
  obtain ⟨v', hv', hvv'⟩ := hc u u' v huu' (Or.inl huv)
  rcases hv' with hR | ⟨h1, h2⟩
  · exact ⟨v', hR, hvv'⟩
  · subst h1 h2
    exact ⟨x, (hx.2 _).2, s.trans hvv' (h u v huu' huv hvv')⟩

/-- In `𝒢` every point of the block of `z` has its arrows into the blocks of `x` and `t`. -/
lemma s197_blockZ (hz : ∀ y, y ≠ x → ¬ R z y) {s : Setoid W}
    (hc : IsCongruence (s197Add R z t) s) {u v : W} (hu : s u z) (huv : s197Add R z t u v) :
    s v x ∨ s v t := by
  obtain ⟨v', hv', hvv'⟩ := hc u z v hu huv
  rcases s197Add_z hz hv' with rfl | rfl
  · exact Or.inl hvv'
  · exact Or.inr hvv'

/-- In `𝒢` every point of the block of `z` sees the block of `t`. -/
lemma s197_blockZ_sees {s : Setoid W} (hc : IsCongruence (s197Add R z t) s) {u : W}
    (hu : s u z) : ∃ v, s197Add R z t u v ∧ s v t := by
  obtain ⟨v', hv', hvv'⟩ := hc z u t (s.symm hu) (Or.inr ⟨rfl, rfl⟩)
  exact ⟨v', hv', s.symm hvv'⟩

/-- The division `{x}`, `V` is a proper congruence of `𝒢`. -/
lemma s197_xV (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x) (htz : t ≠ z)
    (hz : ∀ y, y ≠ x → ¬ R z y) (htx : t ≠ x) :
    IsCongruence (s197Add R z t) (s197XV x) ∧
      s197Proper (s197XV x) := by
  classical
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    simp only [s197XV_iff] at huu' ⊢
    by_cases hv : v = x
    · exact ⟨x, (s197Add_central hx (z := z) (t := t)).2 u' |>.2, by simp [hv]⟩
    by_cases hu' : u' = x
    · exact ⟨v, hu' ▸ ((s197Add_central hx).2 v).1, Iff.rfl⟩
    by_cases hu'z : u' = z
    · exact ⟨t, Or.inr ⟨hu'z, rfl⟩, by simp [hv, htx]⟩
    obtain ⟨w, hw, hR⟩ := s197_others_see hx hs hzx hz hu' hu'z
    exact ⟨w, Or.inl hR, by simp [hv, hw]⟩
  · have := h x z
    simp [s197XV_iff, hzx] at this
  · exact htz (h t z (by simp [s197XV_iff, hzx, htx]))

/-- `𝒢` has no sink other than `t`: a sink `s ≠ t` of `𝒢` would be one of `ℱ`. -/
lemma s197_sink_t (hs : S225Simple R x) {s : W} (hsx : s ≠ x) (hst : s ≠ t) :
    ∃ y', y' ≠ x ∧ ¬ s197Add R z t y' s := by
  obtain ⟨y', hy', hn⟩ := hs.1 s hsx
  exact ⟨y', hy', fun h => h.elim hn fun h => hst h.2⟩

end addArrow

/-! ## Theorem 197(a) -/

section thm197a

variable {R : W → W → Prop} {x z t : W}

/-- (N′): `t` has no arrow to `z`. -/
theorem s197_N' (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x) (htx : t ≠ x)
    (htz : t ≠ z) (hN : ∀ y, y ≠ x → y ≠ z → y ≠ t → R t y) : ¬ R t z := by
  intro htz'
  refine s197_not_proper hs (s := s167Collapse x {t}) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · refine (S167_collapse hx {t}).2 fun a ha v hv => ?_
    rw [Set.mem_singleton_iff] at ha hv
    subst ha
    by_cases hvx : v = x
    · exact hvx ▸ (hx.2 a).2
    by_cases hvz : v = z
    · exact hvz ▸ htz'
    exact hN v hvx hvz hv
  · rcases h z x with h | ⟨h1, _⟩
    · exact hzx h
    · rcases h1 with h1 | h1
      · exact hzx h1
      · exact htz (Set.mem_singleton_iff.1 h1).symm
  · exact htx (h t x (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))

/-- (M): some non-central point other than `z`, `t` has no arrow to `t`. -/
theorem s197_M (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x) (htx : t ≠ x)
    (htz : t ≠ z) (hz : ∀ y, y ≠ x → ¬ R z y) (hN : ∀ y, y ≠ x → y ≠ z → y ≠ t → R t y)
    (hY : ∃ y, y ≠ x ∧ y ≠ z ∧ y ≠ t) : ∃ y, y ≠ x ∧ y ≠ z ∧ y ≠ t ∧ ¬ R y t := by
  classical
  by_contra hno
  push Not at hno
  have hN' := s197_N' hx hs hzx htx htz hN
  -- blocks: 0 = `{x} ∪ Y₁`, 1 = `{z}`, 2 = `C = {t} ∪ Y₀`
  let f : W → ℕ := fun u => if u = z then 1 else if u = t then 2 else
    if u = x ∨ R u z then 0 else 2
  have f0 : ∀ u, f u = 0 ↔ u ≠ z ∧ u ≠ t ∧ (u = x ∨ R u z) := fun u => by
    simp only [f]; split_ifs <;> simp_all
  have f1 : ∀ u, f u = 1 ↔ u = z := fun u => by
    simp only [f]; split_ifs <;> simp_all
  have f2 : ∀ u, f u = 2 ↔ u ≠ z ∧ (u = t ∨ (u ≠ x ∧ ¬ R u z)) := fun u => by
    simp only [f]; split_ifs <;> (simp_all; try tauto)
  have fall : ∀ u, f u = 0 ∨ f u = 1 ∨ f u = 2 := fun u => by
    simp only [f]; split_ifs <;> simp
  have hft : f t = 2 := (f2 t).2 ⟨htz, Or.inl rfl⟩
  have hfx : f x = 0 := (f0 x).2 ⟨hzx.symm, htx.symm, Or.inl rfl⟩
  have hRC : ∀ u, f u = 2 → ¬ R u z := fun u hu h => by
    obtain ⟨_, hu⟩ := (f2 u).1 hu
    rcases hu with rfl | ⟨_, hu⟩
    · exact hN' h
    · exact hu h
  -- all or none of `C` sees `C`
  have hCC : ∀ u u', f u = 2 → f u' = 2 → (∃ v, R u v ∧ f v = 2) → ∃ v', R u' v' ∧ f v' = 2 := by
    intro u u' hu hu' hsee
    by_cases hu't : u' = t
    · subst hu't
      by_cases hut : u = u'
      · exact hut ▸ hsee
      obtain ⟨huz, hu⟩ := (f2 u).1 hu
      rcases hu with h | ⟨hux, _⟩
      · exact absurd h hut
      exact ⟨u, hN u hux huz hut, (f2 u).2 ⟨huz, Or.inr ⟨hux, hRC u ‹_›⟩⟩⟩
    obtain ⟨hu'z, hu'⟩ := (f2 u').1 hu'
    rcases hu' with h | ⟨hu'x, _⟩
    · exact absurd h hu't
    exact ⟨t, hno u' hu'x hu'z hu't, hft⟩
  refine s197_not_proper hs (s := s197Div f) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    simp only [s197Div_iff] at huu' ⊢
    rcases fall v with hv | hv | hv
    · exact ⟨x, (hx.2 u').2, hv.trans hfx.symm⟩
    · have hvz := (f1 v).1 hv
      subst hvz
      have hu0 : f u = 0 := by
        rcases fall u with h | h | h
        · exact h
        · exact absurd ((f1 u).1 h ▸ huv) (hz v hzx)
        · exact absurd huv (hRC u h)
      obtain ⟨_, _, hu'⟩ := (f0 u').1 (huu' ▸ hu0)
      rcases hu' with rfl | hu'
      · exact ⟨v, (hx.2 v).1, rfl⟩
      · exact ⟨v, hu', rfl⟩
    · rcases fall u with hu | hu | hu
      · obtain ⟨hu'z, hu't, hu'⟩ := (f0 u').1 (huu' ▸ hu)
        by_cases hu'x : u' = x
        · subst hu'x
          exact ⟨v, (hx.2 v).1, rfl⟩
        exact ⟨t, hno u' hu'x hu'z hu't, hv.trans hft.symm⟩
      · have huz := (f1 u).1 hu
        subst huz
        have hvx : v = x := by
          by_contra hvx; exact hz v hvx huv
        rw [hvx, hfx] at hv; exact absurd hv (by norm_num)
      · obtain ⟨v', hv', hfv'⟩ := hCC u u' hu (huu' ▸ hu) ⟨v, huv, hv⟩
        exact ⟨v', hv', hv.trans hfv'.symm⟩
  · have : f z = f x := h z x
    rw [hfx, (f1 z).2 rfl] at this
    exact absurd this (by norm_num)
  · obtain ⟨y, hyx, hyz, hyt⟩ := hY
    rcases fall y with hy | hy | hy
    · exact hyx (h y x (hy.trans hfx.symm))
    · exact hyz ((f1 y).1 hy)
    · exact hyt (h y t (hy.trans hft.symm))

/-- **Theorem 197(a)**: `𝒢 = ℱ + (z → t)` has no sink; `{x}`, `V` is a proper congruence of `𝒢`;
every proper congruence of `𝒢` has the two blocks of `x` and of `t` (different) and a complete
quotient. -/
theorem S197a (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x)
    (hz : ∀ y, y ≠ x → ¬ R z y) (htx : t ≠ x) (htz : t ≠ z)
    (hN : ∀ y, y ≠ x → y ≠ z → y ≠ t → R t y) (hY : ∃ y, y ≠ x ∧ y ≠ z ∧ y ≠ t) :
    (∀ y, y ≠ x → ∃ y', y' ≠ x ∧ ¬ s197Add R z t y' y) ∧
    (IsCongruence (s197Add R z t) (s197XV x) ∧ s197Proper (s197XV x)) ∧
    ∀ s : Setoid W, IsCongruence (s197Add R z t) s → s197Proper s →
      (∀ u, s u x ∨ s u t) ∧ ¬ s t x ∧ ∀ a b, quotRel (s197Add R z t) s a b := by
  classical
  obtain ⟨m, hmx, hmz, hmt, hmR⟩ := s197_M hx hs hzx htx htz hz hN hY
  refine ⟨fun y hy => ?_, s197_xV hx hs hzx htz hz htx, fun s hc hp => ?_⟩
  · by_cases hyt : y = t
    · subst hyt
      exact ⟨m, hmx, fun h => h.elim hmR fun h => hmz h.1⟩
    · exact s197_sink_t hs hy hyt
  have hGx : IsCentral (s197Add R z t) x := s197Add_central hx
  have hnotR : ¬ IsCongruence R s := fun h => s197_not_proper hs h hp
  have htA : ¬ s t x := fun h => hnotR (s197_transfer hx hc fun _ _ _ _ _ => h)
  have key : (∀ u, s u x ∨ s u t) ∧ ∃ u v, s u t ∧ s v t ∧ s197Add R z t u v := by
    by_cases hzA : s z x
    · -- Case 2: `B = A`
      have hall : ∀ u, s u x ∨ s u t := fun u => by
        by_cases hux : s u x
        · exact Or.inl hux
        obtain ⟨v', hv', huv'⟩ := hc x z u (s.symm hzA) (hGx.2 u).1
        rcases s197Add_z hz hv' with rfl | rfl
        · exact Or.inl huv'
        · exact Or.inr huv'
      refine ⟨hall, ?_⟩
      by_cases hC : ∃ c, c ≠ t ∧ s c t
      · obtain ⟨c, hct, hcs⟩ := hC
        have hcx : c ≠ x := fun h => htA (s.symm (h ▸ hcs))
        have hcz : c ≠ z := fun h => htA (s.trans (s.symm (h ▸ hcs)) hzA)
        exact ⟨t, c, s.refl t, hcs, Or.inl (hN c hcx hcz hct)⟩
      · push Not at hC
        exfalso
        have hmx' : s m x := (hall m).resolve_right (hC m hmt)
        obtain ⟨v', hv', hv's⟩ := hc x m t (s.symm hmx') (hGx.2 t).1
        have : v' = t := by
          by_contra h
          exact hC v' h (s.symm hv's)
        subst this
        exact hmR ((s197Add_of_ne hmz).1 hv')
    by_cases hzt : s z t
    · -- Case 3c: `t ∈ B`
      refine ⟨fun u => ?_, z, t, hzt, s.refl t, Or.inr ⟨rfl, rfl⟩⟩
      by_cases hux : u = x
      · exact Or.inl (hux ▸ s.refl _)
      by_cases huz : u = z
      · exact Or.inr (huz ▸ hzt)
      by_cases hut : u = t
      · exact Or.inr (hut ▸ s.refl _)
      obtain ⟨v', hv', huv'⟩ := hc t z u (s.symm hzt) (Or.inl (hN u hux huz hut))
      rcases s197Add_z hz hv' with rfl | rfl
      · exact Or.inl huv'
      · exact Or.inr huv'
    exfalso
    by_cases hB : ∃ u, u ≠ z ∧ s u z
    swap
    · -- Case 1: `B = {z}`
      push Not at hB
      refine hnotR (s197_transfer hx hc fun u v hu hRuv hvt => ?_)
      have huz : u = z := by
        by_contra h
        exact hB u h hu
      subst huz
      have hvx : v = x := by
        by_contra h
        exact hz v h hRuv
      subst hvx
      exact s.symm hvt
    -- Case 3b: the block of `t` moved into the block of `x` gives a proper congruence of `ℱ`
    obtain ⟨u0, hu0z, hu0s⟩ := hB
    have hu0x : u0 ≠ x := fun h => hzA (s.symm (h ▸ hu0s))
    have hu0t : u0 ≠ t := fun h => hzt (s.symm (h ▸ hu0s))
    let g : W → W := fun u => if s u t then x else u
    have hg1 : ∀ u, s u t → g u = x := fun u h => by simp [g, h]
    have hg2 : ∀ u, ¬ s u t → g u = u := fun u h => by simp [g, h]
    have hxt : ¬ s x t := fun h => htA (s.symm h)
    have hgA : ∀ v, (s v x ∨ s v t) → s (g v) x := fun v hv => by
      by_cases hvt : s v t
      · rw [hg1 v hvt]
      · rw [hg2 v hvt]; exact hv.resolve_right hvt
    have hT : ∀ v, ¬ s v x → ¬ s v t → ∃ w, R t w ∧ s v w := fun v hvx hvt => by
      by_cases hvz : s v z
      · exact ⟨u0, hN u0 hu0x hu0z hu0t, s.trans hvz (s.symm hu0s)⟩
      · have h1 : v ≠ x := fun h => hvx (h ▸ s.refl _)
        have h2 : v ≠ z := fun h => hvz (h ▸ s.refl _)
        have h3 : v ≠ t := fun h => hvt (h ▸ s.refl _)
        exact ⟨v, hN v h1 h2 h3, s.refl v⟩
    have hP : ∀ u, (s u x ∨ s u t) → ∀ v, ¬ s v x → ¬ s v t → ∃ v', R u v' ∧ s v v' := by
      intro u hu v hvx hvt
      rcases hu with hux | hut
      · have huz : u ≠ z := fun h => hzA (h ▸ hux)
        obtain ⟨v', hv', hvv'⟩ := hc x u v (s.symm hux) (hGx.2 v).1
        exact ⟨v', (s197Add_of_ne huz).1 hv', hvv'⟩
      · have huz : u ≠ z := fun h => hzt (h ▸ hut)
        obtain ⟨w, hw, hvw⟩ := hT v hvx hvt
        obtain ⟨v', hv', hwv'⟩ := hc t u w (s.symm hut) (Or.inl hw)
        exact ⟨v', (s197Add_of_ne huz).1 hv', s.trans hvw hwv'⟩
    refine hs.2 (s197Pull s g) ?_ |>.elim (fun h => ?_) (fun h => ?_)
    · intro u u' v huu' huv
      simp only [s197Pull_iff] at huu' ⊢
      by_cases hv : s v x ∨ s v t
      · refine ⟨x, (hx.2 u').2, ?_⟩
        rw [hg2 x hxt]
        exact hgA v hv
      push Not at hv
      obtain ⟨hvx, hvt⟩ := hv
      rw [hg2 v hvt]
      by_cases hu' : s u' x ∨ s u' t
      · obtain ⟨v', hR, hvv'⟩ := hP u' hu' v hvx hvt
        have hv't : ¬ s v' t := fun h => hvt (s.trans hvv' h)
        exact ⟨v', hR, by rw [hg2 v' hv't]; exact hvv'⟩
      push Not at hu'
      obtain ⟨hu'x, hu't⟩ := hu'
      rw [hg2 u' hu't] at huu'
      have hut : ¬ s u t := fun h => by
        rw [hg1 u h] at huu'
        exact hu'x (s.symm huu')
      rw [hg2 u hut] at huu'
      have huz : u ≠ z := fun h => by
        subst h
        rcases s197_blockZ hz hc (s.refl _) (Or.inl huv) with h | h
        · exact hvx h
        · exact hvt h
      obtain ⟨v', hv', hvv'⟩ := hc u u' v huu' ((s197Add_of_ne huz).2 huv)
      rcases hv' with hR | ⟨_, h2⟩
      · have hv't : ¬ s v' t := fun h => hvt (s.trans hvv' h)
        exact ⟨v', hR, by rw [hg2 v' hv't]; exact hvv'⟩
      · subst h2
        exact absurd hvv' hvt
    · have := h z x
      simp only [s197Pull_iff, hg2 z hzt, hg2 x hxt] at this
      exact hzA this
    · have := h u0 z
      simp only [s197Pull_iff, hg2 z hzt, hg2 u0 (fun h' => hzt (s.trans (s.symm hu0s) h'))]
        at this
      exact hu0z (this hu0s)
  exact ⟨key.1, htA, s197_complete_of hGx key.1 key.2⟩

/-- **Theorem 197(a)**, conclusion: `𝒢` is rigid and not simple. -/
theorem S197a_rigid (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x)
    (hz : ∀ y, y ≠ x → ¬ R z y) (htx : t ≠ x) (htz : t ≠ z)
    (hN : ∀ y, y ≠ x → y ≠ z → y ≠ t → R t y) (hY : ∃ y, y ≠ x ∧ y ≠ z ∧ y ≠ t) :
    s197Rigid (s197Add R z t) x ∧ ¬ S225Simple (s197Add R z t) x := by
  obtain ⟨h1, ⟨h2c, h2p⟩, h3⟩ := S197a hx hs hzx hz htx htz hN hY
  exact ⟨⟨h1, fun s hc hp => (h3 s hc hp).2.2⟩, fun h => s197_not_proper h h2c h2p⟩

/-- **Theorem 197(a)**: every proper quotient of `𝒢` has exactly two points. -/
theorem S197a_two [Finite W] (hx : IsCentral R x) (hs : S225Simple R x) (hzx : z ≠ x)
    (hz : ∀ y, y ≠ x → ¬ R z y) (htx : t ≠ x) (htz : t ≠ z)
    (hN : ∀ y, y ≠ x → y ≠ z → y ≠ t → R t y) (hY : ∃ y, y ≠ x ∧ y ≠ z ∧ y ≠ t)
    (s : Setoid W) (hc : IsCongruence (s197Add R z t) s) (hp : s197Proper s) :
    Nat.card (Quotient s) = 2 := by
  obtain ⟨hall, htA, -⟩ := (S197a hx hs hzx hz htx htz hN hY).2.2 s hc hp
  refine Nat.card_eq_two_iff.2 ⟨Quotient.mk s x, Quotient.mk s t,
    fun h => htA (s.symm (Quotient.exact h)), ?_⟩
  ext a
  induction a using Quotient.ind with | _ a => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases hall a with h | h
  · exact Or.inl (Quotient.sound h)
  · exact Or.inr (Quotient.sound h)

/-- **Theorem 197(a)**: `𝒢` is an axiom frame for every `0 < p < 1`. -/
theorem S197a_axiom [Finite W] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : IsCentral R x)
    (hs : S225Simple R x) (hzx : z ≠ x) (hz : ∀ y, y ≠ x → ¬ R z y) (htx : t ≠ x) (htz : t ≠ z)
    (hN : ∀ y, y ≠ x → y ≠ z → y ≠ t → R t y) (hY : ∃ y, y ≠ x ∧ y ≠ z ∧ y ≠ t) :
    s168Axiom p (s197Add R z t) :=
  s197_axiom_of_rigid hp0 hp1 (s197Add_central hx) ⟨z, hzx⟩
    (S197a_rigid hx hs hzx hz htx htz hN hY).1

end thm197a

/-! ## Theorem 197(b) -/

section thm197b

variable {W0 : Type*}

/-- The frame of Theorem 197(b) on `Option W0` (`none` is the new point `t`): `ℱ₀` on the old
points; `x ↔ t`; `t → y` for every old `y ≠ z`; a loop at `t` iff `ℓ`; `z → t`; no other arrows. -/
def s197B (R0 : W0 → W0 → Prop) (x0 z : W0) (ℓ : Prop) : Option W0 → Option W0 → Prop
  | some a, some b => R0 a b
  | some a, none => a = x0 ∨ a = z
  | none, some b => b = x0 ∨ b ≠ z
  | none, none => ℓ

lemma s197B_eq (R0 : W0 → W0 → Prop) (x0 z : W0) (ℓ : Prop) :
    s197B R0 x0 z ℓ = s197Add (s176Ext R0 x0 {z} ℓ) (some z) none := by
  funext a b
  apply propext
  rcases a with _ | a <;> rcases b with _ | b <;> simp [s197B, s197Add, s176Ext]

lemma s197_ext_central {R0 : W0 → W0 → Prop} {x0 : W0} (hx : IsCentral R0 x0) (O : Set W0)
    (ℓ : Prop) : IsCentral (s176Ext R0 x0 O ℓ) (some x0) :=
  ⟨hx.1, fun u => by
    rcases u with _ | b
    · exact ⟨rfl, Or.inl rfl⟩
    · exact hx.2 b⟩

/-- **Theorem 197(b)**: for a simple frame `ℱ₀` with a point `z` without arrows to non-central
points, a second non-central point `y0`, and (H), the frame `s197B` is rigid and not simple. -/
theorem S197b {R0 : W0 → W0 → Prop} {x0 z : W0} (hx : IsCentral R0 x0) (hs : S225Simple R0 x0)
    (hzx : z ≠ x0) (hz : ∀ y, y ≠ x0 → ¬ R0 z y) {y0 : W0} (hy0x : y0 ≠ x0) (hy0z : y0 ≠ z)
    (hH : ∀ y, y ≠ x0 → ¬ ∀ b, b ≠ x0 → (R0 y b ↔ b ≠ z)) (ℓ : Prop) :
    s197Rigid (s197B R0 x0 z ℓ) (some x0) ∧ ¬ S225Simple (s197B R0 x0 z ℓ) (some x0) := by
  rw [s197B_eq]
  set R := s176Ext R0 x0 {z} ℓ with hR
  have hxR : IsCentral R (some x0) := s197_ext_central hx {z} ℓ
  have hsR : S225Simple R (some x0) := by
    refine s225_ext_simple (W := Option W0) (e := some) (w := none) (Option.some_injective _)
      (fun u => by rcases u with _ | a; exacts [Or.inl rfl, Or.inr ⟨a, rfl⟩])
      (fun a => Option.some_ne_none a) (fun a b => Iff.rfl) hxR
      (fun a ha h => ha h) ⟨z, hzx, fun h => ?_⟩ ?_ hs
    · rcases h with h | h
      · exact hzx h
      · exact h rfl
    intro z' hz' ⟨h1, h2⟩
    by_cases hz'z : z' = z
    · subst hz'z
      exact hz y0 hy0x ((h1 y0 hy0x hy0z).1 (Or.inr hy0z))
    refine hH z' hz' fun b hb => ?_
    by_cases hbz' : b = z'
    · subst hbz'
      exact ⟨fun _ => hz'z, fun _ => h2.2 (Or.inl (Or.inr hz'z))⟩
    have := h1 b hb hbz'
    simp only [R, s176Ext, Set.mem_singleton_iff] at this
    rw [← this]
    simp [hb]
  have := S197a_rigid (R := R) (x := some x0) (z := some z) (t := none) hxR hsR
    (by simpa using hzx)
    (fun y hy h => by
      rcases y with _ | b
      · exact hzx h
      · exact hz b (by simpa using hy) h)
    (by simp) (by simp)
    (fun y hy hyz hyt => by
      rcases y with _ | b
      · exact absurd rfl hyt
      · exact Or.inr (by simpa using hyz))
    ⟨some y0, by simpa using hy0x, by simpa using hy0z, by simp⟩
  exact this

/-- **Theorem 197(b)**: the frame is an axiom frame for every `0 < p < 1`. -/
theorem S197b_axiom [Finite W0] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {R0 : W0 → W0 → Prop}
    {x0 z : W0} (hx : IsCentral R0 x0) (hs : S225Simple R0 x0) (hzx : z ≠ x0)
    (hz : ∀ y, y ≠ x0 → ¬ R0 z y) {y0 : W0} (hy0x : y0 ≠ x0) (hy0z : y0 ≠ z)
    (hH : ∀ y, y ≠ x0 → ¬ ∀ b, b ≠ x0 → (R0 y b ↔ b ≠ z)) (ℓ : Prop) :
    s168Axiom p (s197B R0 x0 z ℓ) := by
  have hc : IsCentral (s197B R0 x0 z ℓ) (some x0) := by
    rw [s197B_eq]; exact s197Add_central (s197_ext_central hx {z} ℓ)
  exact s197_axiom_of_rigid hp0 hp1 hc ⟨none, by simp⟩
    (S197b hx hs hzx hz hy0x hy0z hH ℓ).1

end thm197b

end Modal
