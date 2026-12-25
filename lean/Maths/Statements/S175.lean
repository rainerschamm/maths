import Maths.Statements.S182

/-!
# S175 (monograph Theorem 10.12, `thm:one-point-extensions`): one-point extensions of simple and
rigid frames; parts (a), (b), (c)

Notation (statement 175 and §10 of the monograph). A frame has a central point `x`; the other
points are its *non-central points* `V`. A *sink* is a non-central point that every non-central
point sees. A congruence is *proper* (`s197Proper`) if it is neither the congruence with one block
nor the one whose blocks are single points. **Simple** (`S225Simple`): no sink and no proper
congruence; **rigid** (`s197Rigid`): no sink and the quotient by every proper congruence complete.
The extension `ℱ^{O,ℓ}` is `s176Ext RF x O ℓ` on `Option W` (`none` is the new point `w`: seen by
`x` and by no old non-central point, `w → x`, `w → y` iff `y ∉ O`, a loop iff `ℓ`); `(O, ℓ)` is a
twin of `z` iff `s176Twin RF x O ℓ z` (`O ∖ {z} = N(z) ∖ {z}` on the non-central points and
`[z → z] ↔ [z ∉ O or ℓ]`). `O ≠ ∅` is "`O` contains a non-central point" (`O ⊆ V` in the book;
here whether `x ∈ O` is irrelevant, since `w → x` always).

**Theorem 175.**
(a) `S175a`: a finite simple frame with `k ≥ 1` non-central points is an axiom frame
  (`s168Axiom`) for every `0 < p < 1`.
(b) `S175b`: if `ℱ` is simple, `O ≠ ∅` and `(O, ℓ)` is a twin of no non-central `z`, then
  `ℱ^{O,ℓ}` is simple. This is derived from `s225_ext_simple` (the same statement for an extension
  given by an embedding, as used in Theorem 225 and for the frames `T_k` in `S175Count`).
(c) `S175c`: if `ℱ` is finite and rigid, `O ≠ ∅`, `O ≠ V` and `(O, ℓ)` is a twin of no `z`, then
  `ℱ^{O,ℓ}` is an axiom frame for every `0 < p < 1`, and the quotient by every proper congruence
  `θ` is either complete, or `{w}` is a block of `θ` and the quotient has the shape
  `s175Shape` with the central block `[x]` and the point `w' = [w]`: complete on the blocks other
  than `w'`, no arrow into `w'` from the blocks other than `[x]` and `w'`, an arrow from `w'` to
  some block other than `[x]` and `w'`, and arrows both ways between `[x]` and `w'` (the loop at
  `w'` is free). `s175_shape_present`: a finite frame of that shape is present (Lemma 10 with the
  anchor set `{w'}`), so `S175c_present`: every proper quotient of `ℱ^{O,ℓ}` is present.
  `s175_res_proper`: the restriction to `ℱ` of a proper congruence of `ℱ^{O,ℓ}` is a proper
  congruence of `ℱ` (the three cases of the book's proof; needs only `O ≠ ∅` and no twins).

Part (d), the frames `T_k` and the count, is in `Maths/Statements/S175Count.lean`.

**Proof.** The book's. (a) is `s197_axiom_of_rigid` (Theorem 99 and complete frames present) with
`s182_rigid_of_simple`. The axiom-frame part of (c) is Theorem 176 (`S176`; a rigid frame is an
axiom frame, has no sink, and its proper quotients are complete), so it is not reproved; the
description of the quotients is proved as in the book: the restriction is proper
(`s175_res_proper`; the book's Cases 1 to 3, here as "restriction with one block ⇒ one block" and
"restriction discrete ⇒ discrete"), so the old points see every block other than `{w}`; if `w`
shares a block with an old point the quotient is complete, otherwise it has the stated shape.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

variable {p : ℝ} {W : Type*}

/-- **Theorem 175(a)**: a finite simple frame with a non-central point is an axiom frame, for every
`0 < p < 1`. -/
theorem S175a [Finite W] (hp0 : 0 < p) (hp1 : p < 1) {R : W → W → Prop} {x : W}
    (hx : IsCentral R x) (hne : ∃ y, y ≠ x) (hs : S225Simple R x) : s168Axiom p R :=
  s197_axiom_of_rigid hp0 hp1 hx hne (s182_rigid_of_simple hs)

/-- The central point of `ℱ` stays central in `ℱ^{O,ℓ}`. -/
lemma s175_ext_central {RF : W → W → Prop} {x : W} (hx : IsCentral RF x) (O : Set W)
    (ℓ : Prop) : IsCentral (s176Ext RF x O ℓ) (some x) :=
  ⟨hx.1, fun u => by
    rcases u with _ | b
    · exact ⟨rfl, Or.inl rfl⟩
    · exact hx.2 b⟩

/-- **Theorem 175(b)**: `ℱ^{O,ℓ}` is simple if `ℱ` is, `O ≠ ∅` and `(O, ℓ)` is a twin of no
non-central point. -/
theorem S175b {RF : W → W → Prop} {x : W} (hx : IsCentral RF x) {O : Set W} {ℓ : Prop}
    (hO : ∃ o ∈ O, o ≠ x) (htwin : ∀ z, z ≠ x → ¬ s176Twin RF x O ℓ z)
    (hs : S225Simple RF x) : S225Simple (s176Ext RF x O ℓ) (some x) := by
  obtain ⟨o, hoO, hox⟩ := hO
  refine s225_ext_simple (e := some) (w := none) (Option.some_injective W)
    (fun u => by
      rcases u with _ | a
      · exact Or.inl rfl
      · exact Or.inr ⟨a, rfl⟩)
    (fun a => Option.some_ne_none a) (fun a b => Iff.rfl) (s175_ext_central hx O ℓ)
    (fun a ha h => ha h) ⟨o, hox, fun h => ?_⟩ ?_ hs
  · rcases h with h | h
    · exact hox h
    · exact h hoO
  · rintro z hz ⟨h1, h2⟩
    refine htwin z hz ⟨fun y hyx hyz => ?_, ?_⟩
    · have h := h1 y hyx hyz
      change (y = x ∨ y ∉ O) ↔ RF z y at h
      constructor
      · intro hyO hzy
        rcases h.2 hzy with h' | h'
        · exact hyx h'
        · exact h' hyO
      · intro hzy
        by_contra hyO
        exact hzy (h.1 (Or.inr hyO))
    · change RF z z ↔ ((z = x ∨ z ∉ O) ∨ ℓ) at h2
      rw [h2]
      constructor
      · rintro ((h | h) | h)
        · exact absurd h hz
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- The restriction of a congruence of `ℱ^{O,ℓ}` to `ℱ` is a congruence of `ℱ`. -/
lemma s175_res_congr {RF : W → W → Prop} {x : W} (hx : IsCentral RF x) {O : Set W} {ℓ : Prop}
    {θ : Setoid (Option W)} (hc : IsCongruence (s176Ext RF x O ℓ) θ) :
    IsCongruence RF (s176Res θ) := by
  intro u u' v huu' huv
  obtain ⟨v'', hv'', hsv⟩ := hc (some u) (some u') (some v) huu' huv
  rcases v'' with _ | v'
  · have hu' : u' = x := hv''
    subst hu'
    exact ⟨v, (hx.2 v).1, (s176Res θ).iseqv.refl v⟩
  · exact ⟨v', hv'', hsv⟩

/-- **The three cases** of the proof of Theorem 175: the restriction to `ℱ` of a proper congruence
of `ℱ^{O,ℓ}` is proper (`O ≠ ∅`, no twins). -/
theorem s175_res_proper {RF : W → W → Prop} {x : W} (hx : IsCentral RF x) {O : Set W}
    {ℓ : Prop} (hO : ∃ o ∈ O, o ≠ x) (htwin : ∀ z, z ≠ x → ¬ s176Twin RF x O ℓ z)
    {θ : Setoid (Option W)} (hc : IsCongruence (s176Ext RF x O ℓ) θ) (hp : s197Proper θ) :
    s197Proper (s176Res θ) := by
  set E := s176Ext RF x O ℓ with hE
  obtain ⟨o, hoO, hox⟩ := hO
  refine ⟨fun hall => hp.1 ?_, fun hsep => hp.2 ?_⟩
  · -- one block: `w` joins it
    have hw : θ none (some x) := by
      obtain ⟨v', h1, h2⟩ := hc (some x) (some o) none (hall x o) rfl
      rcases v' with _ | b
      · exact absurd h1 hox
      · exact θ.iseqv.trans h2 (hall b x)
    have hu : ∀ u, θ u (some x) := by
      intro u
      rcases u with _ | a
      · exact hw
      · exact hall a x
    exact fun u v => θ.iseqv.trans (hu u) (θ.iseqv.symm (hu v))
  · -- discrete restriction: `w` is alone, by `O ≠ ∅` and no twins (Cases 2 and 3)
    have key : ∀ z0, ¬ θ none (some z0) := by
      intro z0 hz0
      have hcls : ∀ y v, θ (some y) v → v = some y ∨ (v = none ∧ y = z0) := by
        intro y v h
        rcases v with _ | b
        · exact Or.inr ⟨rfl, hsep y z0 (θ.iseqv.trans h hz0)⟩
        · exact Or.inl (by rw [hsep y b h])
      by_cases hz0x : z0 = x
      · subst hz0x
        obtain ⟨v', hv', hsv'⟩ := hc (some z0) none (some o) (θ.iseqv.symm hz0) ((hx.2 o).1)
        rcases hcls o v' hsv' with rfl | ⟨rfl, rfl⟩
        · rcases hv' with h | h
          · exact hox h
          · exact h hoO
        · exact hox rfl
      · refine htwin z0 hz0x
          ⟨fun y hyx hyz => ⟨fun hyO hzy => ?_, fun hzy => ?_⟩, ⟨fun hzz => ?_, ?_⟩⟩
        · obtain ⟨v', hv', hsv'⟩ := hc (some z0) none (some y) (θ.iseqv.symm hz0) hzy
          rcases hcls y v' hsv' with rfl | ⟨rfl, h⟩
          · rcases hv' with h | h
            · exact hyx h
            · exact h hyO
          · exact hyz h
        · by_contra hyO
          obtain ⟨v', hv', hsv'⟩ := hc none (some z0) (some y) hz0 (Or.inr hyO)
          rcases hcls y v' hsv' with rfl | ⟨rfl, h⟩
          · exact hzy hv'
          · exact hyz h
        · obtain ⟨v', hv', hsv'⟩ := hc (some z0) none (some z0) (θ.iseqv.symm hz0) hzz
          rcases hcls z0 v' hsv' with rfl | ⟨rfl, -⟩
          · rcases hv' with h | h
            · exact absurd h hz0x
            · exact Or.inl h
          · exact Or.inr hv'
        · intro hor
          have : ∃ v, E none v ∧ θ v (some z0) := by
            rcases hor with h | h
            · exact ⟨some z0, Or.inr h, θ.iseqv.refl _⟩
            · exact ⟨none, h, hz0⟩
          obtain ⟨v, hv, hvz⟩ := this
          obtain ⟨v', hv', hsv'⟩ := hc none (some z0) v hz0 hv
          rcases v' with _ | b
          · exact absurd hv' hz0x
          · have : θ (some z0) (some b) := θ.iseqv.trans (θ.iseqv.symm hvz) hsv'
            rw [← hsep z0 b this] at hv'
            exact hv'
    intro u v huv
    rcases u with _ | a <;> rcases v with _ | b
    · rfl
    · exact absurd huv (key b)
    · exact absurd (θ.iseqv.symm huv) (key a)
    · rw [hsep a b huv]

/-- **The shape of the quotients in Case 1** of Theorem 175(c): a complete frame on the points
other than `w`, with the central point `c`, and one more point `w ≠ c` that no point other than `c`
and `w` sees, that sees some point other than `c` and `w`, and that sees and is seen by `c`. -/
def s175Shape {Q : Type*} (G : Q → Q → Prop) (c w : Q) : Prop :=
  w ≠ c ∧ (∀ a b, a ≠ w → b ≠ w → G a b) ∧ (∀ a, a ≠ w → a ≠ c → ¬ G a w) ∧
    (∃ a, a ≠ w ∧ a ≠ c ∧ G w a) ∧ G c w ∧ G w c

/-- A finite frame of the shape `s175Shape` is present for every `0 < p < 1` (Lemma 10 with the
anchor set `{w}`). -/
theorem s175_shape_present {Q : Type*} [Finite Q] (hp0 : 0 < p) (hp1 : p < 1)
    {G : Q → Q → Prop} {c w : Q} (h : s175Shape G c w) : Present p G := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨hwc, hcomp, hnot, ⟨a, haw, hac, hwa⟩, hcw, hwc'⟩ := h
  refine Modal.S008.S010 (S := {w}) hp0 hp1 ⟨fun c d hc hd => ?_, fun α hα => ?_⟩
  · exact hcomp c d (by simpa using hc) (by simpa using hd)
  · rw [Finset.mem_powerset, Finset.subset_singleton_iff] at hα
    rcases hα with rfl | rfl
    · refine ⟨a, by simpa using haw, fun s hs => ?_, fun s hs => ?_⟩
      · rw [Finset.mem_singleton] at hs
        subst hs
        simpa using hnot a haw hac
      · rw [Finset.mem_singleton] at hs
        subst hs
        exact hwa
    · refine ⟨c, by simpa using hwc.symm, fun s hs => ?_, fun s hs => ?_⟩
      · rw [Finset.mem_singleton] at hs
        subst hs
        simpa using hcw
      · rw [Finset.mem_singleton] at hs
        subst hs
        exact hwc'

/-- **Theorem 175(c)**: for a finite rigid `ℱ`, `O ≠ ∅`, `O ≠ V` and no twins, `ℱ^{O,ℓ}` is an
axiom frame for every `0 < p < 1`; the quotient by every proper congruence is complete, or `{w}` is
a block and the quotient has the shape `s175Shape` with the central block `[x]` and `w' = [w]`. -/
theorem S175c [Finite W] (hp0 : 0 < p) (hp1 : p < 1) {RF : W → W → Prop} {x : W}
    (hx : IsCentral RF x) (hr : s197Rigid RF x) {O : Set W} {ℓ : Prop}
    (hO : ∃ o ∈ O, o ≠ x) (hOV : ∃ z, z ≠ x ∧ z ∉ O)
    (htwin : ∀ z, z ≠ x → ¬ s176Twin RF x O ℓ z) :
    s168Axiom p (s176Ext RF x O ℓ) ∧
      ∀ θ : Setoid (Option W), IsCongruence (s176Ext RF x O ℓ) θ → s197Proper θ →
        (∀ a b, quotRel (s176Ext RF x O ℓ) θ a b) ∨
        ((∀ v, θ v none → v = none) ∧
          s175Shape (quotRel (s176Ext RF x O ℓ) θ) (Quotient.mk θ (some x))
            (Quotient.mk θ none)) := by
  classical
  have := Fintype.ofFinite W
  set E := s176Ext RF x O ℓ with hE
  obtain ⟨o, hoO, hox⟩ := hO
  refine ⟨?_, fun θ hc hp => ?_⟩
  · refine S176 hp0 hp1 hx (s197_axiom_of_rigid hp0 hp1 hx ⟨o, hox⟩ hr)
      (fun θ hc h2 hlt _ => hr.2 θ hc (s197_proper_of_card h2 hlt)) (fun s ⟨hsx, hs⟩ => ?_)
      ⟨o, hoO, hox⟩ hOV htwin
    obtain ⟨y', hy', hn⟩ := hr.1 s hsx
    exact absurd (hs y' hy') hn
  have hcomp := hr.2 _ (s175_res_congr hx hc) (s175_res_proper hx ⟨o, hoO, hox⟩ htwin hc hp)
  -- the old points see every block of an old point
  have hold : ∀ a b : W, quotRel E θ (Quotient.mk θ (some a)) (Quotient.mk θ (some b)) := by
    intro a b
    obtain ⟨a0, b0, ha0, hb0, h⟩ := hcomp (Quotient.mk (s176Res θ) a) (Quotient.mk _ b)
    exact ⟨some a0, some b0, Quotient.sound (@Quotient.exact _ (s176Res θ) _ _ ha0),
      Quotient.sound (@Quotient.exact _ (s176Res θ) _ _ hb0), h⟩
  by_cases h1 : ∀ v, θ v none → v = none
  · right
    refine ⟨h1, ?_⟩
    have hwz : ∀ b, Quotient.mk θ (some b) ≠ Quotient.mk θ none := fun b h =>
      Option.some_ne_none b (h1 _ (Quotient.exact h))
    have hxblock : ∀ b, θ (some b) (some x) → b = x := by
      intro b hb
      obtain ⟨v', hv', hsv'⟩ := hc (some x) (some b) none (θ.iseqv.symm hb) rfl
      rw [h1 v' (θ.iseqv.symm hsv')] at hv'
      exact hv'
    obtain ⟨zO, hzOx, hzO⟩ := hOV
    refine ⟨(hwz x).symm, fun a b ha hb => ?_, fun a ha hax => ?_, ⟨Quotient.mk θ (some zO),
      hwz zO, fun h => hzOx (hxblock zO (Quotient.exact h)), ⟨none, some zO, rfl, rfl,
      Or.inr hzO⟩⟩, ⟨some x, none, rfl, rfl, rfl⟩, ⟨none, some x, rfl, rfl, Or.inl rfl⟩⟩
    · induction a using Quotient.inductionOn with | h u => ?_
      induction b using Quotient.inductionOn with | h v => ?_
      rcases u with _ | u
      · exact absurd rfl ha
      rcases v with _ | v
      · exact absurd rfl hb
      exact hold u v
    · induction a using Quotient.inductionOn with | h u => ?_
      rintro ⟨u0, v0, hu0, hv0, h⟩
      rw [h1 v0 (Quotient.exact hv0)] at h
      rcases u0 with _ | b
      · rcases u with _ | u
        · exact ha rfl
        · exact hwz u hu0.symm
      · have hb : b = x := h
        subst hb
        exact hax hu0.symm
  · left
    push Not at h1
    obtain ⟨v0, hv0, hv0n⟩ := h1
    obtain ⟨z0, rfl⟩ := Option.ne_none_iff_exists'.1 hv0n
    have hz0 : Quotient.mk θ none = Quotient.mk θ (some z0) :=
      Quotient.sound (θ.iseqv.symm hv0)
    have hrep : ∀ q : Quotient θ, ∃ a, q = Quotient.mk θ (some a) := by
      intro q
      induction q using Quotient.inductionOn with | h u => ?_
      rcases u with _ | a
      · exact ⟨z0, hz0⟩
      · exact ⟨a, rfl⟩
    intro a b
    obtain ⟨a', rfl⟩ := hrep a
    obtain ⟨b', rfl⟩ := hrep b
    exact hold a' b'

/-- **Theorem 175(c), presence of the quotients**: under the hypotheses of (c), the quotient of
`ℱ^{O,ℓ}` by every proper congruence is present, for every `0 < p < 1`. -/
theorem S175c_present [Finite W] (hp0 : 0 < p) (hp1 : p < 1) {RF : W → W → Prop} {x : W}
    (hx : IsCentral RF x) (hr : s197Rigid RF x) {O : Set W} {ℓ : Prop}
    (hO : ∃ o ∈ O, o ≠ x) (hOV : ∃ z, z ≠ x ∧ z ∉ O)
    (htwin : ∀ z, z ≠ x → ¬ s176Twin RF x O ℓ z) (θ : Setoid (Option W))
    (hc : IsCongruence (s176Ext RF x O ℓ) θ) (hp : s197Proper θ) :
    Present p (quotRel (s176Ext RF x O ℓ) θ) := by
  rcases (S175c hp0 hp1 hx hr hO hOV htwin).2 θ hc hp with h | ⟨-, h⟩
  · have : Nonempty (Quotient θ) := ⟨Quotient.mk θ none⟩
    exact s168_complete_present hp0 hp1 h
  · exact s175_shape_present hp0 hp1 h

end Modal
