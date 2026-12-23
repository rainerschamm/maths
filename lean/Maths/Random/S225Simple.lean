import Maths.Modal.Congruence

/-!
# S225 helpers: simple frames and one-point extensions (Theorem 175(b) = monograph 10.12(b))

Notation of statement 175: a frame with a central point `x`; its *non-central points* are the
points other than `x`. A *sink* is a non-central point that receives an arrow from every
non-central point. A congruence is *proper* if it has at least two blocks and fewer blocks than
the frame has points, i.e. it is neither the congruence with one block nor the one whose blocks are
the points. The frame is **simple** (`S225Simple R x`) if it has no sink and no proper congruence.

* `s225_ext_simple` (**Theorem 175(b)**, in the form used by 225): a frame `R` obtained from a
  simple frame `R0` by adding one non-central point `w` that no old non-central point sees, that
  sees and is seen by `x`, that misses some old non-central point (`O ≠ ∅`), and that is not a twin
  of any old non-central point, is simple. The old frame is given by an injective map `e` onto the
  points other than `w`, so that the lemma applies both to `Option` and to `Fin.castSucc`.
* `s225_simple_mapsOnto`: a p-morphic image of a finite simple frame with a central point has as
  many points, or it has one point, with a loop.
* `s225_simple_two`: a frame on `Fin 2` with the central point `0` and no loop at `1` (that is,
  `K₂`) is simple.

The proof of `s225_ext_simple` is the book's (restriction of a congruence; the three cases), with
"proper" replaced by "neither trivial congruence". Verified, no `sorry`.
-/

namespace Modal.S225

/-- **Simple** (statement 175): no sink, and every congruence is one of the two trivial ones. -/
def S225Simple {W : Type*} (R : W → W → Prop) (x : W) : Prop :=
  (∀ y, y ≠ x → ∃ y', y' ≠ x ∧ ¬ R y' y) ∧
    ∀ s : Setoid W, IsCongruence R s → (∀ u v, s u v) ∨ (∀ u v, s u v → u = v)

/-- **Theorem 175(b)**: a one-point extension of a simple frame by a point `w` with `O ≠ ∅` that is
not a twin of any old non-central point is simple. The twin condition for `z` is written with the
arrows of `w`: `(O ∖ {z} = N(z) ∖ {z})` and `([z has a loop] ↔ [z ∉ O or ℓ = 1])`. -/
theorem s225_ext_simple {W W0 : Type*} {R : W → W → Prop} {R0 : W0 → W0 → Prop} {e : W0 → W}
    (he : Function.Injective e) {w : W} (hcov : ∀ u, u = w ∨ ∃ a, e a = u)
    (hwe : ∀ a, e a ≠ w)
    (hR0 : ∀ a b, R0 a b ↔ R (e a) (e b)) {x0 : W0} (hx : IsCentral R (e x0))
    (hin : ∀ a, a ≠ x0 → ¬ R (e a) w)
    (hO : ∃ a, a ≠ x0 ∧ ¬ R w (e a))
    (htwin : ∀ z, z ≠ x0 → ¬ ((∀ a, a ≠ x0 → a ≠ z → (R w (e a) ↔ R0 z a)) ∧
      (R0 z z ↔ (R w (e z) ∨ R w w))))
    (hs : S225Simple R0 x0) : S225Simple R (e x0) := by
  obtain ⟨hsink, hcong⟩ := hs
  obtain ⟨a₀, ha₀, hwa₀⟩ := hO
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases hcov y with rfl | ⟨a, rfl⟩
    · exact ⟨e a₀, fun h => ha₀ (he h), hin a₀ ha₀⟩
    · have hax : a ≠ x0 := fun h => hy (h ▸ rfl)
      obtain ⟨a', ha', hn⟩ := hsink a hax
      exact ⟨e a', fun h => ha' (he h), fun h => hn ((hR0 _ _).2 h)⟩
  intro s hs
  have sy : ∀ {u v}, s u v → s v u := fun h => s.symm h
  have tr : ∀ {u v t}, s u v → s v t → s u t := fun h h' => s.trans h h'
  -- the restriction of `s` to the old points is a congruence of the old frame
  let s0 : Setoid W0 :=
    ⟨fun a b => s (e a) (e b), ⟨fun a => s.refl (e a), fun h => sy h, fun h h' => tr h h'⟩⟩
  have hs0r : ∀ a b, s0 a b ↔ s (e a) (e b) := fun _ _ => Iff.rfl
  have hs0 : IsCongruence R0 s0 := by
    intro u u' v huu' huv
    rw [hR0] at huv
    obtain ⟨v'', h1, h2⟩ := hs (e u) (e u') (e v) huu' huv
    rcases hcov v'' with rfl | ⟨b, rfl⟩
    · have hu' : u' = x0 := by
        by_contra h
        exact hin u' h h1
      subst hu'
      exact ⟨v, (hR0 _ _).2 (hx.2 (e v)).1, s.refl (e v)⟩
    · exact ⟨b, (hR0 _ _).2 h1, h2⟩
  rcases hcong s0 hs0 with hall | hdisc
  · -- all old points in one block: `w` joins it
    left
    have hw : s w (e x0) := by
      obtain ⟨v', h1, h2⟩ := hs (e x0) (e a₀) w ((hs0r _ _).1 (hall x0 a₀)) (hx.2 w).1
      rcases hcov v' with rfl | ⟨b, rfl⟩
      · exact absurd h1 (hin a₀ ha₀)
      · exact tr h2 ((hs0r _ _).1 (hall b x0))
    have hu : ∀ u, s u (e x0) := by
      intro u
      rcases hcov u with rfl | ⟨a, rfl⟩
      · exact hw
      · exact (hs0r _ _).1 (hall a x0)
    exact fun u v => tr (hu u) (sy (hu v))
  · -- old points in blocks of their own: `w` is alone
    right
    have hd : ∀ a b, s (e a) (e b) → a = b := fun a b h => hdisc a b ((hs0r a b).2 h)
    have key : ∀ a, ¬ s w (e a) := by
      intro a h
      by_cases hax : a = x0
      · subst hax
        obtain ⟨v', h1, h2⟩ := hs (e a) w (e a₀) (sy h) (hx.2 (e a₀)).1
        rcases hcov v' with rfl | ⟨b, rfl⟩
        · exact ha₀ (hd _ _ (tr h2 h))
        · obtain rfl := hd _ _ h2
          exact hwa₀ h1
      · refine htwin a hax ⟨fun a' ha' haz => ⟨fun hw => ?_, fun hz => ?_⟩, ⟨fun hz => ?_, ?_⟩⟩
        · obtain ⟨v', h1, h2⟩ := hs w (e a) (e a') h hw
          rcases hcov v' with rfl | ⟨b, rfl⟩
          · exact absurd h1 (hin a hax)
          · obtain rfl := hd _ _ h2; exact (hR0 _ _).2 h1
        · obtain ⟨v', h1, h2⟩ := hs (e a) w (e a') (sy h) ((hR0 _ _).1 hz)
          rcases hcov v' with rfl | ⟨b, rfl⟩
          · exact absurd (hd _ _ (tr h2 h)) haz
          · obtain rfl := hd _ _ h2; exact h1
        · obtain ⟨v', h1, h2⟩ := hs (e a) w (e a) (sy h) ((hR0 _ _).1 hz)
          rcases hcov v' with rfl | ⟨b, rfl⟩
          · exact Or.inr h1
          · obtain rfl := hd _ _ h2; exact Or.inl h1
        · rintro (hz | hz)
          · obtain ⟨v', h1, h2⟩ := hs w (e a) (e a) h hz
            rcases hcov v' with rfl | ⟨b, rfl⟩
            · exact absurd h1 (hin a hax)
            · obtain rfl := hd _ _ h2; exact (hR0 _ _).2 h1
          · obtain ⟨v', h1, h2⟩ := hs w (e a) w h hz
            rcases hcov v' with rfl | ⟨b, rfl⟩
            · exact absurd h1 (hin a hax)
            · obtain rfl := hd _ _ (tr (sy h) h2); exact (hR0 _ _).2 h1
    intro u v huv
    rcases hcov u with rfl | ⟨a, rfl⟩ <;> rcases hcov v with rfl | ⟨b, rfl⟩
    · rfl
    · exact absurd huv (key b)
    · exact absurd (sy huv) (key a)
    · rw [hd a b huv]

/-- A p-morphic image of a finite simple frame with a central point has as many points, or it has
one point, with a loop. -/
theorem s225_simple_mapsOnto {W S : Type*} [Fintype W] [Fintype S] {R : W → W → Prop}
    {RF : S → S → Prop} {x : W} (hx : IsCentral R x) (hs : S225Simple R x)
    (h : MapsOnto R RF) :
    Fintype.card S = Fintype.card W ∨ (Fintype.card S = 1 ∧ ∀ t, RF t t) := by
  obtain ⟨f, hsurj, hf⟩ := h
  rcases hs.2 (Setoid.ker f) hf.ker_congruence with hall | hdisc
  · right
    have hconst : ∀ t, t = f x := by
      intro t
      obtain ⟨u, rfl⟩ := hsurj t
      exact hall u x
    refine ⟨Fintype.card_eq_one_iff.2 ⟨f x, hconst⟩, fun t => ?_⟩
    rw [hconst t]
    exact hf.forth _ _ hx.1
  · left
    have hinj : Function.Injective f := fun u v huv => hdisc u v huv
    exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm

/-- `K₂` on `Fin 2` (central point `0`, no loop at `1`) is simple. -/
theorem s225_simple_two {R : Fin 2 → Fin 2 → Prop} (h11 : ¬ R 1 1) : S225Simple R 0 := by
  refine ⟨fun y hy => ⟨1, by decide, ?_⟩, fun s _ => ?_⟩
  · have : y = 1 := by omega
    subst this; exact h11
  · by_cases h : s 0 1
    · left
      have hu : ∀ u : Fin 2, s u 0 := by
        intro u
        rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
        · exact s.refl 0
        · exact s.symm h
      exact fun u v => s.trans (hu u) (s.symm (hu v))
    · right
      intro u v huv
      rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;>
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · rfl
      · exact absurd huv h
      · exact absurd (s.symm huv) h
      · rfl

end Modal.S225
