import Maths.Statements.S193a
import Maths.Statements.S195a

/-!
# S194(a) (monograph Theorem 10.36(a), `thm:special-points-miss-a-cell`): the gadget points and
the special points are blocks of their own

Notation of `Maths/Statements/S189Frame.lean`: members of `𝒲(𝓕, n)` are the maps
`e : W × (V ⊕ W) → Bool`, the frame is `s189G RF e` (central point `none`), the gadget `𝓕` is
`RF` on `Option V`, `r = |V|`. The *pattern* of `w ∈ W` (`s194Pat e w`) is its row on `V`; the
*cell* of `a : V → Bool` is the set of the points of `W` with pattern `a`. The special points
are `u j` (`j : Fin s`), with patterns `a j`.

The family `𝒜` (`s194A u a e`):
* (E1) every point of `W` has arrows to at least four points of `V` (`s193E1`);
* (E2) every `u j` has no arrow to a point of the cell of `a j` (its loop included) (`s194E2`);
* (E3) every cell of `a j` is non-empty, and every point of `W` other than `u j` has an arrow
  into it (`s194E3`).

**Theorem 194(a).** If `𝓕` is simple, `|N(v)| ≥ r - 3` for every `v` and no `a j` is `𝟏`, then
in a frame of `𝒜` every proper congruence has each point of `V` and each special point as a
block of its own. (For every `r`, `n`, `s`.)

* `S194a`: the theorem, for every congruence with at least two blocks; neither the injectivity
  of `u` and `a` nor "at least four ones" in `a j` is needed for (a).

**Proof.** The book's: the points of `V` by `s189_restrict` and Theorem 193(a) (`S193a`); a
special point by the claim of the proof of Theorem 195(a) (`s195_step`) with `T = V` and `C`
the cell of `a j` (the points of `C` miss a point of `V` because `a j ≠ 𝟏`; the cells are the
classes of "the same arrows to `V`").

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.S225

variable {V W : Type*} [Fintype V] {s : ℕ}

/-- The pattern of `w ∈ W`: its arrows to `V`. -/
def s194Pat (e : W × (V ⊕ W) → Bool) (w : W) : V → Bool := fun v => e (w, .inl v)

/-- (E2): `u j` has no arrow into the cell of `a j`. -/
def s194E2 (u : Fin s → W) (a : Fin s → V → Bool) (e : W × (V ⊕ W) → Bool) : Prop :=
  ∀ j t, s194Pat e t = a j → e (u j, .inr t) = false

/-- (E3): the cell of `a j` is non-empty and every point other than `u j` has an arrow into it. -/
def s194E3 (u : Fin s → W) (a : Fin s → V → Bool) (e : W × (V ⊕ W) → Bool) : Prop :=
  ∀ j, (∃ t, s194Pat e t = a j) ∧
    ∀ w, w ≠ u j → ∃ t, s194Pat e t = a j ∧ e (w, .inr t) = true

/-- The family `𝒜`: (E1), (E2), (E3). -/
def s194A (u : Fin s → W) (a : Fin s → V → Bool) (e : W × (V ⊕ W) → Bool) : Prop :=
  s193E1 e ∧ s194E2 u a e ∧ s194E3 u a e

open Classical in
/-- **Theorem 194(a)**: in a frame of `𝒜`, every congruence with at least two blocks has each
point of `V` and each special point as a block of its own. -/
theorem S194a {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    {u : Fin s → W} {a : Fin s → V → Bool} (ha1 : ∀ j, a j ≠ fun _ => true)
    {e : W × (V ⊕ W) → Bool} (he : s194A u a e) {θ : Setoid (Option (V ⊕ W))}
    (hθ : IsCongruence (s189G RF e) θ) (htwo : ∃ a b, ¬ θ a b) :
    (∀ v c, θ c (some (.inl v)) → c = some (.inl v)) ∧
      ∀ j c, θ c (some (.inr (u j))) → c = some (.inr (u j)) := by
  obtain ⟨hE1, hE2, hE3⟩ := he
  have hall : ¬ ∀ u v, θ u v := fun h => by
    obtain ⟨a, b, hab⟩ := htwo
    exact hab (h a b)
  have hV : ∀ v c, θ c (some (.inl v)) → c = some (.inl v) := by
    intro v c hcv
    have hne : Nonempty V := ⟨v⟩
    have hd := s189_restrict hc hs hθ hall
    rcases c with _ | v' | w
    · exact absurd (hd none (some v) hcv) (by simp)
    · have := hd (some v') (some v) hcv
      simp only [Option.some.injEq] at this
      rw [this]
    · exact absurd (θ.symm hcv) (S193a hc hs hN hE1 hθ htwo v w)
  refine ⟨hV, fun j => ?_⟩
  have hx : IsCentral (s189G RF e) none := s189G_central
  refine s195_step hx hθ (T := {c | ∃ v, c = some (.inl v)})
    (C := {c | ∃ t, c = some (.inr t) ∧ s194Pat e t = a j}) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨v, rfl⟩ c hc'
    exact hV v c hc'
  · rintro _ ⟨t, rfl, ht⟩
    have : ∃ v, a j v = false := by
      by_contra h
      push Not at h
      exact ha1 j (funext fun v => by simpa using h v)
    obtain ⟨v, hv⟩ := this
    refine ⟨some (.inl v), ⟨v, rfl⟩, ?_⟩
    show ¬ e (t, .inl v) = true
    have : s194Pat e t v = a j v := by rw [ht]
    simp only [s194Pat] at this
    rw [this, hv]; simp
  · rintro _ ⟨t, rfl, ht⟩ p hpx hpT hsame
    rcases p with _ | v | w
    · exact absurd rfl hpx
    · exact absurd ⟨v, rfl⟩ hpT
    · refine ⟨w, rfl, ?_⟩
      rw [← ht]
      funext v
      have := hsame (some (.inl v)) ⟨v, rfl⟩
      simp only [s189G] at this
      simp only [s194Pat]
      cases h1 : e (w, .inl v) <;> cases h2 : e (t, .inl v) <;> simp_all
  · obtain ⟨t, ht⟩ := (hE3 j).1
    exact ⟨some (.inr t), t, rfl, ht⟩
  · rintro _ ⟨t, rfl, ht⟩ hR
    have : e (u j, .inr t) = true := hR
    rw [hE2 j t ht] at this
    exact Bool.noConfusion this
  · intro c hcx hmiss
    rcases c with _ | v | w
    · exact absurd rfl hcx
    · exact Or.inr ⟨v, rfl⟩
    · by_cases hw : w = u j
      · exact Or.inl (by rw [hw])
      · obtain ⟨t, ht, hwt⟩ := (hE3 j).2 w hw
        exact absurd hwt (hmiss (some (.inr t)) ⟨t, rfl, ht⟩)

end Modal
