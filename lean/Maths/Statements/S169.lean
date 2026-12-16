import Maths.Statements.S168

/-!
# S169 (monograph Proposition 10.5, `prop:anchor-quotients`): anchor quotients give minimality

**Statement (book).** Let `ℱ ∈ 𝒞` satisfy the hypotheses of an absence theorem (for example
(S1), (S2) of Theorem 4.17, or "no sink", Theorem 4.32), and suppose every quotient of `ℱ` by a
proper congruence satisfies (A1), (A2) of Lemma 7.1 for some set `S`. Then `ℱ` is an axiom frame,
for every `p` for which the absence theorem holds.

**Formal statements.**
* `S169`: for a finite frame with a central point, `0 < p < 1`, if `ℱ` is absent and every
  quotient by a proper congruence (at least two blocks, fewer blocks than points) has an anchor
  set (`IsAnchorSet`, S10), then `s168Axiom p ℱ` (the axiom-frame property of S167(d'), on any
  finite type; `s168Axiom_fin_iff` turns it into `s167Axiom` on `Fin n`).
* `S169_noSink` (absence by S99) and `S169_sparse` (absence by S17, (S1) and (S2)): the two
  instances named in the book, for every `0 < p < 1`.

The table of counts is not formalised.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Finset

variable {p : ℝ} {W : Type*} {RF : W → W → Prop}

open Classical in
/-- **S169 = Proposition 10.5**: absent, with all proper quotients anchor frames, gives an axiom
frame. -/
theorem S169 [Finite W] (hp0 : 0 < p) (hp1 : p < 1) {x : W} (hx : IsCentral RF x)
    (hA : Absent p RF)
    (hq : ∀ s : Setoid W, IsCongruence RF s → 2 ≤ Nat.card (Quotient s) →
      Nat.card (Quotient s) < Nat.card W →
        ∃ S : Finset (Quotient s), S008.IsAnchorSet (quotRel RF s) S) :
    s168Axiom p RF := by
  refine s168_axiom_of hp0 hp1 hx hA fun s hc h2 hlt => ?_
  obtain ⟨S, hS⟩ := hq s hc h2 hlt
  have : Fintype (Quotient s) := Fintype.ofFinite _
  exact s168_not_absent_of_present (Modal.S008.S010 hp0 hp1 hS)

open Classical in
/-- **S169** with "no sink" (S99) as the absence theorem. -/
theorem S169_noSink [Fintype W] (hp0 : 0 < p) (hp1 : p < 1) {x : W} (hx : IsCentral RF x)
    (hne : ∃ y, y ≠ x) (hsink : ∀ s, ¬ IsSink RF x s)
    (hq : ∀ s : Setoid W, IsCongruence RF s → 2 ≤ Nat.card (Quotient s) →
      Nat.card (Quotient s) < Nat.card W →
        ∃ S : Finset (Quotient s), S008.IsAnchorSet (quotRel RF s) S) :
    s168Axiom p RF :=
  S169 hp0 hp1 hx (S099 hp0 hp1 hx hne hsink) hq

open Classical in
/-- **S169** with (S1), (S2) of S17 as the absence theorem. -/
theorem S169_sparse [Fintype W] [DecidableRel RF] (hp0 : 0 < p) (hp1 : p < 1) {x : W}
    (hx : IsCentral RF x)
    (hS1 : (univ.filter fun y => y ≠ x).card + 1 ≤
      (((univ.filter fun y => y ≠ x) ×ˢ (univ.filter fun y => y ≠ x)).filter
        fun ab => ¬ RF ab.1 ab.2).card)
    (hS2 : ∀ c j, ¬ s017IsHost RF x c j)
    (hq : ∀ s : Setoid W, IsCongruence RF s → 2 ≤ Nat.card (Quotient s) →
      Nat.card (Quotient s) < Nat.card W →
        ∃ S : Finset (Quotient s), S008.IsAnchorSet (quotRel RF s) S) :
    s168Axiom p RF :=
  S169 hp0 hp1 hx (S017 hp0 hp1 hx hS1 hS2) hq

end Modal
