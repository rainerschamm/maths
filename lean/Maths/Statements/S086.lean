import Maths.Statements.S190

/-!
# S86 = Theorem 86 (seeds with loops and several class points, next to an anchor)

Source: `thesis/statements/086-anchored-in-stars.md`; monograph chapter 7 (`\stno{86}`,
`thm:anchored-in-stars`, with Definition `def:in-star`).

## The statement (book)

A frame with a central point is an *in-star frame* if every non-central point has a loop, every
non-central point misses at most one other non-central point, and a point that is missed by some
point misses nobody.

**Theorem 86.** Let `ℱ` have a central point and a non-central point `y` with a host `h`
(Theorem 17's sense) such that `ℱ \ y` is an in-star frame. Then for every fixed `0 < p < 1` the
probability that a random frame has an `ℱ`-partition tends to `1`.

## Formal statements (verified; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `s086_InStar RF x₀ Dm`: the book's definition for the subframe on the points satisfying `Dm`
  (`Dm = (· ≠ y)` for `ℱ \ y`), central point `x₀`.
* **`S086`**: `IsCentral RF x₀ → s017IsHost RF x₀ h y → s086_InStar RF x₀ (· ≠ y) →
  Present p RF`, every `0 < p < 1`, any finite frame; **`S086_chi`**: `χ_ℱ ∉ ML^as`. Nothing is
  assumed about the loop of `y` or the arrows between `y` and the points other than `h`.
* `s086_outForestHosts`: an in-star frame is an out-forest with hosts (Definition of Theorem 190)
  in which no point has a parent (`s086_no_parent`): every class point is a host, its guest is
  its seed point.
* `S086_frames`: three frames with a seed point that has two or three class points are present
  for every `0 < p < 1` (hypotheses by `decide`). The source names no frame by its code (it says
  only that the rule is the first for 61 classes with five non-central points, among them "one
  point missed by two others"); the codes here were written down by hand in the coding of
  `s017codeFrame` and are not claimed to be the canonical codes of their classes.

## How (difference from the book's proof)

Not the book's construction, but a reduction to Theorem 190 (b) (`S190b`), which is already
verified: in an in-star frame a class point `u` of a seed point `w` receives an arrow from every
non-central point (a point that misses somebody is not missed) and has an arrow to every
non-central point except exactly `w`; so `u` is a host with guest `w` in the sense of Theorem
190, the ordinary points are the seed points and the free points, none of them misses another
point, and the frame is an out-forest with hosts without any parent. So **Theorem 86 is the
special case "no ordinary point has a parent" of Theorem 190 (b)**. The construction behind
`S190b` in that case is the book's for Theorem 86 up to the differences recorded in
`Maths/Statements/S190.lean`: the cluster of a seed point is a subset, from the covering lemma
(Lemma 84), of its cell that every point outside the cells of its class points hits, and the
cluster of a class point is the set of the points of its cell that send no arrow into it.

## Not verified

* The rate (only the limit); the count of 61 classes with five non-central points; that no absent
  or oscillating class satisfies the hypotheses; the classifier rule `anchoredInStar` against the
  definition; the remark on seed points without loops (frame 30655).
-/

namespace Modal

open Modal.Random Modal.S190

set_option linter.unusedSectionVars false

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **An in-star frame** (the subframe on `Dm`, central point `x₀`): loops everywhere; every
non-central point misses at most one other non-central point; a point that is missed by another
point misses nobody. -/
structure s086_InStar (RF : S → S → Prop) (x0 : S) (Dm : S → Prop) : Prop where
  loops : ∀ a, Dm a → a ≠ x0 → RF a a
  one : ∀ a b b', Dm a → a ≠ x0 → Dm b → b ≠ x0 → Dm b' → b' ≠ x0 → b ≠ a → b' ≠ a →
    ¬ RF a b → ¬ RF a b' → b = b'
  seed : ∀ a b c, Dm a → a ≠ x0 → Dm b → b ≠ x0 → Dm c → c ≠ x0 → a ≠ b → ¬ RF a b → RF b c

/-- In an in-star frame a non-central point that misses another one is a host in the sense of
Theorem 190 (its guest is the point it misses). -/
lemma s086_host {RF : S → S → Prop} {x0 : S} {Dm : S → Prop} (H : s086_InStar RF x0 Dm)
    {u t : S} (hu : Dm u) (hux : u ≠ x0) (ht : Dm t) (htx : t ≠ x0) (hut : u ≠ t)
    (hn : ¬ RF u t) : BookHost RF x0 Dm u := by
  refine ⟨hu, hux, fun v hv hvx => ?_, t, ht, htx, hn, fun g' hg' hg'x hng' => ?_⟩
  · by_contra hvu
    have hvne : v ≠ u := fun e => hvu (e ▸ H.loops u hu hux)
    exact hn (H.seed v u t hv hvx hu hux ht htx hvne hvu)
  · have hg'u : g' ≠ u := fun e => hng' (e ▸ H.loops u hu hux)
    exact H.one u g' t hu hux hg' hg'x ht htx hg'u (Ne.symm hut) hng' hn

/-- In an in-star frame no ordinary point (of Theorem 190) has a parent. -/
lemma s086_no_parent {RF : S → S → Prop} {x0 : S} {Dm : S → Prop} (H : s086_InStar RF x0 Dm)
    (u t : S) : ¬ BookPar RF x0 Dm u t := by
  rintro ⟨⟨hu, hux, hnh⟩, ⟨ht, htx, _⟩, hut, hn⟩
  exact hnh (s086_host H hu hux ht htx hut hn)

/-- **An in-star frame is an out-forest with hosts** (without parents). -/
theorem s086_outForestHosts {RF : S → S → Prop} {x0 : S} {Dm : S → Prop}
    (H : s086_InStar RF x0 Dm) : OutForestHosts RF x0 Dm := by
  refine ⟨H.loops, fun t u u' h _ => absurd h (s086_no_parent H u t), fun t h => ?_⟩
  obtain ⟨b, hb⟩ := Relation.TransGen.head'_iff.1 h
  exact s086_no_parent H t b hb.1

variable {p : ℝ}

/-- **Theorem 86**: a frame with a central point `x₀` and a non-central point `y` with a host
`h` such that `ℱ \ y` is an in-star frame is present, for every `0 < p < 1`. -/
theorem S086 (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 y h : S}
    (hx : IsCentral RF x0) (hhost : s017IsHost RF x0 h y)
    (H : s086_InStar RF x0 (· ≠ y)) : Present p RF :=
  S190b hp0 hp1 hx hhost (s086_outForestHosts H)

/-- Under the hypotheses of Theorem 86, `χ_ℱ ∉ ML^as`. -/
theorem S086_chi (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} {x0 y h : S}
    (hx : IsCentral RF x0) (hhost : s017IsHost RF x0 h y)
    (H : s086_InStar RF x0 (· ≠ y)) : chi RF ∉ MLas p S :=
  S190b_chi hp0 hp1 hx hhost (s086_outForestHosts H)

/-! ## Frames

Coding of `s017codeFrame m c`: bit `(i-1)m + (j-1)` of `c` is the arrow `y_i → y_j`. -/

/-- Five non-central points; absent arrows `y₂ ↛ y₁`, `y₃ ↛ y₁`, `y₄ ↛ y₅`: the seed point `y₁`
with class points `y₂, y₃`, and `y = y₅` with host `y₄` ("one point missed by two others"). -/
theorem s086_hyp_33029087 :
    s017IsHost (s017codeFrame 5 33029087) none (some 3) (some 4) ∧
      s086_InStar (s017codeFrame 5 33029087) none (· ≠ some 4) :=
  ⟨by unfold s017IsHost; decide, by decide, by decide, by decide⟩

/-- As before, and `y = y₅` has no loop, no arrow to the seed point `y₁` and receives none from
the class point `y₂`: absent arrows `y₂ ↛ y₁`, `y₃ ↛ y₁`, `y₄ ↛ y₅`, `y₂ ↛ y₅`, `y₅ ↛ y₁`,
`y₅ ↛ y₅`. -/
theorem s086_hyp_15202783 :
    s017IsHost (s017codeFrame 5 15202783) none (some 3) (some 4) ∧
      s086_InStar (s017codeFrame 5 15202783) none (· ≠ some 4) :=
  ⟨by unfold s017IsHost; decide, by decide, by decide, by decide⟩

/-- Six non-central points; absent arrows `y₂ ↛ y₁`, `y₃ ↛ y₁`, `y₄ ↛ y₁`, `y₅ ↛ y₆`: the seed
point `y₁` with three class points, and `y = y₆` with host `y₅`. -/
theorem s086_hyp_68182339519 :
    s017IsHost (s017codeFrame 6 68182339519) none (some 4) (some 5) ∧
      s086_InStar (s017codeFrame 6 68182339519) none (· ≠ some 5) :=
  ⟨by unfold s017IsHost; decide, by decide, by decide, by decide⟩

/-- **Three frames with a seed point that has several class points, next to an anchor, are
present**, for every `0 < p < 1`. -/
theorem S086_frames (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s017codeFrame 5 33029087) ∧ Present p (s017codeFrame 5 15202783) ∧
      Present p (s017codeFrame 6 68182339519) :=
  ⟨S086 hp0 hp1 (s017codeFrame_central 5 _) s086_hyp_33029087.1 s086_hyp_33029087.2,
    S086 hp0 hp1 (s017codeFrame_central 5 _) s086_hyp_15202783.1 s086_hyp_15202783.2,
    S086 hp0 hp1 (s017codeFrame_central 6 _) s086_hyp_68182339519.1 s086_hyp_68182339519.2⟩

end Modal
