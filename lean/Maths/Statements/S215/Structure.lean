import Maths.Statements.S215.Defs

/-!
# S215(a): the structure lemma

Let a point `r` have the type `τ*` in a model on a frame, let `D` be the set of the points of type
`d₁` and `P` the set of the successors of `r` of colour `1`. Then `D, P ≠ ∅`, the sets `D`, `P`,
`{r}` are disjoint, and
* (a1) there is no arrow inside `D`, none between `r` and `D` in either direction, and `r ↛ r`;
* (a2) there is no arrow from `D` to `P`, none inside `P`, and none from `P` to `r`;
* (a3) every successor of `r` has an arrow into `D`;
* (a4) every successor of `r` outside `P` has an arrow into `{r} ∪ P ∪ W`, where `W` is the set of
  the points outside `D ∪ P ∪ {r}` that receive no arrow from `D`, from `P` or from `r`.

Verified exactly as stated, for any frame and valuation (`S215a`).
-/

namespace Modal.S215

open Formula Modal.S217

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma sat_alphaA (u : W) : Sat R V alphaA u ↔
    ¬ col V u ∧ (∃ v, R u v ∧ Sat R V gG0 v) ∧ (∃ v, R u v ∧ Sat R V gG1 v) ∧
      (∃ v, R u v ∧ Sat R V gD1 v) ∧
      ∀ v, R u v → (Sat R V gG0 v ∨ Sat R V gG1 v ∨ Sat R V gD1 v) := by
  simp [alphaA, sat_P]

lemma sat_betaB (u : W) : Sat R V betaB u ↔
    col V u ∧ (∃ v, R u v ∧ Sat R V gG0 v) ∧ (∃ v, R u v ∧ Sat R V gD1 v) ∧
      ∀ v, R u v → (Sat R V gG0 v ∨ Sat R V gD1 v) := by
  simp [betaB, sat_P]

lemma sat_tauStar (u : W) : Sat R V tauStar u ↔
    col V u ∧ (∃ v, R u v ∧ Sat R V alphaA v) ∧ (∃ v, R u v ∧ Sat R V betaB v) ∧
      ∀ v, R u v → (Sat R V alphaA v ∨ Sat R V betaB v) := by
  simp [tauStar, sat_P]

/-- **S215(a)**, the structure lemma, exactly as stated in the book. -/
theorem S215a {r : W} (hr : Sat R V tauStar r) :
    let D := {u | Sat R V gD1 u}
    let P := {u | R r u ∧ col V u}
    let Ws := {q | q ∉ D ∧ q ∉ P ∧ q ≠ r ∧ (∀ u ∈ D, ¬ R u q) ∧ (∀ u ∈ P, ¬ R u q) ∧ ¬ R r q}
    D.Nonempty ∧ P.Nonempty ∧ r ∉ D ∧ r ∉ P ∧ (∀ u ∈ D, u ∉ P) ∧
    -- (a1)
    (∀ u ∈ D, ∀ v ∈ D, ¬ R u v) ∧ (∀ u ∈ D, ¬ R r u ∧ ¬ R u r) ∧ ¬ R r r ∧
    -- (a2)
    (∀ u ∈ D, ∀ q ∈ P, ¬ R u q) ∧ (∀ q ∈ P, ∀ q' ∈ P, ¬ R q q') ∧ (∀ q ∈ P, ¬ R q r) ∧
    -- (a3)
    (∀ v, R r v → ∃ u ∈ D, R v u) ∧
    -- (a4)
    (∀ v, R r v → v ∉ P → R v r ∨ (∃ q ∈ P, R v q) ∨ ∃ q ∈ Ws, R v q) := by
  intro D P Ws
  rw [sat_tauStar] at hr
  obtain ⟨hcr, ⟨a, hra, ha⟩, ⟨b, hrb, hb⟩, hall⟩ := hr
  have hDcol : ∀ u ∈ D, col V u := fun u hu => ((sat_gD1 u).1 hu).1
  have hDsucc : ∀ u ∈ D, ∀ v, R u v → ¬ col V v := fun u hu => ((sat_gD1 u).1 hu).2.2
  -- a point of 2-type `B'` has colour 1, is not in `D`, and sees no point of colour 1 that sees a
  -- point of colour 1
  have hBcol : ∀ q, Sat R V betaB q → col V q := fun q hq => ((sat_betaB q).1 hq).1
  have hBnotD : ∀ q, Sat R V betaB q → q ∉ D := by
    intro q hq hqD
    obtain ⟨v, hqv, hv⟩ := ((sat_betaB q).1 hq).2.2.1
    exact hDsucc q hqD v hqv ((sat_gD1 v).1 hv).1
  have hBsees : ∀ q, Sat R V betaB q → ∀ w, R q w → col V w → ∀ y, R w y → ¬ col V y := by
    intro q hq w hqw hw y hwy hy
    rcases ((sat_betaB q).1 hq).2.2.2 w hqw with h | h
    · exact ((sat_gG0 w).1 h).1 hw
    · exact ((sat_gD1 w).1 h).2.2 y hwy hy
  -- the successors of `r` of colour 1 are the points of 2-type `B'`
  have hPB : ∀ q, R r q → col V q → Sat R V betaB q := by
    intro q hrq hq
    rcases hall q hrq with h | h
    · exact absurd hq ((sat_alphaA q).1 h).1
    · exact h
  have hPB' : ∀ q ∈ P, Sat R V betaB q := fun q hq => hPB q hq.1 hq.2
  have hbP : b ∈ P := ⟨hrb, hBcol b hb⟩
  -- `b` sees a point of colour 1 (in `D`), so every point of `P` does
  have hPsees : ∀ q ∈ P, ∃ y, R q y ∧ col V y := by
    intro q hq
    obtain ⟨v, hqv, hv⟩ := ((sat_betaB q).1 (hPB' q hq)).2.2.1
    exact ⟨v, hqv, ((sat_gD1 v).1 hv).1⟩
  have hnoloop : ¬ R r r := by
    intro hrr
    obtain ⟨y, hby, hy⟩ := hPsees b hbP
    exact hBsees r (hPB r hrr hcr) b hrb (hBcol b hb) y hby hy
  have hrnotD : r ∉ D := fun hrD => hDsucc r hrD b hrb (hBcol b hb)
  have hrnoD : ∀ u ∈ D, ¬ R r u := by
    intro u hu hru
    exact hBnotD u (hPB u hru (hDcol u hu)) hu
  refine ⟨?_, ⟨b, hbP⟩, hrnotD, fun h => hnoloop h.1, fun u hu hP => hBnotD u (hPB' u hP) hu,
    ?_, ?_, hnoloop, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, -, hu⟩ := ((sat_betaB b).1 hb).2.2.1
    exact ⟨u, hu⟩
  · intro u hu v hv huv
    exact hDsucc u hu v huv (hDcol v hv)
  · intro u hu
    exact ⟨hrnoD u hu, fun hur => hDsucc u hu r hur hcr⟩
  · intro u hu q hq huq
    exact hDsucc u hu q huq hq.2
  · intro q hq q' hq' hqq'
    obtain ⟨y, hq'y, hy⟩ := hPsees q' hq'
    exact hBsees q (hPB' q hq) q' hqq' hq'.2 y hq'y hy
  · intro q hq hqr
    exact hBsees q (hPB' q hq) r hqr hcr b hrb (hBcol b hb)
  · intro v hrv
    rcases hall v hrv with h | h
    · obtain ⟨u, hvu, hu⟩ := ((sat_alphaA v).1 h).2.2.2.1
      exact ⟨u, hu, hvu⟩
    · obtain ⟨u, hvu, hu⟩ := ((sat_betaB v).1 h).2.2.1
      exact ⟨u, hu, hvu⟩
  · intro v hrv hvP
    have hva : Sat R V alphaA v := by
      rcases hall v hrv with h | h
      · exact h
      · exact absurd ⟨hrv, hBcol v h⟩ hvP
    obtain ⟨q, hvq, hq⟩ := ((sat_alphaA v).1 hva).2.2.1
    obtain ⟨hqc, ⟨y, hqy, hy⟩, -⟩ := (sat_gG1 q).1 hq
    by_cases hqr : q = r
    · exact Or.inl (hqr ▸ hvq)
    by_cases hqP : q ∈ P
    · exact Or.inr (Or.inl ⟨q, hqP, hvq⟩)
    refine Or.inr (Or.inr ⟨q, ⟨fun hqD => hDsucc q hqD y hqy hy, hqP, hqr,
      fun u hu huq => hDsucc u hu q huq hqc, fun u hu huq => ?_, fun hrq => hqP ⟨hrq, hqc⟩⟩,
      hvq⟩)
    exact hBsees u (hPB' u hu) q huq hqc y hqy hy

end Modal.S215
