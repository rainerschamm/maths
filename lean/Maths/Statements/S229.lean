import Maths.Statements.S228

/-!
# S229 (monograph chapter 14, `\stno{229}`): Lemma 1 (the configuration realises `τ₂`)

Source: `thesis/statements/229-the-bounded-type-is-realised-with-positive-probability.md`.

Only **Lemma 1** of Theorem 229 is formalised (`S229_lemma1`), on an arbitrary frame: if `D` is a
set, `r ≠ y` lie outside `D`, `E` is the set of the points outside `D` without an arrow into `D`
and `T` the set of the other points outside `D`, and

* (C1) no arrow inside `D`; (C2) `r` and `y` have no arrow into `D`;
* (C3) `r ↛ r`, `r → y`, and `y` has no arrow into `E`;
* (C4) every `v ∈ E \ {r,y}` with `r → v` has no arrow into `E`;
* (C5) every `v ∈ T` with `r → v` has an arrow into `E`;
* (G) every point has an arrow into `T`,

then `r` has the type `τ₂` under the valuation true exactly on `D`. (The condition (W) on `|E|`
is not needed for Lemma 1, as in the book.)

**Not formalised**: Lemmas 2 and 3 (the first and second moments), part (a) (the lower bound
`0.0725` for `liminf p_{n*_k}`), part (b) (the first moment `1/(2π ln 2)`) and the corollary
(`¬τ̂₂ ∉ ML^as`, no limiting probability). So `¬τ̂₂ ∉ ML^as` is **not** verified in Lean.
-/

namespace Modal.S229

open Modal.S236 Modal.S228

section lemma1

variable {W : Type*} {R : W → W → Prop}

lemma tp1_eq {V : ℕ → Set W} {u : W} {t : T1} (h1 : col V u = t.1)
    (h2 : ∀ b, b ∈ t.2 ↔ ∃ w, R u w ∧ col V w = b) : tp1 R V u = t := by
  refine Prod.ext h1 (Finset.ext fun b => ?_)
  rw [mem_tp1, h2]

lemma tp2_eq {V : ℕ → Set W} {u : W} {s : T2} (h1 : col V u = s.1)
    (h2 : ∀ t, t ∈ s.2 ↔ ∃ w, R u w ∧ tp1 R V w = t) : tp2 R V u = s := by
  refine Prod.ext h1 (Finset.ext fun t => ?_)
  rw [mem_tp2, h2]

lemma tp3_eq {V : ℕ → Set W} {u : W} {s : T3} (h1 : col V u = s.1)
    (h2 : ∀ t, t ∈ s.2 ↔ ∃ w, R u w ∧ tp2 R V w = t) : tp3 R V u = s := by
  refine Prod.ext h1 (Finset.ext fun t => ?_)
  rw [mem_tp3, h2]

/-- **S229, Lemma 1.** -/
theorem S229_lemma1 (D : Set W) (r y : W) (hrD : r ∉ D) (hyD : y ∉ D)
    (C1 : ∀ u ∈ D, ∀ v ∈ D, ¬ R u v)
    (C2 : ∀ d ∈ D, ¬ R r d ∧ ¬ R y d)
    (C3 : ¬ R r r ∧ R r y ∧ ∀ w, R y w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (C4 : ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → v ≠ r → v ≠ y → R r v →
      ∀ w, R v w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (C5 : ∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) → R r v →
      ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))) :
    tp3 R (fun _ => D) r = tau2 := by
  classical
  set V : ℕ → Set W := fun _ => D
  have hcol : ∀ v, col V v = decide (v ∈ D) := fun v => rfl
  -- the three kinds of points and their 1-types
  have hD1 : ∀ u ∈ D, tp1 R V u = d1 := by
    intro u hu
    refine tp1_eq (by rw [hcol]; simp [hu, d1]) fun b => ?_
    obtain ⟨w, huw, hwD, -⟩ := G u
    constructor
    · intro hb
      simp only [d1, Finset.mem_singleton] at hb
      subst hb
      exact ⟨w, huw, by rw [hcol]; simp [hwD]⟩
    · rintro ⟨w', huw', rfl⟩
      have : w' ∉ D := fun h => C1 u hu w' h huw'
      simp [d1, hcol, this]
  have hE1 : ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → tp1 R V v = e0 := by
    intro v ⟨hvD, hvno⟩
    refine tp1_eq (by rw [hcol]; simp [hvD, e0]) fun b => ?_
    obtain ⟨w, hvw, hwD, -⟩ := G v
    constructor
    · intro hb
      simp only [e0, Finset.mem_singleton] at hb
      subst hb
      exact ⟨w, hvw, by rw [hcol]; simp [hwD]⟩
    · rintro ⟨w', hvw', rfl⟩
      have : w' ∉ D := fun h => hvno w' h hvw'
      simp [e0, hcol, this]
  have hT1 : ∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) → tp1 R V v = g0 := by
    intro v ⟨hvD, hvE⟩
    refine tp1_eq (by rw [hcol]; simp [hvD, g0]) fun b => ?_
    obtain ⟨w, hvw, hwD, -⟩ := G v
    have : ∃ d ∈ D, R v d := by
      by_contra hc; push Not at hc; exact hvE ⟨hvD, fun d hd => hc d hd⟩
    obtain ⟨d, hd, hvd⟩ := this
    simp only [g0, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨w, hvw, by rw [hcol]; simp [hwD]⟩
      · exact ⟨d, hvd, by rw [hcol]; simp [hd]⟩
    · rintro ⟨w', -, rfl⟩
      rw [hcol]
      by_cases h : w' ∈ D <;> simp [h]
  -- every point is of one of the three kinds
  have htri : ∀ w, w ∈ D ∨ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) ∨
      (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) := by
    intro w
    by_cases hw : w ∈ D
    · exact Or.inl hw
    · by_cases hwE : ∀ d ∈ D, ¬ R w d
      · exact Or.inr (Or.inl ⟨hw, hwE⟩)
      · exact Or.inr (Or.inr ⟨hw, fun h => hwE h.2⟩)
  -- points of `E` that see only `T` have the 2-type `B₀`
  have hB : ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → (∀ w, R v w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) →
      tp2 R V v = tB0 := by
    intro v hvE hvno
    refine tp2_eq (by rw [hcol]; simp [hvE.1, tB0]) fun t => ?_
    simp only [tB0, Finset.mem_singleton]
    constructor
    · rintro rfl
      obtain ⟨w, hvw, hwT⟩ := G v
      exact ⟨w, hvw, hT1 w hwT⟩
    · rintro ⟨w, hvw, rfl⟩
      rcases htri w with hw | hw | hw
      · exact absurd hvw (hvE.2 w hw)
      · exact absurd hw (hvno w hvw)
      · exact hT1 w hw
  -- points of `T` that see `E` have the 2-type `A`
  have hA : ∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) →
      (∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) → tp2 R V v = tA := by
    intro v hvT ⟨we, hvwe, hwe⟩
    refine tp2_eq (by rw [hcol]; simp [hvT.1, tA]) fun t => ?_
    have : ∃ d ∈ D, R v d := by
      by_contra hc; push Not at hc; exact hvT.2 ⟨hvT.1, fun d hd => hc d hd⟩
    obtain ⟨d, hd, hvd⟩ := this
    obtain ⟨w, hvw, hwT⟩ := G v
    simp only [tA, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨w, hvw, hT1 w hwT⟩
      · exact ⟨d, hvd, hD1 d hd⟩
      · exact ⟨we, hvwe, hE1 we hwe⟩
    · rintro ⟨w', -, rfl⟩
      rcases htri w' with hw | hw | hw
      · exact Or.inr (Or.inl (hD1 w' hw))
      · exact Or.inr (Or.inr (hE1 w' hw))
      · exact Or.inl (hT1 w' hw)
  have hrE : r ∉ D ∧ ∀ d ∈ D, ¬ R r d := ⟨hrD, fun d hd => (C2 d hd).1⟩
  have hyE : y ∉ D ∧ ∀ d ∈ D, ¬ R y d := ⟨hyD, fun d hd => (C2 d hd).2⟩
  obtain ⟨hrr, hry, hyno⟩ := C3
  refine tp3_eq (by rw [hcol]; simp [hrD, tau2]) fun t => ?_
  simp only [tau2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · obtain ⟨w, hrw, hwT⟩ := G r
      exact ⟨w, hrw, hA w hwT (C5 w hwT hrw)⟩
    · exact ⟨y, hry, hB y hyE hyno⟩
  · rintro ⟨w, hrw, rfl⟩
    rcases htri w with hw | hw | hw
    · exact absurd hrw (hrE.2 w hw)
    · right
      by_cases hwy : w = y
      · subst hwy; exact hB w hyE hyno
      · have hwr : w ≠ r := fun h => hrr (h ▸ hrw)
        exact hB w hw (C4 w hw hwr hwy hrw)
    · left; exact hA w hw (C5 w hw hrw)

end lemma1

end Modal.S229
