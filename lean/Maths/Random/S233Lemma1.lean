import Maths.Statements.S229
import Maths.Statements.S232

/-!
# S233, part 1: Lemma 1 of Theorem 233 (the configurations realise `ψ₁`, `ψ₂`)

Source: `thesis/statements/233-two-types-without-g1-realised-at-all-sizes.md`, Lemma 1.

On an arbitrary frame, `D` a set, `E` the set of the points outside `D` without an arrow into `D`
and `T` the set of the other points outside `D`. Types as in `Maths/Random/S228Prob.lean`,
`Maths/Random/S232Prob.lean`:

  `ψ₁ = (0,{A,(0,{g₀}),(1,{g₀,e₀})})` (`psi1`), `ψ₂ = (0,{A,(1,{g₀,e₀}),(1,{g₀})})` (`psi2`).

* `S233_lemma1₁`: (C1) no arrow inside `D`; (P) `y ∈ E`, `r ∉ D` has an arrow into `D`;
  (C3), (C4) `r → y` and every successor of `r` in `E` has no arrow into `E`; (C5) every successor
  of `r` in `T` has an arrow into `E`; (C6) every successor of `r` in `D` has an arrow into `E`;
  (G) every point has an arrow into `T`. Then `r` has the type `ψ₁` under the valuation true
  exactly on `D`.
* `S233_lemma1₂`: (C1); (P) `y ∈ D`, `r ∉ D`, `r → y`; (C3) `y` has no arrow into `E`, `r` has no
  successor in `E`; (C5); (C6) some successor of `r` in `D` has an arrow into `E`; (G). Then `r`
  has the type `ψ₂`.

These are the book's hypotheses, with (C5) asked of every successor of `r` in `T` (the book
excludes `r` itself for `ψ₁` and treats it through `y`; for `ψ₂` it has `r ↛ r`), and "`r` has an
arrow into `T \ {r}`" of (G) not needed in this form.
-/

namespace Modal.S233

open Modal.S236 Modal.S228 Modal.S232 Modal.S229

/-- `ψ₁ = (0,{A,(0,{g₀}),(1,{g₀,e₀})})`. -/
def psi1 : T3 := (false, {tA, tB0, tB1e})
/-- `ψ₂ = (0,{A,(1,{g₀,e₀}),(1,{g₀})})`. -/
def psi2 : T3 := (false, {tA, tB1e, tB1})

section lemma1

variable {W : Type*} {R : W → W → Prop}

/-- The 2-types of the points, from (C1) and (G). -/
lemma s233_types (D : Set W) (C1 : ∀ u ∈ D, ∀ v ∈ D, ¬ R u v)
    (G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))) :
    (∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → (∀ w, R v w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) →
      tp2 R (fun _ => D) v = tB0) ∧
    (∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) →
      (∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) → tp2 R (fun _ => D) v = tA) ∧
    (∀ v ∈ D, (∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) → tp2 R (fun _ => D) v = tB1e) ∧
    (∀ v ∈ D, (∀ w, R v w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) → tp2 R (fun _ => D) v = tB1) := by
  classical
  set V : ℕ → Set W := fun _ => D
  have hcol : ∀ v, col V v = decide (v ∈ D) := fun v => rfl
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
  have htri : ∀ w, w ∈ D ∨ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) ∨
      (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) := by
    intro w
    by_cases hw : w ∈ D
    · exact Or.inl hw
    · by_cases hwE : ∀ d ∈ D, ¬ R w d
      · exact Or.inr (Or.inl ⟨hw, hwE⟩)
      · exact Or.inr (Or.inr ⟨hw, fun h => hwE h.2⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hvE hvno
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
  · intro v hvT ⟨we, hvwe, hwe⟩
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
  · intro v hvD ⟨we, hvwe, hwe⟩
    refine tp2_eq (by rw [hcol]; simp [hvD, tB1e]) fun t => ?_
    obtain ⟨w, hvw, hwT⟩ := G v
    simp only [tB1e, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨w, hvw, hT1 w hwT⟩
      · exact ⟨we, hvwe, hE1 we hwe⟩
    · rintro ⟨w', hvw', rfl⟩
      rcases htri w' with hw | hw | hw
      · exact absurd hvw' (C1 v hvD w' hw)
      · exact Or.inr (hE1 w' hw)
      · exact Or.inl (hT1 w' hw)
  · intro v hvD hvno
    refine tp2_eq (by rw [hcol]; simp [hvD, tB1]) fun t => ?_
    obtain ⟨w, hvw, hwT⟩ := G v
    simp only [tB1, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨w, hvw, hT1 w hwT⟩
    · rintro ⟨w', hvw', rfl⟩
      rcases htri w' with hw | hw | hw
      · exact absurd hvw' (C1 v hvD w' hw)
      · exact absurd hw (hvno w' hvw')
      · exact hT1 w' hw

/-- **S233, Lemma 1 for `ψ₁`.** -/
theorem S233_lemma1₁ (D : Set W) (r y : W) (hrD : r ∉ D)
    (C1 : ∀ u ∈ D, ∀ v ∈ D, ¬ R u v)
    (P : (y ∉ D ∧ ∀ d ∈ D, ¬ R y d) ∧ ∃ d ∈ D, R r d)
    (C3 : R r y)
    (C4 : ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → R r v →
      ∀ w, R v w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (C5 : ∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) → R r v →
      ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (C6 : ∀ v ∈ D, R r v → ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))) :
    tp3 R (fun _ => D) r = psi1 := by
  classical
  obtain ⟨hB0, hA, hB1e, -⟩ := s233_types D C1 G
  set V : ℕ → Set W := fun _ => D
  have hcol : ∀ v, col V v = decide (v ∈ D) := fun v => rfl
  obtain ⟨hyE, d, hd, hrd⟩ := P
  refine tp3_eq (by rw [hcol]; simp [hrD, psi1]) fun t => ?_
  simp only [psi1, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · obtain ⟨w, hrw, hwT⟩ := G r
      exact ⟨w, hrw, hA w hwT (C5 w hwT hrw)⟩
    · exact ⟨y, C3, hB0 y hyE (C4 y hyE C3)⟩
    · exact ⟨d, hrd, hB1e d hd (C6 d hd hrd)⟩
  · rintro ⟨w, hrw, rfl⟩
    by_cases hw : w ∈ D
    · exact Or.inr (Or.inr (hB1e w hw (C6 w hw hrw)))
    · by_cases hwE : ∀ d ∈ D, ¬ R w d
      · exact Or.inr (Or.inl (hB0 w ⟨hw, hwE⟩ (C4 w ⟨hw, hwE⟩ hrw)))
      · have hwT : w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) := ⟨hw, fun h => hwE h.2⟩
        exact Or.inl (hA w hwT (C5 w hwT hrw))

/-- **S233, Lemma 1 for `ψ₂`.** -/
theorem S233_lemma1₂ (D : Set W) (r y : W) (hrD : r ∉ D) (hyD : y ∈ D)
    (C1 : ∀ u ∈ D, ∀ v ∈ D, ¬ R u v)
    (P : R r y)
    (C3 : (∀ w, R y w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) ∧
      ∀ w, R r w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (C5 : ∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) → R r v →
      ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (C6 : ∃ v ∈ D, R r v ∧ ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))) :
    tp3 R (fun _ => D) r = psi2 := by
  classical
  obtain ⟨-, hA, hB1e, hB1⟩ := s233_types D C1 G
  set V : ℕ → Set W := fun _ => D
  have hcol : ∀ v, col V v = decide (v ∈ D) := fun v => rfl
  obtain ⟨hyno, hrno⟩ := C3
  obtain ⟨d, hd, hrd, hdE⟩ := C6
  refine tp3_eq (by rw [hcol]; simp [hrD, psi2]) fun t => ?_
  simp only [psi2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · obtain ⟨w, hrw, hwT⟩ := G r
      exact ⟨w, hrw, hA w hwT (C5 w hwT hrw)⟩
    · exact ⟨d, hrd, hB1e d hd hdE⟩
    · exact ⟨y, P, hB1 y hyD hyno⟩
  · rintro ⟨w, hrw, rfl⟩
    by_cases hw : w ∈ D
    · by_cases hwE : ∃ w', R w w' ∧ (w' ∉ D ∧ ∀ d ∈ D, ¬ R w' d)
      · exact Or.inr (Or.inl (hB1e w hw hwE))
      · exact Or.inr (Or.inr (hB1 w hw fun w' hww' h => hwE ⟨w', hww', h⟩))
    · by_cases hwE : ∀ d ∈ D, ¬ R w d
      · exact absurd ⟨hw, hwE⟩ (hrno w hrw)
      · have hwT : w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) := ⟨hw, fun h => hwE h.2⟩
        exact Or.inl (hA w hwT (C5 w hwT hrw))

end lemma1

end Modal.S233
