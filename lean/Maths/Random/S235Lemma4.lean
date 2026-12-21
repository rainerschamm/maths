import Maths.Random.S233Lemma1

/-!
# S235, part 1: Lemma 4 of Theorem 235 (a core with a candidate realises `υ₂`, `υ₃`, `ψ₃`)

Source: `thesis/statements/235-the-last-three-types-without-g1-are-realised.md`, Lemma 4.

On an arbitrary frame, `D` a set, `E` the set of the points outside `D` without an arrow into `D`
and `T` the set of the other points outside `D`. Types as in `Maths/Random/S228Prob.lean`,
`Maths/Random/S232Prob.lean`, and

  `ψ₃ = (0,{A,(0,{g₀,e₀}),(0,{g₀}),(1,{g₀,e₀}),(1,{g₀})})` (`psi3`).

`s235_lemma4`: (C1) no arrow inside `D`; `c = y_C ∈ D` and `b = y_B ∈ E` have no arrow into `E`
((C2), (C3)); every other point of `D` and of `E` has an arrow into `E` (`D₀ = {y_C}`,
`E₀ = {y_B}`); every point of `T` has an arrow into `E` (`T₀ = ∅`); `r ∉ D`, `r → c`, `r → b`;
(G) every point has an arrow into `T`. Then, under the valuation true exactly on `D`, `r` has

* the type `υ₂` if `c` is its only successor in `D` and it has a successor in `E` other than `b`;
* the type `υ₃` if `b` is its only successor in `E` and it has a successor in `D` other than `c`;
* the type `ψ₃` if it has both.

The two alternatives are the flags `fD` ("`c` is the only successor in `D`") and `fE`; the type
is `s235_type fD fE`. (The book asks `T₀ = ∅` only of the successors of `r`, and "an arrow from
`r` into `T \ {r}`"; here (G) gives a successor of `r` in `T`, which may be `r` itself.)
-/

namespace Modal.S235

open Modal.S236 Modal.S228 Modal.S232 Modal.S229 Modal.S233

/-- `ψ₃ = (0,{A,(0,{g₀,e₀}),(0,{g₀}),(1,{g₀,e₀}),(1,{g₀})})`. -/
def psi3 : T3 := (false, {tA, tB0e, tB0, tB1e, tB1})

/-- The type of `r` by the two flags. -/
def s235_type (fD fE : Bool) : T3 :=
  (false, ({tA, tB0, tB1} : Finset T2) ∪ (if fD then ∅ else {tB1e}) ∪ (if fE then ∅ else {tB0e}))

lemma s235_type_ups2 : s235_type true false = ups2 := by decide
lemma s235_type_ups3 : s235_type false true = ups3 := by decide
lemma s235_type_psi3 : s235_type false false = psi3 := by decide

lemma s235_mem_type (fD fE : Bool) (t : T2) : t ∈ (s235_type fD fE).2 ↔
    t = tA ∨ t = tB0 ∨ t = tB1 ∨ (fD = false ∧ t = tB1e) ∨ (fE = false ∧ t = tB0e) := by
  cases fD <;> cases fE <;> simp [s235_type]

section lemma4

variable {W : Type*} {R : W → W → Prop}

/-- The 2-type `(0,{g₀,e₀})` of a point of `E` with an arrow into `E`. -/
lemma s235_type_B0e (D : Set W)
    (G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))) :
    ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → (∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)) →
      tp2 R (fun _ => D) v = tB0e := by
  classical
  set V : ℕ → Set W := fun _ => D
  have hcol : ∀ v, col V v = decide (v ∈ D) := fun v => rfl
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
  intro v hvE ⟨we, hvwe, hwe⟩
  refine tp2_eq (by rw [hcol]; simp [hvE.1, tB0e]) fun t => ?_
  simp only [tB0e, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · obtain ⟨w, hvw, hwT⟩ := G v
      exact ⟨w, hvw, hT1 w hwT⟩
    · exact ⟨we, hvwe, hE1 we hwe⟩
  · rintro ⟨w, hvw, rfl⟩
    by_cases hw : w ∈ D
    · exact absurd hvw (hvE.2 w hw)
    · by_cases hwE : ∀ d ∈ D, ¬ R w d
      · exact Or.inr (hE1 w ⟨hw, hwE⟩)
      · exact Or.inl (hT1 w ⟨hw, fun h => hwE h.2⟩)

/-- **S235, Lemma 4.** -/
theorem s235_lemma4 (D : Set W) (r c b : W) (hrD : r ∉ D) (hcD : c ∈ D)
    (hbE : b ∉ D ∧ ∀ d ∈ D, ¬ R b d)
    (C1 : ∀ u ∈ D, ∀ v ∈ D, ¬ R u v)
    (hc : ∀ w, R c w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hb : ∀ w, R b w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hDs : ∀ v ∈ D, v ≠ c → ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hEs : ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → v ≠ b →
      ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hTs : ∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) →
      ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hrc : R r c) (hrb : R r b)
    (G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d)))
    (fD fE : Bool)
    (hfD : if fD = true then ∀ v ∈ D, R r v → v = c else ∃ v ∈ D, v ≠ c ∧ R r v)
    (hfE : if fE = true then ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → R r v → v = b
      else ∃ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) ∧ v ≠ b ∧ R r v) :
    tp3 R (fun _ => D) r = s235_type fD fE := by
  classical
  obtain ⟨hB0, hA, hB1e, hB1⟩ := s233_types D C1 G
  have hB0e := s235_type_B0e (R := R) D G
  set V : ℕ → Set W := fun _ => D
  have hcol : ∀ v, col V v = decide (v ∈ D) := fun v => rfl
  refine tp3_eq (by rw [hcol]; simp [hrD, s235_type]) fun t => ?_
  rw [s235_mem_type]
  constructor
  · rintro (rfl | rfl | rfl | ⟨hf, rfl⟩ | ⟨hf, rfl⟩)
    · obtain ⟨w, hrw, hwT⟩ := G r
      exact ⟨w, hrw, hA w hwT (hTs w hwT)⟩
    · exact ⟨b, hrb, hB0 b hbE hb⟩
    · exact ⟨c, hrc, hB1 c hcD hc⟩
    · rw [hf] at hfD
      simp only [Bool.false_eq_true, ↓reduceIte] at hfD
      obtain ⟨v, hvD, hvc, hrv⟩ := hfD
      exact ⟨v, hrv, hB1e v hvD (hDs v hvD hvc)⟩
    · rw [hf] at hfE
      simp only [Bool.false_eq_true, ↓reduceIte] at hfE
      obtain ⟨v, hvE, hvb, hrv⟩ := hfE
      exact ⟨v, hrv, hB0e v hvE (hEs v hvE hvb)⟩
  · rintro ⟨w, hrw, rfl⟩
    by_cases hw : w ∈ D
    · by_cases hwc : w = c
      · rw [hwc]; exact Or.inr (Or.inr (Or.inl (hB1 c hcD hc)))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hB1e w hw (hDs w hw hwc)⟩)))
        cases fD
        · rfl
        · simp only [↓reduceIte] at hfD
          exact absurd (hfD w hw hrw) hwc
    · by_cases hwE : ∀ d ∈ D, ¬ R w d
      · by_cases hwb : w = b
        · rw [hwb]; exact Or.inr (Or.inl (hB0 b hbE hb))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hB0e w ⟨hw, hwE⟩ (hEs w ⟨hw, hwE⟩ hwb)⟩)))
          cases fE
          · rfl
          · simp only [↓reduceIte] at hfE
            exact absurd (hfE w ⟨hw, hwE⟩ hrw) hwb
      · have hwT : w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d) := ⟨hw, fun h => hwE h.2⟩
        exact Or.inl (hA w hwT (hTs w hwT))

end lemma4

end Modal.S235
