import Maths.Random.S220Crit
import Maths.Random.Indep

/-!
# S220: the structure lemma, as an event on the arrows

The special points are indexed by `Option Q` (`Sl Q`): the slot `none` is the point `r`, the slot
`some σ` the point `q_σ` chosen for `σ ∈ Q`. The slot `none` is a special point (outside `D`) iff
`ρ₁ ≠ d₁` (`outS`). `labS` is the 1-type of a slot, `inC`/`outC` its two cut-off directions
(no arrow from `D` to it / none from it into `D`).

For a set `D` of points and an injective `pt : Sl Q → Fin n`, `Fev τ Q D pt x` is the event on the
arrows `x` (`x (u, v)` is the arrow `u → v`):
* (prescribed) no arrow inside `D`, none from `D` to a slot with `inC`, none from a slot with
  `outC` into `D`;
* (no bad point) no point `v ∉ D ∪ pt(Sl Q)` has `r → v` and a bad triple `(h, b, Y)`, where
  `h = [D hits v]`, `b = [v sees D]` and `Y` is the set of the 1-types of the special points
  that `v` has an arrow to.

`realises_Fev` (steps 1 to 5 of the book's proof): if `r` has the type `τ` in the random frame,
`τ` is `D`-forced and `Q` is a witness set, then `Fev τ Q D pt` holds for `D` the set of the
points of type `d₁`, and `pt` the special points, with `pt none = r` and `pt j ∉ D` exactly for the
special slots `j`.
-/

namespace Modal.S220

open Finset Modal.Random

variable (τ : T3) (Q : Finset T2)

/-- The slots of the special points. -/
abbrev Sl := Option Q

/-- The 1-type of a slot. -/
def labS : Sl Q → T1
  | none => rho1 τ
  | some σ => tOf σ.1

/-- The slot is a special point outside `D`. -/
def outS : Sl Q → Bool
  | none => !decide (rho1 τ = d1)
  | some _ => true

/-- No arrow from `D` to the slot is allowed. -/
def inC : Sl Q → Bool
  | none => !decide (rho1 τ = d1) && τ.1
  | some σ => σ.1.1

/-- No arrow from the slot into `D` is allowed. -/
def outC : Sl Q → Bool
  | none => !decide (rho1 τ = d1) && !decide (∃ σ ∈ τ.2, tOf σ = d1)
  | some σ => !decide (d1 ∈ σ.1.2)

variable {n : ℕ}

/-- The prescribed absent arrows. -/
def preSet (D : Finset (Fin n)) (pt : Sl Q → Fin n) : Finset (Fin n × Fin n) :=
  D ×ˢ D ∪ univ.biUnion fun j =>
    (if inC τ Q j then D ×ˢ {pt j} else ∅) ∪ (if outC τ Q j then {pt j} ×ˢ D else ∅)

/-- The points that can be bad. -/
def Rest (D : Finset (Fin n)) (pt : Sl Q → Fin n) : Finset (Fin n) :=
  univ \ (D ∪ univ.image pt)

/-- The set `Y` of the 1-types of the special points that `v` has an arrow to. -/
def Yof (pt : Sl Q → Fin n) (v : Fin n) (x : Fin n × Fin n → Bool) : Finset T1 :=
  univ.filter fun u => ∃ j, outS τ Q j = true ∧ labS τ Q j = u ∧ x (v, pt j) = true

/-- The point `v` is bad: `r → v` and its triple is bad. -/
def badEv (D : Finset (Fin n)) (pt : Sl Q → Fin n) (v : Fin n) (x : Fin n × Fin n → Bool) :
    Prop :=
  x (pt none, v) = true ∧
    Bad τ (decide (∃ u ∈ D, x (u, v) = true)) (decide (∃ u ∈ D, x (v, u) = true))
      (Yof τ Q pt v x)

/-- The event `F(D, pt)`. -/
def Fev (D : Finset (Fin n)) (pt : Sl Q → Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ preSet τ Q D pt, x i = false) ∧ ∀ v ∈ Rest Q D pt, ¬ badEv τ Q D pt v x

/-- The admissible choices of `D` and the special points. -/
def Valid (D : Finset (Fin n)) (pt : Sl Q → Fin n) : Prop :=
  D.Nonempty ∧ Function.Injective pt ∧ ∀ j, pt j ∉ D ↔ outS τ Q j = true

/-! ## Types of points: general facts -/

section general

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma t1_eq_rho1 (u : W) : t1 R V u = rho1 (t3 R V u) := by
  ext1
  · rfl
  · ext b
    simp only [rho1, mem_image, mem_t1, mem_t3]
    constructor
    · rintro ⟨v, huv, hv⟩; exact ⟨t2 R V v, ⟨v, huv, rfl⟩, hv⟩
    · rintro ⟨σ, ⟨v, huv, rfl⟩, hv⟩; exact ⟨v, huv, hv⟩

lemma t2_eq_rho (u : W) : t2 R V u = rho (t3 R V u) := by
  ext1
  · rfl
  · ext t
    simp only [rho, mem_image, mem_t2, mem_t3]
    constructor
    · rintro ⟨v, huv, rfl⟩; exact ⟨t2 R V v, ⟨v, huv, rfl⟩, (t1_eq_tOf v).symm⟩
    · rintro ⟨σ, ⟨v, huv, rfl⟩, rfl⟩; exact ⟨v, huv, t1_eq_tOf v⟩

/-- A point of type `d₁` has the colour 1 and only successors of colour 0. -/
lemma d1_facts {u : W} (hu : t1 R V u = d1) :
    colB V u = true ∧ ∀ v, R u v → colB V v = false := by
  refine ⟨congrArg Prod.fst hu, fun v huv => ?_⟩
  have : colB V v ∈ (t1 R V u).2 := (mem_t1 u _).2 ⟨v, huv, rfl⟩
  rw [hu] at this
  simpa [d1] using this

end general

/-! ## The structure lemma -/

/-- **Steps 1 to 5 of the proof of S220.** -/
theorem realises_Fev {τ : T3} {Q : Finset T2} (hD : DForced τ) (hQ : IsWitness τ Q)
    (E : Config n) (V : ℕ → Set (Fin n)) (r : Fin n) (hr : t3 (rel E) V r = τ) :
    ∃ D : Finset (Fin n), ∃ pt : Sl Q → Fin n, Valid τ Q D pt ∧ pt none = r ∧
      Fev τ Q D pt (fun e => E e.1 e.2) := by
  classical
  set R := rel E
  set D : Finset (Fin n) := univ.filter fun u => t1 R V u = d1 with hDdef
  have hmemD : ∀ u, u ∈ D ↔ t1 R V u = d1 := fun u => by simp [D]
  have hRE : ∀ u v, R u v ↔ E u v = true := fun _ _ => Iff.rfl
  -- step 1
  have hDsucc : ∀ u ∈ D, ∀ v, R u v → colB V v = false := fun u hu =>
    (d1_facts ((hmemD u).1 hu)).2
  have hDcol : ∀ u ∈ D, colB V u = true := fun u hu => (d1_facts ((hmemD u).1 hu)).1
  have hr1 : t1 R V r = rho1 τ := by rw [t1_eq_rho1, hr]
  have hr2 : t2 R V r = rho τ := by rw [t2_eq_rho, hr]
  have hrT : ∀ σ, σ ∈ τ.2 ↔ ∃ v, R r v ∧ t2 R V v = σ := fun σ => by rw [← hr, mem_t3]
  -- the points `q_σ`
  have hq : ∀ σ : Q, ∃ v, R r v ∧ t2 R V v = σ.1 := fun σ => (hrT σ.1).1 (hQ.1 σ.2)
  choose q hqr hqt using hq
  let pt : Sl Q → Fin n := fun j => match j with
    | none => r
    | some σ => q σ
  have hcolr : colB V r = τ.1 := by rw [← t3_fst, hr]
  -- the 1-type of each slot is the 1-type of its point
  have hlab : ∀ j, t1 R V (pt j) = labS τ Q j := by
    rintro (_ | σ)
    · exact hr1
    · simp only [pt, labS]; rw [t1_eq_tOf, hqt]
  have hrD : r ∈ D ↔ rho1 τ = d1 := by rw [hmemD, hr1]
  -- step 2
  have hne : D.Nonempty := by
    rcases hD with h | ⟨σ, hσ, hd⟩
    · exact ⟨r, hrD.2 h⟩
    · obtain ⟨v, -, hv⟩ := (hrT σ).1 hσ
      have : d1 ∈ (t2 R V v).2 := hv ▸ hd
      obtain ⟨u, -, hu⟩ := (mem_t2 v d1).1 this
      exact ⟨u, (hmemD u).2 hu⟩
  have hout : ∀ j, pt j ∉ D ↔ outS τ Q j = true := by
    rintro (_ | σ)
    · simp only [pt, outS, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_congr hrD
    · simp only [pt, outS, iff_true]
      intro h
      have := (hmemD _).1 h
      rw [t1_eq_tOf, hqt] at this
      exact (hQ.2 σ.1 σ.2).2 this
  have hinj : Function.Injective pt := by
    have hqinj : ∀ σ σ' : Q, q σ = q σ' → σ = σ' := fun σ σ' h =>
      Subtype.ext ((hqt σ).symm.trans ((congrArg (t2 R V) h).trans (hqt σ')))
    have hqr' : ∀ σ : Q, q σ ≠ r := fun σ h => by
      have := hqt σ
      rw [h, hr2] at this
      exact (hQ.2 σ.1 σ.2).1 this.symm
    rintro (_ | σ) (_ | σ') h <;> simp only [pt] at h
    · rfl
    · exact absurd h.symm (hqr' σ')
    · exact absurd h (hqr' σ)
    · rw [hqinj σ σ' h]
  refine ⟨D, pt, ⟨hne, hinj, hout⟩, rfl, ?_, ?_⟩
  · -- the prescribed arrows (steps 1, 3, 4)
    intro e he
    show E e.1 e.2 = false
    simp only [preSet, mem_union, mem_biUnion, mem_univ, true_and] at he
    have hf : ∀ {u v : Fin n}, ¬ R u v → E u v = false := fun h => by simpa [R, rel] using h
    rcases he with he | ⟨j, hj⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 he
      refine hf fun h => ?_
      have := hDsucc _ h1 _ h
      rw [hDcol _ h2] at this
      exact Bool.noConfusion this
    · rcases hj with hj | hj
      · split_ifs at hj with hc
        · obtain ⟨h1, h2⟩ := mem_product.1 hj
          rw [mem_singleton.1 h2]
          refine hf fun h => ?_
          have h3 := hDsucc _ h1 _ h
          have hc' : colB V (pt j) = true := by
            rcases j with _ | σ
            · simp only [inC, Bool.and_eq_true] at hc
              simpa [pt, hcolr] using hc.2
            · simp only [inC] at hc
              have := congrArg Prod.fst (hqt σ)
              simp only [t2_fst] at this
              simpa [pt, this] using hc
          rw [hc'] at h3
          exact Bool.noConfusion h3
        · simp at hj
      · split_ifs at hj with hc
        · obtain ⟨h1, h2⟩ := mem_product.1 hj
          rw [mem_singleton.1 h1]
          refine hf fun h => ?_
          -- `pt j` sees a point of type `d₁`
          have hd : d1 ∈ (t2 R V (pt j)).2 := (mem_t2 _ _).2 ⟨_, h, (hmemD _).1 h2⟩
          rcases j with _ | σ
          · simp only [outC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
            simp only [pt] at hd
            rw [hr2] at hd
            simp only [rho, mem_image] at hd
            exact hc.2 hd
          · simp only [outC, Bool.not_eq_true', decide_eq_false_iff_not] at hc
            simp only [pt] at hd
            rw [hqt] at hd
            exact hc hd
        · simp at hj
  · -- step 5: no bad point
    intro v hv hbad
    simp only [Rest, mem_sdiff, mem_univ, true_and, mem_union, mem_image, not_or,
      not_exists] at hv
    obtain ⟨hvD, hvpt⟩ := hv
    obtain ⟨hrv, hb⟩ := hbad
    apply hb
    have hrv' : R r v := hrv
    have hσv : t2 R V v ∈ τ.2 := (hrT _).2 ⟨v, hrv', rfl⟩
    refine ⟨t2 R V v, ?_, ?_, ?_, ?_⟩
    · simp only [Tp, mem_filter]
      refine ⟨hσv, fun h => hvD ((hmemD v).2 ?_)⟩
      rw [t1_eq_tOf]; exact h
    · intro hh
      simp only [decide_eq_true_eq] at hh
      obtain ⟨u, hu, huv⟩ := hh
      exact hDsucc u hu v huv
    · simp only [decide_eq_true_eq]
      rw [mem_t2]
      constructor
      · rintro ⟨u, hu, hvu⟩; exact ⟨u, hvu, (hmemD u).1 hu⟩
      · rintro ⟨u, hvu, hu⟩; exact ⟨u, (hmemD u).2 hu, hvu⟩
    · intro u hu
      simp only [Yof, mem_filter, mem_univ, true_and] at hu
      obtain ⟨j, -, rfl, hj⟩ := hu
      rw [mem_t2]
      exact ⟨pt j, hj, hlab j⟩

end Modal.S220
