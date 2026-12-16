import Maths.Random.S191BMain

/-!
# S191B, part 10: the book's exponent `Φ` of a scheme with a pair root

`s191bPhi S β` is the book's
`Φ(β) = (1 + ln β_{s1}) + (1 + ln β_{s2}) + ∑_{t derived critical} (1 + ln β_{Y_t} - β_{Y_t})
  + ∑_{t leaf} ℓ(β_{Y_t}) - ∑_{t critical without Z-child} β_t`
(no leaf groups, so `ℓ = ℓ₁ = s184ell`; the roots count among the critical points).

`s191b_Phi_eq`: `Φ_sc(β) + bonus(β) = Φ(β)` for the encoding `sc = s191bSc S` (the encoding
makes `s2` its own Z-child, which removes `β_{s2}` from `Φ_sc` when `s2` has a Z-child).
So the hypothesis of `s191b_present` is exactly the book's `Φ_min > 0` (`S191B` in
`Maths/Statements/S191B.lean`).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- The critical points: the roots and the points with a child. -/
def s191bCrit (S : S191Scheme m) (t : Fin m) : Prop :=
  t = S.s1 ∨ t = S.s2 ∨ ∃ u b, S.src u = some (b, t)

instance (S : S191Scheme m) (t : Fin m) : Decidable (s191bCrit S t) := by
  unfold s191bCrit; infer_instance

/-- `t` has a Z-child. -/
def s191bHasZ (S : S191Scheme m) (t : Fin m) : Prop := ∃ u, S.src u = some (true, t)

instance (S : S191Scheme m) (t : Fin m) : Decidable (s191bHasZ S t) := by
  unfold s191bHasZ; infer_instance

/-- The term of a derived point. -/
noncomputable def s191bPhiT (S : S191Scheme m) (β : Fin m → ℝ) (t : Fin m) : ℝ :=
  match S.src t with
  | some (_, Y) => if s191bCrit S t then 1 + Real.log (β Y) - β Y else s184ell (β Y)
  | none => 0

/-- **The book's exponent** `Φ(β)` (no leaf groups). -/
noncomputable def s191bPhi (S : S191Scheme m) (β : Fin m → ℝ) : ℝ :=
  (1 + Real.log (β S.s1)) + (1 + Real.log (β S.s2)) + ∑ t, s191bPhiT S β t -
    ∑ t, (if s191bCrit S t ∧ ¬ s191bHasZ S t then β t else 0)

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {S : S191Scheme m}

lemma s191b_crit_iff (hV : s191Valid RF S) (t : Fin m) :
    (s191bSc S).Crit t ↔ s191bCrit S t := by
  have hs1 : S.src S.s1 = none := (s191b_root_none hV).2 (Or.inl rfl)
  constructor
  · rintro (h | ⟨u, hu, hp⟩)
    · exact Or.inl h
    · rcases hs : S.src u with _ | ⟨b, Y⟩
      · rcases (s191b_root_none hV).1 hs with h | h
        · exact absurd h hu
        · rw [(s191b_par_none hs).1] at hp; subst hp; exact Or.inr (Or.inl h)
      · rw [(s191b_par_some hs).1] at hp; subst hp; exact Or.inr (Or.inr ⟨u, b, hs⟩)
  · rintro (h | h | ⟨u, b, hu⟩)
    · exact Or.inl h
    · subst h
      exact Or.inr ⟨S.s2, Ne.symm (s191b_ne hV),
        (s191b_par_none ((s191b_root_none hV).2 (Or.inr rfl))).1⟩
    · refine Or.inr ⟨u, fun h => ?_, (s191b_par_some hu).1⟩
      rw [h, show (s191bSc S).s = S.s1 from rfl, hs1] at hu; simp at hu

lemma s191b_hasZ_iff (hV : s191Valid RF S) (t : Fin m) :
    (s191bSc S).HasZ t ↔ s191bHasZ S t ∨ t = S.s2 := by
  have hs1 : S.src S.s1 = none := (s191b_root_none hV).2 (Or.inl rfl)
  have hs2 : S.src S.s2 = none := (s191b_root_none hV).2 (Or.inr rfl)
  constructor
  · rintro ⟨u, hu, hp, hz⟩
    rcases hs : S.src u with _ | ⟨b, Y⟩
    · rcases (s191b_root_none hV).1 hs with h | h
      · exact absurd h hu
      · rw [(s191b_par_none hs).1] at hp; subst hp; exact Or.inr h
    · obtain ⟨h1, h2⟩ := s191b_par_some hs
      rw [h1] at hp; rw [h2] at hz; subst hp hz; exact Or.inl ⟨u, hs⟩
  · rintro (⟨u, hu⟩ | h)
    · refine ⟨u, fun h => ?_, (s191b_par_some hu).1, (s191b_par_some hu).2⟩
      rw [h, show (s191bSc S).s = S.s1 from rfl, hs1] at hu; simp at hu
    · subst h
      exact ⟨S.s2, Ne.symm (s191b_ne hV), (s191b_par_none hs2).1, (s191b_par_none hs2).2⟩

/-- **`Φ_sc + bonus = Φ`.** -/
theorem s191b_Phi_eq (hV : s191Valid RF S) (β : Fin m → ℝ) :
    s184Phi (s191bSc S) β + s191bBonus S β = s191bPhi S β := by
  classical
  set sc := s191bSc S
  have hne := s191b_ne hV
  have hs1 : S.src S.s1 = none := (s191b_root_none hV).2 (Or.inl rfl)
  have hs2 : S.src S.s2 = none := (s191b_root_none hV).2 (Or.inr rfl)
  have hss : sc.s = S.s1 := rfl
  -- the summands
  set P : Fin m → ℝ := fun t =>
    (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
    (if t ≠ sc.s ∧ ¬ sc.Crit t then s184ell (β (sc.par t)) else 0) -
    (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0) with hP
  set Q : Fin m → ℝ := fun t =>
    s191bPhiT S β t - (if s191bCrit S t ∧ ¬ s191bHasZ S t then β t else 0) with hQ
  set c := 1 + Real.log (β S.s2) - s191bBonus S β
  have hPQ : ∀ t, P t = Q t + (if t = S.s2 then c else 0) := by
    intro t
    by_cases h1 : t = S.s1
    · subst h1
      have hc : sc.Crit S.s1 := s191b_crit_s1
      have hc' : s191bCrit S S.s1 := Or.inl rfl
      simp only [hP, hQ, s191bPhiT, hs1, hss, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        hne]
      have hZ : sc.HasZ S.s1 ↔ s191bHasZ S S.s1 := by
        rw [s191b_hasZ_iff hV]; simp [hne]
      by_cases hz : s191bHasZ S S.s1
      · simp [hc, hc', hz, hZ.2 hz]
      · have hnZ : ¬ sc.HasZ S.s1 := fun h => hz (hZ.1 h)
        simp [hc, hc', hz, hnZ]
    by_cases h2 : t = S.s2
    · subst h2
      have hc : sc.Crit S.s2 := s191b_crit_s2 hV
      have hc' : s191bCrit S S.s2 := Or.inr (Or.inl rfl)
      have hZ : sc.HasZ S.s2 := (s191b_hasZ_iff hV _).2 (Or.inr rfl)
      have hpar : sc.par S.s2 = S.s2 := (s191b_par_none hs2).1
      simp only [hP, hQ, s191bPhiT, hs2, hss, ne_eq, Ne.symm hne, not_false_eq_true,
        true_and, hc, ↓reduceIte, hpar, not_true_eq_false, and_false, hZ, hc', c,
        s191bBonus, s191bHasZ]
      split_ifs <;> ring
    · -- a derived point
      rcases hs : S.src t with _ | ⟨b, Y⟩
      · rcases (s191b_root_none hV).1 hs with h | h
        · exact absurd h h1
        · exact absurd h h2
      have hpar : sc.par t = Y := (s191b_par_some hs).1
      have hci := s191b_crit_iff hV t
      have hZ : sc.HasZ t ↔ s191bHasZ S t := by rw [s191b_hasZ_iff hV]; simp [h2]
      simp only [hP, hQ, s191bPhiT, hs, hss, ne_eq, h1, h2, not_false_eq_true, true_and,
        ↓reduceIte, hpar, add_zero]
      by_cases hc : s191bCrit S t
      · have hc2 : sc.Crit t := hci.2 hc
        by_cases hz : s191bHasZ S t
        · simp [hc, hc2, hz, hZ.2 hz]
        · have hnZ : ¬ sc.HasZ t := fun h => hz (hZ.1 h)
          simp [hc, hc2, hz, hnZ]
      · have hc2 : ¬ sc.Crit t := fun h => hc (hci.1 h)
        simp [hc, hc2]
  have hsumP : ∑ t, P t = ∑ t, Q t + c := by
    rw [Finset.sum_congr rfl fun t _ => hPQ t, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hΦsc : s184Phi sc β = (1 + Real.log (β S.s1)) + ∑ t, P t := by
    simp only [s184Phi, hP, Finset.sum_add_distrib, Finset.sum_sub_distrib, hss]
    ring
  have hΦ : s191bPhi S β = (1 + Real.log (β S.s1)) + (1 + Real.log (β S.s2)) + ∑ t, Q t := by
    simp only [s191bPhi, hQ, Finset.sum_sub_distrib]
    ring
  rw [hΦsc, hΦ, hsumP]
  simp only [c]
  ring

end Modal.Random
