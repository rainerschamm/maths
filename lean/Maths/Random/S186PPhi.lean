import Maths.Random.S186PEv

/-!
# S186P, part 2: the exponents with the group term `ℓ_r`

`Φ_det` (`s186qPhiD`) and `Φ_sub` (`s186qPhiS`) of Theorem 186 with the leaf term `ℓ(β_Y)`
replaced by the book's group term `ℓ_r(β_Y)` (`s185pell (r t)`); the regroupings
`s186q_regroupD`, `s186q_regroupS` of the cluster exponents `s185ph` (copies of those of
`S186Phi`).

*S186P copy.* Monograph chapter 6 (`\stno{186}`), statement file
`186-determined-schemes-with-one-choice.md`. This file is a copy of `S186Phi` with the sizes of
`S185P` (`s185pk`, a group gets `⌈r (L + log₂ L)⌉` points in the Poisson regime) in place of
Theorem 184's (`s184k`), the group sizes `rg` as an extra argument, `s186g` renamed `s186q`,
the facts `S185PFacts` (with `hr1 : ∀ g, 1 ≤ rg g` stored in `S186qFacts`), the cluster
exponents and errors of `S185P` (`s185ph`, `s185perr`, group term `ℓ_r`), the size bound
`s185pKk` in `Kt` and in the factors of Lemma E, and the scale `L + log₂ L + 1 + …` of the
overlap bound. Otherwise the statements and proofs are those of `S186Phi`.
-/

namespace Modal.GenSM

open Finset Modal.Random

variable {m : ℕ}

/-- **`Φ_det`.** -/
noncomputable def s186qPhiD (ch : S186gScheme m) (rg : Fin m → ℕ) (ξ : ℝ) (β : Fin m → ℝ) : ℝ :=
  (1 + Real.log (β ch.sc.s)) +
    ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
      1 + Real.log (β (ch.sc.par t)) - β (ch.sc.par t) else 0) +
    ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
      s185pell (rg t) (β (ch.sc.par t)) else 0) +
    s186gT ξ (β ch.Y) -
    ∑ t, (if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then β t else 0)

/-- **`Φ_sub`.** -/
noncomputable def s186qPhiS (ch : S186gScheme m) (rg : Fin m → ℕ) (β : Fin m → ℝ) : ℝ :=
  ∑ t, (if ch.ChildC t then s185pell (rg t) (β ch.c) else 0) -
    (if ch.sc.HasZ ch.c then 0 else β ch.c)

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {ch : S186gScheme m} {rg : Fin m → ℕ}

/-- The cluster exponent of a child of `c`. -/
lemma s186q_h_child (β : Fin m → ℝ) {t : Fin m} (hsc : S186gIs RF ch) (ht : ch.ChildC t) :
    s185ph ch.sc rg β t - β ch.c = s185pell (rg t) (β ch.c) := by
  have hnc : ¬ ch.sc.Crit t := by
    rintro (h | ⟨w, hw, hpw⟩)
    · exact ht.1 h
    · exact hsc.leafC ht.1 ht.2 hw hpw
  simp only [s185ph, hnc, if_false, ht.2, s185pell]
  split_ifs <;> ring

/-- **The regrouping of `Φ_sub`.** -/
theorem s186q_regroupS (hsc : S186gIs RF ch) (β : Fin m → ℝ) :
    ∑ t, (if ch.ChildC t then s185ph ch.sc rg β t else 0) - β ch.c -
      (if ch.sc.HasD ch.c then β ch.c else 0) = s186qPhiS ch rg β := by
  classical
  -- the children of `c` of each kind
  have hcount : ∀ z : Bool, ∑ t, (if ch.ChildC t ∧ ch.sc.zk t = z then β ch.c else 0) =
      if ∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = ch.c ∧ ch.sc.zk w = z then β ch.c else 0 := by
    intro z
    by_cases h : ∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = ch.c ∧ ch.sc.zk w = z
    · rw [if_pos h]
      obtain ⟨w, hw, hpw, hzw⟩ := h
      rw [Finset.sum_eq_single w]
      · simp [S186gScheme.ChildC, hw, hpw, hzw]
      · intro w' _ hne
        rw [if_neg]
        rintro ⟨⟨h1, h2⟩, h3⟩
        have hpc : ch.sc.par ch.c ≠ ch.c := s186g_par_ne_self hsc hsc.c_ne
        rcases hsc.uniq h1 hw (h2.trans hpw.symm) (h3.trans hzw.symm) with h | ⟨h, -⟩ | ⟨-, h⟩
        · exact hne h
        · rw [h] at h2; exact hpc h2
        · rw [h] at hpw; exact hpc hpw
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact h ⟨w, h1, h2, h3⟩
  have hsplit : ∑ t, (if ch.ChildC t then β ch.c else 0) =
      ∑ t, (if ch.ChildC t ∧ ch.sc.zk t = true then β ch.c else 0) +
        ∑ t, (if ch.ChildC t ∧ ch.sc.zk t = false then β ch.c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases ch.sc.zk t <;> simp
  rw [hcount, hcount] at hsplit
  have hS : ∑ t, (if ch.ChildC t then s185ph ch.sc rg β t else 0) =
      ∑ t, (if ch.ChildC t then s185pell (rg t) (β ch.c) else 0) +
        ∑ t, (if ch.ChildC t then β ch.c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · linarith [s186q_h_child (rg := rg) β hsc h]
    · simp
  unfold s186qPhiS S184Scheme.HasZ S184Scheme.HasD
  rw [hS, hsplit]
  split_ifs <;> ring

/-- **The regrouping of `Φ_det`.** -/
theorem s186q_regroupD (hsc : S186gIs RF ch) (ξ : ℝ) (β : Fin m → ℝ) :
    ∑ t, (if ¬ ch.InSub t then s185ph ch.sc rg β t else 0) +
      ξ * (1 + Real.log (β ch.Y) - Real.log ξ) -
      ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then β t else 0) -
      ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then β t else 0) = s186qPhiD ch rg ξ β := by
  classical
  have hZc : ∀ t, ch.sc.HasZ t → ch.sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  -- (1)
  have e1 : ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then β t else 0) =
      ∑ t, (if ch.sc.HasZ t ∧ t ≠ ch.c then β t else 0) +
        ∑ t, (if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then β t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : ch.sc.HasZ t
    · simp [h1, hZc t h1]
    · by_cases h2 : ch.sc.Crit t <;> simp [h1, h2]
  -- (2), (3)
  have e2 := s186g_sum_child hsc true β
  have e3 := s186g_sum_child hsc false β
  have eZ : ∑ p, (if (∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = p ∧ ch.sc.zk w = true) ∧ p ≠ ch.c then
      β p else 0) = ∑ t, (if ch.sc.HasZ t ∧ t ≠ ch.c then β t else 0) := rfl
  have eD : ∑ p, (if (∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = p ∧ ch.sc.zk w = false) ∧ p ≠ ch.c then
      β p else 0) = ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then β t else 0) := rfl
  rw [eZ] at e2
  rw [eD] at e3
  -- (4)
  have e4 : ∑ w, (if w ≠ ch.sc.s ∧ ¬ ch.InSub w then β (ch.sc.par w) else 0) =
      ∑ w, (if w ≠ ch.sc.s ∧ ch.sc.zk w = true ∧ ¬ ch.InSub w then β (ch.sc.par w) else 0) +
        ∑ w, (if w ≠ ch.sc.s ∧ ch.sc.zk w = false ∧ ¬ ch.InSub w then
          β (ch.sc.par w) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases ch.sc.zk t <;> simp
  have eY : (if true = ch.sc.zk ch.c then β ch.Y else 0) +
      (if false = ch.sc.zk ch.c then β ch.Y else 0) = β ch.Y := by
    cases ch.sc.zk ch.c <;> simp
  -- (5), (6)
  have hsS : ¬ ch.InSub ch.sc.s := s186g_notSub_s hsc
  have e5 : ∑ t, (if ¬ ch.InSub t then s185ph ch.sc rg β t else 0) =
      s185ph ch.sc rg β ch.sc.s +
        ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t then s185ph ch.sc rg β t else 0) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ ch.sc.s), if_pos hsS]
    congr 1
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1; ext t; simp [and_comm]
  have hhs : s185ph ch.sc rg β ch.sc.s = 1 + Real.log (β ch.sc.s) := by
    simp [s185ph, S184Scheme.Crit, S184Scheme.Y]
  have e6 : ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t then s185ph ch.sc rg β t else 0) -
      ∑ w, (if w ≠ ch.sc.s ∧ ¬ ch.InSub w then β (ch.sc.par w) else 0) =
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        1 + Real.log (β (ch.sc.par t)) - β (ch.sc.par t) else 0) +
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s185pell (rg t) (β (ch.sc.par t)) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t ≠ ch.sc.s ∧ ¬ ch.InSub t
    · obtain ⟨h1, h2⟩ := h
      by_cases hc : ch.sc.Crit t
      · simp [h1, h2, hc, s185ph, S184Scheme.Y]
      · simp only [h1, h2, hc, not_false_eq_true, and_self, if_true, ite_true, and_false,
          if_false, ite_false, zero_add, s185ph, s185pell]
        split_ifs <;> ring
    · rw [if_neg h, if_neg h]
      have : ¬ (t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t) := fun h' => h ⟨h'.1, h'.2.1⟩
      have : ¬ (t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t) := fun h' => h ⟨h'.1, h'.2.1⟩
      simp [*]
  unfold s186qPhiD s186gT
  rw [e5, hhs, e1]
  linarith [e2, e3, e4, eY, e6]

end Modal.GenSM
