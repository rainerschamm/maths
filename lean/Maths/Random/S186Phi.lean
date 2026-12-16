import Maths.Random.S186Far
import Maths.Random.S184Rat

/-!
# S186 (general), part 7: the exponents

The book's exponents for a scheme with one choice (window positions `β`, `ℓ = s184ell`):
* `s186gT ξ β = ξ (1 + ln β - ln ξ) - β`: the size `|X| = ξ L` (Poisson) with the requirement of
  `Y` of the kind of `c`;
* `s186gH ξ = ξ ln ξ - (ξ - 1) ln (ξ - 1)`: the choices `C(ξ L, L)`;
* `s186gPhiD`: `Φ_det`, Theorem 184's exponent over the points outside the subtree of the
  choice (`c`, its children, the remainder), plus `T(ξ, β_Y)`;
* `s186gPhiS`: `Φ_sub = ∑_{children of c} ℓ(β_c) - [c has no Z-child] β_c`.
The regrouping (`s186g_regroupD`, `s186g_regroupS`): the sums of the cluster exponents `s184h`
minus the costs of the requirements equal these regrouped forms (the identity behind the book's
Lemma B, with the exception at the choice node: the requirement of `Y` of the kind of `c` is
paired with `X`).
-/

namespace Modal.GenSM

open Finset Modal.Random

variable {m : ℕ}

/-- `T(ξ, β) = ξ (1 + ln β - ln ξ) - β`. -/
noncomputable def s186gT (ξ β : ℝ) : ℝ := ξ * (1 + Real.log β - Real.log ξ) - β

/-- `H(ξ) = ξ ln ξ - (ξ - 1) ln (ξ - 1)`. -/
noncomputable def s186gH (ξ : ℝ) : ℝ := ξ * Real.log ξ - (ξ - 1) * Real.log (ξ - 1)

/-- **`Φ_det`.** -/
noncomputable def s186gPhiD (ch : S186gScheme m) (ξ : ℝ) (β : Fin m → ℝ) : ℝ :=
  (1 + Real.log (β ch.sc.s)) +
    ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
      1 + Real.log (β (ch.sc.par t)) - β (ch.sc.par t) else 0) +
    ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then s184ell (β (ch.sc.par t)) else 0) +
    s186gT ξ (β ch.Y) -
    ∑ t, (if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then β t else 0)

/-- **`Φ_sub`.** -/
noncomputable def s186gPhiS (ch : S186gScheme m) (β : Fin m → ℝ) : ℝ :=
  ∑ t, (if ch.ChildC t then s184ell (β ch.c) else 0) - (if ch.sc.HasZ ch.c then 0 else β ch.c)

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {ch : S186gScheme m}

/-- Children of a kind outside the subtree, by their source. -/
lemma s186g_sum_child (hsc : S186gIs RF ch) (z : Bool) (f : Fin m → ℝ) :
    ∑ w, (if w ≠ ch.sc.s ∧ ch.sc.zk w = z ∧ ¬ ch.InSub w then f (ch.sc.par w) else 0) =
      ∑ p, (if (∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = p ∧ ch.sc.zk w = z) ∧ p ≠ ch.c then f p else 0)
        - (if z = ch.sc.zk ch.c then f ch.Y else 0) := by
  classical
  -- the fibres
  have hfib : ∑ w, (if w ≠ ch.sc.s ∧ ch.sc.zk w = z ∧ ¬ ch.InSub w then f (ch.sc.par w) else 0) =
      ∑ p, (if ∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = p ∧ ch.sc.zk w = z ∧ ¬ ch.InSub w then f p
        else 0) := by
    rw [← Finset.sum_fiberwise univ ch.sc.par]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = p ∧ ch.sc.zk w = z ∧ ¬ ch.InSub w
    · rw [if_pos h]
      obtain ⟨w, hw, hpw, hzw, hnw⟩ := h
      rw [Finset.sum_eq_single w]
      · simp [hw, hzw, hnw, hpw]
      · intro w' hw' hne
        simp only [mem_filter, mem_univ, true_and] at hw'
        rw [if_neg]
        rintro ⟨h1, h2, h3⟩
        rcases hsc.uniq h1 hw (hw'.trans hpw.symm) (h2.trans hzw.symm) with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact hne h
        · exact h3 (Or.inl h)
        · exact h3 (Or.inr (Or.inr h))
      · intro hw'; simp [hpw] at hw'
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      exact h ⟨w, h1, hw, h2, h3⟩
  rw [hfib]
  -- which sources have such a child
  have hiff : ∀ p, (∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = p ∧ ch.sc.zk w = z ∧ ¬ ch.InSub w) ↔
      ((∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = p ∧ ch.sc.zk w = z) ∧ p ≠ ch.c) ∧
        ¬ (p = ch.Y ∧ z = ch.sc.zk ch.c) := by
    intro p
    constructor
    · rintro ⟨w, hw, hpw, hzw, hnw⟩
      refine ⟨⟨⟨w, hw, hpw, hzw⟩, fun hpc => hnw (Or.inr (Or.inl ⟨hw, hpw.trans hpc⟩))⟩, ?_⟩
      rintro ⟨hpY, hzc⟩
      rcases hsc.uniq hw hsc.c_ne (hpw.trans hpY) (hzw.trans hzc) with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact hnw (Or.inl h)
      · exact hnw (Or.inl h)
      · exact hnw (Or.inr (Or.inr h))
    · rintro ⟨⟨⟨w, hw, hpw, hzw⟩, hpc⟩, hno⟩
      refine ⟨w, hw, hpw, hzw, ?_⟩
      rintro (h | ⟨-, h⟩ | h)
      · subst h; exact hno ⟨hpw.symm, hzw.symm⟩
      · exact hpc (hpw.symm.trans h)
      · obtain ⟨-, -, h3, h4, -⟩ := hsc.rem_some h
        exact hno ⟨hpw.symm.trans h3, hzw.symm.trans h4⟩
  have hY : z = ch.sc.zk ch.c →
      ((∃ w, w ≠ ch.sc.s ∧ ch.sc.par w = ch.Y ∧ ch.sc.zk w = z) ∧ ch.Y ≠ ch.c) :=
    fun hz => ⟨⟨ch.c, hsc.c_ne, rfl, hz.symm⟩, hsc.Y_ne_c⟩
  have hsing : (if z = ch.sc.zk ch.c then f ch.Y else 0) =
      ∑ p, (if p = ch.Y then (if z = ch.sc.zk ch.c then f p else 0) else 0) := by
    rw [Finset.sum_ite_eq' univ ch.Y]; simp
  rw [eq_sub_iff_add_eq, hsing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hiff p]
  by_cases hp : p = ch.Y
  · subst hp
    by_cases hz : z = ch.sc.zk ch.c
    · simp only [hz, true_and, and_true, if_true, ite_true]
      have h1 := (hY hz)
      rw [hz] at h1
      simp only [h1, if_true, not_true_eq_false, and_false, if_false, ite_false, ite_true]
      simp [hsc.Y_ne_c]
    · simp [hz]
  · simp [hp]

/-- The cluster exponent of a child of `c`. -/
lemma s186g_h_child (β : Fin m → ℝ) {t : Fin m} (hsc : S186gIs RF ch) (ht : ch.ChildC t) :
    s184h ch.sc β t - β ch.c = s184ell (β ch.c) := by
  have hnc : ¬ ch.sc.Crit t := by
    rintro (h | ⟨w, hw, hpw⟩)
    · exact ht.1 h
    · exact hsc.leafC ht.1 ht.2 hw hpw
  simp only [s184h, hnc, if_false, ht.2, s184ell]
  split_ifs <;> ring

/-- **The regrouping of `Φ_sub`.** -/
theorem s186g_regroupS (hsc : S186gIs RF ch) (β : Fin m → ℝ) :
    ∑ t, (if ch.ChildC t then s184h ch.sc β t else 0) - β ch.c -
      (if ch.sc.HasD ch.c then β ch.c else 0) = s186gPhiS ch β := by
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
  have hS : ∑ t, (if ch.ChildC t then s184h ch.sc β t else 0) =
      ∑ t, (if ch.ChildC t then s184ell (β ch.c) else 0) +
        ∑ t, (if ch.ChildC t then β ch.c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · linarith [s186g_h_child β hsc h]
    · simp
  unfold s186gPhiS S184Scheme.HasZ S184Scheme.HasD
  rw [hS, hsplit]
  split_ifs <;> ring

/-- **The regrouping of `Φ_det`.** -/
theorem s186g_regroupD (hsc : S186gIs RF ch) (ξ : ℝ) (β : Fin m → ℝ) :
    ∑ t, (if ¬ ch.InSub t then s184h ch.sc β t else 0) +
      ξ * (1 + Real.log (β ch.Y) - Real.log ξ) -
      ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then β t else 0) -
      ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then β t else 0) = s186gPhiD ch ξ β := by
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
  have e5 : ∑ t, (if ¬ ch.InSub t then s184h ch.sc β t else 0) =
      s184h ch.sc β ch.sc.s + ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t then s184h ch.sc β t else 0) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ ch.sc.s), if_pos hsS]
    congr 1
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1; ext t; simp [and_comm]
  have hhs : s184h ch.sc β ch.sc.s = 1 + Real.log (β ch.sc.s) := by
    simp [s184h, S184Scheme.Crit, S184Scheme.Y]
  have e6 : ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t then s184h ch.sc β t else 0) -
      ∑ w, (if w ≠ ch.sc.s ∧ ¬ ch.InSub w then β (ch.sc.par w) else 0) =
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        1 + Real.log (β (ch.sc.par t)) - β (ch.sc.par t) else 0) +
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s184ell (β (ch.sc.par t)) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t ≠ ch.sc.s ∧ ¬ ch.InSub t
    · obtain ⟨h1, h2⟩ := h
      by_cases hc : ch.sc.Crit t
      · simp [h1, h2, hc, s184h, S184Scheme.Y]
      · simp only [h1, h2, hc, not_false_eq_true, and_self, if_true, ite_true, and_false,
          if_false, ite_false, zero_add, s184h, s184ell]
        split_ifs <;> ring
    · rw [if_neg h, if_neg h]
      have : ¬ (t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t) := fun h' => h ⟨h'.1, h'.2.1⟩
      have : ¬ (t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t) := fun h' => h ⟨h'.1, h'.2.1⟩
      simp [*]
  unfold s186gPhiD s186gT
  rw [e5, hhs, e1]
  linarith [e2, e3, e4, eY, e6]

end Modal.GenSM
