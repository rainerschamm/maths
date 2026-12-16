import Maths.Statements.S237.Defs
import Maths.Modal.Congruence
import Mathlib.Tactic.FinCases

/-!
# S237 (monograph Theorem 13.24), part (c): the frames `𝒮_m`

* `Sm_central`: `c 0` is a central point of `𝒮_m`.
* `Sm_tau` (part (c)): under the valuation `V237` the point `c 6` has the type `τ‡`.
* `Sm_congruence` (part (c)): the only congruences of `𝒮_m` are the two trivial ones.
* `Sm_mapsOnto`: so a p-morphic image of `𝒮_m` has `m + 7` points, or one point with a loop.

The proof of the congruence part: if `c 1` (which sees only `c 0`) is in the block of `c 0`, there
is one block. Otherwise the block of `c 0` is `{c 0}`, then the block of `c 1` is `{c 1}` (every
other point has a successor besides `c 0`). A point that is the only predecessor (besides `c 0`)
of a point with a singleton block has a singleton block; this gives `c 4`, `c 6` and the tail after
`c 3` and `c 5` are separated (both see `c 1`, only `c 5` sees `c 2`); `c 2` is then the last.
-/

namespace Modal.S237

open Formula SPt

variable {m : ℕ}

/-! ## Arrows -/

lemma Sm_c0_left (v : SPt m) : Sm (c 0) v := by cases v <;> simp [Sm]

lemma Sm_c0_right (v : SPt m) : Sm v (c 0) := by
  rcases v with i | i
  · fin_cases i <;> simp [Sm]
  · simp [Sm]

theorem Sm_central (m : ℕ) : IsCentral (Sm (m := m)) (SPt.c 0) :=
  ⟨Sm_c0_left _, fun u => ⟨Sm_c0_left u, Sm_c0_right u⟩⟩

/-- Successors of a base point, as a list of cases. -/
local macro "succ_tac " v:ident : tactic =>
  `(tactic| (rcases $v:ident with j | j <;> [fin_cases j; skip] <;> simp [Sm, baseSucc]))

lemma succ1 (v : SPt m) : Sm (c 1) v ↔ v = c 0 := by succ_tac v
lemma succ2 (v : SPt m) : Sm (c 2) v ↔ v = c 0 ∨ v = c 2 := by succ_tac v
lemma succ3 (v : SPt m) : Sm (c 3) v ↔ v = c 0 ∨ v = c 1 := by succ_tac v
lemma succ4 (v : SPt m) : Sm (c 4) v ↔ v = c 0 ∨ v = c 3 := by succ_tac v
lemma succ5 (v : SPt m) : Sm (c 5) v ↔ v = c 0 ∨ v = c 1 ∨ v = c 2 ∨ v = c 4 := by succ_tac v
lemma succ6 (v : SPt m) : Sm (c 6) v ↔ v = c 0 ∨ v = c 5 := by succ_tac v

lemma pred1 (v : SPt m) : Sm v (c 1) ↔ v = c 0 ∨ v = c 3 ∨ v = c 5 := by succ_tac v
lemma pred3 (v : SPt m) : Sm v (c 3) ↔ v = c 0 ∨ v = c 4 := by succ_tac v
lemma pred5 (v : SPt m) : Sm v (c 5) ↔ v = c 0 ∨ v = c 6 := by succ_tac v
lemma pred6 (v : SPt m) : Sm v (c 6) ↔ v = c 0 ∨ ∃ i : Fin m, i.val = 0 ∧ v = w i := by
  succ_tac v

lemma predw (j : Fin m) (v : SPt m) :
    Sm v (w j) ↔ v = c 0 ∨ ∃ i : Fin m, i.val = j.val + 1 ∧ v = w i := by
  succ_tac v

lemma succw (i : Fin m) (v : SPt m) :
    Sm (w i) v ↔ v = c 0 ∨ (i.val = 0 ∧ v = c 6) ∨ ∃ j : Fin m, i.val = j.val + 1 ∧ v = w j := by
  rcases v with j | j
  · fin_cases j <;> simp [Sm]
  · simp [Sm]

/-- Every point but `c 0` and `c 1` has a successor other than `c 0`. -/
lemma Sm_next (u : SPt m) (h0 : u ≠ c 0) (h1 : u ≠ c 1) : ∃ y, Sm u y ∧ y ≠ c 0 := by
  rcases u with i | ⟨i, hi⟩
  · fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact ⟨c 2, by simp [succ2], by simp⟩
    · exact ⟨c 1, by simp [succ3], by simp⟩
    · exact ⟨c 3, by simp [succ4], by simp⟩
    · exact ⟨c 1, by simp [succ5], by simp⟩
    · exact ⟨c 5, by simp [succ6], by simp⟩
  · cases i with
    | zero => exact ⟨c 6, by simp [Sm], by simp⟩
    | succ n => exact ⟨w ⟨n, by omega⟩, by simp [Sm], by simp⟩

/-- `w i` has only one successor other than `c 0`. -/
lemma Sm_w_unique (i : Fin m) (v v' : SPt m) (hv : Sm (w i) v) (hv' : Sm (w i) v')
    (hvx : v ≠ c 0) (hvx' : v' ≠ c 0) : v = v' := by
  rw [succw] at hv hv'
  rcases hv with h | ⟨h0, rfl⟩ | ⟨j, hj, rfl⟩
  · exact absurd h hvx
  · rcases hv' with h' | ⟨h0', rfl⟩ | ⟨j', hj', rfl⟩
    · exact absurd h' hvx'
    · rfl
    · omega
  · rcases hv' with h' | ⟨h0', rfl⟩ | ⟨j', hj', rfl⟩
    · exact absurd h' hvx'
    · omega
    · exact congrArg w (Fin.ext (by omega))

/-! ## Part (c): the type of `c 6` -/

@[simp] lemma sat_X_Sm (u : SPt m) :
    Sat Sm V237 X u ↔ u = c 1 ∨ u = c 2 ∨ u = c 6 ∨ ∃ i, u = w i := by
  simp [X, V237]

/-- The rewriting rules for the formulae of the 1-types and 2-types. -/
local macro "type_simp " d:ident : tactic =>
  `(tactic| simp [$d:ident, or_imp, forall_and, exists_or, succ1, succ2, succ3, succ4, succ5,
    succ6])

lemma g0_c0 : Sat Sm (V237 (m := m)) gG0 (c 0) := by
  simp only [gG0, sat_bigAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, sat_neg, sat_dia, sat_X_Sm]
  exact ⟨by simp, ⟨c 1, Sm_c0_left _, by simp⟩, ⟨c 0, Sm_c0_left _, by simp⟩⟩

lemma d1_c1 : Sat Sm (V237 (m := m)) gD1 (c 1) := by type_simp gD1
lemma g1_c2 : Sat Sm (V237 (m := m)) gG1 (c 2) := by type_simp gG1
lemma g0_c3 : Sat Sm (V237 (m := m)) gG0 (c 3) := by type_simp gG0
lemma e0_c4 : Sat Sm (V237 (m := m)) gE0 (c 4) := by type_simp gE0
lemma g0_c5 : Sat Sm (V237 (m := m)) gG0 (c 5) := by type_simp gG0
lemma d1_c6 : Sat Sm (V237 (m := m)) gD1 (c 6) := by type_simp gD1

lemma g1_w (i : Fin m) : Sat Sm (V237 (m := m)) gG1 (w i) := by
  simp only [gG1, sat_bigAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, sat_neg, sat_dia, sat_X_Sm]
  refine ⟨by simp, ?_, ⟨c 0, Sm_c0_right _, by simp⟩⟩
  obtain ⟨y, hy, hy0⟩ := Sm_next (w i) (by simp) (by simp)
  refine ⟨y, hy, ?_⟩
  rw [succw] at hy
  rcases hy with h | ⟨-, rfl⟩ | ⟨j, -, rfl⟩
  · exact absurd h hy0
  · simp
  · simp

/-- Every point has one of the four 1-types. -/
lemma one_type (u : SPt m) :
    Sat Sm (V237 (m := m)) (bigOr [gG0, gG1, gD1, gE0]) u := by
  simp only [sat_bigOr, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  rcases u with i | i
  · fin_cases i
    · exact Or.inl g0_c0
    · exact Or.inr (Or.inr (Or.inl d1_c1))
    · exact Or.inr (Or.inl g1_c2)
    · exact Or.inl g0_c3
    · exact Or.inr (Or.inr (Or.inr e0_c4))
    · exact Or.inl g0_c5
    · exact Or.inr (Or.inr (Or.inl d1_c6))
  · exact Or.inr (Or.inl (g1_w i))

/-- `c 0` and `c 5` have the 2-type `A^e`. -/
lemma alpha_of (u : SPt m) (hu : u = c 0 ∨ u = c 5) : Sat Sm (V237 (m := m)) alpha u := by
  simp only [alpha, sat_bigAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, sat_neg, sat_dia, sat_box, sat_X_Sm]
  refine ⟨by rcases hu with rfl | rfl <;> simp, ⟨c 0, ?_, g0_c0⟩, ⟨c 2, ?_, g1_c2⟩,
    ⟨c 1, ?_, d1_c1⟩, ⟨c 4, ?_, e0_c4⟩, fun v _ => one_type v⟩
  all_goals rcases hu with rfl | rfl
  all_goals first | exact Sm_c0_left _ | simp [succ5]

/-- **S237(c)**: `c 6` has the type `τ‡` in `𝒮_m` under `V237`. -/
theorem Sm_tau (m : ℕ) : Sat Sm (V237 (m := m)) tauHat (SPt.c 6) := by
  simp only [tauHat, sat_bigAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, sat_dia, sat_box, sat_X_Sm]
  refine ⟨by simp, ⟨c 0, Sm_c0_right _, sat_top _⟩, fun v hv => alpha_of v ?_⟩
  simpa [succ6] using hv

/-! ## Part (c): the congruences of `𝒮_m` -/

/-- **S237(c)**: `𝒮_m` has only the two trivial congruences, the one with a single block and the
one whose blocks are the points. -/
theorem Sm_congruence (m : ℕ) (s : Setoid (SPt m)) (hs : IsCongruence Sm s) :
    (∀ u v, s u v) ∨ (∀ u v, s u v → u = v) := by
  have sy : ∀ {u v}, s u v → s v u := fun h => s.symm h
  have tr : ∀ {u v w}, s u v → s v w → s u w := fun h h' => s.trans h h'
  -- If `c 1` is in the block of `c 0`, every point is: `c 0` sees `u`, and `c 1` sees only `c 0`.
  by_cases h01 : s (c 0) (c 1)
  · left
    have hall : ∀ u, s u (c 0) := by
      intro u
      obtain ⟨v', h1, h2⟩ := hs (c 0) (c 1) u h01 (Sm_c0_left u)
      rwa [(succ1 v').1 h1] at h2
    exact fun u v => tr (hall u) (sy (hall v))
  right
  -- A point of the block of `c 1` sees only the block of `c 0`.
  have toOne : ∀ u v, s (c 1) u → Sm u v → s v (c 0) := by
    intro u v h huv
    obtain ⟨v', h1, h2⟩ := hs u (c 1) v (sy h) huv
    rwa [(succ1 v').1 h1] at h2
  -- A point of the block of `c 0` sees every block.
  have fromZero : ∀ u v, s (c 0) u → ∃ v', Sm u v' ∧ s v v' :=
    fun u v h => hs (c 0) u v h (Sm_c0_left v)
  have n02 : ¬ s (c 0) (c 2) := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromZero (c 2) (c 1) h
    rcases (succ2 v').1 h1 with rfl | rfl
    · exact h01 (sy h2)
    · exact h01 (tr h (sy h2))
  have n12 : ¬ s (c 1) (c 2) := fun h => n02 (sy (toOne (c 2) (c 2) h (by simp [succ2])))
  have n13 : ¬ s (c 1) (c 3) := fun h => h01 (sy (toOne (c 3) (c 1) h (by simp [succ3])))
  have n15 : ¬ s (c 1) (c 5) := fun h => h01 (sy (toOne (c 5) (c 1) h (by simp [succ5])))
  have n23 : ¬ s (c 2) (c 3) := by
    intro h
    obtain ⟨v', h1, h2⟩ := hs (c 2) (c 3) (c 2) h (by simp [succ2])
    rcases (succ3 v').1 h1 with rfl | rfl
    · exact n02 (sy h2)
    · exact n12 (sy h2)
  have n03 : ¬ s (c 0) (c 3) := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromZero (c 3) (c 2) h
    rcases (succ3 v').1 h1 with rfl | rfl
    · exact n02 (sy h2)
    · exact n12 (sy h2)
  have n34 : ¬ s (c 3) (c 4) := by
    intro h
    obtain ⟨v', h1, h2⟩ := hs (c 3) (c 4) (c 1) h (by simp [succ3])
    rcases (succ4 v').1 h1 with rfl | rfl
    · exact h01 (sy h2)
    · exact n13 h2
  have n04 : ¬ s (c 0) (c 4) := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromZero (c 4) (c 2) h
    rcases (succ4 v').1 h1 with rfl | rfl
    · exact n02 (sy h2)
    · exact n23 h2
  have n05 : ¬ s (c 0) (c 5) := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromZero (c 5) (c 3) h
    rcases (succ5 v').1 h1 with rfl | rfl | rfl | rfl
    · exact n03 (sy h2)
    · exact n13 (sy h2)
    · exact n23 (sy h2)
    · exact n34 h2
  have n06 : ¬ s (c 0) (c 6) := by
    intro h
    obtain ⟨v', h1, h2⟩ := fromZero (c 6) (c 1) h
    rcases (succ6 v').1 h1 with rfl | rfl
    · exact h01 (sy h2)
    · exact n15 h2
  have n0w : ∀ i, ¬ s (c 0) (w i) := by
    intro i h
    obtain ⟨v1, h1, h1'⟩ := fromZero (w i) (c 1) h
    obtain ⟨v2, h2, h2'⟩ := fromZero (w i) (c 2) h
    have hv1 : v1 ≠ c 0 := by rintro rfl; exact h01 (sy h1')
    have hv2 : v2 ≠ c 0 := by rintro rfl; exact n02 (sy h2')
    rw [Sm_w_unique i v1 v2 h1 h2 hv1 hv2] at h1'
    exact n12 (tr h1' (sy h2'))
  -- The block of `c 0` is `{c 0}`.
  have P0 : ∀ u, s (c 0) u → u = c 0 := by
    intro u h
    rcases u with i | i
    · fin_cases i
      · rfl
      · exact absurd h h01
      · exact absurd h n02
      · exact absurd h n03
      · exact absurd h n04
      · exact absurd h n05
      · exact absurd h n06
    · exact absurd h (n0w i)
  -- The block of `c 1` is `{c 1}`: every other point has a successor besides `c 0`.
  have P1 : ∀ u, s (c 1) u → u = c 1 := by
    intro u h
    by_contra hu1
    by_cases hu0 : u = c 0
    · subst hu0; exact h01 (sy h)
    obtain ⟨y, hy, hy0⟩ := Sm_next u hu0 hu1
    exact hy0 (P0 y (sy (toOne u y h hy)))
  have ne0 : ∀ t, t ≠ c 0 → ¬ s t (c 0) := fun t ht h => ht (P0 t (sy h))
  -- The only predecessor (besides `c 0`) of a point with a singleton block has one.
  have uniq : ∀ a t, (∀ v, s a v → v = a) → Sm t a → t ≠ c 0 →
      (∀ t', Sm t' a → t' = c 0 ∨ t' = t) → ∀ v, s t v → v = t := by
    intro a t ha hta ht0 hpred v h
    obtain ⟨v', h1, h2⟩ := hs t v a h hta
    rw [ha v' h2] at h1
    rcases hpred v h1 with rfl | rfl
    · exact absurd h (ne0 t ht0)
    · rfl
  -- `c 3` and `c 5` (the other points that see `c 1`).
  have seesOne : ∀ u v, s u v → Sm u (c 1) → Sm v (c 1) := by
    intro u v h hu
    obtain ⟨v', h1, h2⟩ := hs u v (c 1) h hu
    rwa [P1 v' h2] at h1
  have n35 : ¬ s (c 3) (c 5) := by
    intro h
    obtain ⟨v', h1, h2⟩ := hs (c 5) (c 3) (c 2) (sy h) (by simp [succ5])
    rcases (succ3 v').1 h1 with rfl | rfl
    · exact ne0 (c 2) (by simp) h2
    · exact absurd (P1 _ (sy h2)) (by simp)
  have P3 : ∀ v, s (c 3) v → v = c 3 := by
    intro v h
    rcases (pred1 v).1 (seesOne _ _ h (by simp [succ3])) with rfl | rfl | rfl
    · exact absurd h (ne0 (c 3) (by simp))
    · rfl
    · exact absurd h n35
  have P5 : ∀ v, s (c 5) v → v = c 5 := by
    intro v h
    rcases (pred1 v).1 (seesOne _ _ h (by simp [succ5])) with rfl | rfl | rfl
    · exact absurd h (ne0 (c 5) (by simp))
    · exact absurd (sy h) n35
    · rfl
  have P4 := uniq (c 3) (c 4) P3 (by simp [succ4]) (by simp) (fun t' h => (pred3 t').1 h)
  have P6 := uniq (c 5) (c 6) P5 (by simp [succ6]) (by simp) (fun t' h => (pred5 t').1 h)
  -- The tail, by induction.
  have Pw : ∀ n (i : Fin m), i.val = n → ∀ v, s (w i) v → v = w i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      refine uniq (c 6) (w i) P6 (by simp [Sm, hi]) (by simp) (fun t' h => ?_)
      rcases (pred6 t').1 h with h | ⟨i', hi', rfl⟩
      · exact Or.inl h
      · exact Or.inr (congrArg w (Fin.ext (by omega)))
    | succ n ih =>
      intro i hi
      refine uniq (w ⟨n, by omega⟩) (w i) (ih _ rfl) (by simp [Sm, hi]) (by simp)
        (fun t' h => ?_)
      rcases (predw _ t').1 h with h | ⟨i', hi', rfl⟩
      · exact Or.inl h
      · exact Or.inr (congrArg w (Fin.ext (by simp at hi'; omega)))
  have hsing : ∀ u, u ≠ c 2 → ∀ v, s u v → v = u := by
    intro u hu
    rcases u with i | i
    · fin_cases i
      · exact P0
      · exact P1
      · exact absurd rfl hu
      · exact P3
      · exact P4
      · exact P5
      · exact P6
    · exact Pw _ i rfl
  intro u v h
  by_cases hu : u = c 2
  · subst hu
    by_cases hv : v = c 2
    · exact hv.symm
    · exact hsing v hv _ (sy h)
  · exact (hsing u hu v h).symm

/-! ## Consequence: the p-morphic images of `𝒮_m` -/

/-- `𝒮_m` has `m + 7` points. -/
theorem card_SPt (m : ℕ) : Fintype.card (SPt m) = m + 7 := by
  let e : SPt m ≃ Fin 7 ⊕ Fin m :=
    { toFun := fun | c i => .inl i | w i => .inr i
      invFun := fun | .inl i => c i | .inr i => w i
      left_inv := fun u => by cases u <;> rfl
      right_inv := fun u => by cases u <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- **S237(c)**, as used later: a p-morphic image of `𝒮_m` is isomorphic to it (it has `m + 7`
points), or it has one point, with a loop. -/
theorem Sm_mapsOnto {S : Type*} [Fintype S] {RF : S → S → Prop}
    (h : MapsOnto (Sm (m := m)) RF) :
    Fintype.card S = m + 7 ∨ (Fintype.card S = 1 ∧ ∀ t, RF t t) := by
  obtain ⟨f, hsurj, hf⟩ := h
  rcases Sm_congruence m (Setoid.ker f) hf.ker_congruence with hall | hdisc
  · right
    have hconst : ∀ t, t = f (c 0) := by
      intro t
      obtain ⟨u, rfl⟩ := hsurj t
      exact hall u (c 0)
    refine ⟨Fintype.card_eq_one_iff.2 ⟨f (c 0), hconst⟩, fun t => ?_⟩
    rw [hconst t]
    exact hf.forth _ _ (Sm_c0_left _)
  · left
    have hinj : Function.Injective f := fun u v huv => hdisc u v huv
    rw [← Fintype.card_of_bijective ⟨hinj, hsurj⟩, card_SPt]

end Modal.S237
