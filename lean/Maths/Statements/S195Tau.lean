import Maths.Statements.S195Omega

/-!
# S195(b), the value of `τ` and the weights of the sets `C_j` (monograph Theorem 10.33(b))

With the notation of `Maths/Statements/S195Omega.lean`, and the hypotheses of the family on the
patterns (`s195Hyp`): `b 0, …, b 3` have at least four ones, `b 0, b 1, b 2` are distinct, the
vectors `cv j` (`h + 2 ≤ j ≤ s`) are distinct, and `s - h - 1 ≤ 2^h`.

* `s195_In_unique`: the sets `C_j` are pairwise disjoint; `s195_γ_le_one`: `γ(a) ≤ 1`.
* `s195_card_Al`: `22 · 2^h` patterns satisfy (E1) (the `22` by `decide`).
* `s195_τ_ge`: `τ ≥ 41/128`; `s195_τ_le`: `τ ≤ 11/32`; `s195_τ_pos`.
* `s195_q_ge`: for `1 ≤ j ≤ s`, `q_j = 2^{-(h+6)} ∑_{a ∈ C_j, (E1)} 2^{-γ(a)} ≥ 2^{-(h+7)}`
  (`s195q`), by one pattern `a_j` of `C_j` (`s195aj`).

**Proof.** `2^{-γ} ≥ 1 - [γ ≠ 0]/2` as `γ ≤ 1`, and the patterns with `γ ≠ 0` lie in
`{b 1, b 0} × {0,1}^h ∪ {b 2} × {cv j}`, at most `3 · 2^h` of them; so
`τ ≥ 2^{-(h+6)} (22 · 2^h - 3 · 2^h / 2) = 41/128`. (The book's count has `log 22 - 3/11` per
point of `W₀`; here `log 22 - log(22 · 128/(41 · 64))`, slightly better.)

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k h s : ℕ} {b : Fin 4 → Fin 6 → Bool} {cv : ℕ → Fin h → Bool}

/-- The hypotheses on the patterns and the vectors. -/
def s195Hyp (h s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool) : Prop :=
  (∀ l, 4 ≤ (univ.filter fun i => b l i = true).card) ∧ b 0 ≠ b 1 ∧ b 0 ≠ b 2 ∧ b 1 ≠ b 2 ∧
    (∀ j ∈ Icc (h + 2) s, ∀ j' ∈ Icc (h + 2) s, cv j = cv j' → j = j') ∧ s - h - 1 ≤ 2 ^ h

/-- **The sets `C_j` are pairwise disjoint.** -/
lemma s195_In_unique (hy : s195Hyp h s b cv) {a : s195P h} {j j' : ℕ} (hj : j ∈ Icc 1 s)
    (hj' : j' ∈ Icc 1 s) (h1 : s195In b cv j a) (h2 : s195In b cv j' a) : j = j' := by
  obtain ⟨-, h01, h02, h12, hinj, -⟩ := hy
  have hj1 := mem_Icc.1 hj
  have hj1' := mem_Icc.1 hj'
  -- the chain: two chain indices
  have chain : ∀ j j', 1 ≤ j → j ≠ 1 → j' ≠ 1 → j ≤ h + 1 → j' ≤ h + 1 → j < j' →
      s195In b cv j a → s195In b cv j' a → False := by
    intro j j' hj0 hj1 hj1' hjh hjh' hlt h1 h2
    unfold s195In at h1 h2
    rw [ite_eq_right hj1, ite_eq_left hjh] at h1
    rw [ite_eq_right hj1', ite_eq_left hjh'] at h2
    have hi : j - 2 < h := by omega
    have e1 := (h1.2 ⟨j - 2, hi⟩).2 (by simp; omega)
    have e2 := (h2.2 ⟨j - 2, hi⟩).1 (by simp; omega)
    rw [e1] at e2
    exact Bool.noConfusion e2
  unfold s195In at h1 h2
  by_cases a1 : j = 1 <;> by_cases a2 : j' = 1
  · omega
  · rw [ite_eq_left a1] at h1
    rw [ite_eq_right a2] at h2
    split_ifs at h2
    · exact absurd (h1.symm.trans h2.1) (Ne.symm h01)
    · exact absurd (h1.symm.trans h2.1) h12
  · rw [ite_eq_left a2] at h2
    rw [ite_eq_right a1] at h1
    split_ifs at h1
    · exact absurd (h2.symm.trans h1.1) (Ne.symm h01)
    · exact absurd (h2.symm.trans h1.1) h12
  · rw [ite_eq_right a1] at h1
    rw [ite_eq_right a2] at h2
    by_cases b1 : j ≤ h + 1 <;> by_cases b2 : j' ≤ h + 1
    · rcases lt_trichotomy j j' with hlt | heq | hgt
      · exfalso
        refine chain j j' hj1.1 a1 a2 b1 b2 hlt ?_ ?_
        · unfold s195In; rw [ite_eq_right a1, ite_eq_left b1]; rw [ite_eq_left b1] at h1; exact h1
        · unfold s195In; rw [ite_eq_right a2, ite_eq_left b2]; rw [ite_eq_left b2] at h2; exact h2
      · exact heq
      · exfalso
        refine chain j' j hj1'.1 a2 a1 b2 b1 hgt ?_ ?_
        · unfold s195In; rw [ite_eq_right a2, ite_eq_left b2]; rw [ite_eq_left b2] at h2; exact h2
        · unfold s195In; rw [ite_eq_right a1, ite_eq_left b1]; rw [ite_eq_left b1] at h1; exact h1
    · rw [ite_eq_left b1] at h1
      rw [ite_eq_right b2] at h2
      exact absurd (h1.1.symm.trans h2.1) h02
    · rw [ite_eq_right b1] at h1
      rw [ite_eq_left b2] at h2
      exact absurd (h2.1.symm.trans h1.1) h02
    · rw [ite_eq_right b1] at h1
      rw [ite_eq_right b2] at h2
      exact hinj j (mem_Icc.2 ⟨by omega, hj1.2⟩) j' (mem_Icc.2 ⟨by omega, hj1'.2⟩)
        (h1.2.symm.trans h2.2)

/-- **`γ(a) ≤ 1`.** -/
lemma s195_γ_le_one (hy : s195Hyp h s b cv) (a : s195P h) : s195γ s b cv a ≤ 1 := by
  classical
  unfold s195γ
  refine card_le_one.2 fun j hj j' hj' => ?_
  exact s195_In_unique hy (mem_filter.1 hj).1 (mem_filter.1 hj').1 (mem_filter.1 hj).2
    (mem_filter.1 hj').2

/-- The number of `V`-patterns with at least four ones. -/
lemma s195_card_V4 :
    ((univ : Finset (Fin 6 → Bool)).filter fun v =>
      4 ≤ (univ.filter fun i => v i = true).card).card = 22 := by
  decide

open Classical in
/-- **`22 · 2^h` patterns satisfy (E1).** -/
lemma s195_card_Al : ((univ : Finset (s195P h)).filter fun a => s195Al a).card = 22 * 2 ^ h := by
  have : ((univ : Finset (s195P h)).filter fun a => s195Al a) =
      ((univ : Finset (Fin 6 → Bool)).filter fun v =>
        4 ≤ (univ.filter fun i => v i = true).card) ×ˢ univ := by
    ext a
    rw [mem_filter, mem_product, mem_filter]
    simp only [mem_univ, true_and, and_true, s195Al]
  rw [this, card_product, s195_card_V4, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]

open Classical in
/-- The patterns with `γ ≠ 0` are at most `3 · 2^h`. -/
lemma s195_card_γ (hy : s195Hyp h s b cv) :
    ((univ : Finset (s195P h)).filter fun a => s195γ s b cv a ≠ 0).card ≤ 3 * 2 ^ h := by
  have hsub : ((univ : Finset (s195P h)).filter fun a => s195γ s b cv a ≠ 0) ⊆
      ({b 1, b 0} : Finset (Fin 6 → Bool)) ×ˢ univ ∪
        ({b 2} : Finset (Fin 6 → Bool)) ×ˢ ((Icc (h + 2) s).image cv) := by
    intro a ha
    have hγ := (mem_filter.1 ha).2
    unfold s195γ at hγ
    obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero hγ)
    obtain ⟨hjI, hin⟩ := mem_filter.1 hj
    have hjI' := mem_Icc.1 hjI
    unfold s195In at hin
    split_ifs at hin with h1 h2
    · exact mem_union_left _ (mem_product.2 ⟨by simp [hin], mem_univ _⟩)
    · exact mem_union_left _ (mem_product.2 ⟨by simp [hin.1], mem_univ _⟩)
    · refine mem_union_right _ (mem_product.2 ⟨by simp [hin.1], mem_image.2 ⟨j, ?_, hin.2.symm⟩⟩)
      exact mem_Icc.2 ⟨by omega, hjI'.2⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, card_singleton]
  have h1 : ({b 1, b 0} : Finset (Fin 6 → Bool)).card ≤ 2 := card_insert_le _ _
  have h2 : ((Icc (h + 2) s).image cv).card ≤ 2 ^ h := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    have := hy.2.2.2.2.2
    omega
  nlinarith

open Classical in
/-- **`τ ≥ 41/128`.** -/
theorem s195_τ_ge (hy : s195Hyp h s b cv) : 41 / 128 ≤ s195τ s b cv := by
  classical
  have hpt : ∀ a : s195P h, ((if s195Al a then (1 : ℝ) else 0) -
      (1 / 2) * (if s195γ s b cv a ≠ 0 then (1 : ℝ) else 0)) ≤
      (if s195Al a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0) := by
    intro a
    have hγ := s195_γ_le_one hy a
    by_cases hA : s195Al a <;> by_cases h0 : s195γ s b cv a = 0
    · simp [hA, h0]
    · have : s195γ s b cv a = 1 := by omega
      simp [hA, this]; norm_num
    · simp [hA, h0]
    · simp [hA, h0]
  have hsum := sum_le_sum fun a (_ : a ∈ (univ : Finset (s195P h))) => hpt a
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_boole, s195_card_Al] at hsum
  have hc := s195_card_γ hy
  have hc' : (((univ : Finset (s195P h)).filter fun a => s195γ s b cv a ≠ 0).card : ℝ) ≤
      3 * 2 ^ h := by exact_mod_cast hc
  unfold s195τ
  have h2 : (0 : ℝ) < (1 / 2) ^ (h + 6) := by positivity
  have h3 : (1 / 2 : ℝ) ^ (h + 6) * 2 ^ h = 1 / 64 := by
    rw [pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
  push_cast at hsum
  nlinarith

open Classical in
/-- **`τ ≤ 11/32`.** -/
theorem s195_τ_le : s195τ s b cv ≤ 11 / 32 := by
  have hpt : ∀ a : s195P h, (if s195Al a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0) ≤
      (if s195Al a then (1 : ℝ) else 0) := by
    intro a
    split_ifs
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact le_rfl
  have hsum := sum_le_sum fun a (_ : a ∈ (univ : Finset (s195P h))) => hpt a
  rw [sum_boole, s195_card_Al] at hsum
  unfold s195τ
  have h3 : (1 / 2 : ℝ) ^ (h + 6) * 2 ^ h = 1 / 64 := by
    rw [pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
  push_cast at hsum
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ (h + 6) := by positivity
  nlinarith

lemma s195_τ_pos (hy : s195Hyp h s b cv) : 0 < s195τ s b cv :=
  lt_of_lt_of_le (by norm_num) (s195_τ_ge hy)

open Classical in
/-- `q_P = 2^{-(h+6)} ∑_{a with (E1) and P} 2^{-γ(a)}`. -/
noncomputable def s195q (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool)
    (P : s195P h → Prop) : ℝ :=
  (1 / 2 : ℝ) ^ (h + 6) *
    ∑ a : s195P h, if s195Al a ∧ P a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0

/-- A pattern of `C_j`. -/
def s195aj (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool) (j : ℕ) : s195P h :=
  if j = 1 then (b 1, fun _ => false)
  else if j ≤ h + 1 then (b 0, fun i => decide (i.val + 2 < j)) else (b 2, cv j)

lemma s195_aj_In (j : ℕ) : s195In b cv j (s195aj b cv j) := by
  unfold s195In s195aj
  split_ifs with h1 h2
  · rfl
  · refine ⟨rfl, fun i => ⟨fun hi => by simp [hi], fun hi => by simp; omega⟩⟩
  · exact ⟨rfl, rfl⟩

lemma s195_aj_Al (hy : s195Hyp h s b cv) (j : ℕ) : s195Al (s195aj b cv j) := by
  unfold s195Al s195aj
  split_ifs
  · exact hy.1 1
  · exact hy.1 0
  · exact hy.1 2

open Classical in
/-- **`q_j ≥ 2^{-(h+7)}`** for the sets `C_j`. -/
theorem s195_q_ge (hy : s195Hyp h s b cv) (j : ℕ) :
    (1 / 2 : ℝ) ^ (h + 7) ≤ s195q s b cv (s195In b cv j) := by
  unfold s195q
  have hterm : (1 / 2 : ℝ) ≤ if s195Al (s195aj b cv j) ∧ s195In b cv j (s195aj b cv j) then
      (1 / 2 : ℝ) ^ s195γ s b cv (s195aj b cv j) else 0 := by
    rw [ite_eq_left ⟨s195_aj_Al hy j, s195_aj_In j⟩]
    have := s195_γ_le_one hy (s195aj b cv j)
    calc (1 / 2 : ℝ) = (1 / 2) ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) this
  have hsum : (if s195Al (s195aj b cv j) ∧ s195In b cv j (s195aj b cv j) then
      (1 / 2 : ℝ) ^ s195γ s b cv (s195aj b cv j) else 0) ≤ ∑ a : s195P h,
      if s195Al a ∧ s195In b cv j a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0 :=
    single_le_sum (f := fun a => if s195Al a ∧ s195In b cv j a then
      (1 / 2 : ℝ) ^ s195γ s b cv a else 0) (fun a _ => by split_ifs <;> positivity)
      (mem_univ _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (hterm.trans hsum) (by positivity)

end Modal
