import Maths.Statements.S199cOmega

/-!
# S199(c), the value of `τ` (monograph Theorem 10.41(c), `thm:simple-share`)

With the notation of `Maths/Statements/S199cOmega.lean`, for `2 ≤ h < s` and second-layer
patterns `cvB i` (`h < i < s`) with `cvB i 0 = 0` and `cvB i 1 = 1`:

* `s199c_τ_ge`: `τ ≥ 2/3 - (s - h - 1)/2^{h+2}` (the book's `τ ≥ 2/3 - 1/(16 log k)` once
  `(s - h - 1) log k ≤ 2^{h-2}`); `s199c_τ_le`: `τ ≤ 1`; `s199c_τ_pos`.
* `s199c_γ_le`: if the `cvB i` are distinct, `γ(a) ≤ h + 1` for every pattern `a`;
  `s199c_γ_le_two`: `γ(a) ≤ 2` if `a 0 = 0` and `a 1 = 1`.
* `s199c_card_P`: there are `2^h/4` patterns with `a 0 = 0` and `a 1 = 1`.

**Proof.** `γ(a)` is the number `chain(a)` of chain sets that contain `a` plus the number of
second-layer indices `i` with `a = cvB i` (`s199c_γ_split`). `∑_a 2^{-chain(a)} ≥ (2/3) 2^h` by
induction on `h` (`s199c_chain_sum`: `∑ = 2^{h-1} + ∑'/2`, the book's `N_i = 1/2 + N_{i+1}/4`),
and a pattern `cvB i` has `chain = 1`, so each of the `s - h - 1` second-layer indices costs at
most `1/4` in the sum (no distinctness needed here).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

section chain

open Classical in
/-- `chain(a)`: the number of `j < h` with `a t = 0` for all `t ≤ j`. -/
noncomputable def s199cCh {h : ℕ} (a : Fin h → Bool) : ℕ :=
  ∑ j ∈ range h, if ∀ t : Fin h, t.val ≤ j → a t = false then 1 else 0

lemma s199cCh_cons {h : ℕ} (b : Bool) (a : Fin h → Bool) :
    s199cCh (Fin.cons b a : Fin (h + 1) → Bool) = if b = true then 0 else 1 + s199cCh a := by
  classical
  unfold s199cCh
  rw [sum_range_succ']
  have h0 : (∀ t : Fin (h + 1), t.val ≤ 0 → (Fin.cons b a : Fin (h + 1) → Bool) t = false) ↔
      b = false := by
    constructor
    · intro H; simpa using H 0 (le_refl _)
    · intro hb t ht
      have : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst this; simpa using hb
  have hs : ∀ j, (∀ t : Fin (h + 1), t.val ≤ j + 1 →
      (Fin.cons b a : Fin (h + 1) → Bool) t = false) ↔
      b = false ∧ ∀ t : Fin h, t.val ≤ j → a t = false := by
    intro j
    rw [Fin.forall_fin_succ]
    simp only [Fin.val_zero, zero_le, Fin.cons_zero, forall_const, Fin.val_succ,
      Fin.cons_succ, add_le_add_iff_right]
  simp only [h0, hs]
  cases b
  · simp [add_comm]
  · simp

lemma s199c_chain_sum (h : ℕ) :
    (2 / 3 : ℝ) * 2 ^ h ≤ ∑ a : Fin h → Bool, (1 / 2 : ℝ) ^ s199cCh a := by
  induction h with
  | zero => simp [s199cCh]; norm_num
  | succ h ih =>
    rw [s199_sum_cons, Fintype.sum_bool]
    simp only [s199cCh_cons, ↓reduceIte, pow_zero, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Bool.false_eq_true, pow_add, pow_one]
    rw [← mul_sum]
    push_cast
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) h]

end chain

variable {s h : ℕ} {cvB : ℕ → Fin h → Bool}

open Classical in
/-- `γ(a) = chain(a) + #{i ∈ [h+1, s) | a = cvB i}`. -/
lemma s199c_γ_split (hhs : h < s) (a : Fin h → Bool) :
    s199cγ s h cvB a = s199cCh a + ((Ico (h + 1) s).filter fun i => a = cvB i).card := by
  classical
  unfold s199cγ s199cCh
  have hu : Ico 1 s = Ico 1 (h + 1) ∪ Ico (h + 1) s := (Ico_union_Ico_eq_Ico (by omega)
    (by omega)).symm
  rw [hu, filter_union, card_union_of_disjoint (disjoint_filter_filter
    (Ico_disjoint_Ico_consecutive 1 (h + 1) s))]
  congr 1
  · rw [card_filter, sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_right]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    unfold s199cIn
    rw [ite_eq_left (by omega : 1 + j ≤ h)]
    congr 1
    exact propext ⟨fun H t ht => H t (by omega), fun H t ht => H t (by omega)⟩
  · congr 1
    refine filter_congr fun i hi => ?_
    have := (mem_Ico.1 hi).1
    unfold s199cIn
    rw [ite_eq_right (by omega)]

lemma s199c_Ch_le (a : Fin h → Bool) : s199cCh a ≤ h := by
  classical
  unfold s199cCh
  calc _ ≤ ∑ _j ∈ range h, 1 := sum_le_sum fun j _ => by split_ifs <;> omega
    _ = h := by simp

lemma s199c_Ch_one (hh : 2 ≤ h) {a : Fin h → Bool} (h0 : a ⟨0, by omega⟩ = false)
    (h1 : a ⟨1, by omega⟩ = true) : s199cCh a = 1 := by
  classical
  unfold s199cCh
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [sum_range_succ']
  have hz : ∀ t : Fin (h' + 1), t.val ≤ 0 → a t = false := fun t ht => by
    have : t = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.1 ht)
    rw [this]; exact h0
  rw [ite_eq_left hz]
  have hrest : ∀ j ∈ range h', (if ∀ t : Fin (h' + 1), t.val ≤ j + 1 → a t = false then 1 else 0)
      = 0 := fun j _ => by
    rw [ite_eq_right]
    intro H
    have := H ⟨1, by omega⟩ (by simp)
    rw [h1] at this
    exact Bool.noConfusion this
  rw [sum_congr rfl hrest]
  simp

/-- `γ(a) ≤ 2` for a pattern with `a 0 = 0` and `a 1 = 1`, if the `cvB i` are distinct. -/
lemma s199c_γ_le_two (hhs : h < s) (hh : 2 ≤ h)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {a : Fin h → Bool} (h0 : a ⟨0, by omega⟩ = false) (h1 : a ⟨1, by omega⟩ = true) :
    s199cγ s h cvB a ≤ 2 := by
  classical
  rw [s199c_γ_split hhs, s199c_Ch_one hh h0 h1]
  have : ((Ico (h + 1) s).filter fun i => a = cvB i).card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    exact hinj i (mem_filter.1 hi).1 i' (mem_filter.1 hi').1
      ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
  convert Nat.add_le_add_left this 1 using 2

/-- `γ(a) ≤ h + 1` if the `cvB i` are distinct. -/
lemma s199c_γ_le (hhs : h < s)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    (a : Fin h → Bool) : s199cγ s h cvB a ≤ h + 1 := by
  classical
  rw [s199c_γ_split hhs]
  have : ((Ico (h + 1) s).filter fun i => a = cvB i).card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    exact hinj i (mem_filter.1 hi).1 i' (mem_filter.1 hi').1
      ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
  have := s199c_Ch_le a
  omega

/-- **`τ ≥ 2/3 - (s - h - 1)/2^{h+2}`.** -/
theorem s199c_τ_ge (hhs : h < s) (hh : 2 ≤ h)
    (hc0 : ∀ i, cvB i ⟨0, by omega⟩ = false) (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true) :
    2 / 3 - ((s - h - 1 : ℕ) : ℝ) / 2 ^ (h + 2) ≤ s199cτ s h cvB := by
  classical
  have hterm : ∀ a : Fin h → Bool, (1 / 2 : ℝ) ^ s199cCh a -
      (((Ico (h + 1) s).filter fun i => a = cvB i).card : ℝ) / 4 ≤
        (1 / 2 : ℝ) ^ s199cγ s h cvB a := by
    intro a
    rw [s199c_γ_split hhs]
    set N := ((Ico (h + 1) s).filter fun i => a = cvB i).card with hN
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨i, hi⟩ := card_pos.1 hpos
      have ha := (mem_filter.1 hi).2
      have hch : s199cCh a = 1 :=
        s199c_Ch_one hh (by rw [ha]; exact hc0 i) (by rw [ha]; exact hc1 i)
      rw [hch]
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + N) := by positivity
      rcases Nat.lt_or_ge N 2 with h2 | h2
      · have hN1 : N = 1 := by omega
        rw [hN1]; norm_num
      · have : (2 : ℝ) ≤ N := by exact_mod_cast h2
        nlinarith
  have hsum : ∑ a : Fin h → Bool, ((((Ico (h + 1) s).filter fun i => a = cvB i).card : ℕ) : ℝ) =
      ((s - h - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp_rw [card_filter]
    rw [sum_comm]
    simp [Nat.sub_sub]
  unfold s199cτ
  have h1 := s199c_chain_sum h
  have h2 := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin h → Bool))) => hterm a
  rw [sum_sub_distrib, ← sum_div, hsum] at h2
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ h := by positivity
  have h3 : (1 / 2 : ℝ) ^ h * 2 ^ h = 1 := by rw [← mul_pow]; norm_num
  have h4 : ((s - h - 1 : ℕ) : ℝ) / 2 ^ (h + 2) =
      (1 / 2 : ℝ) ^ h * (((s - h - 1 : ℕ) : ℝ) / 4) := by
    rw [one_div_pow, pow_add]; field_simp; ring
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le, mul_le_mul_of_nonneg_left h1 hpos.le]

lemma s199c_τ_le : s199cτ s h cvB ≤ 1 := by
  unfold s199cτ
  calc (1 / 2 : ℝ) ^ h * ∑ a : Fin h → Bool, (1 / 2 : ℝ) ^ s199cγ s h cvB a
      ≤ (1 / 2 : ℝ) ^ h * ∑ _a : Fin h → Bool, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by positivity)
        exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = 1 := by simp

lemma s199c_τ_pos : 0 < s199cτ s h cvB := by
  unfold s199cτ
  refine mul_pos (by positivity) (sum_pos (fun a _ => by positivity) univ_nonempty)

/-- There are `2^h/4` patterns with `a 0 = 0` and `a 1 = 1`. -/
lemma s199c_card_P (hh : 2 ≤ h) :
    (((univ : Finset (Fin h → Bool)).filter fun a =>
      a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = true).card : ℝ) = 2 ^ h / 4 := by
  classical
  have hpr := s198_pr_half (ι := Fin h) (fun a => a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = true)
  have hq : pr (1 / 2) (fun a : Fin h → Bool => a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = true)
      = 1 / 4 := by
    have := s199_pr_forall_single (ι := Fin h) (univ : Finset (Fin 2))
      (fun j => ⟨j.val, by omega⟩) (fun j _ j' _ hj => Fin.ext (by simpa using hj))
      (fun j => if j.val = 0 then false else true)
    rw [pr_congr (B := fun a : Fin h → Bool => ∀ j ∈ (univ : Finset (Fin 2)),
      a ⟨j.val, by omega⟩ = if j.val = 0 then false else true), this]
    · norm_num
    · intro a
      simp only [mem_univ, true_implies, Fin.forall_fin_two, Fin.val_zero, ↓reduceIte,
        Fin.val_one, one_ne_zero]
  rw [hq, Fintype.card_fin] at hpr
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  field_simp at hpr
  linarith

end Modal
