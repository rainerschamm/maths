import Maths.Random.S071Lim

/-!
# S146, part 1: the parts `|P_y| ≥ 2` of the union bound of Theorem 71

Monograph chapter 5, `thm:cut-off-missed-by-anchor` (statement file
`146-cut-off-cluster-missed-by-the-anchor.md`), at `p = 1/2`. The proof of Theorem 146 keeps the
parts of the union bound of Theorem 71 (`Maths/Random/S071Prob.lean`) with `|P_y| ≥ 2` and
replaces the part with `|P_y| = 1`. This file isolates the parts with `|Y| ≥ 2`: the triple sum
restricted to `|Y| ≥ 2` (`s146Triple2`) is at most `∑_{k ≥ 1} (T₂ + T₃)` (`s146_triple2_le`),
the same `T₂`, `T₃` as in `S071Bin.lean` (the proof is that of `s071_inner_le` without the term
`y = 1`).
-/

namespace Modal.Random

open Finset

/-- The bound for one triple, restricted to `|Y| ≥ 2`. -/
noncomputable def s146g (n m0 k z y : ℕ) : ℝ := if 2 ≤ y then s071g n m0 k z y else 0

lemma s146g_nonneg (n m0 k z y : ℕ) : 0 ≤ s146g n m0 k z y := by
  unfold s146g; split_ifs
  · exact s071g_nonneg _ _ _ _ _
  · exact le_rfl

/-- The triple sum restricted to `|Y| ≥ 2`. -/
noncomputable def s146Triple2 (n m0 : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
    ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 k z y

/-- For one `k ≥ 1`: the double sum over `z, y` with `y ≥ 2` is at most `T₂ + T₃`. -/
lemma s146_inner_le (n m0 k : ℕ) :
    (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
      ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 k z y ≤
      s071T2 n m0 k + s071T3 n m0 k := by
  set N := n - k with hNdef
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0 with hρdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := s071_half_pow_le_one k
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := s071_half_pow_le_one m0
  set G : ℕ → ℝ := fun y => if 2 ≤ y then
    (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y)
    else 0 with hGdef
  have hgle : ∀ z y, s146g n m0 k z y ≤ if 2 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * t ^ z *
      (1 - t) ^ (N - z) * (1 / 2 : ℝ) ^ (z - y) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k)
      else 0 := by
    intro z y
    unfold s146g
    split_ifs with h2
    · have := s071g_le n m0 k z y
      simp only [show 1 ≤ y by omega, ↓reduceIte] at this
      exact this
    · exact le_rfl
  have hstep : ∑ z ∈ range (N + 1), (N.choose z : ℝ) *
      ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 k z y ≤
      (1 / 2 : ℝ) ^ (k ^ 2) * ∑ y ∈ range (N + 1), G y := by
    calc ∑ z ∈ range (N + 1), (N.choose z : ℝ) *
          ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 k z y
        ≤ ∑ z ∈ range (N + 1), ∑ y ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
            (if 2 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) *
              (1 / 2 : ℝ) ^ (z - y) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k) else 0) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzN : z ≤ N := by have := mem_range.1 hz; omega
          rw [Finset.mul_sum]
          calc ∑ y ∈ range (z + 1), (N.choose z : ℝ) * ((z.choose y : ℝ) * s146g n m0 k z y)
              ≤ ∑ y ∈ range (z + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
                  (if 2 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) *
                    (1 / 2 : ℝ) ^ (z - y) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k)
                    else 0) := by
                refine Finset.sum_le_sum fun y _ => ?_
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_left (hgle z y) (by positivity)
            _ ≤ _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_subset_range.2 (by omega)) fun y _ _ => ?_
                have h1 : (0 : ℝ) ≤ 1 - t := by linarith
                have h2 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by
                  have := s071_half_pow_le_one y; linarith
                split_ifs <;> positivity
      _ = ∑ y ∈ range (N + 1), ∑ z ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
            (if 2 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) *
              (1 / 2 : ℝ) ^ (z - y) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k) else 0) :=
          Finset.sum_comm
      _ = (1 / 2 : ℝ) ^ (k ^ 2) * ∑ y ∈ range (N + 1), G y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyN : y ≤ N := by have := mem_range.1 hy; omega
          simp only [hGdef]
          split_ifs with h1
          · have := s071_binom_shift N y hyN t (1 - t) (1 / 2)
            calc ∑ z ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
                  ((1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) * (1 / 2 : ℝ) ^ (z - y) *
                    (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k))
                = ((1 / 2 : ℝ) ^ (k ^ 2) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k)) *
                    ∑ z ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) * t ^ z *
                      (1 - t) ^ (N - z) * (1 / 2 : ℝ) ^ (z - y) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z _ => by ring
              _ = _ := by
                  rw [this]
                  have : t * (1 / 2) + (1 - t) = 1 - t / 2 := by ring
                  rw [this]; ring
          · simp
  have hG : ∑ y ∈ range (N + 1), G y ≤
      (3 / 4 : ℝ) ^ k * ρ * (N.choose 2 : ℝ) * t ^ 2 * (1 - t / 2) ^ (N - 2) +
      ρ ^ 2 * (N.choose 3 : ℝ) * t ^ 3 * (ρ * t + (1 - t / 2)) ^ (N - 3) := by
    have h12 : (0 : ℝ) ≤ 1 - t / 2 := by linarith
    have hsplit : ∀ y ∈ range (N + 1), G y ≤
        (if y = 2 then (3 / 4 : ℝ) ^ k * ρ * (N.choose 2 : ℝ) * t ^ 2 * (1 - t / 2) ^ (N - 2)
          else 0) +
        (if 3 ≤ y then ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y)
          else 0) := by
      intro y _
      simp only [hGdef]
      rcases Nat.lt_or_ge y 3 with hy | hy
      · interval_cases y
        · simp
        · simp
        · norm_num
          first | done | exact le_of_eq (by ring)
      · have hy2 : 2 ≤ y := by omega
        have hne2 : y ≠ 2 := by omega
        simp only [hy2, hy, hne2, ↓reduceIte, zero_add]
        have hk1 : (1 - (1 / 2 : ℝ) ^ y) ^ k ≤ 1 := by
          have := s071_half_pow_le_one y
          have h0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
          exact pow_le_one₀ h0 (by linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y)])
        have hpos : 0 ≤ ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y) := by
          positivity
        calc ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k * (N.choose y : ℝ) * t ^ y *
              (1 - t / 2) ^ (N - y)
            = (1 - (1 / 2 : ℝ) ^ y) ^ k * (ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y *
                (1 - t / 2) ^ (N - y)) := by ring
          _ ≤ 1 * (ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y)) :=
              mul_le_mul_of_nonneg_right hk1 hpos
          _ = _ := one_mul _
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib]
    have hA : ∀ (j : ℕ) (X : ℝ), 0 ≤ X →
        ∑ y ∈ range (N + 1), (if y = j then X else 0) ≤ X := by
      intro j X hX
      rw [Finset.sum_ite_eq' (range (N + 1)) j]
      split_ifs
      · exact le_rfl
      · exact hX
    exact add_le_add (hA 2 _ (by positivity)) (s071_tail3 N hρ0 ht0 h12)
  have hCk : (0 : ℝ) ≤ n.choose k := Nat.cast_nonneg _
  calc (n.choose k : ℝ) * ∑ z ∈ range (N + 1), (N.choose z : ℝ) *
        ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 k z y
      ≤ (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * ∑ y ∈ range (N + 1), G y) :=
        mul_le_mul_of_nonneg_left hstep hCk
    _ ≤ (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) *
          ((3 / 4 : ℝ) ^ k * ρ * (N.choose 2 : ℝ) * t ^ 2 * (1 - t / 2) ^ (N - 2) +
          ρ ^ 2 * (N.choose 3 : ℝ) * t ^ 3 * (ρ * t + (1 - t / 2)) ^ (N - 3))) := by
        gcongr
    _ = s071T2 n m0 k + s071T3 n m0 k := by
        unfold s071T2 s071T3
        have e2 : n - k - 2 = N - 2 := rfl
        have e3 : n - k - 3 = N - 3 := rfl
        rw [e2, e3]
        ring

/-- **The triple sum with `|Y| ≥ 2` is at most `∑_{1 ≤ k ≤ n} (T₂ + T₃)`.** -/
theorem s146_triple2_le (n m0 : ℕ) :
    s146Triple2 n m0 ≤ ∑ k ∈ range (n + 1),
      (if 1 ≤ k then s071T2 n m0 k + s071T3 n m0 k else 0) := by
  unfold s146Triple2
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with hk
  · exact s146_inner_le n m0 k
  · have hk0 : k = 0 := by omega
    subst hk0
    refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_)))
    unfold s146g s071g
    simp

/-! ## The union bound over triples with `|Y| ≥ 2` -/

variable {n : ℕ}

lemma s146_pr_ev3 (P : Prop) (m0 : ℕ) (S Z Y : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x => s071Ev3 P m0 S Z Y x ∧ 2 ≤ Y.card) ≤
      if Z ⊆ Sᶜ ∧ Y ⊆ Z then s146g n m0 S.card Z.card Y.card else 0 := by
  classical
  by_cases hY : 2 ≤ Y.card
  · refine (pr_mono (by norm_num) (by norm_num) fun x h => h.1).trans ?_
    refine (s071_pr_ev3 P m0 S Z Y).trans (le_of_eq ?_)
    unfold s146g; simp [hY]
  · refine le_of_eq_of_le (s071_pr_false fun x h => hY h.2) ?_
    split_ifs
    · exact s146g_nonneg _ _ _ _ _
    · exact le_rfl

lemma s146_sum_triples (m0 : ℕ) (P : Prop) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
      (univ : Finset (Fin n)).powerset,
        pr (1 / 2 : ℝ) (fun x => s071Ev3 P m0 T.1 T.2.1 T.2.2 x ∧ 2 ≤ T.2.2.card) ≤
      s146Triple2 n m0 := by
  classical
  refine (Finset.sum_le_sum fun T _ => s146_pr_ev3 P m0 T.1 T.2.1 T.2.2).trans (le_of_eq ?_)
  rw [Finset.sum_product]
  have hinner : ∀ S : Finset (Fin n),
      ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset,
        (if T.1 ⊆ Sᶜ ∧ T.2 ⊆ T.1 then s146g n m0 S.card T.1.card T.2.card else 0) =
      ∑ z ∈ range (n - S.card + 1), ((n - S.card).choose z : ℝ) *
        ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 S.card z y := by
    intro S
    rw [Finset.sum_product]
    have hZ : ∀ Z : Finset (Fin n), ∑ Y ∈ (univ : Finset (Fin n)).powerset,
        (if Z ⊆ Sᶜ ∧ Y ⊆ Z then s146g n m0 S.card Z.card Y.card else 0) =
        if Z ⊆ Sᶜ then ∑ y ∈ range (Z.card + 1), (Z.card.choose y : ℝ) *
          s146g n m0 S.card Z.card y else 0 := by
      intro Z
      split_ifs with hZS
      · have e1 : ∑ Y ∈ (univ : Finset (Fin n)).powerset,
            (if Z ⊆ Sᶜ ∧ Y ⊆ Z then s146g n m0 S.card Z.card Y.card else 0) =
            ∑ Y ∈ Z.powerset, s146g n m0 S.card Z.card Y.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext Y; simp [hZS]
        rw [e1, Finset.sum_powerset_apply_card (fun y => s146g n m0 S.card Z.card y)]
        simp [nsmul_eq_mul]
      · exact Finset.sum_eq_zero fun Y _ => by simp [hZS]
    rw [Finset.sum_congr rfl fun Z _ => hZ Z, ← Finset.sum_filter]
    have e2 : (univ : Finset (Fin n)).powerset.filter (fun Z => Z ⊆ Sᶜ) = Sᶜ.powerset := by
      ext Z; simp
    rw [e2, Finset.sum_powerset_apply_card
      (fun z => ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 S.card z y)]
    rw [card_compl, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S _ => hinner S]
  rw [Finset.sum_powerset_apply_card (fun k => ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
      ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s146g n m0 k z y) (x := (univ : Finset (Fin n)))]
  rw [card_univ, Fintype.card_fin]
  unfold s146Triple2
  simp [nsmul_eq_mul]

end Modal.Random
