import Maths.Statements.S055

/-!
# S172, probability tools (monograph Theorem 10.21, `thm:almost-no-axiom-frames`)

Generic tools for the proof of Theorem 172(a), on any finite set of coordinates `ι` with the
probability `pr p` of `Maths/Random/Indep.lean`.

* `s172_pr_sub`: `Pr(A ∧ ¬B) = Pr(A) - Pr(B)` when `B ⊆ A`.
* `s172_low` (lower tail, the book's Chernoff step, as an exponential moment): for events
  `B_w ⊆ A_w` (`w ∈ W₀`) on pairwise disjoint sets of coordinates,
  `Pr(∀ w, A_w ∧ #{w : B_w} < m) ≤ 2^m ∏_w (Pr A_w - Pr B_w / 2)`.
* `s172_high` (upper tail): for events `A_w, B_w` on pairwise disjoint sets of coordinates,
  `Pr(∀ w, A_w ∧ #{w : B_w} ≥ m) ≤ ∑_{|S| = m} ∏_{w ∈ S} Pr B_w ∏_{w ∉ S} Pr A_w`.
* `s172_sm` (the second-moment reduction): for candidates `S ∈ 𝒮` with pre-events `P S` and
  events `Q S`, if `Pr(P S ∧ ¬Q S) ≤ η Pr(P S)` with `η < 1`, then
  `Pr(no S with P S ∧ Q S) ≤ ∑∑ Pr(P S ∧ P S') / ((1-η)² (∑ Pr P S)²) - 1`.
  (The proof of `s055_second_moment`, for any coordinates and any events.)

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.Random

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

lemma s172_pr_sub {A B : (ι → Bool) → Prop} (h : ∀ x, B x → A x) :
    pr p (fun x => A x ∧ ¬ B x) = pr p A - pr p B := by
  classical
  unfold pr
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hB : B x
  · simp [hB, h x hB]
  · by_cases hA : A x <;> simp [hA, hB]

lemma s172_prod_ite {κ : Type*} [DecidableEq κ] {W0 S : Finset κ} (hS : S ⊆ W0) (f g : κ → ℝ) :
    ∏ w ∈ W0, (if w ∈ S then f w else g w) = (∏ w ∈ S, f w) * ∏ w ∈ W0 \ S, g w := by
  rw [prod_ite]
  congr 1
  · congr 1; ext w; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  · congr 1; ext w; simp [mem_sdiff]

variable {κ : Type*} [DecidableEq κ]

/-- **Lower tail.** -/
theorem s172_low (hp : 0 ≤ p) (hp1 : p ≤ 1) (W0 : Finset κ) (K : κ → Set ι)
    (hK : ∀ w ∈ W0, ∀ w' ∈ W0, w ≠ w' → Disjoint (K w) (K w'))
    (A B : κ → (ι → Bool) → Prop) [∀ w x, Decidable (B w x)] (hA : ∀ w ∈ W0, DependsOn (A w) (K w))
    (hB : ∀ w ∈ W0, DependsOn (B w) (K w)) (hBA : ∀ w ∈ W0, ∀ x, B w x → A w x) (m : ℕ) :
    pr p (fun x => (∀ w ∈ W0, A w x) ∧ (W0.filter fun w => B w x).card < m) ≤
      2 ^ m * ∏ w ∈ W0, (pr p (A w) - pr p (B w) / 2) := by
  classical
  set 𝒮 := W0.powerset.filter fun S => S.card < m
  have hsub : ∀ x, ((∀ w ∈ W0, A w x) ∧ (W0.filter fun w => B w x).card < m) →
      ∃ S ∈ 𝒮, ∀ w ∈ W0, A w x ∧ (B w x ↔ w ∈ S) := by
    rintro x ⟨hAx, hc⟩
    refine ⟨W0.filter fun w => B w x, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hc⟩,
      fun w hw => ⟨hAx w hw, ?_⟩⟩
    simp [hw]
  have hterm : ∀ S ∈ 𝒮, pr p (fun x => ∀ w ∈ W0, A w x ∧ (B w x ↔ w ∈ S)) =
      (∏ w ∈ S, pr p (B w)) * ∏ w ∈ W0 \ S, (pr p (A w) - pr p (B w)) := by
    intro S hS
    have hSW : S ⊆ W0 := mem_powerset.1 (mem_filter.1 hS).1
    rw [pr_forall_finset W0 (fun w x => A w x ∧ (B w x ↔ w ∈ S)) K
      (fun w hw => fun x y hxy => and_congr (hA w hw x y hxy) (iff_congr (hB w hw x y hxy)
        Iff.rfl)) hK]
    rw [← s172_prod_ite hSW]
    refine prod_congr rfl fun w hw => ?_
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte, iff_true]
      exact pr_congr fun x => ⟨fun h => h.2, fun h => ⟨hBA w hw x h, h⟩⟩
    · simp only [hwS, ↓reduceIte, iff_false]
      exact s172_pr_sub (hBA w hw)
  have hb0 : ∀ w ∈ W0, 0 ≤ pr p (B w) := fun w _ => pr_nonneg hp hp1 _
  have hab : ∀ w ∈ W0, pr p (B w) ≤ pr p (A w) := fun w hw => pr_mono hp hp1 (hBA w hw)
  calc _ ≤ pr p (fun x => ∃ S ∈ 𝒮, ∀ w ∈ W0, A w x ∧ (B w x ↔ w ∈ S)) := pr_mono hp hp1 hsub
    _ ≤ ∑ S ∈ 𝒮, pr p (fun x => ∀ w ∈ W0, A w x ∧ (B w x ↔ w ∈ S)) := pr_exists_le hp hp1 _ _
    _ = ∑ S ∈ 𝒮, (∏ w ∈ S, pr p (B w)) * ∏ w ∈ W0 \ S, (pr p (A w) - pr p (B w)) :=
        sum_congr rfl hterm
    _ ≤ ∑ S ∈ W0.powerset, 2 ^ m *
          ((∏ w ∈ S, pr p (B w) / 2) * ∏ w ∈ W0 \ S, (pr p (A w) - pr p (B w))) := by
        rw [sum_filter]
        refine sum_le_sum fun S hS => ?_
        have hSW : S ⊆ W0 := mem_powerset.1 hS
        have hP : 0 ≤ (∏ w ∈ S, pr p (B w)) * ∏ w ∈ W0 \ S, (pr p (A w) - pr p (B w)) :=
          mul_nonneg (prod_nonneg fun w hw => hb0 w (hSW hw))
            (prod_nonneg fun w hw => sub_nonneg.2 (hab w (mem_sdiff.1 hw).1))
        split_ifs with hm
        · rw [prod_div_distrib, prod_const]
          have h2 : (1 : ℝ) ≤ 2 ^ m / 2 ^ S.card := by
            rw [le_div_iff₀ (by positivity), one_mul]
            exact pow_le_pow_right₀ (by norm_num) hm.le
          calc (∏ w ∈ S, pr p (B w)) * ∏ w ∈ W0 \ S, (pr p (A w) - pr p (B w))
              ≤ (2 ^ m / 2 ^ S.card) * ((∏ w ∈ S, pr p (B w)) *
                  ∏ w ∈ W0 \ S, (pr p (A w) - pr p (B w))) := le_mul_of_one_le_left hP h2
            _ = _ := by field_simp
        · exact mul_nonneg (by positivity) (mul_nonneg (prod_nonneg fun w hw =>
            div_nonneg (hb0 w (hSW hw)) (by norm_num))
            (prod_nonneg fun w hw => sub_nonneg.2 (hab w (mem_sdiff.1 hw).1)))
    _ = 2 ^ m * ∏ w ∈ W0, (pr p (A w) - pr p (B w) / 2) := by
        have hpr : ∏ w ∈ W0, (pr p (A w) - pr p (B w) / 2) =
            ∏ w ∈ W0, (pr p (B w) / 2 + (pr p (A w) - pr p (B w))) :=
          prod_congr rfl fun w _ => by ring
        rw [hpr, prod_add, mul_sum]

/-- **Upper tail.** -/
theorem s172_high (hp : 0 ≤ p) (hp1 : p ≤ 1) (W0 : Finset κ) (K : κ → Set ι)
    (hK : ∀ w ∈ W0, ∀ w' ∈ W0, w ≠ w' → Disjoint (K w) (K w'))
    (A B : κ → (ι → Bool) → Prop) [∀ w x, Decidable (B w x)] (hA : ∀ w ∈ W0, DependsOn (A w) (K w))
    (hB : ∀ w ∈ W0, DependsOn (B w) (K w)) (m : ℕ) :
    pr p (fun x => (∀ w ∈ W0, A w x) ∧ m ≤ (W0.filter fun w => B w x).card) ≤
      ∑ S ∈ W0.powersetCard m, (∏ w ∈ S, pr p (B w)) * ∏ w ∈ W0 \ S, pr p (A w) := by
  classical
  have hsub : ∀ x, ((∀ w ∈ W0, A w x) ∧ m ≤ (W0.filter fun w => B w x).card) →
      ∃ S ∈ W0.powersetCard m, ∀ w ∈ W0, (if w ∈ S then B w x else A w x) := by
    rintro x ⟨hAx, hc⟩
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hc
    refine ⟨S, mem_powersetCard.2 ⟨hS.trans (filter_subset _ _), hSc⟩, fun w hw => ?_⟩
    split_ifs with hwS
    · exact (mem_filter.1 (hS hwS)).2
    · exact hAx w hw
  calc _ ≤ pr p (fun x => ∃ S ∈ W0.powersetCard m, ∀ w ∈ W0,
          (if w ∈ S then B w x else A w x)) := pr_mono hp hp1 hsub
    _ ≤ ∑ S ∈ W0.powersetCard m, pr p (fun x => ∀ w ∈ W0,
          (if w ∈ S then B w x else A w x)) := pr_exists_le hp hp1 _ _
    _ = ∑ S ∈ W0.powersetCard m, (∏ w ∈ S, pr p (B w)) * ∏ w ∈ W0 \ S, pr p (A w) := by
        refine sum_congr rfl fun S hS => ?_
        have hSW : S ⊆ W0 := (mem_powersetCard.1 hS).1
        rw [pr_forall_finset W0 (fun w x => if w ∈ S then B w x else A w x) K
          (fun w hw => fun x y hxy => by
            by_cases hwS : w ∈ S
            · simp only [hwS, ↓reduceIte]; exact hB w hw x y hxy
            · simp only [hwS, ↓reduceIte]; exact hA w hw x y hxy) hK]
        rw [← s172_prod_ite hSW]
        refine prod_congr rfl fun w _ => ?_
        by_cases hwS : w ∈ S <;> simp [hwS]

/-! ## The second-moment reduction -/

omit [DecidableEq ι] in
lemma s172_ex_sum [DecidableEq ι] {α : Type*} (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    ex p (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, ex p (f j) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma s172_ex_ind (A : (ι → Bool) → Prop) [DecidablePred A] :
    ex p (fun x => if A x then (1 : ℝ) else 0) = pr p A := by
  rw [ex, pr_eq_sum_ind]

/-- **The second-moment reduction.** -/
theorem s172_sm (hp : 0 ≤ p) (hp1 : p ≤ 1) {α : Type*} (𝒮 : Finset α)
    (P Q : α → (ι → Bool) → Prop) {η : ℝ} (hη : η < 1)
    (hbad : ∀ S ∈ 𝒮, pr p (fun x => P S x ∧ ¬ Q S x) ≤ η * pr p (P S))
    (hpos : 0 < ∑ S ∈ 𝒮, pr p (P S)) :
    pr p (fun x => ¬ ∃ S ∈ 𝒮, P S x ∧ Q S x) ≤
      (∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => P S x ∧ P S' x)) /
        ((1 - η) ^ 2 * (∑ S ∈ 𝒮, pr p (P S)) ^ 2) - 1 := by
  classical
  set EY := ∑ S ∈ 𝒮, pr p (P S) with hEY
  let W : (ι → Bool) → ℝ := fun x => ∑ S ∈ 𝒮, if (P S x ∧ Q S x) then (1 : ℝ) else 0
  let Y : (ι → Bool) → ℝ := fun x => ∑ S ∈ 𝒮, if P S x then (1 : ℝ) else 0
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
  have hWY : ∀ x, W x ≤ Y x := fun x => Finset.sum_le_sum fun S _ => by
    by_cases h1 : P S x <;> by_cases h2 : Q S x <;> simp [h1, h2]
  have hEW : ex p W = ∑ S ∈ 𝒮, pr p (fun x => P S x ∧ Q S x) := by
    simp only [W]; rw [s172_ex_sum]
    exact Finset.sum_congr rfl fun S _ => s172_ex_ind _
  have hEW' : (1 - η) * EY ≤ ex p W := by
    rw [hEW, hEY, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have h1 : pr p (fun x => P S x ∧ ¬ Q S x) = pr p (P S) - pr p (fun x => P S x ∧ Q S x) := by
      have := s172_pr_sub (p := p) (A := P S) (B := fun x => P S x ∧ Q S x) fun x h => h.1
      rw [← this]
      exact pr_congr fun x => by tauto
    have := hbad S hS
    linarith
  have hEY2 : ex p (fun x => Y x ^ 2) =
      ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => P S x ∧ P S' x) := by
    have : ∀ x, Y x ^ 2 = ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, if (P S x ∧ P S' x) then (1 : ℝ) else 0 := by
      intro x
      simp only [Y, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
      by_cases h1 : P S x <;> by_cases h2 : P S' x <;> simp [h1, h2]
    simp only [this]
    rw [s172_ex_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [s172_ex_sum]
    exact Finset.sum_congr rfl fun S' _ => s172_ex_ind _
  have hW2 : ex p (fun x => W x ^ 2) ≤ ex p (fun x => Y x ^ 2) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hW0 x) (hWY x) 2)
      (wt_nonneg hp hp1 x)
  have h1η : 0 < 1 - η := by linarith
  have hEWpos : 0 < ex p W := lt_of_lt_of_le (mul_pos h1η hpos) hEW'
  have hmain := pr_eq_zero_le hp hp1 W hEWpos
  have hsub : pr p (fun x => ¬ ∃ S ∈ 𝒮, P S x ∧ Q S x) ≤ pr p (fun x => W x = 0) := by
    refine pr_mono hp hp1 fun x hx => ?_
    refine le_antisymm ?_ (hW0 x)
    refine Finset.sum_nonpos fun S hS => ?_
    split_ifs with h
    · exact absurd ⟨S, hS, h⟩ hx
    · exact le_refl 0
  refine hsub.trans (hmain.trans ?_)
  rw [← hEY2]
  have hden : ((1 - η) * EY) ^ 2 ≤ ex p W ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEW' 2
  have hnum0 : 0 ≤ ex p (fun x => W x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have : ex p (fun x => W x ^ 2) / ex p W ^ 2 ≤
      ex p (fun x => Y x ^ 2) / ((1 - η) ^ 2 * EY ^ 2) := by
    rw [← mul_pow]
    exact div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
  linarith

end Modal.Random
