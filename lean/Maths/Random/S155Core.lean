import Maths.Random.S131Lim
import Maths.Random.S154Main

/-!
# S155, part 1: the configurations of Theorem 155 and the two copied lemmas

Configurations `ω = (Q, R, T, D)` (indices `0, 1, 2, 3`) of sizes `(k, c, b, m)`, the book's
event `G_κ` (`s131G false true ω`: no arrow `R → Q`, `Q → R`, `T → Q`, `T → D`; every point
outside `R ∪ T` hits `Q`, every point outside `Q` hits `R`, every point hits `T`, every point
outside the configuration receives an arrow from `T`), and the event of stage 2 (`s155Q`: Lemma
154 for the region `D`, the set `T`, and the outside `O`). `s155Good = G_κ ∧ Q`.

* `s155_good_S1`: a good configuration satisfies stage 1 of Theorem 131 (every point of
  `Q ∪ R ∪ D` sends an arrow into `D`), so `s131_close_pr` applies to the close pairs.
* `s155_sum_RQ`: `s079_sum_RQ` with `|U| ≤ 6M` in place of `|D| ≤ M` (the only use of that
  hypothesis); `s155_lemma80_sets`: `s079_lemma80_sets` with `s 3` unbounded (no cell of `D` is
  bounded in the proof, as the book says: Lemma 80 of type B for a fourth set of any size);
  `s155_far_Lam`: `40 Λ ≤ 39 M σ` when `|U| ≤ 5M`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The event of stage 2: Lemma 154 for the region `D = ω 3`. -/
def s155Q (v xs : ℕ) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s154Ev (ω 3) (ω 2) (univ \ s062U ω) v xs x

/-- The good event. -/
def s155Good (v xs : ℕ) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s131G false true ω x ∧ s155Q v xs ω x

/-- The data. -/
def s155D (n k c b m v xs : ℕ) : S062Data n 4 4 where
  s := ![k, c, b, m]
  a0 := 1
  rq := s131rq
  A := s131A false true
  Good := s155Good v xs

lemma s155_valid (n k c b m v xs : ℕ) : S079Valid (s155D n k c b m v xs) where
  rq_inj := s131_rq_inj
  A_sub := s131_A_sub false true
  good_A := fun _ _ _ hG i hi => hG.1.1 i hi
  good_E := fun _ _ _ hG _ hv => s131_good_E hG.1 hv

/-- A good configuration satisfies stage 1 of Theorem 131. -/
lemma s155_good_S1 {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {v xs : ℕ} {x : Fin n × Fin n → Bool} (hG : s155Good v xs ω x) :
    s131Good false true ω x := by
  refine ⟨hG.1, fun u hu => ?_⟩
  obtain ⟨V, hV, hA, -, -⟩ := hG.2
  have hu2 : u ∉ ω 2 := by
    rcases s131_mem_src.1 hu with h | h | ⟨h, -⟩ | ⟨-, h⟩
    · exact fun h2 => s079_d hω (by decide : (0 : Fin 4) ≠ 2) h h2
    · exact fun h2 => s079_d hω (by decide : (1 : Fin 4) ≠ 2) h h2
    · exact absurd h (by decide)
    · exact fun h2 => s079_d hω (by decide : (3 : Fin 4) ≠ 2) h h2
  obtain ⟨w, hw, hx⟩ := hA u hu2
  exact ⟨w, (mem_powersetCard.1 hV).1 hw, hx⟩

section Sums

variable {a : Bool} {k c b j : ℕ} {ω : Fin 4 → Finset (Fin n)}

theorem s155_sum_RQ (hω : ω ∈ s062Cfg n ![k, c, b, j]) {xi yi : Fin 4}
    (hxy : (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1)) {M : ℕ} (hM1 : 1 ≤ M) (hkc : k + 1 = c)
    (hcM : c ≤ M) (hbM : b ≤ M) (hUM : k + c + b + j ≤ 6 * M)
    (hWf : (M : ℝ) * (b * (1 / 2 : ℝ) ^ k + n * (1 / 4 : ℝ) ^ k) ≤ 1 / 2)
    (hWg : (M : ℝ) * (6 * M * (8 ^ (M / 4) * (1 / 2 : ℝ) ^ c) +
      n * (4 ^ (M / 4) * (1 / 4 : ℝ) ^ c)) ≤ 1 / 2) :
    ∑ RQ ∈ s079PX ω xi c k M, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card ≤ 4 * M := by
  classical
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hX : (ω xi).card ≤ c ∧ (ω yi).card ≤ k + 1 := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  set F : Finset (Fin n) → ℝ := fun R' => ∏ z ∈ R' \ ω xi, s079f (ω 2) k z
  set G : Finset (Fin n) → ℝ := fun Q' => ∏ y ∈ Q' \ ω yi, s079g (s062U ω) c (M / 4) y
  set PR := (powersetCard c (univ : Finset (Fin n))).filter
    (fun R' => 0 ≤ (R' \ ω xi).card ∧ (R' \ ω xi).card ≤ M / 4)
  set PQ := (powersetCard k (univ : Finset (Fin n))).filter
    (fun Q' => 0 ≤ (Q' \ ω yi).card ∧ (Q' \ ω yi).card ≤ k)
  have hF0 : ∀ R', 0 ≤ F R' := fun R' => Finset.prod_nonneg fun z _ => s079f_nonneg _ _ _
  have hG0 : ∀ Q', 0 ≤ G Q' := fun Q' => Finset.prod_nonneg fun z _ => s079g_nonneg _ _ _ _
  -- one pair
  have hone : ∀ RQ ∈ s079PX ω xi c k M,
      (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card ≤ F RQ.1 * G RQ.2 := by
    rintro ⟨R', Q'⟩ h
    simp only [s079PX, mem_filter, mem_product, mem_powersetCard] at h
    obtain ⟨⟨⟨-, hR'⟩, ⟨-, hQ'⟩⟩, hRQ, hnear⟩ := h
    have hm : (R' \ ω xi).card ≤ M / 4 := by
      have := card_inter_add_card_sdiff R' (ω xi)
      rw [inter_comm] at hnear
      omega
    exact s079_KA_le hω hxy hRQ hR' hQ' hm
  -- the sums
  have hsub : s079PX ω xi c k M ⊆ PR ×ˢ PQ := by
    rintro ⟨R', Q'⟩ h
    simp only [s079PX, mem_filter, mem_product, mem_powersetCard] at h
    obtain ⟨⟨⟨-, hR'⟩, ⟨-, hQ'⟩⟩, hRQ, hnear⟩ := h
    simp only [PR, PQ, mem_product, mem_filter, mem_powersetCard, subset_univ, true_and,
      Nat.zero_le]
    refine ⟨⟨hR', ?_⟩, ⟨hQ', ?_⟩⟩
    · have := card_inter_add_card_sdiff R' (ω xi)
      rw [inter_comm] at hnear
      omega
    · rw [← hQ']; exact card_le_card sdiff_subset
  have hFs : ∑ R' ∈ PR, F R' ≤ 2 := by
    have h1 := s093_sum_sets_le (ω xi) c 0 0 (M / 4) M (s079f (ω 2) k)
      (fun z => s079f_nonneg _ _ _) (by omega) (by omega) hM1
    have hW := s079_sum_f_le (ω xi) (ω 2) k
    rw [c2] at hW
    have hW0 : 0 ≤ ∑ z ∈ univ \ ω xi, s079f (ω 2) k z :=
      Finset.sum_nonneg fun z _ => s079f_nonneg _ _ _
    have hMW : (M : ℝ) * ∑ z ∈ univ \ ω xi, s079f (ω 2) k z ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hW (by positivity)).trans hWf
    have h2 := s093_geom_le (by positivity) hW0 hMW 0 (M / 4) 0
    simp only [add_zero, pow_zero, mul_one] at h1 h2
    exact h1.trans h2
  have hGs : ∑ Q' ∈ PQ, G Q' ≤ 2 * M := by
    have h1 := s093_sum_sets_le (ω yi) k 1 0 k M (s079g (s062U ω) c (M / 4))
      (fun z => s079g_nonneg _ _ _ _) hX.2 (by omega) hM1
    have hW := s079_sum_g_le (ω yi) (s062U ω) c (M / 4)
    have hU : ((s062U ω).card : ℝ) ≤ 6 * M := by
      rw [s062_card_U hω, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have : k + c + b + j ≤ 6 * M := by omega
      exact_mod_cast this
    have hW' : ∑ y ∈ univ \ ω yi, s079g (s062U ω) c (M / 4) y ≤
        6 * M * (8 ^ (M / 4) * (1 / 2 : ℝ) ^ c) + n * (4 ^ (M / 4) * (1 / 4 : ℝ) ^ c) :=
      hW.trans (add_le_add (mul_le_mul_of_nonneg_right hU (by positivity)) le_rfl)
    have hW0 : 0 ≤ ∑ y ∈ univ \ ω yi, s079g (s062U ω) c (M / 4) y :=
      Finset.sum_nonneg fun z _ => s079g_nonneg _ _ _ _
    have hMW : (M : ℝ) * ∑ y ∈ univ \ ω yi, s079g (s062U ω) c (M / 4) y ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hW' (by positivity)).trans hWg
    have h2 := s093_geom_le (by positivity) hW0 hMW 0 k 1
    simp only [pow_zero, mul_one, pow_one] at h1 h2
    exact h1.trans h2
  calc ∑ RQ ∈ s079PX ω xi c k M, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card
      ≤ ∑ RQ ∈ s079PX ω xi c k M, F RQ.1 * G RQ.2 := Finset.sum_le_sum hone
    _ ≤ ∑ RQ ∈ PR ×ˢ PQ, F RQ.1 * G RQ.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun RQ _ _ => mul_nonneg (hF0 _) (hG0 _)
    _ = (∑ R' ∈ PR, F R') * ∑ Q' ∈ PQ, G Q' := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ 2 * (2 * M) := mul_le_mul hFs hGs (Finset.sum_nonneg fun Q' _ => hG0 Q') (by norm_num)
    _ = 4 * M := by ring
end Sums

theorem s155_lemma80_sets (a : Bool) {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {M : ℕ} (hM : ∀ i, i ≠ 3 → s i ≤ M)
    (hf1 : 4 * (ω 1 ∩ ω' 1).card ≤ 3 * M) (hf2 : 4 * (ω 0 ∩ ω' 1).card ≤ 3 * M) :
    4 * ((s079A a ω ∩ s079A a ω').card : ℝ) ≤ 3 * M * (s062U ω ∩ s062U ω').card ∨
      8 * ((s079A a ω ∩ s079A a ω').card : ℝ) + (M : ℝ) ^ 2 ≤
        8 * M * (s062U ω ∩ s062U ω').card := by
  have hΛ := s079_card_AA_cells a ω ω'
  have hU := s062_card_UU_cells hω hω'
  have hcs : ∀ i, (ω i).card = s i := (s062_mem_cfg.1 hω).1
  have hcs' : ∀ i, (ω' i).card = s i := (s062_mem_cfg.1 hω').1
  have hc : ∀ i j, i ≠ 3 → (s062cell ω ω' i j : ℝ) ≤ M := fun i j hi => by
    have : s062cell ω ω' i j ≤ M := (card_le_card inter_subset_left).trans ((hcs i).le.trans
      (hM i hi))
    exact_mod_cast this
  have hcη : (s062cell ω ω' 1 2 : ℝ) + s062cell ω ω' 2 2 ≤ M := by
    have := (s079_cell_add_le hω (by decide : (1 : Fin 4) ≠ 2) 2 (ω' := ω')).trans
      ((hcs' 2).le.trans (hM 2 (by decide)))
    exact_mod_cast this
  have heη : (s062cell ω ω' 2 1 : ℝ) + s062cell ω ω' 2 2 ≤ M := by
    have := (s079_cell_add_le' hω' 2 (by decide : (1 : Fin 4) ≠ 2) (ω := ω)).trans
      ((hcs 2).le.trans (hM 2 (by decide)))
    exact_mod_cast this
  have hUe : ((s062U ω ∩ s062U ω').card : ℝ) = s062cell ω ω' 1 1 + s062cell ω ω' 0 0 +
      s062cell ω ω' 1 0 + s062cell ω ω' 0 1 + s062cell ω ω' 1 2 + s062cell ω ω' 0 2 +
      s062cell ω ω' 2 1 + s062cell ω ω' 2 0 + s062cell ω ω' 2 2 + s062cell ω ω' 3 3 +
      s062cell ω ω' 1 3 + s062cell ω ω' 0 3 + s062cell ω ω' 2 3 + s062cell ω ω' 3 1 +
      s062cell ω ω' 3 0 + s062cell ω ω' 3 2 := by
    rw [hU]; push_cast; simp only [Fin.sum_univ_four]; ring
  have l80 := s079_lemma80 a (M := (M : ℝ)) (α := s062cell ω ω' 1 1) (ξ := s062cell ω ω' 0 0)
    (a₁ := s062cell ω ω' 1 0) (b₁ := s062cell ω ω' 0 1) (c := s062cell ω ω' 1 2)
    (d := s062cell ω ω' 0 2) (e := s062cell ω ω' 2 1) (f := s062cell ω ω' 2 0)
    (η := s062cell ω ω' 2 2) (ζ := s062cell ω ω' 3 3) (xRV := s062cell ω ω' 1 3)
    (xQV := s062cell ω ω' 0 3) (xTV := s062cell ω ω' 2 3) (xVR := s062cell ω ω' 3 1)
    (xVQ := s062cell ω ω' 3 0) (xVT := s062cell ω ω' 3 2) (by positivity) (by positivity)
    (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (hc 0 0 (by decide)) (hc 1 0 (by decide))
    (hc 0 2 (by decide)) (hc 2 0 (by decide)) (hc 1 2 (by decide)) (hc 2 1 (by decide))
    (hc 2 2 (by decide)) hcη heη (by exact_mod_cast hf1) (by exact_mod_cast hf2)
  rw [← hUe] at l80
  rcases l80 with h | h
  · left; linarith
  · right; linarith

/-- **The far pairs**: `40 |A ∩ A'| ≤ 39 M |U ∩ U'|` when `|U| ≤ 5M`. -/
theorem s155_far_Lam {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {M : ℕ} (hM : ∀ i, i ≠ 3 → s i ≤ M)
    (hU5 : ∑ i, s i ≤ 5 * M)
    (hf1 : 4 * (ω 1 ∩ ω' 1).card ≤ 3 * M) (hf2 : 4 * (ω 0 ∩ ω' 1).card ≤ 3 * M) :
    40 * ((s079A false ω ∩ s079A false ω').card : ℝ) ≤ 39 * M * (s062U ω ∩ s062U ω').card := by
  have l80 := s155_lemma80_sets false hω hω' hM hf1 hf2
  have hU : ((s062U ω ∩ s062U ω').card : ℝ) ≤ 5 * M := by
    have h1 : (s062U ω ∩ s062U ω').card ≤ (s062U ω').card := card_le_card inter_subset_right
    rw [s062_card_U hω'] at h1
    exact_mod_cast h1.trans hU5
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hσ0 : (0 : ℝ) ≤ (s062U ω ∩ s062U ω').card := by positivity
  rcases l80 with h | h
  · have := mul_nonneg hM0 hσ0
    linarith
  · have : (M : ℝ) * (s062U ω ∩ s062U ω').card ≤ 5 * M ^ 2 := by
      rw [sq, mul_comm 5, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hM0
    linarith

end Modal.Random
