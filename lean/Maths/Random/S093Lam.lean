import Maths.Random.S093Pair

/-!
# S93, part 4: the arrows prescribed by both configurations (Lemmas A and 80)

* `s093_sum_inter_le`: `∑_u |C_u ∩ C'_u| ≤ Λ + 2 |S ∩ S'|`, `Λ = ∑_u |F_u ∩ F'_u|` the number of
  arrows forbidden for both (Lemma A of Corollary 160: the anchor arrows add at most two per
  point of `S ∩ S'`).
* `s093_Lam_eq`: `Λ = ∑_{a,b} x_{ab} x_{f(a) f(b)}` over the nine cells `x_{ab} = |X_a ∩ X'_b|`
  (`X = (R, Q, T)`, `f = (Q, R, Q)`).
* `s093_lemma80`: **Lemma 80** with `V = V' = ∅`: if `4 x_{RR'} ≤ 3M`, `4 x_{QR'} ≤ 3M` and all
  cells are at most `M`, then `4Λ ≤ 3Ma` or `8Λ + M² ≤ 8Ma`, `a` the sum of the cells.
* `s093_far_pow_le`: for a far pair, `2^{∑_u |C_u ∩ C'_u|} ≤ (2^A)^σ + (2^{M+2})^σ / 2^{⌊M²/8⌋}`,
  `σ = |S ∩ S'|`, `A = ⌊(3M + 11)/4⌋`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Lemma 80 -/

/-- **Lemma 80** (with an empty fourth cluster). -/
theorem s093_lemma80 {M α ξ a₁ b₁ c d e f η : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (ha₁ : 0 ≤ a₁)
    (hb₁ : 0 ≤ b₁) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hη : 0 ≤ η)
    (hξM : ξ ≤ M) (ha₁M : a₁ ≤ M) (hα34 : 4 * α ≤ 3 * M) (hb34 : 4 * b₁ ≤ 3 * M) :
    4 * (2 * α * ξ + 2 * a₁ * b₁ + ξ * (c + e + η) + d * a₁ + f * b₁) ≤
        3 * M * (α + ξ + a₁ + b₁ + c + d + e + f + η) ∨
      8 * (2 * α * ξ + 2 * a₁ * b₁ + ξ * (c + e + η) + d * a₁ + f * b₁) + M ^ 2 ≤
        8 * M * (α + ξ + a₁ + b₁ + c + d + e + f + η) := by
  -- `M a - Λ` as a sum of non-negative terms
  have key : M * (α + ξ + a₁ + b₁ + c + d + e + f + η) -
      (2 * α * ξ + 2 * a₁ * b₁ + ξ * (c + e + η) + d * a₁ + f * b₁) =
      α * (M - ξ) + ξ * (M - α) + a₁ * (M - b₁) + b₁ * (M - a₁) + (c + e + η) * (M - ξ) +
        d * (M - a₁) + f * (M - b₁) := by ring
  have m1 : 0 ≤ M - ξ := by linarith
  have m2 : M / 4 ≤ M - α := by linarith
  have m3 : M / 4 ≤ M - b₁ := by linarith
  have m4 : 0 ≤ M - a₁ := by linarith
  have hM : 0 ≤ M := by linarith
  have t1 := mul_nonneg hα m1
  have t2 := mul_nonneg hξ (show 0 ≤ M - α by linarith)
  have t3 := mul_nonneg ha₁ (show 0 ≤ M - b₁ by linarith)
  have t4 := mul_nonneg hb₁ m4
  have t5 := mul_nonneg (show 0 ≤ c + e + η by linarith) m1
  have t6 := mul_nonneg hd m4
  have t7 := mul_nonneg hf (show 0 ≤ M - b₁ by linarith)
  by_cases case1 : ξ ≤ M / 2 ∧ a₁ ≤ M / 2 ∧ d ≤ M / 2 ∧ f ≤ M / 2 ∧ c ≤ M / 4 ∧
      e ≤ M / 4 ∧ η ≤ M / 4
  · left
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := case1
    have b1 : M / 4 ≤ M - ξ := by linarith
    have b4 : M / 4 ≤ M - a₁ := by linarith
    have s1 := mul_le_mul_of_nonneg_left b1 hα
    have s2 := mul_le_mul_of_nonneg_left m2 hξ
    have s3 := mul_le_mul_of_nonneg_left m3 ha₁
    have s4 := mul_le_mul_of_nonneg_left b4 hb₁
    have s5 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ c + e + η by linarith)
    have s6 := mul_le_mul_of_nonneg_left b4 hd
    have s7 := mul_le_mul_of_nonneg_left m3 hf
    nlinarith
  · right
    have big : M ^ 2 / 8 ≤ α * (M - ξ) + ξ * (M - α) + a₁ * (M - b₁) + b₁ * (M - a₁) +
        (c + e + η) * (M - ξ) + d * (M - a₁) + f * (M - b₁) := by
      by_cases g1 : M / 2 < ξ
      · have := mul_le_mul (le_of_lt g1) m2 (by positivity) (by linarith)
        nlinarith
      by_cases g2 : M / 2 < a₁
      · have := mul_le_mul (le_of_lt g2) m3 (by positivity) (by linarith)
        nlinarith
      by_cases g3 : M / 2 < f
      · have := mul_le_mul (le_of_lt g3) m3 (by positivity) (by linarith)
        nlinarith
      by_cases g4 : M / 2 < d
      · have := mul_le_mul (le_of_lt g4) (show M / 2 ≤ M - a₁ by linarith) (by positivity)
          (by linarith)
        nlinarith
      have g5 : M / 4 < c + e + η := by
        push Not at g1 g2 g3 g4
        by_contra hcon
        push Not at hcon
        exact case1 ⟨g1, g2, g4, g3, by linarith, by linarith, by linarith⟩
      have := mul_le_mul (le_of_lt g5) (show M / 2 ≤ M - ξ by push Not at g1; linarith)
        (by positivity) (by linarith)
      nlinarith
    nlinarith

/-! ## The prescribed arrows of both configurations -/

section Both

variable {s s' : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

/-- **Lemma A**, row by row. -/
lemma s093_card_inter_row (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s') (h0 : s 0 = 1)
    (h0' : s' 0 = 1) (u : Fin n) :
    (s093C ω u ∩ s093C ω' u).card ≤ (s093F ω u ∩ s093F ω' u).card +
      2 * (if u ∈ s062U ω ∩ s062U ω' then 1 else 0) := by
  classical
  have c0 := s093_card hω 0; have c0' := s093_card hω' 0
  rw [h0] at c0; rw [h0'] at c0'
  by_cases hu : u ∈ s062U ω
  · by_cases hu' : u ∈ s062U ω'
    · have hsub : s093C ω u ∩ s093C ω' u ⊆ (s093F ω u ∩ s093F ω' u) ∪ (ω 0 ∪ ω' 0) := by
        intro a ha
        simp only [s093C, hu, hu', ite_true, mem_inter, mem_union] at ha
        simp only [mem_union, mem_inter]
        tauto
      have hin : u ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨hu, hu'⟩
      rw [ite_eq_left_iff.2 (fun h => absurd hin h)]
      calc (s093C ω u ∩ s093C ω' u).card ≤ ((s093F ω u ∩ s093F ω' u) ∪ (ω 0 ∪ ω' 0)).card :=
            card_le_card hsub
        _ ≤ (s093F ω u ∩ s093F ω' u).card + (ω 0 ∪ ω' 0).card := card_union_le _ _
        _ ≤ (s093F ω u ∩ s093F ω' u).card + ((ω 0).card + (ω' 0).card) := by
            have := card_union_le (ω 0) (ω' 0); omega
        _ = _ := by rw [c0, c0']
    · have : s093C ω' u = ∅ := s093_C_out hu'
      simp [this]
  · have : s093C ω u = ∅ := s093_C_out hu
    simp [this]

/-- **Lemma A**: `∑_u |C_u ∩ C'_u| ≤ Λ + 2 |S ∩ S'|`. -/
theorem s093_sum_inter_le (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s') (h0 : s 0 = 1)
    (h0' : s' 0 = 1) :
    ∑ u, (s093C ω u ∩ s093C ω' u).card ≤ ∑ u, (s093F ω u ∩ s093F ω' u).card +
      2 * (s062U ω ∩ s062U ω').card := by
  classical
  calc ∑ u, (s093C ω u ∩ s093C ω' u).card
      ≤ ∑ u, ((s093F ω u ∩ s093F ω' u).card +
          2 * (if u ∈ s062U ω ∩ s062U ω' then 1 else 0)) :=
        Finset.sum_le_sum fun u _ => s093_card_inter_row hω hω' h0 h0' u
    _ = _ := by
        have hf : (univ.filter fun u => u ∈ s062U ω ∩ s062U ω') = s062U ω ∩ s062U ω' := by
          ext u; simp
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, hf]
        simp

/-- The image `f` of a requirement index: `R ↦ Q`, `Q ↦ R`, `T ↦ Q`. -/
def s093f : Fin 3 → Fin 3 := ![1, 0, 1]

/-- `F_u` in terms of the requirement sets. -/
lemma s093_F_eq (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    s093F ω u = if u ∈ s093X ω 0 then s093X ω 1 else if u ∈ s093X ω 1 then s093X ω 0
      else if u ∈ s093X ω 2 then s093X ω 1 else ∅ := rfl

/-- The nine cells. -/
def s093cell (ω ω' : Fin 4 → Finset (Fin n)) (a b : Fin 3) : ℕ := (s093X ω a ∩ s093X ω' b).card

/-- `Λ` cell by cell. -/
theorem s093_Lam_eq (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s') :
    ∑ u, (s093F ω u ∩ s093F ω' u).card =
      ∑ a : Fin 3, ∑ b : Fin 3, s093cell ω ω' a b * s093cell ω ω' (s093f a) (s093f b) := by
  classical
  have hrow : ∀ u, (s093F ω u ∩ s093F ω' u).card = ∑ a : Fin 3, ∑ b : Fin 3,
      (if u ∈ s093X ω a ∩ s093X ω' b then s093cell ω ω' (s093f a) (s093f b) else 0) := by
    intro u
    have d := fun {a b : Fin 4} (h : a ≠ b) => s093_not_mem hω h (u := u)
    have d' := fun {a b : Fin 4} (h : a ≠ b) => s093_not_mem hω' h (u := u)
    rw [s093_F_eq, s093_F_eq]
    simp only [Fin.sum_univ_three, s093cell, s093f, s093X, mem_inter, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue, Matrix.cons_val]
    by_cases h1 : u ∈ ω 1
    · have h2 := d (by decide : (1 : Fin 4) ≠ 2) h1
      have h3 := d (by decide : (1 : Fin 4) ≠ 3) h1
      by_cases g1 : u ∈ ω' 1
      · have g2 := d' (by decide : (1 : Fin 4) ≠ 2) g1
        have g3 := d' (by decide : (1 : Fin 4) ≠ 3) g1
        simp [h1, h2, h3, g1, g2, g3]
      · by_cases g2 : u ∈ ω' 2
        · have g3 := d' (by decide : (2 : Fin 4) ≠ 3) g2
          simp [h1, h2, h3, g1, g2, g3]
        · by_cases g3 : u ∈ ω' 3 <;> simp [h1, h2, h3, g1, g2, g3]
    · by_cases h2 : u ∈ ω 2
      · have h3 := d (by decide : (2 : Fin 4) ≠ 3) h2
        by_cases g1 : u ∈ ω' 1
        · have g2 := d' (by decide : (1 : Fin 4) ≠ 2) g1
          have g3 := d' (by decide : (1 : Fin 4) ≠ 3) g1
          simp [h1, h2, h3, g1, g2, g3]
        · by_cases g2 : u ∈ ω' 2
          · have g3 := d' (by decide : (2 : Fin 4) ≠ 3) g2
            simp [h1, h2, h3, g1, g2, g3]
          · by_cases g3 : u ∈ ω' 3 <;> simp [h1, h2, h3, g1, g2, g3]
      · by_cases h3 : u ∈ ω 3
        · by_cases g1 : u ∈ ω' 1
          · have g2 := d' (by decide : (1 : Fin 4) ≠ 2) g1
            have g3 := d' (by decide : (1 : Fin 4) ≠ 3) g1
            simp [h1, h2, h3, g1, g2, g3]
          · by_cases g2 : u ∈ ω' 2
            · have g3 := d' (by decide : (2 : Fin 4) ≠ 3) g2
              simp [h1, h2, h3, g1, g2, g3]
            · by_cases g3 : u ∈ ω' 3 <;> simp [h1, h2, h3, g1, g2, g3]
        · simp [h1, h2, h3]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  rfl

/-- The cells sum to `|U ∩ U'| ≤ |S ∩ S'|`. -/
theorem s093_sum_cells_le (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s') :
    ∑ a : Fin 3, ∑ b : Fin 3, s093cell ω ω' a b ≤ (s062U ω ∩ s062U ω').card := by
  classical
  have e : ∀ a : Fin 3, ∑ b : Fin 3, s093cell ω ω' a b =
      (s093X ω a ∩ univ.biUnion (s093X ω')).card := fun a => by
    rw [Finset.inter_biUnion, card_biUnion]
    · rfl
    · intro b _ b' _ hbb
      exact (s093_X_disj hω' hbb).mono inter_subset_right inter_subset_right
  simp_rw [e]
  rw [← card_biUnion]
  · refine card_le_card fun u hu => ?_
    simp only [mem_biUnion, mem_univ, true_and, mem_inter] at hu
    obtain ⟨a, hua, b, hub⟩ := hu
    refine mem_inter.2 ⟨?_, ?_⟩
    · fin_cases a <;> exact s093_mem_S hua
    · fin_cases b <;> exact s093_mem_S hub
  · intro a _ a' _ haa
    exact (s093_X_disj hω haa).mono inter_subset_left inter_subset_left

/-- A cell is at most the size of its first set. -/
lemma s093_cell_le (ω ω' : Fin 4 → Finset (Fin n)) (a b : Fin 3) :
    s093cell ω ω' a b ≤ (s093X ω a).card := card_le_card inter_subset_left

/-- **The bound for a far pair**: `2^{∑ |C ∩ C'|} ≤ (2^A)^σ + (2^{M+2})^σ / 2^{⌊M²/8⌋}`. -/
theorem s093_far_pow_le (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s') (h0 : s 0 = 1)
    (h0' : s' 0 = 1) {M : ℕ} (hM1 : s 1 ≤ M) (hM2 : s 2 ≤ M) (hM3 : s 3 ≤ M)
    (hfar1 : 4 * (ω 1 ∩ ω' 1).card ≤ 3 * M) (hfar2 : 4 * (ω 2 ∩ ω' 1).card ≤ 3 * M) :
    (2 : ℝ) ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) ≤
      ((2 : ℝ) ^ ((3 * M + 11) / 4)) ^ (s062U ω ∩ s062U ω').card +
        ((2 : ℝ) ^ (M + 2)) ^ (s062U ω ∩ s062U ω').card / 2 ^ (M * M / 8) := by
  set K := ∑ u, (s093C ω u ∩ s093C ω' u).card with hK
  set σ := (s062U ω ∩ s062U ω').card with hσ
  set Λ := ∑ u, (s093F ω u ∩ s093F ω' u).card with hΛ
  have hKΛ : K ≤ Λ + 2 * σ := s093_sum_inter_le hω hω' h0 h0'
  have hΛe := s093_Lam_eq hω hω'
  have hcells := s093_sum_cells_le hω hω'
  set x := s093cell ω ω' with hx
  have hxM : ∀ a b, x a b ≤ M := fun a b => (s093_cell_le ω ω' a b).trans (by
    fin_cases a
    · exact (s093_card hω 1).le.trans hM1
    · exact (s093_card hω 2).le.trans hM2
    · exact (s093_card hω 3).le.trans hM3)
  have hΛx : (Λ : ℝ) = 2 * x 0 0 * x 1 1 + 2 * x 0 1 * x 1 0 +
      x 1 1 * (x 0 2 + x 2 0 + x 2 2) + x 1 2 * x 0 1 + x 2 1 * x 1 0 := by
    rw [hΛ, hΛe]
    have hf0 : s093f 0 = 1 := rfl
    have hf1 : s093f 1 = 0 := rfl
    have hf2 : s093f 2 = 1 := rfl
    simp only [Fin.sum_univ_three, hf0, hf1, hf2]
    push_cast; ring
  have hax : (∑ a : Fin 3, ∑ b : Fin 3, x a b : ℕ) = x 0 0 + x 1 1 + x 0 1 + x 1 0 + x 0 2 +
      x 1 2 + x 2 0 + x 2 1 + x 2 2 := by
    simp only [Fin.sum_univ_three]; ring
  have hcσ : ((x 0 0 + x 1 1 + x 0 1 + x 1 0 + x 0 2 + x 1 2 + x 2 0 + x 2 1 + x 2 2 : ℕ) : ℝ)
      ≤ σ := by rw [← hax]; exact_mod_cast hcells
  have hf1 : 4 * (x 0 0 : ℝ) ≤ 3 * M := by exact_mod_cast hfar1
  have hf2 : 4 * (x 1 0 : ℝ) ≤ 3 * M := by exact_mod_cast hfar2
  have l80 := s093_lemma80 (M := (M : ℝ)) (α := x 0 0) (ξ := x 1 1) (a₁ := x 0 1)
    (b₁ := x 1 0) (c := x 0 2) (d := x 1 2) (e := x 2 0) (f := x 2 1) (η := x 2 2)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hxM 1 1) (by exact_mod_cast hxM 0 1) hf1 hf2
  have hKr : (K : ℝ) ≤ Λ + 2 * σ := by exact_mod_cast hKΛ
  have hM0 : (0 : ℝ) ≤ M := by positivity
  push_cast at hcσ
  have h2pos : (0 : ℝ) < 2 ^ (M * M / 8) := by positivity
  rcases l80 with h | h
  · -- `4K ≤ (3M + 8) σ`
    have h4 : 4 * (K : ℝ) ≤ (3 * M + 8) * σ := by
      rw [← hΛx] at h
      have : 3 * (M : ℝ) * (x 0 0 + x 1 1 + x 0 1 + x 1 0 + x 0 2 + x 1 2 + x 2 0 + x 2 1 +
          x 2 2) ≤ 3 * M * σ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hA : 3 * M + 8 ≤ 4 * ((3 * M + 11) / 4) := by omega
    have hKA : K ≤ (3 * M + 11) / 4 * σ := by
      have h4' : 4 * K ≤ (3 * M + 8) * σ := by exact_mod_cast h4
      have := Nat.mul_le_mul_right σ hA
      nlinarith
    have : (2 : ℝ) ^ K ≤ ((2 : ℝ) ^ ((3 * M + 11) / 4)) ^ σ := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hKA
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (M + 2)) ^ σ / 2 ^ (M * M / 8) := by positivity
    linarith
  · -- `8K + M² ≤ 8(M + 2) σ`
    have h8 : 8 * (K : ℝ) + M ^ 2 ≤ 8 * (M + 2) * σ := by
      rw [← hΛx] at h
      have : 8 * (M : ℝ) * (x 0 0 + x 1 1 + x 0 1 + x 1 0 + x 0 2 + x 1 2 + x 2 0 + x 2 1 +
          x 2 2) ≤ 8 * M * σ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have h8' : 8 * K + M * M ≤ 8 * (M + 2) * σ := by
      have : (8 * K + M * M : ℕ) ≤ (8 * (M + 2) * σ : ℕ) := by
        exact_mod_cast (by push_cast; nlinarith : (8 * (K : ℝ) + M * M) ≤ 8 * (M + 2) * σ)
      exact this
    have hKM : K + M * M / 8 ≤ (M + 2) * σ := by
      rw [mul_assoc] at h8'
      generalize M * M = P at h8' ⊢
      generalize (M + 2) * σ = Qv at h8' ⊢
      omega
    have : (2 : ℝ) ^ K * 2 ^ (M * M / 8) ≤ ((2 : ℝ) ^ (M + 2)) ^ σ := by
      rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hKM
    have : (2 : ℝ) ^ K ≤ ((2 : ℝ) ^ (M + 2)) ^ σ / 2 ^ (M * M / 8) := by
      rw [le_div_iff₀ h2pos]; exact this
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ ((3 * M + 11) / 4)) ^ σ := by positivity
    linarith

end Both

end Modal.Random
