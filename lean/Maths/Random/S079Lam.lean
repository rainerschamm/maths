import Maths.Random.S079Part

/-!
# S79, part 3: Lemma 80 (coinciding forbidden arrows of two mutual-pair configurations)

**Lemma 80** (`s079_lemma80`), in the book's generality (both types, with `V`): with the cells
`x_{XY'} = |X ∩ Y'|` (book names `α = x_{RR'}`, `ξ = x_{QQ'}`, `a₁ = x_{RQ'}`, `b₁ = x_{QR'}`,
`c = x_{RT'}`, `d = x_{QT'}`, `e = x_{TR'}`, `f = x_{TQ'}`, `η = x_{TT'}`, `ζ = x_{VV'}`), all
non-negative, the nine core cells at most `M`, `c + η ≤ M`, `e + η ≤ M`, and
`x_{RR'} ≤ ¾M`, `x_{QR'} ≤ ¾M`: with `Λ = Λ_core + Λ_A` (type A) or `Λ_core + Λ_B` (type B) the
book's polynomials and `a` the sum of the sixteen cells, `4Λ ≤ 3Ma` or `8Λ + M² ≤ 8Ma`.
(Only the nine core cells, `c + η` and `e + η` need the bound `M`, as in the book.)

`s079_card_AA_le`: the number of arrows forbidden for both configurations is at most the book's
`Λ` of the cells (`|A ∩ A'| ≤ ∑` over pairs of forbidden pairs of `x_{XX'} x_{YY'}`).

`s079_far_Lam`: for a *far* pair (`4|R ∩ R'| ≤ 3M`, `4|Q ∩ R'| ≤ 3M`, all sets of at most `M`
points), `32 |A ∩ A'| ≤ 31 M |U ∩ U'|` (Lemma 80 and `|U ∩ U'| ≤ 4M`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The core polynomial `Λ_core`. -/
def s079Lcore (α ξ a₁ b₁ c d e f η : ℝ) : ℝ :=
  2 * α * ξ + 2 * a₁ * b₁ + ξ * (c + e + η) + d * a₁ + f * b₁

/-- The polynomial `Λ_A` (type A) or `Λ_B` (type B). -/
def s079LV (A : Bool) (c d e f η ζ xRV xQV xTV xVR xVQ xVT : ℝ) : ℝ :=
  if A then d * xRV + c * xQV + d * xTV + f * xVR + e * xVQ + f * xVT + η * ζ
  else d * xRV + (c + η) * xQV + f * xVR + (e + η) * xVQ + η * ζ

/-- **Lemma 80.** -/
theorem s079_lemma80 (A : Bool) {M α ξ a₁ b₁ c d e f η ζ xRV xQV xTV xVR xVQ xVT : ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (h1 : 0 ≤ xRV) (h2 : 0 ≤ xQV)
    (h3 : 0 ≤ xTV) (h4 : 0 ≤ xVR) (h5 : 0 ≤ xVQ) (h6 : 0 ≤ xVT)
    (Mξ : ξ ≤ M) (Ma₁ : a₁ ≤ M) (Md : d ≤ M) (Mf : f ≤ M) (Mc : c ≤ M) (Me : e ≤ M)
    (Mη : η ≤ M) (Mcη : c + η ≤ M) (Meη : e + η ≤ M)
    (hαM : 4 * α ≤ 3 * M) (hbM : 4 * b₁ ≤ 3 * M) :
    4 * (s079Lcore α ξ a₁ b₁ c d e f η + s079LV A c d e f η ζ xRV xQV xTV xVR xVQ xVT) ≤
        3 * M * (α + ξ + a₁ + b₁ + c + d + e + f + η + ζ + xRV + xQV + xTV + xVR + xVQ + xVT) ∨
      8 * (s079Lcore α ξ a₁ b₁ c d e f η + s079LV A c d e f η ζ xRV xQV xTV xVR xVQ xVT) +
        M ^ 2 ≤
        8 * M * (α + ξ + a₁ + b₁ + c + d + e + f + η + ζ + xRV + xQV + xTV + xVR + xVQ + xVT) := by
  set a := α + ξ + a₁ + b₁ + c + d + e + f + η + ζ + xRV + xQV + xTV + xVR + xVQ + xVT with ha
  have hM0 : 0 ≤ M := le_trans hξ Mξ
  -- the book's identity `Ma - Λ = ∑ cell · bracket`
  set Sc := α * (M - ξ) + ξ * (M - α) + a₁ * (M - b₁) + b₁ * (M - a₁) +
    (c + e + η) * (M - ξ) + d * (M - a₁) + f * (M - b₁) with hSc
  set SV := if A then xRV * (M - d) + xQV * (M - c) + xTV * (M - d) + xVR * (M - f) +
      xVQ * (M - e) + xVT * (M - f) + ζ * (M - η)
    else xRV * (M - d) + xQV * (M - c - η) + xVR * (M - f) + xVQ * (M - e - η) +
      ζ * (M - η) + M * (xTV + xVT) with hSV
  have key : M * a - (s079Lcore α ξ a₁ b₁ c d e f η +
      s079LV A c d e f η ζ xRV xQV xTV xVR xVQ xVT) = Sc + SV := by
    cases A <;> simp only [hSc, hSV, ha, s079Lcore, s079LV, Bool.false_eq_true, ite_false,
      ite_true] <;> ring
  -- every term is non-negative
  have hc0 : 0 ≤ Sc := by
    have := mul_nonneg hα (sub_nonneg.2 Mξ)
    have := mul_nonneg hξ (by linarith : (0 : ℝ) ≤ M - α)
    have := mul_nonneg ha₁ (by linarith : (0 : ℝ) ≤ M - b₁)
    have := mul_nonneg hb₁ (sub_nonneg.2 Ma₁)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ c + e + η) (sub_nonneg.2 Mξ)
    have := mul_nonneg hd (sub_nonneg.2 Ma₁)
    have := mul_nonneg hf (by linarith : (0 : ℝ) ≤ M - b₁)
    linarith
  have hV0 : 0 ≤ SV := by
    cases A
    · simp only [hSV, Bool.false_eq_true, ite_false]
      have := mul_nonneg h1 (sub_nonneg.2 Md)
      have := mul_nonneg h2 (by linarith : (0 : ℝ) ≤ M - c - η)
      have := mul_nonneg h4 (sub_nonneg.2 Mf)
      have := mul_nonneg h5 (by linarith : (0 : ℝ) ≤ M - e - η)
      have := mul_nonneg hζ (sub_nonneg.2 Mη)
      have := mul_nonneg hM0 (add_nonneg h3 h6)
      linarith
    · simp only [hSV, ite_true]
      have := mul_nonneg h1 (sub_nonneg.2 Md)
      have := mul_nonneg h2 (sub_nonneg.2 Mc)
      have := mul_nonneg h3 (sub_nonneg.2 Md)
      have := mul_nonneg h4 (sub_nonneg.2 Mf)
      have := mul_nonneg h5 (sub_nonneg.2 Me)
      have := mul_nonneg h6 (sub_nonneg.2 Mf)
      have := mul_nonneg hζ (sub_nonneg.2 Mη)
      linarith
  by_cases hcase : ξ ≤ M / 2 ∧ a₁ ≤ M / 2 ∧ d ≤ M / 2 ∧ f ≤ M / 2 ∧ c ≤ M / 4 ∧ e ≤ M / 4 ∧
      η ≤ M / 4
  · -- case 1: every bracket is at least `M/4`
    left
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hcase
    have hc1 : M / 4 * (α + ξ + a₁ + b₁ + c + e + η + d + f) ≤ Sc := by
      have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - ξ) hα
      have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - α) hξ
      have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - b₁) ha₁
      have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - a₁) hb₁
      have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - ξ)
        (by linarith : (0 : ℝ) ≤ c + e + η)
      have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - a₁) hd
      have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - b₁) hf
      linarith
    have hV1 : M / 4 * (ζ + xRV + xQV + xTV + xVR + xVQ + xVT) ≤ SV := by
      cases A
      · simp only [hSV, Bool.false_eq_true, ite_false]
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - d) h1
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - c - η) h2
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - f) h4
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - e - η) h5
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - η) hζ
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M) (add_nonneg h3 h6)
        linarith
      · simp only [hSV, ite_true]
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - d) h1
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - c) h2
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - d) h3
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - f) h4
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - e) h5
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - f) h6
        have := mul_le_mul_of_nonneg_left (by linarith : M / 4 ≤ M - η) hζ
        linarith
    have : M / 4 * a ≤ Sc + SV := by rw [ha]; linarith
    linarith
  · -- case 2: one term alone is at least `M²/8`
    right
    have hbig : M ^ 2 / 8 ≤ Sc := by
      push Not at hcase
      have t1 := mul_nonneg hα (sub_nonneg.2 Mξ)
      have t2 := mul_nonneg hξ (by linarith : (0 : ℝ) ≤ M - α)
      have t3 := mul_nonneg ha₁ (by linarith : (0 : ℝ) ≤ M - b₁)
      have t4 := mul_nonneg hb₁ (sub_nonneg.2 Ma₁)
      have t5 := mul_nonneg (by linarith : (0 : ℝ) ≤ c + e + η) (sub_nonneg.2 Mξ)
      have t6 := mul_nonneg hd (sub_nonneg.2 Ma₁)
      have t7 := mul_nonneg hf (by linarith : (0 : ℝ) ≤ M - b₁)
      by_cases g1 : ξ ≤ M / 2
      · by_cases g2 : a₁ ≤ M / 2
        · by_cases g3 : d ≤ M / 2
          · by_cases g4 : f ≤ M / 2
            · -- one of `c, e, η` exceeds `M/4`
              have g5 : M / 4 < c + e + η := by
                by_contra h
                push Not at h
                exact absurd (hcase g1 g2 g3 g4 (by linarith) (by linarith)) (by linarith)
              have := mul_le_mul (le_of_lt g5) (by linarith : M / 2 ≤ M - ξ) (by positivity)
                (by linarith)
              linarith
            · push Not at g4
              have := mul_le_mul (le_of_lt g4) (by linarith : M / 4 ≤ M - b₁) (by positivity)
                (by linarith)
              linarith
          · push Not at g3
            have := mul_le_mul (le_of_lt g3) (by linarith : M / 2 ≤ M - a₁) (by positivity)
              (by linarith)
            linarith
        · push Not at g2
          have := mul_le_mul (le_of_lt g2) (by linarith : M / 4 ≤ M - b₁) (by positivity)
            (by linarith)
          linarith
      · push Not at g1
        have := mul_le_mul (le_of_lt g1) (by linarith : M / 4 ≤ M - α) (by positivity)
          (by linarith)
        linarith
    linarith

/-! ## The forbidden arrows of two configurations -/

/-- The forbidden pairs `(source, target)`: `R → Q`, `Q → R`, `T → Q`, and `V → T` or `T → V`. -/
def s079pr (a : Bool) : Fin 4 → Fin 4 × Fin 4 :=
  ![(1, 0), (0, 1), (2, 0), if a then (3, 2) else (2, 3)]

lemma s079_A_eq (a : Bool) (ω : Fin 4 → Finset (Fin n)) :
    s079A a ω = univ.biUnion (fun i => ω (s079pr a i).1 ×ˢ ω (s079pr a i).2) := by
  ext ⟨u, v⟩
  rw [s079_mem_A, mem_biUnion]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · exact ⟨0, mem_univ _, by simp [s079pr, h1, h2]⟩
    · exact ⟨1, mem_univ _, by simp [s079pr, h1, h2]⟩
    · exact ⟨2, mem_univ _, by simp [s079pr, h1, h2]⟩
    · exact ⟨3, mem_univ _, by simp [s079pr, h1, h2]⟩
    · exact ⟨3, mem_univ _, by simp [s079pr, h1, h2]⟩
  · rintro ⟨i, -, hi⟩
    fin_cases i <;> cases a <;> simp_all [s079pr, mem_product]

/-- **The arrows forbidden for both**: `|A ∩ A'| ≤ ∑_{i,j} x_{X_i X'_j} x_{Y_i Y'_j}`. -/
theorem s079_card_AA_le (a : Bool) (ω ω' : Fin 4 → Finset (Fin n)) :
    (s079A a ω ∩ s079A a ω').card ≤ ∑ i, ∑ j,
      s062cell ω ω' (s079pr a i).1 (s079pr a j).1 *
        s062cell ω ω' (s079pr a i).2 (s079pr a j).2 := by
  classical
  have hsub : s079A a ω ∩ s079A a ω' ⊆ univ.biUnion fun i => univ.biUnion fun j =>
      (ω (s079pr a i).1 ∩ ω' (s079pr a j).1) ×ˢ (ω (s079pr a i).2 ∩ ω' (s079pr a j).2) := by
    rintro ⟨u, v⟩ h
    rw [mem_inter, s079_A_eq, s079_A_eq, mem_biUnion, mem_biUnion] at h
    obtain ⟨⟨i, -, hi⟩, ⟨j, -, hj⟩⟩ := h
    simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_inter] at hi hj ⊢
    exact ⟨i, j, ⟨hi.1, hj.1⟩, ⟨hi.2, hj.2⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_))
  refine card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [card_product]; rfl

/-- The cells and `Λ`, type by type. -/
theorem s079_card_AA_cells (a : Bool) (ω ω' : Fin 4 → Finset (Fin n)) :
    ((s079A a ω ∩ s079A a ω').card : ℝ) ≤
      s079Lcore (s062cell ω ω' 1 1) (s062cell ω ω' 0 0) (s062cell ω ω' 1 0) (s062cell ω ω' 0 1)
        (s062cell ω ω' 1 2) (s062cell ω ω' 0 2) (s062cell ω ω' 2 1) (s062cell ω ω' 2 0)
        (s062cell ω ω' 2 2) +
      s079LV a (s062cell ω ω' 1 2) (s062cell ω ω' 0 2) (s062cell ω ω' 2 1) (s062cell ω ω' 2 0)
        (s062cell ω ω' 2 2) (s062cell ω ω' 3 3) (s062cell ω ω' 1 3) (s062cell ω ω' 0 3)
        (s062cell ω ω' 2 3) (s062cell ω ω' 3 1) (s062cell ω ω' 3 0) (s062cell ω ω' 3 2) := by
  have h := s079_card_AA_le a ω ω'
  have h' : ((s079A a ω ∩ s079A a ω').card : ℝ) ≤ ((∑ i, ∑ j, s062cell ω ω' (s079pr a i).1
      (s079pr a j).1 * s062cell ω ω' (s079pr a i).2 (s079pr a j).2 : ℕ) : ℝ) := by
    exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  cases a <;> simp [s079pr, Fin.sum_univ_four, s079Lcore, s079LV] <;> ring

/-- `|ω a ∩ ω' b| + |ω a' ∩ ω' b| ≤ |ω' b|` for `a ≠ a'`. -/
lemma s079_cell_add_le {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {a a' : Fin 4} (h : a ≠ a') (b : Fin 4) :
    s062cell ω ω' a b + s062cell ω ω' a' b ≤ (ω' b).card := by
  unfold s062cell
  rw [← card_union_of_disjoint (Finset.disjoint_of_subset_left inter_subset_left
    (Finset.disjoint_of_subset_right inter_subset_left ((s062_mem_cfg.1 hω).2 a a' h)))]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma s079_cell_add_le' {s' : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω' : ω' ∈ s062Cfg n s') (a : Fin 4) {b b' : Fin 4} (h : b ≠ b') :
    s062cell ω ω' a b + s062cell ω ω' a b' ≤ (ω a).card := by
  unfold s062cell
  rw [← card_union_of_disjoint (Finset.disjoint_of_subset_left inter_subset_right
    (Finset.disjoint_of_subset_right inter_subset_right ((s062_mem_cfg.1 hω').2 b b' h)))]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

/-- **Lemma 80, for sets**: with `Λ = |A ∩ A'|` and `a = |U ∩ U'|` (the sum of the sixteen
cells), all sets of at most `M` points, `4|R ∩ R'| ≤ 3M` and `4|Q ∩ R'| ≤ 3M`:
`4Λ ≤ 3Ma` or `8Λ + M² ≤ 8Ma`. -/
theorem s079_lemma80_sets (a : Bool) {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {M : ℕ} (hM : ∀ i, s i ≤ M)
    (hf1 : 4 * (ω 1 ∩ ω' 1).card ≤ 3 * M) (hf2 : 4 * (ω 0 ∩ ω' 1).card ≤ 3 * M) :
    4 * ((s079A a ω ∩ s079A a ω').card : ℝ) ≤ 3 * M * (s062U ω ∩ s062U ω').card ∨
      8 * ((s079A a ω ∩ s079A a ω').card : ℝ) + (M : ℝ) ^ 2 ≤
        8 * M * (s062U ω ∩ s062U ω').card := by
  have hΛ := s079_card_AA_cells a ω ω'
  have hU := s062_card_UU_cells hω hω'
  have hcs : ∀ i, (ω i).card = s i := (s062_mem_cfg.1 hω).1
  have hcs' : ∀ i, (ω' i).card = s i := (s062_mem_cfg.1 hω').1
  have hc : ∀ i j, (s062cell ω ω' i j : ℝ) ≤ M := fun i j => by
    have : s062cell ω ω' i j ≤ M := (card_le_card inter_subset_left).trans ((hcs i).le.trans
      (hM i))
    exact_mod_cast this
  have hcη : (s062cell ω ω' 1 2 : ℝ) + s062cell ω ω' 2 2 ≤ M := by
    have := (s079_cell_add_le hω (by decide : (1 : Fin 4) ≠ 2) 2 (ω' := ω')).trans
      ((hcs' 2).le.trans (hM 2))
    exact_mod_cast this
  have heη : (s062cell ω ω' 2 1 : ℝ) + s062cell ω ω' 2 2 ≤ M := by
    have := (s079_cell_add_le' hω' 2 (by decide : (1 : Fin 4) ≠ 2) (ω := ω)).trans
      ((hcs 2).le.trans (hM 2))
    exact_mod_cast this
  have hU4 : ((s062U ω ∩ s062U ω').card : ℝ) ≤ 4 * M := by
    have h1 : (s062U ω ∩ s062U ω').card ≤ (s062U ω').card := card_le_card inter_subset_right
    rw [s062_card_U hω', Fin.sum_univ_four] at h1
    have : (s062U ω ∩ s062U ω').card ≤ 4 * M := by
      have := hM 0; have := hM 1; have := hM 2; have := hM 3; omega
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
    (by positivity) (by positivity) (by positivity) (hc 0 0) (hc 1 0) (hc 0 2) (hc 2 0)
    (hc 1 2) (hc 2 1) (hc 2 2) hcη heη (by exact_mod_cast hf1) (by exact_mod_cast hf2)
  rw [← hUe] at l80
  rcases l80 with h | h
  · left; linarith
  · right; linarith

/-- **The far pairs**: `32 |A ∩ A'| ≤ 31 M |U ∩ U'|` (Lemma 80 and `|U ∩ U'| ≤ 4M`). -/
theorem s079_far_Lam (a : Bool) {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {M : ℕ} (hM : ∀ i, s i ≤ M)
    (hf1 : 4 * (ω 1 ∩ ω' 1).card ≤ 3 * M) (hf2 : 4 * (ω 0 ∩ ω' 1).card ≤ 3 * M) :
    32 * ((s079A a ω ∩ s079A a ω').card : ℝ) ≤ 31 * M * (s062U ω ∩ s062U ω').card := by
  have l80 := s079_lemma80_sets a hω hω' hM hf1 hf2
  have hU4 : ((s062U ω ∩ s062U ω').card : ℝ) ≤ 4 * M := by
    have h1 : (s062U ω ∩ s062U ω').card ≤ (s062U ω').card := card_le_card inter_subset_right
    rw [s062_card_U hω', Fin.sum_univ_four] at h1
    have : (s062U ω ∩ s062U ω').card ≤ 4 * M := by
      have := hM 0; have := hM 1; have := hM 2; have := hM 3; omega
    exact_mod_cast this
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hσ0 : (0 : ℝ) ≤ (s062U ω ∩ s062U ω').card := by positivity
  rcases l80 with h | h
  · nlinarith
  · -- `M σ ≤ 4 M²`, so `M² / 8 ≥ M σ / 32`
    have : (M : ℝ) * (s062U ω ∩ s062U ω').card ≤ 4 * M ^ 2 := by nlinarith
    nlinarith

end Modal.Random
