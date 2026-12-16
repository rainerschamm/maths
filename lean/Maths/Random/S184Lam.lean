import Maths.Random.S184Prob

/-!
# S184, part 3: two configurations that share few points (the bound for `Λ`)

With `x_{XX'} = |P_X ∩ P'_{X'}|`: `|A(ω) ∩ A(ω')| = ∑ x_{aa'} x_{bb'}` over pairs of absent
arrows `(a,b), (a',b')` (`s184_card_AA`). The products with a factor `x_{ss} = i` add up to at
most `2 i |U ∩ U'|`; the others form `Λ₀(x)`, bounded by the **overlap constant** `τ`
(`S184Overlap`, the book's definition, with row and column sums at most `κ`) after scaling by
`M` (`s184_card_AA_le`): `|A ∩ A'| ≤ (2i + τ M) |U ∩ U'|` when every `|P_X| ≤ κ_X M`.
-/

namespace Modal.Random

open Finset

variable {m n : ℕ}

/-- The book's `Λ₀(x)`: products over pairs of absent arrows, neither cell being `(s, s)`. -/
noncomputable def s184Lam0 (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (s : Fin m) (x : Fin m → Fin m → ℝ) : ℝ :=
  ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
    if (ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s) then 0 else x ab.1 ab'.1 * x ab.2 ab'.2

/-- **Overlap constant** `τ` with the bounds `κ` (the book's definition). -/
def S184Overlap (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (s : Fin m)
    (κ : Fin m → ℝ) (τ : ℝ) : Prop :=
  ∀ x : Fin m → Fin m → ℝ, (∀ a b, 0 ≤ x a b) → x s s = 0 → (∀ a, ∑ b, x a b ≤ κ a) →
    (∀ b, ∑ a, x a b ≤ κ b) → s184Lam0 RF s x ≤ τ * ∑ a, ∑ b, x a b

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF]

/-- The cells. -/
def s184x (ω ω' : Fin m → Finset (Fin n)) (a b : Fin m) : ℕ := (ω a ∩ ω' b).card

lemma s184_ind_A {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (u v : Fin n) :
    (if (u, v) ∈ s184A RF ω then (1 : ℕ) else 0) =
      ∑ ab ∈ s184F RF, (if u ∈ ω ab.1 then 1 else 0) * (if v ∈ ω ab.2 then 1 else 0) := by
  classical
  by_cases h : (u, v) ∈ s184A RF ω
  · rw [if_pos h]
    obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 h
    rw [Finset.sum_eq_single (a, b)]
    · simp [ha, hb]
    · intro ab _ hne
      by_cases h1 : u ∈ ω ab.1
      · by_cases h2 : v ∈ ω ab.2
        · exact absurd (Prod.ext (s184_eq_of_mem hω h1 ha) (s184_eq_of_mem hω h2 hb)) hne
        · simp [h2]
      · simp [h1]
    · intro hn; exact absurd (by simp [s184F, hab]) hn
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    by_cases h1 : u ∈ ω ab.1
    · by_cases h2 : v ∈ ω ab.2
      · exact absurd (s184_mem_A.2 ⟨ab.1, ab.2, by simpa [s184F] using hab, h1, h2⟩) h
      · simp [h2]
    · simp [h1]

/-- **`|A ∩ A'|` by cells.** -/
theorem s184_card_AA {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hω' : ω' ∈ s062Cfg n k) :
    (s184A RF ω ∩ s184A RF ω').card =
      ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF, s184x ω ω' ab.1 ab'.1 * s184x ω ω' ab.2 ab'.2 := by
  classical
  have hc : ∀ {α : Type} [Fintype α] [DecidableEq α] (X Y : Finset α),
      (X ∩ Y).card = ∑ u, (if u ∈ X then 1 else 0) * (if u ∈ Y then 1 else 0) := by
    intro α _ _ X Y
    have e : ∀ u, ((if u ∈ X then 1 else 0) * (if u ∈ Y then 1 else 0) : ℕ) =
        if u ∈ X ∩ Y then 1 else 0 := by
      intro u; by_cases h1 : u ∈ X <;> by_cases h2 : u ∈ Y <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_one]
  rw [hc, Fintype.sum_prod_type]
  have e1 : ∀ u v : Fin n, (if (u, v) ∈ s184A RF ω then 1 else 0) *
      (if (u, v) ∈ s184A RF ω' then 1 else 0) =
      ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
        ((if u ∈ ω ab.1 then 1 else 0) * (if u ∈ ω' ab'.1 then 1 else 0)) *
        ((if v ∈ ω ab.2 then 1 else 0) * (if v ∈ ω' ab'.2 then 1 else 0)) := by
    intro u v
    rw [s184_ind_A hω, s184_ind_A hω', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun ab' _ => ?_
    ring
  simp_rw [e1]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := s184F RF) (β := ℕ)]
  refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun ab' _ => ?_
  rw [s184x, s184x, hc, hc, Finset.sum_mul_sum]


lemma s184_sum_x {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hω' : ω' ∈ s062Cfg n k) :
    ∑ a, ∑ b, s184x ω ω' a b = (s062U ω ∩ s062U ω').card := by
  rw [inter_comm, s062_card_inter_U hω]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inter_comm, s062_card_inter_U hω']
  rfl

lemma s184_row_x {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hω' : ω' ∈ s062Cfg n k) (a : Fin m) : ∑ b, s184x ω ω' a b ≤ k a := by
  have := s062_card_inter_U hω' (ω a)
  rw [← (s062_mem_cfg.1 hω).1 a]
  unfold s184x
  rw [← this]
  exact card_le_card inter_subset_left

lemma s184_col_x {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hω' : ω' ∈ s062Cfg n k) (b : Fin m) : ∑ a, s184x ω ω' a b ≤ k b := by
  have := s062_card_inter_U hω (ω' b)
  rw [← (s062_mem_cfg.1 hω').1 b]
  have e : ∑ a, s184x ω ω' a b = ((ω' b) ∩ s062U ω).card := by
    rw [this]; exact Finset.sum_congr rfl fun a _ => by rw [s184x, inter_comm]
  rw [e]
  exact card_le_card inter_subset_left

/-- A sum over pairs of absent arrows with both first coordinates `s`. -/
lemma s184_sum_ss1 (s : Fin m) (f : Fin m → Fin m → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
      (if ab.1 = s ∧ ab'.1 = s then f ab.2 ab'.2 else 0) ≤ ∑ a, ∑ b, f a b := by
  classical
  have hnn : ∀ ab ab' : Fin m × Fin m,
      0 ≤ (if ab.1 = s ∧ ab'.1 = s then f ab.2 ab'.2 else 0) := by
    intro ab ab'; split_ifs
    · exact hf _ _
    · exact le_refl _
  calc _ ≤ ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
        (if ab.1 = s ∧ ab'.1 = s then f ab.2 ab'.2 else 0) := by
        refine (Finset.sum_le_sum fun ab _ => Finset.sum_le_sum_of_subset_of_nonneg
          (subset_univ _) fun ab' _ _ => hnn ab ab').trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ab _ _ =>
          Finset.sum_nonneg fun ab' _ => hnn ab ab'
    _ = ∑ a, ∑ b, f a b := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro a' _ ha'; simp [ha']
          · simp
        · intro a _ ha; simp [ha]
        · simp

/-- A sum over pairs of absent arrows with both second coordinates `s`. -/
lemma s184_sum_ss2 (s : Fin m) (f : Fin m → Fin m → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
      (if ab.2 = s ∧ ab'.2 = s then f ab.1 ab'.1 else 0) ≤ ∑ a, ∑ b, f a b := by
  classical
  have hnn : ∀ ab ab' : Fin m × Fin m,
      0 ≤ (if ab.2 = s ∧ ab'.2 = s then f ab.1 ab'.1 else 0) := by
    intro ab ab'; split_ifs
    · exact hf _ _
    · exact le_refl _
  calc _ ≤ ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
        (if ab.2 = s ∧ ab'.2 = s then f ab.1 ab'.1 else 0) := by
        refine (Finset.sum_le_sum fun ab _ => Finset.sum_le_sum_of_subset_of_nonneg
          (subset_univ _) fun ab' _ _ => hnn ab ab').trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ab _ _ =>
          Finset.sum_nonneg fun ab' _ => hnn ab ab'
    _ = ∑ a, ∑ b, f a b := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single s]
        · refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro b' _ hb'; simp [hb']
          · simp
        · intro b _ hb; simp [hb]
        · simp


/-- **The bound for `Λ`** (Lemma C of the book, the absent arrows): with the overlap constant
`τ` and `|P_X| ≤ κ_X M`, `|A ∩ A'| ≤ (2 |S ∩ S'| + τ M) |U ∩ U'|`. -/
theorem s184_card_AA_le {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hω' : ω' ∈ s062Cfg n k) (s : Fin m) {κ : Fin m → ℝ} {τ M : ℝ}
    (hτ : S184Overlap RF s κ τ) (hτ0 : 0 ≤ τ) (hM : 0 < M) (hk : ∀ a, (k a : ℝ) ≤ κ a * M) :
    ((s184A RF ω ∩ s184A RF ω').card : ℝ) ≤
      (2 * (ω s ∩ ω' s).card + τ * M) * (s062U ω ∩ s062U ω').card := by
  classical
  set X : Fin m → Fin m → ℝ := fun a b => (s184x ω ω' a b : ℝ) with hX
  have hX0 : ∀ a b, 0 ≤ X a b := fun a b => Nat.cast_nonneg _
  set i : ℝ := ((ω s ∩ ω' s).card : ℝ) with hi
  have hi0 : 0 ≤ i := Nat.cast_nonneg _
  have hXs : X s s = i := rfl
  set T : ℝ := ((s062U ω ∩ s062U ω').card : ℝ) with hT
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hsum : ∑ a, ∑ b, X a b = T := by
    simp only [hX, hT]; rw [← s184_sum_x hω hω']; push_cast; rfl
  have hcard : ((s184A RF ω ∩ s184A RF ω').card : ℝ) =
      ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF, X ab.1 ab'.1 * X ab.2 ab'.2 := by
    rw [s184_card_AA hω hω']; push_cast; rfl
  -- split every product
  have hsplit : ∀ ab ab' : Fin m × Fin m, X ab.1 ab'.1 * X ab.2 ab'.2 ≤
      (if ab.1 = s ∧ ab'.1 = s then i * X ab.2 ab'.2 else 0) +
      (if ab.2 = s ∧ ab'.2 = s then i * X ab.1 ab'.1 else 0) +
      (if (ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s) then 0
        else X ab.1 ab'.1 * X ab.2 ab'.2) := by
    intro ab ab'
    have hp : ∀ a b, 0 ≤ i * X a b := fun a b => mul_nonneg hi0 (hX0 a b)
    by_cases h1 : ab.1 = s ∧ ab'.1 = s
    · rw [if_pos h1, if_pos (Or.inl h1)]
      have e : X ab.1 ab'.1 = i := by rw [h1.1, h1.2]; exact hXs
      have e' : X ab.1 ab'.1 * X ab.2 ab'.2 = i * X ab.2 ab'.2 := by rw [e]
      have : 0 ≤ (if ab.2 = s ∧ ab'.2 = s then i * X ab.1 ab'.1 else 0) := by
        split_ifs
        · exact hp _ _
        · exact le_refl _
      linarith
    · rw [if_neg h1]
      by_cases h2 : ab.2 = s ∧ ab'.2 = s
      · rw [if_pos h2, if_pos (Or.inr h2)]
        have e : X ab.2 ab'.2 = i := by rw [h2.1, h2.2]; exact hXs
        rw [e]; linarith [le_of_eq (mul_comm (X ab.1 ab'.1) i)]
      · rw [if_neg h2, if_neg (by tauto)]; linarith
  have hfst := s184_sum_ss1 (RF := RF) s (fun a b => i * X a b)
    (fun a b => mul_nonneg hi0 (hX0 a b))
  have hsnd := s184_sum_ss2 (RF := RF) s (fun a b => i * X a b)
    (fun a b => mul_nonneg hi0 (hX0 a b))
  have hiT : ∑ a, ∑ b, i * X a b = i * T := by
    rw [← hsum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  rw [hiT] at hfst hsnd
  -- the overlap constant, scaled
  set Y : Fin m → Fin m → ℝ := fun a b => if a = s ∧ b = s then 0 else X a b / M with hY
  have hY0 : ∀ a b, 0 ≤ Y a b := fun a b => by
    simp only [hY]; split_ifs
    · exact le_refl _
    · exact div_nonneg (hX0 a b) hM.le
  have hYle : ∀ a b, Y a b ≤ X a b / M := fun a b => by
    simp only [hY]; split_ifs
    · exact div_nonneg (hX0 a b) hM.le
    · exact le_refl _
  have hrow : ∀ a, ∑ b, Y a b ≤ κ a := fun a => by
    calc ∑ b, Y a b ≤ ∑ b, X a b / M := Finset.sum_le_sum fun b _ => hYle a b
      _ = (∑ b, X a b) / M := by rw [Finset.sum_div]
      _ ≤ (k a : ℝ) / M := by
          refine div_le_div_of_nonneg_right ?_ hM.le
          simp only [hX]; exact_mod_cast s184_row_x hω hω' a
      _ ≤ κ a := by rw [div_le_iff₀ hM]; exact hk a
  have hcol : ∀ b, ∑ a, Y a b ≤ κ b := fun b => by
    calc ∑ a, Y a b ≤ ∑ a, X a b / M := Finset.sum_le_sum fun a _ => hYle a b
      _ = (∑ a, X a b) / M := by rw [Finset.sum_div]
      _ ≤ (k b : ℝ) / M := by
          refine div_le_div_of_nonneg_right ?_ hM.le
          simp only [hX]; exact_mod_cast s184_col_x hω hω' b
      _ ≤ κ b := by rw [div_le_iff₀ hM]; exact hk b
  have hYs : Y s s = 0 := by simp [hY]
  have hL := hτ Y hY0 hYs hrow hcol
  have hLam : s184Lam0 RF s X = M ^ 2 * s184Lam0 RF s Y := by
    unfold s184Lam0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab' _ => ?_
    by_cases h : (ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s)
    · simp [h]
    · rw [if_neg h, if_neg h]
      push Not at h
      simp only [hY]
      rw [if_neg (fun h' => h.1 h'.1 h'.2), if_neg (fun h' => h.2 h'.1 h'.2)]
      field_simp
  have hYsum : ∑ a, ∑ b, Y a b ≤ T / M := by
    calc ∑ a, ∑ b, Y a b ≤ ∑ a, ∑ b, X a b / M :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hYle a b
      _ = T / M := by rw [← hsum, Finset.sum_div]; simp_rw [Finset.sum_div]
  have hY00 : 0 ≤ s184Lam0 RF s Y := by
    unfold s184Lam0
    exact Finset.sum_nonneg fun ab _ => Finset.sum_nonneg fun ab' _ => by
      split_ifs
      · exact le_refl _
      · exact mul_nonneg (hY0 _ _) (hY0 _ _)
  have hLamX : s184Lam0 RF s X ≤ τ * M * T := by
    rw [hLam]
    calc M ^ 2 * s184Lam0 RF s Y ≤ M ^ 2 * (τ * (T / M)) :=
          mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left hYsum hτ0))
            (by positivity)
      _ = τ * M * T := by field_simp
  -- assemble
  rw [hcard]
  have hΛ0 : s184Lam0 RF s X = ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
      (if (ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s) then 0
        else X ab.1 ab'.1 * X ab.2 ab'.2) := rfl
  have hle := Finset.sum_le_sum fun ab (_ : ab ∈ s184F RF) =>
    Finset.sum_le_sum fun ab' (_ : ab' ∈ s184F RF) => hsplit ab ab'
  simp only [Finset.sum_add_distrib] at hle
  rw [← hΛ0] at hle
  calc _ ≤ _ := hle
    _ ≤ i * T + i * T + τ * M * T := by linarith
    _ = (2 * i + τ * M) * T := by ring

end Modal.Random
