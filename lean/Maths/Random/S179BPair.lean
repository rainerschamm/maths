import Maths.Random.S179BSpec

/-!
# S179B, part 2: far pairs of configurations of Theorem 179

Notation of `S179BSpec.lean`. At a fixed `n`, `p = 1/2`:
* `s179b_AA`: `q^{|A ∪ A'|} ≤ q^{2α} 2^{|A ∩ A'|}`;
* `s179b_far_pair`: the pair bound `s179bPB` in the shape of `s062_far_pair` with `R = 7`
  requirements (`q^{2α} e₀^{2(n-2t)} (D₁ θ^{|U∩U'|} + D₂ θ'^{-(x₀+1)} (θθ')^{|U∩U'|})`) when
  `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`. The requirement sets `L₁, L₂ ⊆ D` are not classes; only
  `X_r ⊆ ω (cls r)` and `|X_r| = Xs r` are used.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045 Modal.S179

variable {n : ℕ} {k c b w d : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}

/-- `α = k² + ck + (b + w)c + 2bd`. -/
abbrev s179bα (k c b w d : ℕ) : ℕ := k * k + c * k + (b + w) * c + b * (2 * d)

/-- `t = k + c + b + w + 2d`. -/
abbrev s179bt (k c b w d : ℕ) : ℕ := k + c + b + w + 2 * d

/-- `q^{|A ∪ A'|} ≤ q^{2α} 2^{|A ∩ A'|}`. -/
lemma s179b_AA (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) :
    (1 - 1 / 2 : ℝ) ^ (s179bA ω ∪ s179bA ω').card ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) * 2 ^ (s179bA ω ∩ s179bA ω').card := by
  have e := card_union_add_card_inter (s179bA ω) (s179bA ω')
  rw [s179b_card_A hω, s179b_card_A hω'] at e
  have := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s179bA ω ∪ s179bA ω').card) (b := 2 * s179bα k c b w d)
    (d := (s179bA ω ∩ s179bA ω').card) (by simp only [s179bα]; omega)
  rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at this

/-- The outside points of a pair. -/
lemma s179b_card_out (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) :
    n - 2 * s179bt k c b w d ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
  have h2 := card_union_le (s062U ω) (s062U ω')
  rw [s179b_card_U hω, s179b_card_U hω'] at h2
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  simp only [s179bt]
  omega

/-- **A far pair**, in the shape of `s062_far_pair`. -/
theorem s179b_far_pair (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s179bE k c b w d)
    (hΛ : (2 : ℝ) ^ (s179bA ω ∩ s179bA ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    s179bPB k c b w d ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) *
        s179bE k c b w d ^ (2 * (n - 2 * s179bt k c b w d)) *
        (s062Dl 7 n (ε ^ 2 * 2 ^ x₀) (s179bE k c b w d) * θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl 7 n ε (s179bE k c b w d) / θ' ^ (x₀ + 1) *
            (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
  classical
  set q : ℝ := 1 - 1 / 2 with hq
  set e0 := s179bE k c b w d with he0def
  have he1 : e0 ≤ 1 := s179b_e0_le_one
  set α := s179bα k c b w d
  set t := s179bt k c b w d
  set a := (s062U ω ∩ s062U ω').card with ha
  set Vc := univ \ (s062U ω ∪ s062U ω') with hVc
  have hVcard : n - 2 * t ≤ Vc.card := s179b_card_out hω hω'
  have hVout : ∀ v ∈ Vc, v ∉ s062U ω := fun v hv h =>
    (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hAA : q ^ (s179bA ω ∪ s179bA ω').card ≤ q ^ (2 * α) * θ ^ a :=
    (s179b_AA hω hω').trans (mul_le_mul_of_nonneg_left hΛ (by positivity))
  set f : Fin n → Fin 7 × Fin 7 → ℝ := fun v rs =>
    q ^ ((s179breq d ω rs.1).H v ∪ (s179breq d ω' rs.2).H v).card with hf
  have hf0 : ∀ v rs, 0 ≤ f v rs := fun _ _ => by positivity
  have hHH : ∀ v ∈ Vc, ∀ rs : Fin 7 × Fin 7, f v rs ≤ ε ∧
      ((∀ a b, (ω a ∩ ω' b).card ≤ x₀) → f v rs ≤ ε ^ 2 * 2 ^ x₀) := by
    intro v hv rs
    have hX : v ∉ (s179breq d ω rs.1).X := fun h =>
      hVout v hv (s062_sub_U ω _ (s179b_X_sub d ω _ h))
    have c1 : (1 - 1 / 2 : ℝ) ^ (s179breq d ω rs.1).X.card ≤ ε := by
      rw [s179b_card_X hω]; exact hε _
    have c2 : (1 - 1 / 2 : ℝ) ^ (s179breq d ω' rs.2).X.card ≤ ε := by
      rw [s179b_card_X hω']; exact hε _
    constructor
    · exact (s077b_pow_H_le _ _ v).trans c1
    · intro hsm
      refine (s077b_pow_HH _ _ hX).trans ?_
      have hi : ((s179breq d ω rs.1).X ∩ (s179breq d ω' rs.2).X).card ≤ x₀ :=
        (card_le_card (inter_subset_inter (s179b_X_sub d ω _) (s179b_X_sub d ω' _))).trans
          (hsm _ _)
      have h2 : (2 : ℝ) ^ ((s179breq d ω rs.1).X ∩ (s179breq d ω' rs.2).X).card ≤ 2 ^ x₀ :=
        pow_le_pow_right₀ (by norm_num) hi
      rw [sq]
      exact mul_le_mul (mul_le_mul c1 c2 (by positivity) hε0) h2 (by positivity)
        (by positivity)
  have hprod : ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 7, ∑ r' : Fin 7,
      (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card) =
      ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 7 × Fin 7, f v rs) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    exact (Fintype.sum_prod_type' (fun r r' => (1 - 1 / 2 : ℝ) ^
      ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card)).symm
  have hPB : s179bPB k c b w d ω ω' =
      q ^ (s179bA ω ∪ s179bA ω').card * ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 7 × Fin 7, f v rs) := by
    rw [← hprod]; rfl
  rw [hPB]
  have hD1 := s062Dl_nonneg 7 n (b := ε ^ 2 * 2 ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg 7 n (b := ε) (e := e0) hε0
  have hθa : 0 ≤ θ ^ a := pow_nonneg hθ a
  have hθ'a : 0 ≤ (θ * θ') ^ a := pow_nonneg (mul_nonneg hθ (by linarith)) a
  have hθ'pos : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  have hpos : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 7 × Fin 7, f v rs) :=
    Finset.prod_nonneg fun v _ => by
      have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin 7 × Fin 7))) => hf0 v rs
      positivity
  have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
  by_cases hsm : ∀ a b, (ω a ∩ ω' b).card ≤ x₀
  · have hP := s062_prod_out he0 he1 (by positivity) hVcard f hf0
      (fun v hv rs => (hHH v hv rs).2 hsm)
    calc q ^ (s179bA ω ∪ s179bA ω').card * ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 7 × Fin 7, f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl 7 n (ε ^ 2 * 2 ^ x₀) e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (s062Dl 7 n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a) := by
          ring
      _ ≤ _ := by
          have : 0 ≤ s062Dl 7 n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right this) h0
  · have hP := s062_prod_out he0 he1 hε0 hVcard f hf0 (fun v hv rs => (hHH v hv rs).1)
    push Not at hsm
    obtain ⟨a1, b1, hab⟩ := hsm
    have hxa : x₀ + 1 ≤ a := by
      have : (ω a1 ∩ ω' b1) ⊆ s062U ω ∩ s062U ω' :=
        inter_subset_inter (s062_sub_U ω a1) (s062_sub_U ω' b1)
      have := card_le_card this
      omega
    have hge : 1 ≤ θ' ^ a / θ' ^ (x₀ + 1) := by
      rw [le_div_iff₀ hθ'pos, one_mul]; exact pow_le_pow_right₀ hθ' hxa
    calc q ^ (s179bA ω ∪ s179bA ω').card * ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 7 × Fin 7, f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl 7 n ε e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl 7 n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a) := by
          have e : s062Dl 7 n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a =
              s062Dl 7 n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) := by
            rw [mul_pow]; field_simp
          rw [e]
          have : s062Dl 7 n ε e0 * θ ^ a ≤ s062Dl 7 n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) :=
            le_mul_of_one_le_right (by positivity) hge
          calc q ^ (2 * α) * θ ^ a * (e0 ^ (2 * (n - 2 * t)) * s062Dl 7 n ε e0)
              = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (s062Dl 7 n ε e0 * θ ^ a) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this h0
      _ ≤ _ := by
          have : 0 ≤ s062Dl 7 n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left this) h0

end Modal.GenSM
