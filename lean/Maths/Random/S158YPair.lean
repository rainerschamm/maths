import Maths.Random.S158Spec

/-!
# S158, stage 2 (Lemma 157), part 1: one completion and two completions at a fixed `n`

Lemma 157 of the book (`thesis/statements/157-completions-inside-a-region.md`, stage 2 of
Theorem 158). A core `(S, C, R)` is fixed, `O = s158O S C R`; a completion `τ = (T, B, V)`
gives the specification `s158σ C O T B V` of `S158Spec`. Here, at a fixed `n` and `p = 1/2`:

* `s158y_prE`: for `v ∉ U = T ∪ B ∪ V`, `Pr(E_v) = G v` with `G v = 1` on `C`,
  `e₂ = (1 - 2^{-y})(1 - 2^{-a})²(1 - 2^{-m})` on `O` and
  `e₁ = (1 - 2^{-y})(1 - 2^{-a})(1 - 2^{-m})` elsewhere (`s158yG`): it does not depend on the
  completion.
* `s158y_core`: `Pr(Core τ) = π₀ := 2^{-a(y+m)} ∏_v G v / (e₁^y e₂^{a+m})`, the same for all
  completions (the book: `π₂` is exact; here only the core is computed exactly).
* `s158y_holds_ge`: `Pr(H_τ) ≥ π₀ (1 - 4(y + a + m) 2^{-y})` (requirements of the points of the
  support by a union bound, `gsm_pr_holds_ge`).
* `s158y_pair_le`: for two completions,
  `Pr(H_τ ∧ H_τ') ≤ π₀² 2^{|B∩B'|(|T∩T'| + |V∩V'|)} exp(n Δ / e₂²) / e₂^{2(y+a+m)}` with
  `Δ = Σ_{r,r'} 2^{-|X_r ∪ X'_{r'}|}` written out by the cells (`s158yΔ`) (the book's (1); the
  book keeps the requirements of the points of `C` only as factors `1`; here they are part of
  the uniform bound `δ_v ≤ Δ`).
-/

namespace Modal.Random

open Finset Modal.S045 Modal.GenSM

variable {n : ℕ}

/-- `e₁ = (1 - 2^{-y})(1 - 2^{-a})(1 - 2^{-m})`. -/
noncomputable def s158yE1 (y a m : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ y) * (1 - (1 / 2 : ℝ) ^ a) * (1 - (1 / 2 : ℝ) ^ m)

/-- `e₂ = e₁ (1 - 2^{-a})`. -/
noncomputable def s158yE2 (y a m : ℕ) : ℝ := s158yE1 y a m * (1 - (1 / 2 : ℝ) ^ a)

/-- The probability of the requirements of an outside point. -/
noncomputable def s158yG (C O : Finset (Fin n)) (y a m : ℕ) (v : Fin n) : ℝ :=
  if v ∈ C then 1 else if v ∈ O then s158yE2 y a m else s158yE1 y a m

/-- `π₀`, the probability of the core of any completion. -/
noncomputable def s158yπ (C O : Finset (Fin n)) (y a m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (a * y + a * m) * (∏ v, s158yG C O y a m v) /
    (s158yE1 y a m ^ y * s158yE2 y a m ^ (a + m))

/-- The cell form of `Δ = Σ_{r,r'} 2^{-|X_r ∪ X'_{r'}|}`. -/
noncomputable def s158yΔ (y a m : ℕ) (j b u z w : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * y) * 2 ^ j + 4 * (1 / 2 : ℝ) ^ (y + a) + 2 * (1 / 2 : ℝ) ^ (y + m) +
    4 * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b + 2 * (1 / 2 : ℝ) ^ (a + m) * 2 ^ u +
    2 * (1 / 2 : ℝ) ^ (a + m) * 2 ^ z + (1 / 2 : ℝ) ^ (2 * m) * 2 ^ w

section Basic

variable {C O T B V : Finset (Fin n)}

lemma s158y_R : (s158σ C O T B V).R = 4 := rfl

lemma s158y_req0 : s158req C O T B V 0 = ⟨true, T, C ∪ B⟩ := rfl
lemma s158y_req1 : s158req C O T B V 1 = ⟨true, B, C⟩ := rfl
lemma s158y_req2 : s158req C O T B V 2 = ⟨false, B, univ \ (O \ (B ∪ V))⟩ := rfl
lemma s158y_req3 : s158req C O T B V 3 = ⟨true, V, B ∪ C⟩ := rfl

/-- The sets of the requirements, `X = (T, B, B, V)`. -/
def s158yX (T B V : Finset (Fin n)) : Fin 4 → Finset (Fin n)
  | 0 => T
  | 1 => B
  | 2 => B
  | 3 => V

lemma s158y_X (r : Fin 4) : ((s158σ C O T B V).req r).X = s158yX T B V r := by
  fin_cases r <;> rfl

lemma s158y_valid : (s158σ C O T B V).Valid where
  pos_sub := by simp [s158σ]
  neg_sub := by
    intro i hi
    simp only [s158σ, mem_union, mem_product] at hi ⊢
    tauto
  X_sub := by
    intro r
    change ((s158σ C O T B V).req r).X ⊆ T ∪ B ∪ V
    fin_cases r <;> intro v hv <;> simp_all [s158σ, s158req]
  disj := by simp [s158σ]

/-- The product over the active requirements as a product over `Fin 4`. -/
lemma s158y_prod_act (v : Fin n) (f : Fin 4 → ℝ) :
    ∏ r ∈ (s158σ C O T B V).act v, f r =
      ∏ r : Fin 4, if v ∉ (s158req C O T B V r).O then f r else 1 := by
  exact Finset.prod_filter (s := (univ : Finset (Fin 4)))
    (fun r => v ∉ (s158req C O T B V r).O) f

lemma s158y_sum_act (v : Fin n) (f : Fin 4 → ℝ) :
    ∑ r ∈ (s158σ C O T B V).act v, f r =
      ∑ r : Fin 4, if v ∉ (s158req C O T B V r).O then f r else 0 := by
  exact Finset.sum_filter (s := (univ : Finset (Fin 4)))
    (fun r => v ∉ (s158req C O T B V r).O) f

end Basic

section Core

variable {C O T B V : Finset (Fin n)} {y a m : ℕ}

/-- At a point outside the support, the arrow sets of the four requirements are disjoint. -/
lemma s158y_H_disj (hTB : Disjoint T B) (hTV : Disjoint T V) (hBV : Disjoint B V)
    {v : Fin n} (hv : v ∉ T ∪ B ∪ V) (r r' : Fin 4) (hrr : r ≠ r') :
    Disjoint (((s158σ C O T B V).req r).H v) (((s158σ C O T B V).req r').H v) := by
  have hvX : ∀ r : Fin 4, v ∉ ((s158σ C O T B V).req r).X := fun r h => by
    rw [s158y_X] at h
    fin_cases r <;> simp_all [s158yX]
  refine gsm_H_disj _ _ (hvX r) fun ho => ?_
  rw [s158y_X, s158y_X]
  fin_cases r <;> fin_cases r' <;>
    simp_all [s158yX, s158σ, s158req, disjoint_comm]

/-- **The requirements of an outside point.** -/
theorem s158y_prE (hCO : Disjoint C O) (hTO : Disjoint T O)
    (hB : B ⊆ O) (hV : V ⊆ O) (hBV : Disjoint B V) (hT : T.card = y) (hBc : B.card = a)
    (hVc : V.card = m) {v : Fin n} (hv : v ∉ T ∪ B ∪ V) :
    pr (1 / 2) ((s158σ C O T B V).E v) = s158yG C O y a m v := by
  have hTB : Disjoint T B := disjoint_of_subset_right hB hTO
  have hTV : Disjoint T V := disjoint_of_subset_right hV hTO
  rw [gsm_pr_E_eq _ v fun r _ r' _ h => s158y_H_disj hTB hTV hBV hv r r' h]
  refine (s158y_prod_act v fun r => 1 - (1 - 1 / 2 : ℝ) ^ (s158req C O T B V r).X.card).trans ?_
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp only [Fin.prod_univ_four, s158y_req0, s158y_req1, s158y_req2, s158y_req3]
  simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or, not_and, not_not, hT, hBc, hVc]
  have hvT : v ∉ T := fun h => hv (by simp [h])
  have hvB : v ∉ B := fun h => hv (by simp [h])
  have hvV : v ∉ V := fun h => hv (by simp [h])
  unfold s158yG s158yE2 s158yE1
  by_cases hC : v ∈ C
  · have hO : v ∉ O := fun h => Finset.disjoint_left.1 hCO hC h
    simp [hC, hO]
  · by_cases hO : v ∈ O
    · simp [hC, hO, hvB, hvV]; ring
    · simp [hC, hO, hvB]

lemma s158y_card_neg (hTV : Disjoint T V) (hT : T.card = y) (hBc : B.card = a)
    (hVc : V.card = m) : (s158σ C O T B V).Neg.card = a * y + a * m := by
  change (B ×ˢ T ∪ B ×ˢ V).card = _
  rw [card_union_of_disjoint, card_product, card_product, hT, hBc, hVc]
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  simp only [mem_product] at h1 h2
  exact Finset.disjoint_left.1 hTV h1.2 h2.2

lemma s158y_prod_U (hCO : Disjoint C O) (hTO : Disjoint T O) (hTC : Disjoint T C)
    (hB : B ⊆ O) (hV : V ⊆ O) (hBV : Disjoint B V) (hT : T.card = y) (hBc : B.card = a)
    (hVc : V.card = m) :
    ∏ v ∈ T ∪ B ∪ V, s158yG C O y a m v = s158yE1 y a m ^ y * s158yE2 y a m ^ (a + m) := by
  have hTB : Disjoint T B := disjoint_of_subset_right hB hTO
  have hTV : Disjoint T V := disjoint_of_subset_right hV hTO
  rw [prod_union (disjoint_union_left.2 ⟨hTV, hBV⟩), prod_union hTB]
  have h1 : ∏ v ∈ T, s158yG C O y a m v = s158yE1 y a m ^ y := by
    rw [prod_congr rfl fun v hv => ?_, prod_const, hT]
    have h1 : v ∉ C := fun h => Finset.disjoint_left.1 hTC hv h
    have h2 : v ∉ O := fun h => Finset.disjoint_left.1 hTO hv h
    simp [s158yG, h1, h2]
  have h2 : ∀ X ⊆ O, ∏ v ∈ X, s158yG C O y a m v = s158yE2 y a m ^ X.card := fun X hX => by
    rw [prod_congr rfl fun v hv => ?_, prod_const]
    have h2 : v ∈ O := hX hv
    have h1 : v ∉ C := fun h => Finset.disjoint_left.1 hCO h h2
    simp [s158yG, h1, h2]
  rw [h1, h2 B hB, h2 V hV, hBc, hVc, pow_add]; ring

lemma s158y_E_pos (hy : 1 ≤ y) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    0 < s158yE2 y a m ∧ s158yE2 y a m ≤ s158yE1 y a m ∧ s158yE1 y a m ≤ 1 := by
  have h : ∀ k : ℕ, 1 ≤ k → 0 < 1 - (1 / 2 : ℝ) ^ k ∧ 1 - (1 / 2 : ℝ) ^ k ≤ 1 := fun k hk => by
    have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 2 := by norm_num
    exact ⟨by linarith, by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]⟩
  obtain ⟨y1, y2⟩ := h y hy
  obtain ⟨a1, a2⟩ := h a ha
  obtain ⟨m1, m2⟩ := h m hm
  unfold s158yE2 s158yE1
  refine ⟨by positivity, ?_, ?_⟩
  · have : 0 ≤ (1 - (1 / 2 : ℝ) ^ y) * (1 - (1 / 2 : ℝ) ^ a) * (1 - (1 / 2 : ℝ) ^ m) := by
      positivity
    nlinarith
  · have e1 : (1 - (1 / 2 : ℝ) ^ y) * (1 - (1 / 2 : ℝ) ^ a) ≤ 1 := by nlinarith
    nlinarith

lemma s158y_G_bounds (hy : 1 ≤ y) (ha : 1 ≤ a) (hm : 1 ≤ m) (v : Fin n) :
    s158yE2 y a m ≤ s158yG C O y a m v ∧ s158yG C O y a m v ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := s158y_E_pos hy ha hm
  unfold s158yG
  split_ifs <;> constructor <;> linarith

/-- **The core of a completion.** -/
theorem s158y_core (hCO : Disjoint C O) (hTO : Disjoint T O) (hTC : Disjoint T C)
    (hB : B ⊆ O) (hV : V ⊆ O) (hBV : Disjoint B V) (hT : T.card = y) (hBc : B.card = a)
    (hVc : V.card = m) (hy : 1 ≤ y) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    pr (1 / 2) (s158σ C O T B V).Core = s158yπ C O y a m := by
  have hTV : Disjoint T V := disjoint_of_subset_right hV hTO
  rw [gsm_pr_core _ s158y_valid, s158y_card_neg hTV hT hBc hVc]
  have hP : (s158σ C O T B V).Pos.card = 0 := rfl
  rw [hP, pow_zero, one_mul]
  have he : ∀ v ∈ univ \ (s158σ C O T B V).U, pr (1 / 2) ((s158σ C O T B V).E v) =
      s158yG C O y a m v := fun v hv =>
    s158y_prE hCO hTO hB hV hBV hT hBc hVc (mem_sdiff.1 hv).2
  rw [prod_congr rfl he]
  have hsplit := prod_sdiff (f := s158yG C O y a m) (subset_univ (s158σ C O T B V).U)
  change (∏ v ∈ univ \ (T ∪ B ∪ V), s158yG C O y a m v) *
    ∏ v ∈ T ∪ B ∪ V, s158yG C O y a m v = ∏ v, s158yG C O y a m v at hsplit
  rw [s158y_prod_U hCO hTO hTC hB hV hBV hT hBc hVc] at hsplit
  obtain ⟨h0, h1, -⟩ := s158y_E_pos hy ha hm
  have hpos : 0 < s158yE1 y a m ^ y * s158yE2 y a m ^ (a + m) := by
    have : 0 < s158yE1 y a m := by linarith
    positivity
  unfold s158yπ
  rw [← hsplit, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_div_assoc,
    mul_div_cancel_right₀ _ hpos.ne']
  rfl

/-- The facts about a completion used below. -/
def s158yOK (C O T B V : Finset (Fin n)) (y a m : ℕ) : Prop :=
  Disjoint T O ∧ Disjoint T C ∧ B ⊆ O ∧ V ⊆ O ∧ Disjoint B V ∧ T.card = y ∧ B.card = a ∧
    V.card = m

lemma s158y_ok_of_mem {R : Finset (Fin n)} (hRO : Disjoint R O) (hRC : Disjoint R C)
    {τ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)} (h : τ ∈ s158Comp R O y a m) :
    s158yOK C O τ.1 τ.2.1 τ.2.2 y a m := by
  simp only [s158Comp, mem_filter, mem_product, mem_powersetCard] at h
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, h7⟩ := h
  exact ⟨disjoint_of_subset_left h1 hRO, disjoint_of_subset_left h1 hRC, h3, h5, h7, h2, h4, h6⟩

lemma s158y_card_X (hT : T.card = y) (hBc : B.card = a) (hVc : V.card = m) (hya : y ≤ a)
    (hym : y ≤ m) (r : Fin 4) : y ≤ (s158yX T B V r).card := by
  fin_cases r <;> simp [s158yX, hT, hBc, hVc, hya, hym]

/-- At an active requirement no arrow is prescribed absent. -/
lemma s158y_H_neg (hTO : Disjoint T O) (_hV : V ⊆ O) (hBV : Disjoint B V) (hB : B ⊆ O)
    (r : Fin 4) (v : Fin n) (hr : v ∉ (s158req C O T B V r).O) :
    Disjoint ((s158req C O T B V r).H v) (B ×ˢ T ∪ B ×ˢ V) := by
  have hTO' : ∀ x ∈ T, x ∉ O := fun x hx h => Finset.disjoint_left.1 hTO hx h
  have hBV' : ∀ x ∈ B, x ∉ V := fun x hx h => Finset.disjoint_left.1 hBV hx h
  have hBT' : ∀ x ∈ B, x ∉ T := fun x hx h => hTO' x h (hB hx)
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  simp only [mem_union, mem_product] at h2
  fin_cases r <;> simp only [s158req, Req.H] at hr h1 <;>
    simp_all [mem_union, mem_sdiff]

/-- **One completion, from below.** -/
theorem s158y_holds_ge (hCO : Disjoint C O) (hok : s158yOK C O T B V y a m) (hy : 1 ≤ y)
    (hya : y ≤ a) (hym : y ≤ m) :
    s158yπ C O y a m * (1 - 4 * (y + a + m) * (1 / 2 : ℝ) ^ y) ≤
      pr (1 / 2) (s158σ C O T B V).Holds := by
  obtain ⟨hTO, hTC, hB, hV, hBV, hT, hBc, hVc⟩ := hok
  have h := gsm_pr_holds_ge (p := 1 / 2) (by norm_num) (by norm_num) _
    (s158y_valid (C := C) (O := O) (T := T) (B := B) (V := V))
  rw [s158y_core hCO hTO hTC hB hV hBV hT hBc hVc hy (hy.trans hya) (hy.trans hym)] at h
  refine le_trans ?_ h
  have hπ : 0 ≤ s158yπ C O y a m := by
    obtain ⟨h0, h1, -⟩ := s158y_E_pos hy (hy.trans hya) (hy.trans hym)
    unfold s158yπ
    have hG : ∀ v, 0 ≤ s158yG C O y a m v := fun v =>
      (h0.le.trans (s158y_G_bounds hy (hy.trans hya) (hy.trans hym) v).1)
    have : 0 < s158yE1 y a m := by linarith
    have := Finset.prod_nonneg fun v (_ : v ∈ univ) => (hG v)
    positivity
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hπ
  have hs : ∀ v ∈ (s158σ C O T B V).U, ∑ r ∈ (s158σ C O T B V).act v,
      (1 - 1 / 2 : ℝ) ^ (((s158σ C O T B V).req r).H v \
        ((s158σ C O T B V).Pos ∪ (s158σ C O T B V).Neg)).card ≤ 4 * (1 / 2 : ℝ) ^ y := by
    intro v _
    refine (s158y_sum_act v (fun r => (1 - 1 / 2 : ℝ) ^ ((s158req C O T B V r).H v \
      ((∅ : Finset (Fin n × Fin n)) ∪ (B ×ˢ T ∪ B ×ˢ V))).card)).trans_le ?_
    calc ∑ r : Fin 4, (if v ∉ (s158req C O T B V r).O then (1 - 1 / 2 : ℝ) ^
          ((s158req C O T B V r).H v \ ((∅ : Finset (Fin n × Fin n)) ∪
            (B ×ˢ T ∪ B ×ˢ V))).card else 0)
        ≤ ∑ _r : Fin 4, (1 / 2 : ℝ) ^ y := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hr : v ∈ (s158req C O T B V r).O
          · simp only [hr, not_true_eq_false, ↓reduceIte]; positivity
          · simp only [hr, not_false_eq_true, ↓reduceIte]
            rw [empty_union, sdiff_eq_self_of_disjoint (s158y_H_neg hTO hV hBV hB r v hr),
              Req.card_H, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
            refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
            have := s158y_card_X hT hBc hVc hya hym r
            have e : (s158req C O T B V r).X = s158yX T B V r := by fin_cases r <;> rfl
            rw [e]; exact this
      _ = 4 * (1 / 2 : ℝ) ^ y := by simp
  calc ∑ v ∈ (s158σ C O T B V).U, ∑ r ∈ (s158σ C O T B V).act v,
        (1 - 1 / 2 : ℝ) ^ (((s158σ C O T B V).req r).H v \
          ((s158σ C O T B V).Pos ∪ (s158σ C O T B V).Neg)).card
      ≤ ∑ _v ∈ (s158σ C O T B V).U, 4 * (1 / 2 : ℝ) ^ y := Finset.sum_le_sum hs
    _ = (T ∪ B ∪ V).card * (4 * (1 / 2 : ℝ) ^ y) := by rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ (y + a + m : ℝ) * (4 * (1 / 2 : ℝ) ^ y) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 := card_union_le (T ∪ B) V
        have h2 := card_union_le T B
        have : (T ∪ B ∪ V).card ≤ y + a + m := by omega
        exact_mod_cast this
    _ = 4 * (y + a + m) * (1 / 2 : ℝ) ^ y := by ring

end Core

section Pair

variable {C O T B V T' B' V' : Finset (Fin n)} {y a m : ℕ}

/-- At a point outside both requirement sets, `|X ∪ X'| ≤ |H_v ∪ H'_v|`. -/
lemma s158y_card_XX (ρ ρ' : Req n) {v : Fin n} (hv : v ∉ ρ.X) (hv' : v ∉ ρ'.X) :
    (ρ.X ∪ ρ'.X).card ≤ (ρ.H v ∪ ρ'.H v).card := by
  classical
  let f : Fin n × Fin n → Fin n := fun i => if i.1 = v then i.2 else i.1
  have hsub : ρ.X ∪ ρ'.X ⊆ (ρ.H v ∪ ρ'.H v).image f := by
    have key : ∀ (σ : Req n), v ∉ σ.X → ∀ x ∈ σ.X, ∃ i ∈ σ.H v, f i = x := by
      intro σ hσ x hx
      unfold Req.H
      cases hσo : σ.out
      · refine ⟨(x, v), by simp [hx], ?_⟩
        have : x ≠ v := fun h => hσ (h ▸ hx)
        simp [f, this]
      · exact ⟨(v, x), by simp [hx], by simp [f]⟩
    intro x hx
    rw [mem_image]
    rcases mem_union.1 hx with h | h
    · obtain ⟨i, hi, e⟩ := key ρ hv x h
      exact ⟨i, mem_union_left _ hi, e⟩
    · obtain ⟨i, hi, e⟩ := key ρ' hv' x h
      exact ⟨i, mem_union_right _ hi, e⟩
  exact (card_le_card hsub).trans card_image_le

lemma s158y_pow_union (X Y : Finset (Fin n)) :
    (1 / 2 : ℝ) ^ (X ∪ Y).card = (1 / 2 : ℝ) ^ X.card * (1 / 2 : ℝ) ^ Y.card *
        2 ^ (X ∩ Y).card := by
  have h := card_union_add_card_inter X Y
  have e : (1 / 2 : ℝ) ^ X.card * (1 / 2 : ℝ) ^ Y.card =
      (1 / 2 : ℝ) ^ (X ∪ Y).card * (1 / 2 : ℝ) ^ (X ∩ Y).card := by
    rw [← pow_add, ← pow_add, h]
  rw [e, mul_assoc, ← mul_pow]; norm_num

/-- `Δ` by the cells. -/
lemma s158y_delta_eq (hTO : Disjoint T O) (hT'O : Disjoint T' O) (hB : B ⊆ O) (hV : V ⊆ O)
    (hB' : B' ⊆ O) (hV' : V' ⊆ O) (hT : T.card = y) (hBc : B.card = a) (hVc : V.card = m)
    (hT' : T'.card = y) (hBc' : B'.card = a) (hVc' : V'.card = m) :
    ∑ r : Fin 4, ∑ r' : Fin 4, (1 / 2 : ℝ) ^ (s158yX T B V r ∪ s158yX T' B' V' r').card =
      s158yΔ y a m (T ∩ T').card (B ∩ B').card (B ∩ V').card (V ∩ B').card (V ∩ V').card := by
  have d1 : (T ∩ B').card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]; exact disjoint_of_subset_right hB' hTO
  have d2 : (T ∩ V').card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]; exact disjoint_of_subset_right hV' hTO
  have d3 : (B ∩ T').card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact disjoint_comm.1 (disjoint_of_subset_right hB hT'O)
  have d4 : (V ∩ T').card = 0 := by
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact disjoint_comm.1 (disjoint_of_subset_right hV hT'O)
  simp only [Fin.sum_univ_four, s158yX, s158y_pow_union, d1, d2, d3, d4, hT, hBc, hVc,
    hT', hBc', hVc', pow_zero, mul_one]
  unfold s158yΔ
  ring

/-- `δ_v ≤ Δ` at a point outside both supports. -/
lemma s158y_delta_le {v : Fin n} (hv : v ∉ T ∪ B ∪ V) (hv' : v ∉ T' ∪ B' ∪ V') :
    gsm_delta (1 / 2) (s158σ C O T B V) (s158σ C O T' B' V') v ≤
      ∑ r : Fin 4, ∑ r' : Fin 4, (1 / 2 : ℝ) ^ (s158yX T B V r ∪ s158yX T' B' V' r').card := by
  have hX : ∀ r : Fin 4, v ∉ s158yX T B V r := fun r h => by
    fin_cases r <;> simp_all [s158yX]
  have hX' : ∀ r : Fin 4, v ∉ s158yX T' B' V' r := fun r h => by
    fin_cases r <;> simp_all [s158yX]
  have eX : ∀ (T B V : Finset (Fin n)) (r : Fin 4), (s158req C O T B V r).X = s158yX T B V r :=
    fun T B V r => by fin_cases r <;> rfl
  have key : ∀ r r' : Fin 4, (1 - 1 / 2 : ℝ) ^ ((s158req C O T B V r).H v ∪
      (s158req C O T' B' V' r').H v).card ≤
      (1 / 2 : ℝ) ^ (s158yX T B V r ∪ s158yX T' B' V' r').card := by
    intro r r'
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have := s158y_card_XX (s158req C O T B V r) (s158req C O T' B' V' r') (v := v)
      (by rw [eX]; exact hX r) (by rw [eX]; exact hX' r')
    rwa [eX, eX] at this
  unfold gsm_delta
  refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ =>
    Finset.sum_nonneg fun r' _ => by positivity).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r' _ _ =>
    by positivity).trans ?_
  exact Finset.sum_le_sum fun r' _ => key r r'

/-- `Pr(E_v) ≥ 1/2` for every point. -/
lemma s158y_prE_half (hT : T.card = y) (hBc : B.card = a) (hVc : V.card = m) (hy : 3 ≤ y)
    (hya : y ≤ a) (hym : y ≤ m) (v : Fin n) :
    1 / 2 ≤ pr (1 / 2) ((s158σ C O T B V).E v) := by
  refine le_trans ?_ (gsm_pr_E_ge (by norm_num) (by norm_num) _ v)
  have hs : ∑ r ∈ (s158σ C O T B V).act v,
      (1 - 1 / 2 : ℝ) ^ ((s158σ C O T B V).req r).X.card ≤ 1 / 2 := by
    refine (s158y_sum_act v (fun r => (1 - 1 / 2 : ℝ) ^ (s158req C O T B V r).X.card)).trans_le
      ?_
    have hq : (1 / 2 : ℝ) ^ y ≤ 1 / 8 := by
      calc (1 / 2 : ℝ) ^ y ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hy
        _ = 1 / 8 := by norm_num
    calc ∑ r : Fin 4, (if v ∉ (s158req C O T B V r).O then
          (1 - 1 / 2 : ℝ) ^ (s158req C O T B V r).X.card else 0)
        ≤ ∑ _r : Fin 4, (1 / 2 : ℝ) ^ y := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hr : v ∈ (s158req C O T B V r).O
          · simp only [hr, not_true_eq_false, ↓reduceIte]; positivity
          · simp only [hr, not_false_eq_true, ↓reduceIte]
            rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
            refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
            have e : (s158req C O T B V r).X = s158yX T B V r := by fin_cases r <;> rfl
            rw [e]; exact s158y_card_X hT hBc hVc hya hym r
      _ ≤ 1 / 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          linarith
  linarith

/-- `|Neg ∩ Neg'| ≤ |B ∩ B'| (|T ∩ T'| + |V ∩ V'|)`. -/
lemma s158y_card_negneg (hTO : Disjoint T O) (hT'O : Disjoint T' O) (hV : V ⊆ O)
    (hV' : V' ⊆ O) :
    ((s158σ C O T B V).Neg ∩ (s158σ C O T' B' V').Neg).card ≤
      (B ∩ B').card * ((T ∩ T').card + (V ∩ V').card) := by
  have hsub : (s158σ C O T B V).Neg ∩ (s158σ C O T' B' V').Neg ⊆
      (B ∩ B') ×ˢ ((T ∩ T') ∪ (V ∩ V')) := by
    rintro ⟨i, k⟩ h
    change (i, k) ∈ (B ×ˢ T ∪ B ×ˢ V) ∩ (B' ×ˢ T' ∪ B' ×ˢ V') at h
    simp only [mem_inter, mem_union, mem_product] at h ⊢
    have h1 : k ∈ T → k ∉ V' := fun h1 h2 => Finset.disjoint_left.1 hTO h1 (hV' h2)
    have h2 : k ∈ V → k ∉ T' := fun h2 h3 => Finset.disjoint_left.1 hT'O h3 (hV h2)
    tauto
  refine (card_le_card hsub).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_left _ (card_union_le _ _)

/-- **Two completions.** -/
theorem s158y_pair_le (hCO : Disjoint C O) (hok : s158yOK C O T B V y a m)
    (hok' : s158yOK C O T' B' V' y a m) (hy : 3 ≤ y) (hya : y ≤ a) (hym : y ≤ m) :
    pr (1 / 2) (fun x => (s158σ C O T B V).Holds x ∧ (s158σ C O T' B' V').Holds x) ≤
      s158yπ C O y a m ^ 2 * 2 ^ ((B ∩ B').card * ((T ∩ T').card + (V ∩ V').card)) *
        Real.exp (n * s158yΔ y a m (T ∩ T').card (B ∩ B').card (B ∩ V').card (V ∩ B').card
          (V ∩ V').card / s158yE2 y a m ^ 2) / s158yE2 y a m ^ (2 * (y + a + m)) := by
  obtain ⟨hTO, hTC, hB, hV, hBV, hT, hBc, hVc⟩ := hok
  obtain ⟨hT'O, hT'C, hB', hV', hB'V', hT', hBc', hVc'⟩ := hok'
  have hy1 : 1 ≤ y := by omega
  have ha1 : 1 ≤ a := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hE0, hE1, hE2⟩ := s158y_E_pos hy1 ha1 hm1
  set σ := s158σ C O T B V
  set σ' := s158σ C O T' B' V'
  set E2 := s158yE2 y a m
  set G := s158yG C O y a m
  have he : ∀ v, 0 < pr (1 / 2) (σ.E v) := fun v =>
    lt_of_lt_of_le (by norm_num) (s158y_prE_half hT hBc hVc hy hya hym v)
  have he' : ∀ v, 0 < pr (1 / 2) (σ'.E v) := fun v =>
    lt_of_lt_of_le (by norm_num) (s158y_prE_half hT' hBc' hVc' hy hya hym v)
  have h := gsm_pr_pair_ratio (by norm_num) (by norm_num) σ σ' s158y_valid s158y_valid he he'
  rw [s158y_core hCO hTO hTC hB hV hBV hT hBc hVc hy1 ha1 hm1,
    s158y_core hCO hT'O hT'C hB' hV' hB'V' hT' hBc' hVc' hy1 ha1 hm1] at h
  refine h.trans ?_
  set π := s158yπ C O y a m
  have hπ : 0 ≤ π := by
    unfold π s158yπ
    have hG : ∀ v, 0 ≤ G v := fun v => (hE0.le.trans (s158y_G_bounds hy1 ha1 hm1 v).1)
    have : 0 < s158yE1 y a m := by linarith
    have := Finset.prod_nonneg fun v (_ : v ∈ univ) => (hG v)
    positivity
  -- the overlap factor
  have hpos : ((1 / 2 : ℝ) ^ (σ.Pos ∩ σ'.Pos).card)⁻¹ = 1 := by
    have : (σ.Pos ∩ σ'.Pos).card = 0 := by simp [σ, σ', s158σ]
    rw [this, pow_zero, inv_one]
  have hneg : ((1 - 1 / 2 : ℝ) ^ (σ.Neg ∩ σ'.Neg).card)⁻¹ ≤
      2 ^ ((B ∩ B').card * ((T ∩ T').card + (V ∩ V').card)) := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow, inv_inv]
    exact pow_le_pow_right₀ (by norm_num) (s158y_card_negneg hTO hT'O hV hV')
  -- the outside points
  set Δ := s158yΔ y a m (T ∩ T').card (B ∩ B').card (B ∩ V').card (V ∩ B').card (V ∩ V').card
  have hΔ0 : 0 ≤ Δ := by unfold Δ s158yΔ; positivity
  have hout : ∏ v ∈ univ \ (σ.U ∪ σ'.U),
      (1 + gsm_delta (1 / 2) σ σ' v / (pr (1 / 2) (σ.E v) * pr (1 / 2) (σ'.E v))) ≤
      Real.exp (n * Δ / E2 ^ 2) := by
    have hf : ∀ v ∈ univ \ (σ.U ∪ σ'.U),
        1 + gsm_delta (1 / 2) σ σ' v / (pr (1 / 2) (σ.E v) * pr (1 / 2) (σ'.E v)) ≤
          Real.exp (Δ / E2 ^ 2) := by
      intro v hv
      have hv1 : v ∉ T ∪ B ∪ V := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
      have hv2 : v ∉ T' ∪ B' ∪ V' := fun h => (mem_sdiff.1 hv).2 (mem_union_right _ h)
      rw [s158y_prE hCO hTO hB hV hBV hT hBc hVc hv1,
        s158y_prE hCO hT'O hB' hV' hB'V' hT' hBc' hVc' hv2]
      have hd := s158y_delta_le (C := C) (O := O) hv1 hv2
      rw [s158y_delta_eq hTO hT'O hB hV hB' hV' hT hBc hVc hT' hBc' hVc'] at hd
      have hd0 := gsm_delta_nonneg (p := 1 / 2) (by norm_num) σ σ' v
      have hG := s158y_G_bounds (C := C) (O := O) hy1 ha1 hm1 v
      have hGG : E2 ^ 2 ≤ G v * G v := by nlinarith
      have hE2sq : 0 < E2 ^ 2 := by positivity
      calc 1 + gsm_delta (1 / 2) σ σ' v / (G v * G v)
          ≤ 1 + Δ / E2 ^ 2 := by
            gcongr
      _ ≤ Real.exp (Δ / E2 ^ 2) := by
            have := Real.add_one_le_exp (Δ / E2 ^ 2); linarith
    calc ∏ v ∈ univ \ (σ.U ∪ σ'.U),
          (1 + gsm_delta (1 / 2) σ σ' v / (pr (1 / 2) (σ.E v) * pr (1 / 2) (σ'.E v)))
        ≤ ∏ _v ∈ univ \ (σ.U ∪ σ'.U), Real.exp (Δ / E2 ^ 2) :=
          Finset.prod_le_prod₀ (fun v _ => by
            have := gsm_delta_nonneg (p := 1 / 2) (by norm_num) σ σ' v
            have := he v; have := he' v
            positivity) hf
      _ = Real.exp (Δ / E2 ^ 2) ^ (univ \ (σ.U ∪ σ'.U)).card := prod_const _
      _ ≤ Real.exp (Δ / E2 ^ 2) ^ n := by
          refine pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ?_
          exact (card_le_univ _).trans (by simp)
      _ = Real.exp (n * Δ / E2 ^ 2) := by
          rw [← Real.exp_natCast_mul]; ring_nf
  -- the points of one support only
  have hden : ∀ (U U' : Finset (Fin n)) (σ0 : Spec n), U'.card ≤ y + a + m →
      (∀ v ∈ U' \ U, E2 ≤ pr (1 / 2) (σ0.E v)) →
      E2 ^ (y + a + m) ≤ ∏ v ∈ U' \ U, pr (1 / 2) (σ0.E v) := by
    intro U U' σ0 hc hle
    have h1 := Finset.prod_le_prod₀ (fun _ _ => hE0.le) hle
    rw [prod_const] at h1
    refine le_trans ?_ h1
    exact pow_le_pow_of_le_one hE0.le (hE1.trans hE2)
      ((card_le_card sdiff_subset).trans hc)
  have hcard : ∀ T B V : Finset (Fin n), T.card = y → B.card = a → V.card = m →
      (T ∪ B ∪ V).card ≤ y + a + m := fun T B V h1 h2 h3 => by
    have := card_union_le (T ∪ B) V
    have := card_union_le T B
    omega
  have hd1 := hden σ.U σ'.U σ (hcard T' B' V' hT' hBc' hVc') fun v hv => by
    have hv1 : v ∉ T ∪ B ∪ V := (mem_sdiff.1 hv).2
    rw [s158y_prE hCO hTO hB hV hBV hT hBc hVc hv1]
    exact (s158y_G_bounds hy1 ha1 hm1 v).1
  have hd2 := hden σ'.U σ.U σ' (hcard T B V hT hBc hVc) fun v hv => by
    have hv1 : v ∉ T' ∪ B' ∪ V' := (mem_sdiff.1 hv).2
    rw [s158y_prE hCO hT'O hB' hV' hB'V' hT' hBc' hVc' hv1]
    exact (s158y_G_bounds hy1 ha1 hm1 v).1
  have hP0 : 0 ≤ ∏ v ∈ univ \ (σ.U ∪ σ'.U),
      (1 + gsm_delta (1 / 2) σ σ' v / (pr (1 / 2) (σ.E v) * pr (1 / 2) (σ'.E v))) :=
    Finset.prod_nonneg fun v _ => by
      have := gsm_delta_nonneg (p := 1 / 2) (by norm_num) σ σ' v
      have := he v; have := he' v
      positivity
  have hEp : 0 < E2 ^ (y + a + m) := pow_pos hE0 _
  rw [hpos, one_mul]
  have e2 : E2 ^ (2 * (y + a + m)) = E2 ^ (y + a + m) * E2 ^ (y + a + m) := by
    rw [two_mul, pow_add]
  rw [e2]
  have hN0 : 0 ≤ ((1 - 1 / 2 : ℝ) ^ (σ.Neg ∩ σ'.Neg).card)⁻¹ := by positivity
  have hq1 := hEp.le.trans hd1
  have hq2 := hEp.le.trans hd2
  calc π * π * ((1 - 1 / 2 : ℝ) ^ (σ.Neg ∩ σ'.Neg).card)⁻¹ *
        (∏ v ∈ univ \ (σ.U ∪ σ'.U),
          (1 + gsm_delta (1 / 2) σ σ' v / (pr (1 / 2) (σ.E v) * pr (1 / 2) (σ'.E v)))) /
        ((∏ v ∈ σ'.U \ σ.U, pr (1 / 2) (σ.E v)) * ∏ v ∈ σ.U \ σ'.U, pr (1 / 2) (σ'.E v))
      ≤ π * π * ((1 - 1 / 2 : ℝ) ^ (σ.Neg ∩ σ'.Neg).card)⁻¹ *
        (∏ v ∈ univ \ (σ.U ∪ σ'.U),
          (1 + gsm_delta (1 / 2) σ σ' v / (pr (1 / 2) (σ.E v) * pr (1 / 2) (σ'.E v)))) /
        (E2 ^ (y + a + m) * E2 ^ (y + a + m)) := by
        gcongr
    _ ≤ π ^ 2 * 2 ^ ((B ∩ B').card * ((T ∩ T').card + (V ∩ V').card)) *
        Real.exp (n * Δ / E2 ^ 2) / (E2 ^ (y + a + m) * E2 ^ (y + a + m)) := by
        rw [sq]
        gcongr

end Pair

end Modal.Random
