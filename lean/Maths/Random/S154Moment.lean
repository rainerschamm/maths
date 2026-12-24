import Maths.Random.S154Pair

/-!
# S154, part 3: the second moment (a finite inequality)

`N` counts the configurations `(V, X)` (`V ⊆ D` of size `v`, `X ⊆ O` of size `xs`) whose event
`s154G` holds. Pairs are close when `|V \ V'| < j₀` and far otherwise.

* `s154_close_le`: for one configuration, the close pairs contribute at most `K π`, where `K`
  bounds the number of close `V'` (for each `V'` at most one `X'` is good, `s154_G_unique`).
* `s154_far_le`: for `V, V'` far, `∑_{X, X'} Pr(G ∧ G') ≤ C(|O|, xs)² π₀² F`, with
  `F = exp(2 n q² B/(1-q)²) exp(xs² B/(|O|+1-xs)) / (1-q)^{2 xs}` and `B ≥ 2^{v - j₀}`.
* `s154_pr_ge` (**the second moment**): `Pr(Ev) ≥ 1/(K/E + F/C²)`, `E = E[N]`,
  `C = (1 - 2^{-xs})^{n-v}`, by Paley–Zygmund (`gsm_pz`).
-/

namespace Modal.Random

open Finset Modal.S045 Modal.GenSM

variable {n : ℕ}

/-- The leaf part of the probability of one configuration. -/
noncomputable def s154π₀ (n t v o xs : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ v) ^ (n - t) * (((1 / 2 : ℝ) ^ v) ^ xs * (1 - (1 / 2 : ℝ) ^ v) ^ (o - xs))

/-- The (C) factor. -/
noncomputable def s154Cc (n v xs : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ xs) ^ (n - v)

/-- The far factor. -/
noncomputable def s154F (n v o xs : ℕ) (B : ℝ) : ℝ :=
  Real.exp (2 * n * (((1 / 2 : ℝ) ^ v) ^ 2 * B / (1 - (1 / 2 : ℝ) ^ v) ^ 2)) *
    Real.exp ((xs : ℝ) ^ 2 * B / ((o + 1 - xs : ℕ) : ℝ)) / (1 - (1 / 2 : ℝ) ^ v) ^ (2 * xs)

lemma s154_card_compl (V : Finset (Fin n)) : (univ \ V).card = n - V.card := by
  rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]

/-- The probability of one configuration. -/
lemma s154_pr_cfg {D T O V X : Finset (Fin n)} {v xs : ℕ} (hDO : Disjoint D O) (hV : V ⊆ D)
    (hVc : V.card = v) (hX : X ⊆ O) (hXc : X.card = xs) :
    pr (1 / 2) (s154G T O (V, X)) = s154π₀ n T.card v O.card xs * s154Cc n v xs := by
  rw [s154_pr_G (hDO.mono_left hV) hX, s154_card_compl, s154_card_compl, hVc, hXc]
  rfl

section Moment

variable {D T O : Finset (Fin n)} {v xs j₀ : ℕ}

/-- The close pairs of one configuration. -/
theorem s154_close_le {V X : Finset (Fin n)} (hDO : Disjoint D O) (hV : V ⊆ D) (hVc : V.card = v)
    (hX : X ⊆ O) (hXc : X.card = xs) :
    ∑ V' ∈ (powersetCard v D).filter (fun V' => (V \ V').card < j₀),
      ∑ X' ∈ powersetCard xs O, pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x)
      ≤ (((powersetCard v D).filter (fun V' => (V \ V').card < j₀)).card : ℝ) *
        (s154π₀ n T.card v O.card xs * s154Cc n v xs) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun V' _ => ?_
  have h := s062_sum_uniq (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (powersetCard xs O)
    (s154G T O (V, X)) (fun _ => True) (fun X' => s154G T O (V', X'))
    (fun x X₁ h₁ X₂ h₂ g₁ g₂ => s154_G_unique (mem_powersetCard.1 h₁).1
      (mem_powersetCard.1 h₂).1 g₁ g₂) (fun _ _ _ _ => trivial)
  refine h.trans (le_of_eq ?_)
  rw [← s154_pr_cfg hDO hV hVc hX hXc]
  exact pr_congr fun x => ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- The far pairs of two subsets `V, V'`. -/
theorem s154_far_le {V V' : Finset (Fin n)} {B : ℝ} (hDO : Disjoint D O) (hV : V ⊆ D)
    (hV' : V' ⊆ D) (hVc : V.card = v) (hV'c : V'.card = v) (hxo : xs ≤ O.card)
    (hq : (1 / 2 : ℝ) ^ v ≤ 1 / 2) (hfar : j₀ ≤ (V \ V').card) (hB : (2 : ℝ) ^ (v - j₀) ≤ B) :
    ∑ X ∈ powersetCard xs O, ∑ X' ∈ powersetCard xs O,
      pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x) ≤
      ((O.card.choose xs : ℝ) * s154π₀ n T.card v O.card xs) ^ 2 * s154F n v O.card xs B := by
  classical
  have hq0 : 0 < ((1 / 2 : ℝ) ^ v) := by positivity
  have h1q : 0 < 1 - ((1 / 2 : ℝ) ^ v) := by linarith
  have hi : (V ∩ V').card ≤ v - j₀ := by
    have := card_sdiff_add_card_inter V V'
    omega
  have h2i : (2 : ℝ) ^ (V ∩ V').card ≤ B := (pow_le_pow_right₀ (by norm_num) hi).trans hB
  have hpi : ∀ X ∈ powersetCard xs O, ∀ X' ∈ powersetCard xs O,
      pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x) ≤
      Real.exp (2 * n * (((1 / 2 : ℝ) ^ v) ^ 2 * B / (1 - ((1 / 2 : ℝ) ^ v)) ^ 2)) *
        s154π₀ n T.card v O.card xs ^ 2 *
        ((2 : ℝ) ^ (V ∩ V').card) ^ (X ∩ X').card / (1 - ((1 / 2 : ℝ) ^ v)) ^ (2 * xs) := by
    intro X hX X' hX'
    obtain ⟨hXs, hXc⟩ := mem_powersetCard.1 hX
    obtain ⟨hX's, hX'c⟩ := mem_powersetCard.1 hX'
    refine (s154_pair_le (T := T) hDO hV hV' hVc hV'c hXs hX's hXc hX'c hq).trans ?_
    have e : (1 - (1 / 2 : ℝ) ^ v) ^ (univ \ T).card * (((1 / 2 : ℝ) ^ v) ^ xs *
        (1 - (1 / 2 : ℝ) ^ v) ^ (O.card - xs)) =
        s154π₀ n T.card v O.card xs := by
      rw [s154π₀, s154_card_compl]
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (sq_nonneg _)) (by positivity)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  set c₀ := Real.exp (2 * n * (((1 / 2 : ℝ) ^ v) ^ 2 * B / (1 - ((1 / 2 : ℝ) ^ v)) ^ 2)) *
    s154π₀ n T.card v O.card xs ^ 2 /
    (1 - ((1 / 2 : ℝ) ^ v)) ^ (2 * xs) with hc₀
  have hc0 : 0 ≤ c₀ := by
    rw [hc₀]; refine div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by positivity)
  calc ∑ X ∈ powersetCard xs O, ∑ X' ∈ powersetCard xs O,
        pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x)
      ≤ ∑ X ∈ powersetCard xs O, ∑ X' ∈ powersetCard xs O,
          c₀ * ((2 : ℝ) ^ (V ∩ V').card) ^ (X ∩ X').card :=
        sum_le_sum fun X hX => sum_le_sum fun X' hX' => (hpi X hX X' hX').trans
          (le_of_eq (by rw [hc₀]; ring))
    _ = c₀ * ∑ X ∈ powersetCard xs O, ∑ X' ∈ powersetCard xs O,
          ((2 : ℝ) ^ (V ∩ V').card) ^ (X ∩ X').card := by
        rw [mul_sum]; exact sum_congr rfl fun X _ => by rw [mul_sum]
    _ ≤ c₀ * ∑ _X ∈ powersetCard xs O, (O.card.choose xs : ℝ) *
          Real.exp ((xs : ℝ) ^ 2 * B / ((O.card + 1 - xs : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun X hX => ?_) hc0
        obtain ⟨hXs, hXc⟩ := mem_powersetCard.1 hX
        refine (s154_sum_X' hXs hXc hxo).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _))
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2i (sq_nonneg _)) ?_
        exact Nat.cast_nonneg _
    _ = _ := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, hc₀, s154F]
        ring

/-- The count of the configurations. -/
lemma s154_card_cfg (D O : Finset (Fin n)) (v xs : ℕ) :
    (s154Cfg D O v xs).card = D.card.choose v * O.card.choose xs := by
  rw [s154Cfg, card_product, card_powersetCard, card_powersetCard]

/-- **The second moment**: `Pr(Ev) ≥ 1/(K/E + F/C²)`. -/
theorem s154_pr_ge {K B : ℝ} (hDO : Disjoint D O) (hxo : xs ≤ O.card)
    (hq : (1 / 2 : ℝ) ^ v ≤ 1 / 2) (hB : (2 : ℝ) ^ (v - j₀) ≤ B)
    (hK : ∀ V ∈ powersetCard v D,
      (((powersetCard v D).filter (fun V' => (V \ V').card < j₀)).card : ℝ) ≤ K)
    (hE : 0 < (D.card.choose v : ℝ) * O.card.choose xs *
      (s154π₀ n T.card v O.card xs * s154Cc n v xs)) :
    1 / (K / ((D.card.choose v : ℝ) * O.card.choose xs *
        (s154π₀ n T.card v O.card xs * s154Cc n v xs)) +
      s154F n v O.card xs B / s154Cc n v xs ^ 2) ≤ pr (1 / 2) (s154Ev D T O v xs) := by
  classical
  set π₀ := s154π₀ n T.card v O.card xs
  set Cc := s154Cc n v xs
  set F := s154F n v O.card xs B
  set E := (D.card.choose v : ℝ) * O.card.choose xs * (π₀ * Cc) with hEdef
  set C := s154Cfg D O v xs
  set W := gsm_W C (fun _ => (1 : ℝ)) (s154G T O)
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hprc : ∀ c ∈ C, pr (1 / 2) (s154G T O c) = π₀ * Cc := by
    rintro ⟨V, X⟩ hc
    obtain ⟨hV, hX⟩ := mem_product.1 hc
    obtain ⟨hVs, hVc⟩ := mem_powersetCard.1 hV
    obtain ⟨hXs, hXc⟩ := mem_powersetCard.1 hX
    exact s154_pr_cfg hDO hVs hVc hXs hXc
  have hEW : ex (1 / 2) W = E := by
    rw [gsm_ex_W, sum_congr rfl fun c hc => by rw [hprc c hc, one_mul], sum_const,
      s154_card_cfg, nsmul_eq_mul, hEdef]
    push_cast; ring
  have hCc0 : 0 < Cc := by
    by_contra h
    have hCc : Cc = 0 := le_antisymm (not_lt.1 h) (by
      simp only [Cc, s154Cc]
      have h12 : (1 / 2 : ℝ) ^ xs ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) _)
    rw [hEdef, hCc, mul_zero, mul_zero] at hE
    exact lt_irrefl _ hE
  -- the second moment
  have hW2 : ex (1 / 2) (fun x => W x ^ 2) ≤ K * E + E ^ 2 * (F / Cc ^ 2) := by
    rw [gsm_ex_W_sq]
    simp only [one_mul]
    have hrow : ∀ c ∈ C, ∑ c' ∈ C, pr (1 / 2) (fun x => s154G T O c x ∧ s154G T O c' x) =
        ∑ V' ∈ (powersetCard v D).filter (fun V' => (c.1 \ V').card < j₀),
          ∑ X' ∈ powersetCard xs O, pr (1 / 2) (fun x => s154G T O c x ∧ s154G T O (V', X') x)
        + ∑ V' ∈ (powersetCard v D).filter (fun V' => ¬ (c.1 \ V').card < j₀),
          ∑ X' ∈ powersetCard xs O, pr (1 / 2) (fun x => s154G T O c x ∧ s154G T O (V', X') x)
        := fun c _ => by
      rw [sum_filter_add_sum_filter_not, show C = powersetCard v D ×ˢ powersetCard xs O from rfl,
        sum_product]
    rw [sum_congr rfl hrow, sum_add_distrib]
    refine add_le_add ?_ ?_
    · calc ∑ c ∈ C, ∑ V' ∈ (powersetCard v D).filter (fun V' => (c.1 \ V').card < j₀),
            ∑ X' ∈ powersetCard xs O, pr (1 / 2) (fun x => s154G T O c x ∧ s154G T O (V', X') x)
          ≤ ∑ _c ∈ C, K * (π₀ * Cc) := by
            refine sum_le_sum fun ⟨V, X⟩ hc => ?_
            obtain ⟨hV, hX⟩ := mem_product.1 hc
            obtain ⟨hVs, hVc⟩ := mem_powersetCard.1 hV
            obtain ⟨hXs, hXc⟩ := mem_powersetCard.1 hX
            refine (s154_close_le (T := T) (j₀ := j₀) hDO hVs hVc hXs hXc).trans ?_
            exact mul_le_mul_of_nonneg_right (hK V hV)
              (by rw [← hprc _ hc]; exact pr_nonneg hp hp1 _)
        _ = K * E := by
            rw [sum_const, s154_card_cfg, nsmul_eq_mul, hEdef]; push_cast; ring
    · calc ∑ c ∈ C, ∑ V' ∈ (powersetCard v D).filter (fun V' => ¬ (c.1 \ V').card < j₀),
            ∑ X' ∈ powersetCard xs O, pr (1 / 2) (fun x => s154G T O c x ∧ s154G T O (V', X') x)
          = ∑ V ∈ powersetCard v D, ∑ V' ∈ (powersetCard v D).filter
              (fun V' => ¬ (V \ V').card < j₀), ∑ X ∈ powersetCard xs O,
              ∑ X' ∈ powersetCard xs O,
                pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x) := by
            rw [show C = powersetCard v D ×ˢ powersetCard xs O from rfl, sum_product]
            exact sum_congr rfl fun V _ => by simp only; exact sum_comm
        _ ≤ ∑ _V ∈ powersetCard v D, ∑ _V' ∈ powersetCard v D,
              ((O.card.choose xs : ℝ) * π₀) ^ 2 * F := by
            refine sum_le_sum fun V hV => ?_
            obtain ⟨hVs, hVc⟩ := mem_powersetCard.1 hV
            refine (sum_le_sum fun V' hV' => ?_).trans (sum_le_sum_of_subset_of_nonneg
              (filter_subset _ _) fun _ _ _ => ?_)
            · obtain ⟨hV'm, hfar⟩ := mem_filter.1 hV'
              obtain ⟨hV's, hV'c⟩ := mem_powersetCard.1 hV'm
              exact s154_far_le hDO hVs hV's hVc hV'c hxo hq (not_lt.1 hfar) hB
            · refine mul_nonneg (sq_nonneg _) ?_
              simp only [F, s154F]
              refine div_nonneg (by positivity) (pow_nonneg (by linarith) _)
        _ = E ^ 2 * (F / Cc ^ 2) := by
            rw [sum_const, sum_const, card_powersetCard, nsmul_eq_mul, nsmul_eq_mul, hEdef]
            field_simp
  have hpz := gsm_pz hp hp1 W
  rw [hEW] at hpz
  have hev : pr (1 / 2) (fun x => W x ≠ 0) ≤ pr (1 / 2) (s154Ev D T O v xs) := by
    refine pr_mono hp hp1 fun x hx => ?_
    obtain ⟨⟨V, X⟩, hc, hG⟩ := gsm_W_ne_zero hx
    obtain ⟨hV, hX⟩ := mem_product.1 hc
    obtain ⟨hXs, hXc⟩ := mem_powersetCard.1 hX
    exact ⟨V, hV, s154_G_H hXs hXc hG⟩
  refine le_trans ?_ hev
  have hE0 : 0 < E := hE
  have hden : 0 < K / E + F / Cc ^ 2 := by
    have : 0 < E ^ 2 * (K / E + F / Cc ^ 2) := by
      have h2 : E ^ 2 * (K / E + F / Cc ^ 2) = K * E + E ^ 2 * (F / Cc ^ 2) := by
        field_simp
      rw [h2]
      have := sq_pos_of_pos hE0
      have hx := pr_nonneg hp hp1 (fun x => W x ≠ 0)
      nlinarith [hW2]
    exact pos_of_mul_pos_right this (sq_nonneg _)
  rw [div_le_iff₀ hden]
  have h2 : E ^ 2 ≤ E ^ 2 * (K / E + F / Cc ^ 2) * pr (1 / 2) (fun x => W x ≠ 0) := by
    have e : E ^ 2 * (K / E + F / Cc ^ 2) = K * E + E ^ 2 * (F / Cc ^ 2) := by field_simp
    rw [e]
    exact hpz.trans (mul_le_mul_of_nonneg_right hW2 (pr_nonneg hp hp1 _))
  have := sq_pos_of_pos hE0
  nlinarith

end Moment

end Modal.Random
