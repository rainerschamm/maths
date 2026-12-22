import Maths.Random.S200F221

/-!
# S56, part 1: the number `γ₊` of Theorem 55

`Φ₁(γ) = 2 + 2 log γ - γ` is `s200Φ`. The book defines `γ₊ ≈ 5.357` as the larger solution of
`2 + 2 log γ = γ`. Here:

* `s056γ` is a root of `Φ₁` in `[5.35, 5.36]` (intermediate value theorem; `s056γ_root`,
  `s056γ_gt`, `s056γ_lt`), the only root in `[2, ∞)` (`s056γ_unique`) and the largest of all
  roots (`s056γ_largest`);
* `Φ₁(x) > 0 ↔ x < γ₊` for `x ≥ 1` (`s056_Φ_pos_iff`), `Φ₁(x) < 0 ↔ γ₊ < x` for `x ≥ 2`
  (`s056_Φ_neg_iff`);
* the exponent `g` of Theorem 55 (`s056g`) is positive exactly on `(1/e, γ₊)` (`s056_g_pos_iff`);
* the identification left open in `S200Apply`: for `0 < q ≤ 1/e`,
  `Φ₁(1/(eq)) > 0 ↔ q > 1/(e γ₊)` (`s056_ident`);
* `0.0686 < 1/(e γ₊) < 0.0688` (`s056_threshold_bounds`).

The enclosure of `γ₊` uses `2.7182818283 < e < 2.7182818286` and the rational inequalities
`2.7182818286^67 < 5.35^40`, `5.36^25 < 2.7182818283^42` (by `norm_num`).
-/

namespace Modal.Random

open Real

/-- `Φ₁` is strictly decreasing on `[2, ∞)`. -/
lemma s056_Φ_strictAnti : StrictAntiOn s200Φ (Set.Ici 2) := by
  intro x hx y _ hxy
  have hx2 : (2 : ℝ) ≤ x := hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y / x) < y / x - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) (by
      rw [Ne, div_eq_one_iff_eq hx0.ne']; exact hxy.ne')
  rw [Real.log_div hy0.ne' hx0.ne'] at h1
  have h2 : y / x - 1 ≤ (y - x) / 2 := by
    have e : y / x - 1 = (y - x) / x := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hx2
  change s200Φ y < s200Φ x
  unfold s200Φ
  linarith

set_option maxRecDepth 4000 in
lemma s056_log_535 : (67 / 40 : ℝ) < Real.log 5.35 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (67 / 40) ^ 40 = Real.exp 1 ^ 67 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
  have h67 : (67 : ℕ) ≠ 0 := by norm_num
  have h2 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le h67
  have h3 : (2.7182818286 : ℝ) ^ 67 < (5.35 : ℝ) ^ 40 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 40 (by norm_num) (by rw [h1]; exact h2.trans h3)

lemma s056_log_536 : Real.log 5.36 < (42 / 25 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : Real.exp (42 / 25) ^ 25 = Real.exp 1 ^ 42 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
  have h2 : (2.7182818283 : ℝ) ^ 42 < Real.exp 1 ^ 42 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have h3 : (5.36 : ℝ) ^ 25 < (2.7182818283 : ℝ) ^ 42 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 25 (Real.exp_pos _).le (by rw [h1]; exact h3.trans h2)

lemma s056_Φ_535 : 0 < s200Φ 5.35 := by
  unfold s200Φ
  have := s056_log_535
  norm_num at this ⊢
  linarith

lemma s056_Φ_536 : s200Φ 5.36 < 0 := by
  unfold s200Φ
  have := s056_log_536
  norm_num at this ⊢
  linarith

lemma s056_exists_root : ∃ γ : ℝ, γ ∈ Set.Icc (5.35 : ℝ) 5.36 ∧ s200Φ γ = 0 := by
  have hc : ContinuousOn s200Φ (Set.Icc (5.35 : ℝ) 5.36) := by
    unfold s200Φ
    refine ((continuousOn_const.add (continuousOn_const.mul ?_))).sub continuousOn_id
    exact Real.continuousOn_log.mono fun x hx => by
      have : (5.35 : ℝ) ≤ x := hx.1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; rw [h] at this; norm_num at this
  have := intermediate_value_Icc' (by norm_num : (5.35 : ℝ) ≤ 5.36) hc
  obtain ⟨γ, hγ, h⟩ := this ⟨s056_Φ_536.le, s056_Φ_535.le⟩
  exact ⟨γ, hγ, h⟩

/-- **`γ₊`**: the root of `Φ₁(γ) = 2 + 2 log γ - γ` in `[5.35, 5.36]`; it is the larger of the
two solutions of `2 + 2 log γ = γ` (`s056γ_largest`). -/
noncomputable def s056γ : ℝ := Classical.choose s056_exists_root

lemma s056γ_root : s200Φ s056γ = 0 := (Classical.choose_spec s056_exists_root).2

lemma s056γ_gt : (5.35 : ℝ) < s056γ := by
  have h := (Classical.choose_spec s056_exists_root).1.1
  refine lt_of_le_of_ne h fun he => ?_
  have := s056_Φ_535
  rw [he] at this
  exact absurd s056γ_root this.ne'

lemma s056γ_lt : s056γ < (5.36 : ℝ) := by
  have h := (Classical.choose_spec s056_exists_root).1.2
  refine lt_of_le_of_ne h fun he => ?_
  have := s056_Φ_536
  rw [← he] at this
  exact absurd s056γ_root this.ne

lemma s056γ_two : (2 : ℝ) ≤ s056γ := by have := s056γ_gt; norm_num at this; linarith

/-- For `x ≥ 2`: `Φ₁(x) < 0` iff `x > γ₊`. -/
lemma s056_Φ_neg_iff {x : ℝ} (hx : 2 ≤ x) : s200Φ x < 0 ↔ s056γ < x := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have := s056_Φ_strictAnti.antitoneOn hx s056γ_two hn
    rw [s056γ_root] at this
    linarith
  · intro h
    have := s056_Φ_strictAnti s056γ_two hx h
    rwa [s056γ_root] at this

lemma s056_Φ_two : 1 ≤ s200Φ 2 := by
  unfold s200Φ
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at this ⊢
  linarith

/-- For `x ≥ 1`: `Φ₁(x) > 0` iff `x < γ₊`. -/
lemma s056_Φ_pos_iff {x : ℝ} (hx : 1 ≤ x) : 0 < s200Φ x ↔ x < s056γ := by
  by_cases h2 : 2 ≤ x
  · constructor
    · intro h
      by_contra hn
      push Not at hn
      have := s056_Φ_strictAnti.antitoneOn s056γ_two h2 hn
      rw [s056γ_root] at this
      linarith
    · intro h
      have := s056_Φ_strictAnti h2 s056γ_two h
      rwa [s056γ_root] at this
  · push Not at h2
    have hm := s200_Φ_min (a := 1) (b := 2) one_pos hx h2.le
    have h1 : s200Φ 1 = 1 := by unfold s200Φ; simp; norm_num
    have h22 := s056_Φ_two
    rw [h1, min_eq_left h22] at hm
    exact ⟨fun _ => h2.trans_le s056γ_two, fun _ => by linarith⟩

/-- `γ₊` is the only root of `Φ₁` in `[2, ∞)`. -/
lemma s056γ_unique {x : ℝ} (hx : 2 ≤ x) (h : s200Φ x = 0) : x = s056γ := by
  rcases lt_trichotomy x s056γ with hlt | heq | hgt
  · have := (s056_Φ_pos_iff (by linarith)).2 hlt; linarith
  · exact heq
  · have := (s056_Φ_neg_iff hx).2 hgt; linarith

/-- `γ₊` is the largest solution of `2 + 2 log γ = γ`. -/
lemma s056γ_largest {x : ℝ} (h : 2 + 2 * Real.log x = x) : x ≤ s056γ := by
  by_cases hx : 2 ≤ x
  · exact (s056γ_unique hx (by unfold s200Φ; linarith)).le
  · push Not at hx; exact hx.le.trans s056γ_two

/-- The exponent of Theorem 55: `g(γ) = 1 + log γ` for `γ ≤ 1`, `Φ₁(γ)` for `γ ≥ 1`. -/
noncomputable def s056g (γ : ℝ) : ℝ := if γ ≤ 1 then 1 + Real.log γ else s200Φ γ

/-- `g` is positive exactly on `(1/e, γ₊)`. -/
lemma s056_g_pos_iff {x : ℝ} (hx : 0 < x) : 0 < s056g x ↔ 1 / Real.exp 1 < x ∧ x < s056γ := by
  have he : 1 / Real.exp 1 = Real.exp (-1) := by rw [Real.exp_neg]; simp
  unfold s056g
  split_ifs with h1
  · rw [he, ← Real.lt_log_iff_exp_lt hx]
    constructor
    · intro h; exact ⟨by linarith, by have := s056γ_two; linarith⟩
    · intro h; linarith [h.1]
  · push Not at h1
    rw [s056_Φ_pos_iff h1.le]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [he]
      have : Real.exp (-1) < 1 := by
        have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
        rwa [Real.exp_zero] at this
      linarith
    · exact fun h => h.2

/-- **The identification**: for `0 < q ≤ 1/e` the hypothesis `Φ₁(1/(eq)) > 0` of
`s200_present221` says `q > 1/(e γ₊)`. -/
lemma s056_ident {q : ℝ} (hq0 : 0 < q) (hq : Real.exp 1 * q ≤ 1) :
    0 < s200Φ (1 / (Real.exp 1 * q)) ↔ 1 / (Real.exp 1 * s056γ) < q := by
  have he := Real.exp_pos 1
  have hγ0 : 0 < s056γ := by have := s056γ_two; linarith
  have hx1 : 1 ≤ 1 / (Real.exp 1 * q) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [s056_Φ_pos_iff hx1, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- `0.0686 < 1/(e γ₊) < 0.0688` (the book: `≈ 0.068677`). -/
lemma s056_threshold_bounds :
    (0.0686 : ℝ) < 1 / (Real.exp 1 * s056γ) ∧ 1 / (Real.exp 1 * s056γ) < (0.0688 : ℝ) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 := s056γ_gt
  have h4 := s056γ_lt
  have hγ0 : 0 < s056γ := by linarith [s056γ_two]
  have he := Real.exp_pos 1
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have : Real.exp 1 * s056γ < 2.7182818286 * 5.36 :=
      mul_lt_mul'' h2 h4 he.le hγ0.le
    norm_num at this ⊢
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have : (2.7182818283 : ℝ) * 5.35 < Real.exp 1 * s056γ :=
      mul_lt_mul'' h1 h3 (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith

end Modal.Random
