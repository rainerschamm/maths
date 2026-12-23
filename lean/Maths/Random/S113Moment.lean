import Maths.Random.S113Prob

/-!
# S113, part 3: the pair bound and the second-moment inequality (no asymptotics)

* `s113_pr_pair_le`: for `|R| = |R'| = ρ`, `θ = q^ρ ≤ ½`, `u = q^{|R' \ R|}`, `τ ≤ N = |B|`:
  `Pr(R, R' good) ≤ Pr(R good)² (1-θ)^{-2τ} e^{(|S|+N) θ u/(1-θ)²} e^{(u/θ − 1) τ²/N}`.
* `s113_bound`: `Pr(X = 0) ≤ Near/E[X] + Φ − 1` with `E[X] = C(d,ρ) Pr(R good)`,
  `Near = H (d+1)^H · H (ρ+1)^H` and `Φ = (1-θ)^{-2τ} e^{n θ q^H/(1-θ)²} e^{q^H τ²/(θ N)}`, for
  any `H` and any real `n ≥ |S| + N`.
-/

namespace Modal.Random

open Finset

variable {S B D : Type*} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype D]
  [DecidableEq D] {p : ℝ}

lemma s113_good_pair_iff (τ : ℕ) (R R' : Finset D) (x : (S ⊕ B) × D → Bool) :
    (s113Good τ R x ∧ s113Good τ R' x) ↔
      ∃ TT ∈ (univ : Finset B).powersetCard τ ×ˢ (univ : Finset B).powersetCard τ,
        ∀ r, s113Row R TT.1 r x ∧ s113Row R' TT.2 r x := by
  rw [s113_good_iff, s113_good_iff]
  constructor
  · rintro ⟨⟨T, hT, h⟩, ⟨T', hT', h'⟩⟩
    exact ⟨(T, T'), mem_product.2 ⟨hT, hT'⟩, fun r => ⟨h r, h' r⟩⟩
  · rintro ⟨⟨T, T'⟩, hTT, h⟩
    exact ⟨⟨T, (mem_product.1 hTT).1, fun r => (h r).1⟩,
      ⟨T', (mem_product.1 hTT).2, fun r => (h r).2⟩⟩

/-- **Two sets.** -/
theorem s113_pr_pair_le (hp : 0 < p) (hp1 : p < 1) {ρ τ : ℕ} (R R' : Finset D)
    (hR : R.card = ρ) (hR' : R'.card = ρ) (hθ : (1 - p) ^ ρ ≤ 1 / 2)
    (hτN : τ ≤ Fintype.card B) :
    pr p (fun x => s113Good (S := S) (B := B) τ R x ∧ s113Good τ R' x) ≤
      pr p (s113Good (S := S) (B := B) τ R) ^ 2 * ((1 - (1 - p) ^ ρ)⁻¹) ^ (2 * τ) *
        Real.exp ((Fintype.card S + Fintype.card B) * (1 - p) ^ ρ * (1 - p) ^ (R' \ R).card /
          (1 - (1 - p) ^ ρ) ^ 2) *
        Real.exp (((1 - p) ^ (R' \ R).card / (1 - p) ^ ρ - 1) * τ ^ 2 / Fintype.card B) := by
  set t := (1 - p) ^ ρ with ht
  set u := (1 - p) ^ (R' \ R).card with hu
  set E := Real.exp (t * u / (1 - t) ^ 2) with hE
  set N := Fintype.card B
  set P := (univ : Finset B).powersetCard τ
  set K := t ^ τ * (1 - t) ^ (N - τ)
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have ht0 : 0 < t := by positivity
  have h1t : 0 < 1 - t := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hz : 1 ≤ u / t := by
    rw [le_div_iff₀ ht0, one_mul, ht, hu]
    exact pow_le_pow_of_le_one hq0.le hq1 (by
      have := card_le_card (sdiff_subset (s := R') (t := R)); omega)
  -- the bound for one pair of missing sets
  have hone : ∀ TT ∈ P ×ˢ P, pr p (fun x => ∀ r, s113Row (S := S) R TT.1 r x ∧
      s113Row R' TT.2 r x) ≤ ((1 - t) ^ 2 * E) ^ Fintype.card S *
        (K * K * (u / t) ^ (TT.1 ∩ TT.2).card * ((1 - t)⁻¹) ^ τ * ((1 - t)⁻¹) ^ τ * E ^ N) := by
    rintro ⟨T, T'⟩ hTT
    obtain ⟨hT, hT'⟩ := mem_product.1 hTT
    have hTc : T.card = τ := (mem_powersetCard.1 hT).2
    have hTc' : T'.card = τ := (mem_powersetCard.1 hT').2
    rw [pr_forall_rows _ fun r =>
      ((s113_row_dep R T r).and (s113_row_dep R' T' r)).mono (by simp)]
    have hle := Finset.prod_le_prod₀ (s := (univ : Finset (S ⊕ B)))
      (fun r _ => pr_nonneg hp.le hp1.le (fun x => s113Row R T r x ∧ s113Row R' T' r x))
      (fun r _ => s113_pr_row_pair_le hp hp1 R R' hR hR' T T' r hθ)
    refine hle.trans (le_of_eq ?_)
    rw [Fintype.prod_sum_type]
    simp only [prod_const, card_univ]
    rw [← ht, ← hu, ← hE]
    simp only [prod_mul_distrib, prod_const, card_univ]
    rw [s113_prod_ite, s113_prod_ite, hTc, hTc']
    have h3 : ∏ b : B, (if b ∈ T ∩ T' then u / t else 1) = (u / t) ^ (T ∩ T').card := by
      rw [s113_prod_ite]; simp
    have h4 : ∀ T₀ : Finset B, T₀.card = τ →
        ∏ b : B, (if b ∈ T₀ then (1 - t)⁻¹ else 1) = ((1 - t)⁻¹) ^ τ := by
      intro T₀ hT₀; rw [s113_prod_ite, hT₀]; simp
    rw [h3, h4 T hTc, h4 T' hTc']
  rw [pr_congr (s113_good_pair_iff τ R R'), s113_pr_exists_disj]
  swap
  · rintro ⟨T, T'⟩ _ ⟨T₂, T₂'⟩ _ x h h'
    have h1 : ∀ r, s113Row R T r x := fun r => (h r).1
    have h2 : ∀ r, s113Row R' T' r x := fun r => (h r).2
    have h3 : ∀ r, s113Row R T₂ r x := fun r => (h' r).1
    have h4 : ∀ r, s113Row R' T₂' r x := fun r => (h' r).2
    rw [s113_rows_iff] at h1 h2 h3 h4
    simp only [Prod.mk.injEq]
    exact ⟨h1.2.symm.trans h3.2, h2.2.symm.trans h4.2⟩
  refine (sum_le_sum hone).trans ?_
  rw [sum_product]
  -- the sum over `T'` for each `T`
  have hsum : ∀ T ∈ P, ∑ T' ∈ P, ((1 - t) ^ 2 * E) ^ Fintype.card S *
      (K * K * (u / t) ^ (T ∩ T').card * ((1 - t)⁻¹) ^ τ * ((1 - t)⁻¹) ^ τ * E ^ N) ≤
      ((1 - t) ^ 2 * E) ^ Fintype.card S * (K * K * ((1 - t)⁻¹) ^ τ * ((1 - t)⁻¹) ^ τ *
        E ^ N) * ((N.choose τ : ℝ) * Real.exp ((u / t - 1) * τ ^ 2 / N)) := by
    intro T hT
    have hTc : T.card = τ := (mem_powersetCard.1 hT).2
    rw [show (∑ T' ∈ P, ((1 - t) ^ 2 * E) ^ Fintype.card S *
      (K * K * (u / t) ^ (T ∩ T').card * ((1 - t)⁻¹) ^ τ * ((1 - t)⁻¹) ^ τ * E ^ N)) =
      ((1 - t) ^ 2 * E) ^ Fintype.card S * (K * K * ((1 - t)⁻¹) ^ τ * ((1 - t)⁻¹) ^ τ *
        E ^ N) * ∑ T' ∈ P, (u / t) ^ (T ∩ T').card by
      rw [mul_sum]; refine sum_congr rfl fun T' _ => by ring]
    refine mul_le_mul_of_nonneg_left (s113_sum_pow_inter_le T hTc hτN hz) ?_
    have : 0 ≤ (1 - t)⁻¹ := inv_nonneg.2 h1t.le
    positivity
  refine (sum_le_sum hsum).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, s113_pr_good, hR, ← ht]
  rw [show Real.exp ((Fintype.card S + N) * t * u / (1 - t) ^ 2) = E ^ Fintype.card S * E ^ N by
    rw [hE, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring]
  rw [show ((1 - t)⁻¹) ^ (2 * τ) = ((1 - t)⁻¹) ^ τ * ((1 - t)⁻¹) ^ τ by rw [two_mul, pow_add]]
  simp only [K, N, mul_pow ((1 - t) ^ 2) E]
  generalize 1 - t = v
  generalize (1 - t)⁻¹ = w
  ring

/-! ## The second moment -/

lemma s113_ex_X (ρ τ : ℕ) :
    ex p (s113X (S := S) (B := B) (D := D) ρ τ) =
      ∑ R ∈ (univ : Finset D).powersetCard ρ, pr p (s113Good (S := S) (B := B) τ R) := by
  classical
  unfold ex s113X pr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma s113_ex_X_sq (ρ τ : ℕ) :
    ex p (fun x => s113X (S := S) (B := B) (D := D) ρ τ x ^ 2) =
      ∑ R ∈ (univ : Finset D).powersetCard ρ, ∑ R' ∈ (univ : Finset D).powersetCard ρ,
        pr p (fun x => s113Good (S := S) (B := B) τ R x ∧ s113Good τ R' x) := by
  classical
  unfold ex s113X pr
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R' _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

lemma s113_X_eq_zero_iff (ρ τ : ℕ) (x : (S ⊕ B) × D → Bool) :
    s113X ρ τ x = 0 ↔ ¬ ∃ R : Finset D, R.card = ρ ∧ s113Good τ R x := by
  classical
  unfold s113X
  rw [Finset.sum_eq_zero_iff_of_nonneg fun R _ => by split_ifs <;> norm_num]
  simp

/-- **The second-moment bound of Lemma 113**, before any asymptotics. -/
theorem s113_bound (hp : 0 < p) (hp1 : p < 1) {ρ τ : ℕ} (H : ℕ) {n : ℝ}
    (hρ : ρ ≤ Fintype.card D) (hθ : (1 - p) ^ ρ ≤ 1 / 2) (hτN : τ ≤ Fintype.card B)
    (hn : (Fintype.card S : ℝ) + Fintype.card B ≤ n) :
    pr p (fun x : (S ⊕ B) × D → Bool => ¬ ∃ R : Finset D, R.card = ρ ∧ s113Good τ R x) ≤
      ((H * (Fintype.card D + 1) ^ H * (H * (ρ + 1) ^ H) : ℕ) : ℝ) /
          (((Fintype.card D).choose ρ : ℝ) * (((Fintype.card B).choose τ : ℝ) *
            (1 - (1 - p) ^ ρ) ^ Fintype.card S * ((1 - p) ^ ρ) ^ τ *
            (1 - (1 - p) ^ ρ) ^ (Fintype.card B - τ))) +
        ((1 - (1 - p) ^ ρ)⁻¹) ^ (2 * τ) *
          Real.exp (n * (1 - p) ^ ρ * (1 - p) ^ H / (1 - (1 - p) ^ ρ) ^ 2) *
          Real.exp ((1 - p) ^ H / (1 - p) ^ ρ * τ ^ 2 / Fintype.card B) - 1 := by
  classical
  set t := (1 - p) ^ ρ with ht
  set N := Fintype.card B
  set π := ((N.choose τ : ℝ) * (1 - t) ^ Fintype.card S * t ^ τ * (1 - t) ^ (N - τ)) with hπ
  set C : ℝ := ((Fintype.card D).choose ρ : ℝ)
  set Near : ℝ := ((H * (Fintype.card D + 1) ^ H * (H * (ρ + 1) ^ H) : ℕ) : ℝ)
  set Φ := ((1 - t)⁻¹) ^ (2 * τ) * Real.exp (n * t * (1 - p) ^ H / (1 - t) ^ 2) *
    Real.exp ((1 - p) ^ H / t * τ ^ 2 / N) with hΦ
  set P := (univ : Finset D).powersetCard ρ
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have ht0 : 0 < t := by positivity
  have h1t : 0 < 1 - t := by linarith
  have hC : 0 < C := Nat.cast_pos.2 (Nat.choose_pos hρ)
  have hπ0 : 0 < π := by
    have : (0 : ℝ) < (N.choose τ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hτN)
    positivity
  have hPc : (P.card : ℝ) = C := by simp [P, C, card_powersetCard]
  have hgood : ∀ R ∈ P, pr p (s113Good (S := S) (B := B) τ R) = π := by
    intro R hR
    rw [s113_pr_good, (mem_powersetCard.1 hR).2]
  have hμ : ex p (s113X (S := S) (B := B) (D := D) ρ τ) = C * π := by
    rw [s113_ex_X, sum_congr rfl hgood, sum_const, nsmul_eq_mul, hPc]
  have hΦ0 : 0 ≤ Φ := by
    have : 0 ≤ (1 - t)⁻¹ := inv_nonneg.2 h1t.le
    positivity
  -- one pair
  have hpair : ∀ R ∈ P, ∀ R' ∈ P,
      pr p (fun x => s113Good (S := S) (B := B) τ R x ∧ s113Good τ R' x) ≤
        (if (R' \ R).card < H then π else 0) + π ^ 2 * Φ := by
    intro R hR R' hR'
    have hRc := (mem_powersetCard.1 hR).2
    have hRc' := (mem_powersetCard.1 hR').2
    split_ifs with hnear
    · have h1 : pr p (fun x => s113Good (S := S) (B := B) τ R x ∧ s113Good τ R' x) ≤ π := by
        rw [← hgood R hR]
        exact pr_mono hp.le hp1.le fun x h => h.1
      nlinarith [sq_nonneg π]
    · rw [zero_add]
      have hb := s113_pr_pair_le (S := S) hp hp1 R R' hRc hRc' hθ hτN
      rw [hgood R hR, ← ht] at hb
      refine hb.trans ?_
      have hu : (1 - p) ^ (R' \ R).card ≤ (1 - p) ^ H :=
        pow_le_pow_of_le_one hq0.le hq1 (by omega)
      have hu0 : 0 ≤ (1 - p) ^ (R' \ R).card := by positivity
      have e1 : Real.exp ((Fintype.card S + N) * t * (1 - p) ^ (R' \ R).card / (1 - t) ^ 2) ≤
          Real.exp (n * t * (1 - p) ^ H / (1 - t) ^ 2) := by
        apply Real.exp_le_exp.2
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h0 : (0 : ℝ) ≤ Fintype.card S + N := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right hn ht0.le) hu hu0
          (mul_nonneg (h0.trans hn) ht0.le)
      have e2 : Real.exp (((1 - p) ^ (R' \ R).card / t - 1) * τ ^ 2 / N) ≤
          Real.exp ((1 - p) ^ H / t * τ ^ 2 / N) := by
        apply Real.exp_le_exp.2
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (1 - p) ^ (R' \ R).card / t ≤ (1 - p) ^ H / t :=
          div_le_div_of_nonneg_right hu ht0.le
        linarith
      have hw : 0 ≤ ((1 - t)⁻¹) ^ (2 * τ) := pow_nonneg (inv_nonneg.2 h1t.le) _
      have hA : 0 ≤ π ^ 2 * ((1 - t)⁻¹) ^ (2 * τ) := mul_nonneg (sq_nonneg _) hw
      have hfin := mul_le_mul (mul_le_mul_of_nonneg_left e1 hA) e2 (Real.exp_pos _).le
        (mul_nonneg hA (Real.exp_pos _).le)
      exact hfin.trans (le_of_eq (by rw [hΦ]; ring))
  -- the second moment
  have h2 : ex p (fun x => s113X (S := S) (B := B) (D := D) ρ τ x ^ 2) ≤
      C * (Near * π + C * (π ^ 2 * Φ)) := by
    rw [s113_ex_X_sq]
    calc _ ≤ ∑ R ∈ P, ∑ R' ∈ P, ((if (R' \ R).card < H then π else 0) + π ^ 2 * Φ) :=
          sum_le_sum fun R hR => sum_le_sum fun R' hR' => hpair R hR R' hR'
      _ = ∑ R ∈ P, (((P.filter fun R' => (R' \ R).card < H).card : ℝ) * π +
            C * (π ^ 2 * Φ)) := by
          refine sum_congr rfl fun R _ => ?_
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
            hPc]
      _ ≤ ∑ R ∈ P, (Near * π + C * (π ^ 2 * Φ)) := by
          refine sum_le_sum fun R hR => ?_
          gcongr
          exact Nat.cast_le.2 (s113_card_near_le R (mem_powersetCard.1 hR).2 H)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hPc]
  rw [pr_congr (B := fun x => s113X (S := S) (B := B) (D := D) ρ τ x = 0)
    (fun x => (s113_X_eq_zero_iff ρ τ x).symm)]
  have hμ0 : 0 < ex p (s113X (S := S) (B := B) (D := D) ρ τ) := by rw [hμ]; positivity
  refine (pr_eq_zero_le hp.le hp1.le _ hμ0).trans ?_
  rw [hμ]
  have hpos : 0 < (C * π) ^ 2 := by positivity
  have : ex p (fun x => s113X (S := S) (B := B) (D := D) ρ τ x ^ 2) / (C * π) ^ 2 ≤
      Near / (C * π) + Φ := by
    rw [div_le_iff₀ hpos]
    refine h2.trans (le_of_eq ?_)
    field_simp
  have e : Near / (C * π) = Near / (C * (↑(N.choose τ) * (1 - t) ^ Fintype.card S * t ^ τ *
      (1 - t) ^ (N - τ))) := rfl
  linarith

end Modal.Random
