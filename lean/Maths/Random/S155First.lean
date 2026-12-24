import Maths.Random.S155Size

/-!
# S155, part 4: the probability of one configuration and the first moment

* `s155_pi`: `Pr(G_κ ∧ Q) ≥ 2^{-α} ι e₀^{n-t}` with
  `ι = (1 - 3L/n)^{4t} (1 - 2^{-m})^t (1 - ε₁₅₄)` (`s131_pr_ge` for `G_κ`, Lemma 154 for `Q`,
  and Harris, `s155_pr_good_ge`); `s155_ι_tendsto`: `ι → 1`.
* `s155_Elow_ge`: `E_low ≥ e^{L/50}`. The exponent is
  `k(1 + ln β') + c(1 + ln γ) + b(1 + ln γ) - (γ + β') L + m Φ(θ) - O(log L)`, at least
  `1.18 L - 0.761 m - O(log L)`, about `0.0385 L` (the book: `0.102 L` with `m = ⌈1.42 L⌉`).
* `s155_ClE`: `Cl/E_low → 0` for `Cl = 8M ι⁻¹ e₀^{-(c+k)}`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- The factor `ι`. -/
noncomputable def s155ι (n : ℕ) : ℝ :=
  (1 - 3 * s059L n / n) ^ (4 * s155t n) * (1 - (1 / 2 : ℝ) ^ s154m n) ^ s155t n * (1 - s154ε n)

noncomputable def s155e0 (n : ℕ) : ℝ :=
  s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s155b n, s154m n] s131rq

noncomputable def s155Elow (n : ℕ) : ℝ := s062Elow (1 / 2) (s155Dn n) (s155αn n) (s155ι n)

noncomputable def s155Cl (n : ℕ) : ℝ :=
  8 * s062j30639 n * (s155ι n)⁻¹ * (s155e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)

lemma s155_e0_eq (n : ℕ) : s155e0 n =
    (1 - (1 / 2 : ℝ) ^ s062k30639 n) * (1 - (1 / 2 : ℝ) ^ s062c30639 n) *
      (1 - (1 / 2 : ℝ) ^ s155b n) * (1 - (1 / 2 : ℝ) ^ s155b n) := by
  have h : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [s155e0, s062e0, Fin.prod_univ_four, s131rq, h, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]

/-- `L²/n` is small. -/
lemma s155_small : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 300000000 ≤ s059L n ∧
    1000 * s059L n ^ 4 ≤ n := by
  filter_upwards [s154_facts] with n hf
  exact ⟨hf.1, hf.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `2^{-|X|} ≤ 3L/n` for the four requirement sets. -/
lemma s155_eps : ∀ᶠ n : ℕ in atTop, ∀ r : Fin 4,
    (1 - 1 / 2 : ℝ) ^ (![s062k30639 n, s062c30639 n, s155b n, s154m n] : Fin 4 → ℕ)
      (s131rq r).1 ≤ 3 * s059L n / n := by
  filter_upwards [s155_facts, s155_small] with n hs hsm
  obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, ⟨-, -, -, -, b5⟩, -, -, ⟨-, m2⟩, -⟩ := hs
  obtain ⟨hn, hL, -⟩ := hsm
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (n : ℝ) * (1 / 2 : ℝ) ^ s155b n ≤ 3 * s059L n := by
    have : (s154m n : ℝ) / √2 ≤ s154m n := div_le_self (by positivity) (by linarith)
    linarith
  intro r
  rw [hq, le_div_iff₀ hn0]
  fin_cases r
  · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s062c30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s155b n * n ≤ 3 * s059L n; linarith
  · change (1 / 2 : ℝ) ^ s155b n * n ≤ 3 * s059L n; linarith

/-- `e₀ > 0` and `e₀⁻¹^{c+k} ≤ 3`. -/
lemma s155_e0_facts : ∀ᶠ n : ℕ in atTop, 0 < s155e0 n ∧
    (s155e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) ≤ 3 := by
  filter_upwards [s155_eps, s155_facts, s155_small] with n hε hs hsm
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -⟩ := hs
  obtain ⟨hn, hL, hn4⟩ := hsm
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : (12 : ℝ) * L / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    have : L ≤ L ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num)
    ![s062k30639 n, s062c30639 n, s155b n, s154m n] s131rq hε
  push_cast at h
  have he : 1 - 12 * L / n ≤ s155e0 n := by
    unfold s155e0; rw [show (12 : ℝ) * L / n = 4 * (3 * L / n) by ring]; exact h
  have hx0 : (0 : ℝ) ≤ 12 * L / n := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 : (s155e0 n)⁻¹ ≤ Real.exp (2 * (12 * L / n)) :=
    (inv_anti₀ (by linarith) he).trans (s062_inv_le_exp hx0 hx)
  have hck : ((s062c30639 n + s062k30639 n : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have he0 : 0 < s155e0 n := by linarith
  calc (s155e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)
      ≤ Real.exp (2 * (12 * L / n)) ^ (s062c30639 n + s062k30639 n) :=
        pow_le_pow_left₀ (inv_pos.2 he0).le h1 _
    _ = Real.exp (((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (12 * L / n))) := by
        rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        calc ((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (12 * L / n))
            ≤ 2 * L * (2 * (12 * L / n)) :=
              mul_le_mul_of_nonneg_right hck (by positivity)
          _ = 48 * L ^ 2 / n := by ring
          _ ≤ 1 := by rw [div_le_one hn0]; linarith
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- `0 ≤ 1 - ε₁₅₄ ≤ 1`. -/
lemma s155_eps154 : ∀ᶠ n : ℕ in atTop, 0 ≤ 1 - s154ε n ∧ 1 - s154ε n ≤ 1 := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 2] with n hL
  set L := s059L n
  have hL0 : 0 < L := by linarith
  have h1 : 1 / L ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hC : 0 < (1 - 1 / L ^ 2) ^ 2 := by
    have : 0 < 1 - 1 / L ^ 2 := by linarith
    positivity
  have hC1 : (1 - 1 / L ^ 2) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - 1 / L ^ 2 := by linarith
    have : 1 - 1 / L ^ 2 ≤ 1 := by
      have : 0 ≤ 1 / L ^ 2 := by positivity
      linarith
    exact pow_le_one₀ h0 this
  have hE : 1 ≤ Real.exp (30 / L) := Real.one_le_exp (by positivity)
  have hF : 1 ≤ Real.exp (30 / L) / (1 - 1 / L ^ 2) ^ 2 := by
    rw [le_div_iff₀ hC]; linarith
  have hden : 1 ≤ Real.exp (-(L / 40)) + Real.exp (30 / L) / (1 - 1 / L ^ 2) ^ 2 := by
    have := Real.exp_pos (-(L / 40)); linarith
  unfold s154ε
  rw [sub_sub_cancel]
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hden⟩

/-- **`ι → 1`.** -/
lemma s155_ι_tendsto : Tendsto s155ι atTop (𝓝 1) := by
  have hL2 : Tendsto (fun n : ℕ => s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) atTop (𝓝 0) := by
    simpa using s062_tendsto_L_pow 2 one_pos 1
  have hε : Tendsto (fun n => 1 - s154ε n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub s154_ε_tendsto
  have hlow : Tendsto (fun n : ℕ => (1 - 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
      (1 - 10 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) * (1 - s154ε n)) atTop (𝓝 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hL2.const_mul 60)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hL2.const_mul 10))).mul hε
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hε ?_ ?_
  · filter_upwards [s155_facts, s154_facts, s155_eps154] with n hs hf he
    obtain ⟨-, -, -, -, -, ⟨m1, -⟩, ht, -⟩ := hs
    obtain ⟨hn, hL, -, -, -, -, -, -, -, -, hx2, -, -, win2, -, -, -, hn4⟩ := hf
    obtain ⟨he0, he1⟩ := he
    set L := s059L n
    set t := s155t n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by rw [one_mul]; exact (s062_inv_n hn).symm
    rw [hinv]
    have hL0 : 0 < L := by linarith
    have hLL : L ≤ L ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    have ht5 : (t : ℝ) ≤ 5 * L := by linarith
    have hx1 : 3 * L / n ≤ 1 := by
      rw [div_le_one hn0]
      have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    -- the first factor
    have h1 := one_sub_pow_ge hx1 (4 * t)
    have h1' : 1 - 60 * (L ^ 2 * (n : ℝ)⁻¹) ≤ (1 - 3 * L / n) ^ (4 * t) := by
      refine le_trans ?_ h1
      have : ((4 * t : ℕ) : ℝ) * (3 * L / n) ≤ 60 * (L ^ 2 * (n : ℝ)⁻¹) := by
        push_cast
        have e : (4 * (t : ℝ)) * (3 * L / n) = 12 * (t * L) * (n : ℝ)⁻¹ := by ring
        rw [e]
        have : (t : ℝ) * L ≤ 5 * L * L := mul_le_mul_of_nonneg_right ht5 hL0.le
        have h2 : 12 * ((t : ℝ) * L) * (n : ℝ)⁻¹ ≤ 12 * (5 * L * L) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e2 : 12 * (5 * L * L) * (n : ℝ)⁻¹ = 60 * (L ^ 2 * (n : ℝ)⁻¹) := by ring
        linarith
      linarith
    -- the second factor: `2^{-m} ≤ 2^{-v} ≤ 2L/n`
    have hm2 : (1 / 2 : ℝ) ^ s154m n ≤ 2 * L / n := by
      have h0 : (1 / 2 : ℝ) ^ s154m n ≤ (1 / 2 : ℝ) ^ s154v n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
          have : s154m n = s154v n + (s154v n + 1) / 2 := rfl
          omega)
      have h3 : (s154x n : ℝ) / √2 ≤ s154x n := div_le_self (by positivity) (by
        have := s062_sqrt2_bounds.1; linarith)
      rw [le_div_iff₀ hn0]
      have : (n : ℝ) * (1 / 2 : ℝ) ^ s154v n ≤ 2 * L := by linarith
      have := mul_le_mul_of_nonneg_left h0 hn0.le
      linarith
    have hm1 : (1 / 2 : ℝ) ^ s154m n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 := one_sub_pow_ge hm1 t
    have h2' : 1 - 10 * (L ^ 2 * (n : ℝ)⁻¹) ≤ (1 - (1 / 2 : ℝ) ^ s154m n) ^ t := by
      refine le_trans ?_ h2
      have : (t : ℝ) * (1 / 2 : ℝ) ^ s154m n ≤ 5 * L * (2 * L / n) :=
        mul_le_mul ht5 hm2 (by positivity) (by linarith)
      have e : 5 * L * (2 * L / n) = 10 * (L ^ 2 * (n : ℝ)⁻¹) := by ring
      linarith
    have hs1 : 0 ≤ 1 - 60 * (L ^ 2 * (n : ℝ)⁻¹) := by
      have : 60 * (L ^ 2 * (n : ℝ)⁻¹) ≤ 1 := by
        rw [← mul_assoc, ← div_eq_mul_inv, div_le_one hn0]
        have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      linarith
    have hs2 : 0 ≤ 1 - 10 * (L ^ 2 * (n : ℝ)⁻¹) := by
      have : 10 * (L ^ 2 * (n : ℝ)⁻¹) ≤ 1 := by
        rw [← mul_assoc, ← div_eq_mul_inv, div_le_one hn0]
        have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      linarith
    unfold s155ι
    exact mul_le_mul (mul_le_mul h1' h2' hs2 (pow_nonneg (by linarith) _)) le_rfl he0
      (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
  · filter_upwards [s155_small, s155_eps154] with n hsm he
    obtain ⟨hn, hL, hn4⟩ := hsm
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hx1 : 3 * s059L n / n ≤ 1 := by
      rw [div_le_one hn0]
      have : s059L n ≤ s059L n ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have hx0 : 0 ≤ 3 * s059L n / n := by positivity
    have hm1 : (1 / 2 : ℝ) ^ s154m n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hm0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s154m n := by positivity
    unfold s155ι
    have p1 : (1 - 3 * s059L n / n) ^ (4 * s155t n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have p2 : (1 - (1 / 2 : ℝ) ^ s154m n) ^ s155t n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have p0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ s154m n) ^ s155t n := pow_nonneg (by linarith) _
    calc _ ≤ (1 : ℝ) * 1 * (1 - s154ε n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul p1 p2 p0 (by norm_num)) he.1
      _ = 1 - s154ε n := by ring

lemma s155_ι_half : ∀ᶠ n : ℕ in atTop, 1 / 2 < s155ι n :=
  s155_ι_tendsto.eventually (lt_mem_nhds (by norm_num))

/-- **The probability of one configuration.** -/
lemma s155_pi : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s155Dn n).s,
    (1 - 1 / 2 : ℝ) ^ s155αn n * s155ι n * s155e0 n ^ (n - ∑ a, (s155Dn n).s a) ≤
      pr (1 / 2) ((s155Dn n).Good ω) := by
  filter_upwards [s155_eps, s155_small, s154_main, s155_facts, s155_eps154] with n hε hsm h154
    hs he
  obtain ⟨hn, hL, hn4⟩ := hsm
  obtain ⟨-, -, -, -, -, -, ht, -⟩ := hs
  intro ω hω
  have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s155b n, s154m n] := hω
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx1 : 3 * s059L n / n ≤ 1 := by
    rw [div_le_one hn0]
    have : s059L n ≤ s059L n ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h1 := s131_pr_ge (a := false) (l := true) hω4 (ε := 3 * s059L n / n) hε (by positivity)
    hx1
  have hG : pr (1 / 2) (s131Good false true ω) ≤ pr (1 / 2) (s131G false true ω) :=
    pr_mono (by norm_num) (by norm_num) fun x h => h.1
  -- stage 2
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω4
  have hQ : 1 - s154ε n ≤ pr (1 / 2) (s155Q (s154v n) (s154x n) ω) := by
    refine h154 (ω 3) (ω 2) (univ \ s062U ω) ?_ (by simpa using c3) ?_
    · rw [Finset.disjoint_left]
      intro u hu hO
      exact (mem_sdiff.1 hO).2 (s062_mem_U.2 ⟨3, hu⟩)
    · rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω]
      rw [s155_sum_s]
      have htn : s155t n ≤ n := by
        have : ((s155t n : ℕ) : ℝ) ≤ n := by
          have : s059L n ≤ s059L n ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
        exact_mod_cast this
      rw [Nat.cast_sub htn]
      linarith
  have hgood := s155_pr_good_ge hω (s154v n) (s154x n)
  rw [s155_sum_s]
  have hsum : s155t n = s062k30639 n + s062c30639 n + s155b n + s154m n := rfl
  rw [hsum]
  change _ ≤ pr (1 / 2) (s155Good (s154v n) (s154x n) ω)
  refine le_trans ?_ hgood
  unfold s155ι
  have hα : s155αn n = s131α true (s062k30639 n) (s062c30639 n) (s155b n) (s154m n) := rfl
  rw [hα, ← hsum]
  have hP0 := pr_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (s131G false true ω)
  have e0eq : s155e0 n = s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s155b n, s154m n]
      s131rq := rfl
  rw [e0eq]
  rw [← hsum] at h1
  calc (1 - 1 / 2 : ℝ) ^ s131α true (s062k30639 n) (s062c30639 n) (s155b n) (s154m n) *
        ((1 - 3 * s059L n / n) ^ (4 * s155t n) * (1 - (1 / 2 : ℝ) ^ s154m n) ^ s155t n *
          (1 - s154ε n)) *
        s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s155b n, s154m n] s131rq ^
          (n - s155t n)
      = ((1 - 1 / 2 : ℝ) ^ s131α true (s062k30639 n) (s062c30639 n) (s155b n) (s154m n) *
          (1 - 3 * s059L n / n) ^ (4 * s155t n) *
          s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s155b n, s154m n] s131rq ^
            (n - s155t n) * (1 - (1 / 2 : ℝ) ^ s154m n) ^ s155t n) * (1 - s154ε n) := by ring
    _ ≤ pr (1 / 2) (s131G false true ω) * pr (1 / 2) (s155Q (s154v n) (s154x n) ω) :=
        mul_le_mul (h1.trans hG) hQ he.1 hP0

end Modal.Random
