import Maths.Random.S155First

/-!
# S155, part 5: the first moment and `Cl / E_low → 0`

`s155_Elow_ge`: `E_low ≥ e^{L/100}`. The exponent is
`k(1 + ln β) + c(1 + ln γ) + b(1 + ln γ) - (γ + β) L + m Φ(θ) - O(log L)` with
`γ = n2^{-k}/L ∈ [√2, 2√2]`, `β = n2^{-c}/L ∈ [√2/2, √2]`, `θ = n2^{-b}/m ∈ (1/(2√2), 1/√2]`
and `Φ(θ) = 1 + ln θ - 2θ ≥ -0.761`; so at least `1.18 L - 0.761 (1.5 L + 1) - O(log L)`,
about `0.0385 L`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- `E_low ≥ (1 - t²/n) ι · ∏ (the four factors) · e₀^n` (as `s131_Elow_prod` with `l = true`,
without the factor `2^{-y²}`). -/
lemma s155_Elow_prod {n k c b m v xs : ℕ} (hn : 1 ≤ n)
    (ht2 : ((k + c + b + m : ℕ) : ℝ) ^ 2 ≤ n) {ι : ℝ} (hι : 0 ≤ ι) :
    (1 - ((k + c + b + m : ℕ) : ℝ) ^ 2 / n) * ι *
      ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k) *
      ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c) *
      ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b) *
      ((n.choose m : ℝ) * ((1 / 2 : ℝ) ^ b) ^ m) *
      s062e0 (1 - 1 / 2) ![k, c, b, m] s131rq ^ n ≤
      s062Elow (1 / 2) (s155D n k c b m v xs) (s131α true k c b m) ι := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q ![k, c, b, m] s131rq
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hcfg := s062_card_cfg_ge (s155D n k c b m v xs).s hn
  have hprod : ∏ i, (n.choose ((s155D n k c b m v xs).s i) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose b * n.choose m := by
    simp [s155D, Fin.prod_univ_four]
  have hsum : ∑ i, ((s155D n k c b m v xs).s i : ℝ) = ((k + c + b + m : ℕ) : ℝ) := by
    simp [s155D, Fin.sum_univ_four]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  have ht : ∑ i, (s155D n k c b m v xs).s i = k + c + b + m := by
    simp [s155D, Fin.sum_univ_four]
  rw [ht]
  set P := ((1 / 2 : ℝ) ^ c) ^ k * ((1 / 2 : ℝ) ^ k) ^ c * ((1 / 2 : ℝ) ^ k) ^ b *
    ((1 / 2 : ℝ) ^ b) ^ m
  have hα : P = q ^ s131α true k c b m := by
    have e : P = q ^ (2 * c * k + b * k + b * m) := by
      simp only [P]
      rw [hq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; ring
    rw [e]; unfold s131α; simp
  have he : e0 ^ n ≤ e0 ^ (n - (k + c + b + m)) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set N := ((s062Cfg n (s155D n k c b m v xs).s).card : ℝ)
  have hP : 0 ≤ P := by positivity
  set Xc := (n.choose k : ℝ) * n.choose c * n.choose b * n.choose m
  set F := 1 - ((k + c + b + m : ℕ) : ℝ) ^ 2 / n
  have hrq : (s155D n k c b m v xs).rq = s131rq := rfl
  have hs : (s155D n k c b m v xs).s = ![k, c, b, m] := rfl
  rw [hrq, hs]
  calc F * ι * ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k) * ((n.choose c : ℝ) *
        ((1 / 2 : ℝ) ^ k) ^ c) * ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b) *
        ((n.choose m : ℝ) * ((1 / 2 : ℝ) ^ b) ^ m) * e0 ^ n
      = (Xc * F) * (P * ι * e0 ^ n) := by ring
    _ ≤ N * (q ^ s131α true k c b m * ι * e0 ^ (n - (k + c + b + m))) := by
        refine mul_le_mul (by simpa [hs] using hcfg) ?_ (by positivity) (by positivity)
        rw [hα]
        exact mul_le_mul_of_nonneg_left he (mul_nonneg (pow_nonneg hq0.le _) hι)

/-- The exponent of the first three factors (as `s131_exp`, with `1.18 L`). -/
lemma s155_exp {L ℓ k c b γ β : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hk : L - 2 * (2 + ℓ) ≤ k) (hc : L - 2 * (1 + ℓ) ≤ c) (hb : L - 2 * (1 + ℓ) ≤ b)
    (hk' : k ≤ L) (hc' : c ≤ L) (hb' : b ≤ L)
    (g1 : 1 ≤ 1 + Real.log γ) (b0 : 0 ≤ 1 + Real.log β)
    (f2 : -7 / 100 ≤ 1 + Real.log β - β) (f1 : 125 / 100 ≤ 2 + 2 * Real.log γ - γ) :
    118 / 100 * L - 2 * (2 + ℓ) * (1 + Real.log β) - 4 * (1 + ℓ) * (1 + Real.log γ) ≤
      k * (1 + Real.log β) + c * (1 + Real.log γ) + b * (1 + Real.log γ) - (γ + β) * L := by
  have h1 : 0 ≤ (k - (L - 2 * (2 + ℓ))) * (1 + Real.log β) := mul_nonneg (by linarith) b0
  have h3 : 0 ≤ (c - (L - 2 * (1 + ℓ))) * (1 + Real.log γ) :=
    mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (b - (L - 2 * (1 + ℓ))) * (1 + Real.log γ) :=
    mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ L * ((1 + Real.log β - β) + (2 + 2 * Real.log γ - γ) - 118 / 100) :=
    mul_nonneg hL (by linarith)
  nlinarith

-- many real-number estimates in one proof (as in `s131_Elow_ge`)
set_option maxHeartbeats 1600000 in
/-- **The first moment**: `E_low ≥ e^{L/100}`. -/
theorem s155_Elow_ge : ∀ᶠ n : ℕ in atTop, Real.exp (s059L n / 100) ≤ s155Elow n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  filter_upwards [s155_facts, s154_facts, s155_ι_half, s155_ι_tendsto.eventually
    (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hs hf hι hι1
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, ⟨c1, c2, c3, c4, c5⟩, ⟨b1, b2, b3, b4, b5⟩, -, -, ⟨m1, m2⟩,
    ht, -⟩ := hs
  obtain ⟨hn, hL, hlog1, hlog2, hlog3, -, -, -, -, -, -, -, -, -, -, -, -, hn4⟩ := hf
  set L := s059L n with hLdef
  set ℓ := Real.log L with hℓ
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s155b n
  set m := s154m n
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLn : 1000 * L ^ 2 ≤ n := by linarith
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ 2 * L → 2 * s ^ 2 ≤ n := by
    intro s hs
    have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have : ((2 * s ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (s : ℝ) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ h0 hs 2
      linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by linarith
  -- the parameters
  set γ := (n : ℝ) * (1 / 2 : ℝ) ^ k / L with hγ
  set β := (n : ℝ) * (1 / 2 : ℝ) ^ c / L with hβ
  set θ := (n : ℝ) * (1 / 2 : ℝ) ^ b / m with hθ
  have hγ1 : √2 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ hL0]; linarith
  have hβ1 : √2 / 2 ≤ β := by rw [hβ, le_div_iff₀ hL0]; linarith
  have hβ2 : β ≤ √2 := by rw [hβ, div_le_iff₀ hL0]; linarith
  have hθ1 : 1 / (2 * √2) ≤ θ := by
    rw [hθ, le_div_iff₀ hm0]
    have : 1 / (2 * √2) * (m : ℝ) = m / (2 * √2) := by ring
    linarith
  have hθ2 : θ ≤ 1 / √2 := by
    rw [hθ, div_le_iff₀ hm0]
    have : 1 / √2 * (m : ℝ) = m / √2 := by ring
    linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ1
  have hγn : (n : ℝ) * (1 / 2 : ℝ) ^ k = γ * L := by rw [hγ]; field_simp
  have hβn : (n : ℝ) * (1 / 2 : ℝ) ^ c = β * L := by rw [hβ]; field_simp
  have hθn : (n : ℝ) * (1 / 2 : ℝ) ^ b = θ * m := by rw [hθ]; field_simp
  have lg1 : 1 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have lg3 : 1 + Real.log γ ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < γ); linarith
  have lb0 : 0 ≤ 1 + Real.log β := by
    have h := Real.log_le_log (by positivity) hβ1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2] at h; linarith
  have lb2 : 1 + Real.log β ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < β); linarith
  have hΦ := s154_Phi_ge hθ1 hθ2
  -- the factors
  have Tk := s062_T_ge (n := n) (s := k) (x := (1 / 2 : ℝ) ^ c) (ρ := β) (L := L) (by positivity)
    k1 (hsn k (by linarith)) (by linarith) hβn k2
  have Tc := s062_T_ge (n := n) (s := c) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    c1 (hsn c (by linarith)) (by linarith) hγn c2
  have Tb := s062_T_ge (n := n) (s := b) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L)
    (by positivity) b1 (hsn b (by linarith)) (by linarith) hγn b2
  have Tm := s062_T_ge (n := n) (s := m) (x := (1 / 2 : ℝ) ^ b) (ρ := θ) (L := m)
    (by positivity) hm1 (hsn m (by linarith)) hθ0 hθn le_rfl
  -- `e₀^n`
  have hx : ∀ s : ℕ, 1 ≤ s → (1 / 2 : ℝ) ^ s ≤ 1 / 2 := fun s hs => by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have hx3 : ∀ s : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ 3 * L → (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) ≤
      1 / 5 := by
    intro s hs
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
    have : (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 / n := by
      field_simp
    rw [this, div_le_iff₀ hn0]
    have h00 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s := by positivity
    have : ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ h00 hs 2
    nlinarith
  have hbm : (n : ℝ) * (1 / 2 : ℝ) ^ b ≤ 3 * L := by
    have : (m : ℝ) / √2 ≤ m := div_le_self (by positivity) (by linarith)
    linarith
  have hE0 : Real.exp (-(γ + β) * L - 2 * θ * m - 1) ≤ s155e0 n ^ n := by
    rw [s155_e0_eq, mul_pow, mul_pow, mul_pow]
    have a1 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ k) (by positivity) (hx k k1) n
    have a2 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ c) (by positivity) (hx c c1) n
    have a3 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ b) (by positivity) (hx b b1) n
    have q1 := hx3 k (by nlinarith)
    have q2 := hx3 c (by nlinarith)
    have q3 := hx3 b hbm
    have hp : ∀ s : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ s) ^ n := by
      intro s
      have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) n
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (Real.exp_pos _).le (hp k)) a3
      (Real.exp_pos _).le (by have := hp k; have := hp c; positivity)) a3 (Real.exp_pos _).le
      (by have := hp k; have := hp c; have := hp b; positivity)
    refine le_trans ?_ hprod
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsplit : ∀ x : ℝ, (n : ℝ) * (x + 2 * x ^ 2) = n * x + n * (2 * x ^ 2) := fun x => by ring
    simp only [hsplit]
    nlinarith [hγn, hβn, hθn, q1, q2, q3]
  -- `(1 - t²/n) ι ≥ 1/4`
  have htt : s155t n = k + c + b + m := rfl
  have ht0 : (0 : ℝ) ≤ ((s155t n : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht5 : ((s155t n : ℕ) : ℝ) ≤ 5 * L := by linarith
  have ht2 : ((s155t n : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have : ((s155t n : ℕ) : ℝ) ^ 2 ≤ (5 * L) ^ 2 := pow_le_pow_left₀ ht0 ht5 2
    linarith
  have hFι : 1 / 4 ≤ (1 - ((s155t n : ℕ) : ℝ) ^ 2 / n) * s155ι n := by
    have hfr : 1 / 2 ≤ 1 - ((s155t n : ℕ) : ℝ) ^ 2 / n := by
      rw [le_sub_comm, div_le_iff₀ hn0]; linarith only [ht2]
    calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hfr hι.le (by norm_num) (by linarith only [hfr])
  rw [htt] at hFι ht2
  have hlow := s155_Elow_prod (k := k) (c := c) (b := b) (m := m) (v := s154v n) (xs := s154x n)
    hn (by linarith only [ht2, hn0]) (by linarith only [hι])
  -- assemble
  set Lg := Real.log (2 * Real.exp 1 * (2 * L + 1))
  have hlc : Real.log (2 * Real.exp 1 * c) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlb : Real.log (2 * Real.exp 1 * b) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlk : Real.log (2 * Real.exp 1 * k) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlm : Real.log (2 * Real.exp 1 * m) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hLg0 := s062_Lg_le (L := 2 * L) (by linarith only [hL])
  have hLg : Lg ≤ 4 + ℓ := by
    have e : Real.log (2 * L) = Real.log 2 + ℓ := Real.log_mul (by norm_num) hL0.ne'
    linarith
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hex := s155_exp (L := L) (ℓ := ℓ) (k := k) (c := c) (b := b) (γ := γ) (β := β)
    hL0.le (by linarith only [hlog1]) (by linarith only [k3])
    (by linarith only [c3]) (by linarith only [b3]) k2 c2 b2 lg1 lb0
    (s062_f2_ge hβ1 hβ2) (s062_f1_ge hγ1 hγ2)
  set E0 := s155e0 n ^ n
  set Tk' := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k
  set Tc' := (n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c
  set Tb' := (n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b
  set Tm' := (n.choose m : ℝ) * ((1 / 2 : ℝ) ^ b) ^ m
  have hprod : Real.exp (k * (1 + Real.log β) - Real.log (2 * Real.exp 1 * k)) *
      Real.exp (c * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * c)) *
      Real.exp (b * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * b)) *
      Real.exp (m * (1 + Real.log θ) - Real.log (2 * Real.exp 1 * m)) *
      Real.exp (-(γ + β) * L - 2 * θ * m - 1) ≤ Tk' * Tc' * Tb' * Tm' * E0 :=
    mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul Tk Tc (Real.exp_pos _).le
      (by positivity)) Tb (Real.exp_pos _).le (by positivity)) Tm (Real.exp_pos _).le
      (by positivity)) hE0 (Real.exp_pos _).le (by positivity)
  have hP : 0 ≤ Tk' * Tc' * Tb' * Tm' * E0 := by
    have : 0 ≤ E0 := le_trans (Real.exp_pos _).le hE0
    positivity
  have hlow' : 1 / 4 * (Tk' * Tc' * Tb' * Tm' * E0) ≤ s155Elow n := by
    refine le_trans ?_ hlow
    calc 1 / 4 * (Tk' * Tc' * Tb' * Tm' * E0)
        ≤ (1 - ((k + c + b + m : ℕ) : ℝ) ^ 2 / n) * s155ι n *
            (Tk' * Tc' * Tb' * Tm' * E0) :=
          mul_le_mul_of_nonneg_right hFι hP
      _ = _ := by unfold E0 s155e0; ring
  refine le_trans ?_ hlow'
  clear_value E0 Tk' Tc' Tb' Tm'
  have h14 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hsq : ℓ ≤ ℓ ^ 2 := by nlinarith only [hlog1]
  have hmΦ : -761 / 1000 * (m : ℝ) ≤ m * (1 + Real.log θ) - 2 * θ * m := by
    have := mul_le_mul_of_nonneg_left hΦ hm0.le
    linarith
  have hk1 : 2 * (2 + ℓ) * (1 + Real.log β) ≤ 4 * (2 + ℓ) :=
    by nlinarith only [lb2, lb0, hlog1]
  have hc1 : 4 * (1 + ℓ) * (1 + Real.log γ) ≤ 12 * (1 + ℓ) :=
    by nlinarith only [lg3, lg1, hlog1]
  have hfin : Real.exp (L / 100) ≤ Real.exp (-Real.log 4) *
      (Real.exp (k * (1 + Real.log β) - Real.log (2 * Real.exp 1 * k)) *
      Real.exp (c * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * c)) *
      Real.exp (b * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * b)) *
      Real.exp (m * (1 + Real.log θ) - Real.log (2 * Real.exp 1 * m)) *
      Real.exp (-(γ + β) * L - 2 * θ * m - 1)) := by
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith only [hex, hlk, hlc, hlb, hlm, hLg, h4, hsq, hlog1, hlog3, hmΦ, hk1, hc1, m2, hL]
  refine hfin.trans ?_
  rw [h14]
  exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le

/-! ## `Cl / E_low → 0` -/

lemma s155_Cl_le : ∀ᶠ n : ℕ in atTop, 0 ≤ s155Cl n ∧ s155Cl n ≤ 48 * (s059L n + 1) := by
  filter_upwards [s155_e0_facts, s155_ι_half, s155_facts] with n he hι hs
  obtain ⟨-, -, -, ⟨j1, j2⟩, -⟩ := hs
  have hι0 : 0 < s155ι n := by linarith
  have hinvι : (s155ι n)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hι0 (by norm_num)]; linarith
  have he0 := he.1
  have hpos : (0 : ℝ) ≤ (s155e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) := by positivity
  unfold s155Cl
  refine ⟨by positivity, ?_⟩
  have : 0 ≤ (s155ι n)⁻¹ := by positivity
  have hj0 : (0 : ℝ) ≤ s062j30639 n := Nat.cast_nonneg _
  calc 8 * (s062j30639 n : ℝ) * (s155ι n)⁻¹ * (s155e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)
      ≤ 8 * (s059L n + 1) * 2 * 3 := by
        have a1 : 8 * (s062j30639 n : ℝ) * (s155ι n)⁻¹ ≤ 8 * (s059L n + 1) * 2 :=
          mul_le_mul (by linarith) hinvι this (by linarith)
        exact mul_le_mul a1 he.2 hpos (by linarith)
    _ = 48 * (s059L n + 1) := by ring

/-- **`Cl / E_low → 0`.** -/
lemma s155_ClE : Tendsto (fun n => s155Cl n / s155Elow n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 48 * Real.exp (-(s059L n / 200))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => s059L n / 200) atTop atTop :=
      s059_tendsto_L.atTop_div_const (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul 48
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [s155_Cl_le, s155_Elow_ge] with n h1 h2
    exact div_nonneg h1.1 ((Real.exp_pos _).le.trans h2)
  · filter_upwards [s155_Cl_le, s155_Elow_ge, s059_tendsto_L.eventually_ge_atTop 100000]
      with n h1 h2 hL
    set L := s059L n
    have hE0 : 0 < Real.exp (L / 100) := Real.exp_pos _
    have hL1 : L + 1 ≤ Real.exp (L / 200) := by
      have := Real.quadratic_le_exp_of_nonneg (x := L / 200) (by positivity)
      nlinarith
    calc s155Cl n / s155Elow n
        ≤ 48 * Real.exp (L / 200) / Real.exp (L / 100) := by
          refine div_le_div₀ (by positivity) (h1.2.trans ?_) hE0 h2
          linarith
      _ = 48 * Real.exp (-(L / 200)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; ring_nf

end Modal.Random
