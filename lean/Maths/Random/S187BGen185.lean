import Maths.Random.S184RatGroups

/-!
# S187B, part 6: Theorem 185 with any target frame

`s187b_S185_gen` is the proof of `S185` (Maths/Statements/S185.lean) with its last step replaced,
as `s187b_S184_gen` does for Theorem 184: a good configuration (`s185Good`) of the merged frame
`RF` and any event `Ev` with `Pr(¬Ev) → 0` are assumed to give a partition onto a frame `RG`.
The second moment is unchanged (copied verbatim). `s187b_present_of_data185` is
`s185r_present_of_data` with the same change.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {m : ℕ}

/-- **Theorem 185 with any target frame** (with the restriction `r < 2^{a_Y}`). -/
theorem s187b_S185_gen (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (r : Fin m → ℕ) (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (a : Fin m → ℝ)
    (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g ∧ (r g : ℝ) < (2 : ℝ) ^ a (sc.par g))
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t => s184β a t n)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hτ : S184Overlap RF sc.s (s184κ sc a) τ)
    {β : Type*} (RG : β → β → Prop) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s184k sc a n), s185Good RF sc r ω x →
      Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG) :
    Modal.Present (1 / 2) RG := by
  classical
  set A := s184Aa a with hAdef
  have hA1 : 1 ≤ A := s184_A_pos a
  set K₀ : ℝ := (m + 1) * (2 : ℝ) ^ (A + 1) + 2 with hK₀
  have h2A : (0 : ℝ) < (2 : ℝ) ^ (A + 1) := by positivity
  have hK₀0 : 0 < K₀ := by positivity
  set T : ℕ → ℕ := fun n => ∑ t, s184k sc a n t with hT
  set R := s184R sc
  set ε : ℕ → ℝ := fun n => K₀ * s059L n / n with hε
  set ι₀ : ℕ → ℝ := fun n => (1 - ε n) ^ (R * T n) * (1 - ((R * T n : ℕ) : ℝ) * ε n) with hι₀
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set c : ℝ := (1 + τ) / 2 with hc
  set i₁ : ℕ → ℕ := fun n => ⌊ε₁ * s059L n⌋₊ with hi₁
  set i₂ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₂
  set D := fun n => s185D RF sc r n (s184k sc a n) with hD
  set α : ℕ → ℕ := fun n => ∑ t, s184k sc a n t * s184k sc a n (sc.Y t) with hα
  have hF := s184_facts sc a
  -- the total size
  have hTK : ∀ᶠ n in atTop, (T n : ℝ) ≤ K₀ * s059L n := by
    filter_upwards [hF] with n F
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have h1 : ∀ t, (s184k sc a n t : ℝ) ≤ (2 : ℝ) ^ (A + 1) * s059L n := fun t => by
      have := F.kK t
      have e : (2 : ℝ) ^ (A + 1) = 2 * (2 : ℝ) ^ A := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
      nlinarith
    have : (T n : ℝ) ≤ m * ((2 : ℝ) ^ (A + 1) * s059L n) := by
      simp only [hT]; push_cast
      calc ∑ t, (s184k sc a n t : ℝ) ≤ ∑ _t : Fin m, (2 : ℝ) ^ (A + 1) * s059L n :=
            Finset.sum_le_sum fun t _ => h1 t
        _ = _ := by simp
    have hL0 : 0 ≤ s059L n := by linarith
    nlinarith
  -- the requirements
  have hεr : ∀ᶠ n in atTop, ∀ t, (1 - 1 / 2 : ℝ) ^ s184k sc a n t ≤ ε n := by
    filter_upwards [hF] with n F t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have h := F.nx t
    have hL0 : 0 ≤ s059L n := by linarith [F.L2]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hε]
    simp only
    rw [le_div_iff₀ hn0, mul_comm]
    have : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
      refine mul_le_mul_of_nonneg_right ?_ hL0
      have : (0 : ℝ) ≤ m * (2 : ℝ) ^ (A + 1) := by positivity
      rw [hK₀]; nlinarith
    linarith
  -- `R T ε → 0`
  have hRTε : Tendsto (fun n => ((R * T n : ℕ) : ℝ) * ε n) atTop (𝓝 0) := by
    have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos (R * K₀ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      have := s184_L_nonneg n
      simp only [hε]; positivity
    · filter_upwards [hTK, eventually_ge_atTop 1] with n hTn hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
      rw [e2]
      simp only [hε]
      push_cast
      have hL0 : 0 ≤ s059L n := by
        unfold s059L; exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have : (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) ≤ R * (K₀ * s059L n) * (K₀ * s059L n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTn hR0) (by positivity)
      calc (R : ℝ) * (T n : ℝ) * (K₀ * s059L n / n)
          = (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) * (n : ℝ)⁻¹ := by ring
        _ ≤ R * (K₀ * s059L n) * (K₀ * s059L n) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = R * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by ring
  have hε0 : ∀ n, 0 ≤ ε n := fun n => by
    have := s184_L_nonneg n
    simp only [hε]; positivity
  have hεsmall : ∀ᶠ n in atTop, ε n ≤ 1 / 2 := by
    have hlim := s062_tendsto_L_pow 1 (b := 1) one_pos K₀
    filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hn hn1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn1]
    rw [e2, pow_one] at hn
    simp only [hε]
    calc K₀ * s059L n / n = K₀ * (s059L n * (n : ℝ)⁻¹) := by ring
      _ ≤ 1 / 2 := hn
  -- `ι → 1`
  have hι₀bd : ∀ᶠ n in atTop, (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2 ≤ ι₀ n ∧ ι₀ n ≤ 1 := by
    filter_upwards [hRTε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hεsmall]
      with n hn hεn
    have h0 : 0 ≤ 1 - ((R * T n : ℕ) : ℝ) * ε n := by linarith
    have h1 := one_sub_pow_ge (x := ε n) (by linarith) (R * T n)
    have h2 : (1 - ε n) ^ (R * T n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hε0 n])
    have h3 : 0 ≤ (1 - ε n) ^ (R * T n) := pow_nonneg (by linarith) _
    have h4 : 1 - ((R * T n : ℕ) : ℝ) * ε n ≤ 1 := by
      have : 0 ≤ ((R * T n : ℕ) : ℝ) * ε n := mul_nonneg (Nat.cast_nonneg _) (hε0 n)
      linarith
    simp only [hι₀]
    push_cast at h1 h0 h4 ⊢
    constructor
    · rw [sq]; exact mul_le_mul_of_nonneg_right h1 h0
    · calc (1 - ε n) ^ (R * T n) * (1 - (R : ℝ) * (T n : ℝ) * ε n) ≤ 1 * 1 :=
            mul_le_mul h2 h4 h0 zero_le_one
        _ = 1 := one_mul 1
  have hι₀lim : Tendsto ι₀ atTop (𝓝 1) := by
    have hlo : Tendsto (fun n => (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hRTε).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hι₀bd] with n h; exact h.1
    · filter_upwards [hι₀bd] with n h; exact h.2
  -- the cost of the part requirements: `ι = ι₀ (1 - η)`
  set η : ℕ → ℝ := fun n => s185η (1 - 1 / 2) r (s184k sc a n) n with hη
  have hηlim : Tendsto η atTop (𝓝 0) := s185_eta_tendsto sc a r hr
  set ι : ℕ → ℝ := fun n => ι₀ n * (1 - η n) with hι
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have := hι₀lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim)
    simpa using this
  -- eventually `ι ≥ 1/2`, `T² ≤ n/2`, the small term
  have hιh : ∀ᶠ n in atTop, 1 / 2 ≤ ι n := hιlim.eventually (le_mem_nhds (by norm_num))
  have hT2 : ∀ᶠ n in atTop, ((T n : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (2 * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hTK, hlim, eventually_ge_atTop 1] with n hTn hs hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
    rw [e2] at hs
    have hb : 2 * K₀ ^ 2 * s059L n ^ 2 ≤ n := by
      have : 2 * K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rwa [mul_inv_le_iff₀ hn0, one_mul] at this
    have hT0 : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
    have : ((T n : ℕ) : ℝ) ^ 2 ≤ (K₀ * s059L n) ^ 2 := pow_le_pow_left₀ hT0 hTn 2
    nlinarith
  have hsmall : ∀ᶠ n : ℕ in atTop,
      4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ 1 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (4 * m * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hF, hlim] with n F hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2] at hs
    have hL0 := s184_L_nonneg n
    have h1 : ∀ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤
        K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ := by
      intro t
      have hx := F.nx t
      have hK : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
        refine mul_le_mul_of_nonneg_right ?_ hL0
        have : (0 : ℝ) ≤ m * (2 : ℝ) ^ (A + 1) := by positivity
        rw [hK₀]; nlinarith
      have hx' : (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤ K₀ * s059L n := hx.trans hK
      have hx0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t := by positivity
      have : ((n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ (K₀ * s059L n) ^ 2 :=
        pow_le_pow_left₀ hx0 hx' 2
      calc (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2
          = ((n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 * (n : ℝ)⁻¹ := by
            field_simp
        _ ≤ (K₀ * s059L n) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2
        ≤ 4 * ∑ _t : Fin m, K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h1 t) (by norm_num)
      _ = 4 * m * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by simp; ring
      _ ≤ 1 := hs
  -- `err ≤ φ L`
  have herr : ∀ φ : ℝ, 0 < φ → ∀ c₀ : ℝ, ∀ᶠ n in atTop,
      c₀ + m * s184err a (s059L n) ≤ φ * s059L n := by
    intro φ hφ c₀
    filter_upwards [s184_ev_sqrt (c₀ + m * (s184Aa a * s184Bb a + s184Bb a + 3))
      (m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a))) hφ,
      s059_tendsto_L.eventually_ge_atTop 1] with n h hL1
    have := s184_err_le a hL1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  -- the first moment
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  have hE : Tendsto Elow atTop atTop := by
    have hlim : Tendsto (fun n : ℕ => 1 / 4 * Real.exp (φ₀ / 2 * s059L n)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp
        (s059_tendsto_L.const_mul_atTop (by positivity)))
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [hF, hιh, hT2, hsmall, hΦ, herr (φ₀ / 2) (by positivity) (2 * m + 1)]
      with n F hιn hTn hsn hΦn hen
    refine le_trans ?_ (s184_Elow_Phi hsc F hιn hTn hsn)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hL0 := s184_L_nonneg n
    have : φ₀ * s059L n ≤ s059L n * s184Phi sc (fun c => s184β a c n) := by nlinarith
    linarith
  have hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      Elow n ^ 2) atTop (𝓝 0) := by
    refine s184_Mid_tendsto (fun n => s184k sc a n sc.s) i₁ i₂ Elow (c₁ := ε₁)
      (C := m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) hε₁0 (by
        have := s184_A_pos a; unfold s184Bb; positivity) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with n F
      exact ⟨F.k1 _, (F.crit_L _ (Or.inl rfl)).1⟩
    · filter_upwards with n
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards with n
      exact (Nat.ceil_lt_add_one (by have := s184_L_nonneg n; positivity)).le
    · filter_upwards [hF, hιh, hT2, hsmall, herr 1 one_pos 0] with n F hιn hTn hsn hen
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hen' : s184err a (s059L n) ≤ s059L n := by
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos sc.s
        have he0 : 0 ≤ s184err a (s059L n) := by
          unfold s184err
          have := s184_A_pos a
          have hL1 : (1 : ℝ) ≤ s059L n := by linarith [F.L2]
          have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
          have : 0 ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (s059L n + 1) + 1)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ Real.exp 1 := by
                have := Real.add_one_le_exp (1 : ℝ); linarith
              have : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a * (s059L n + 1) := by positivity
              nlinarith)
          unfold s184Bb; positivity
        nlinarith
      exact ⟨_, le_refl _, s184_Elow_Tk hsc F hιn hTn hsn hen'⟩
  -- assemble
  refine s184_present_half RG D (c := c) (by rw [hc]; linarith) (by rw [hc]; linarith)
    Ev α ι i₁ i₂ (K := K₀) hK₀0
    (Eventually.of_forall fun n => s185_valid hsc r n _)
    (Eventually.of_forall fun n ω hω => s184_card_A hsc hω) ?_ hιlim ?_ hTK ?_ ?_
    (Eventually.of_forall fun n => Nat.le_ceil _) hE hMid ?_ ?_
  · filter_upwards [hιh] with n h; linarith
  · -- the probability of one configuration
    filter_upwards [hεr, hεsmall, hηlim.eventually (ge_mem_nhds one_pos)]
      with n hrq hεn hηn ω hω
    have h := s184_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num) hω
      (ε := ε n) (fun r => hrq _) (hε0 n) (by linarith)
    rw [s184_card_A hsc hω] at h
    have h2 := s185_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num) r hω
    have hη1 : 0 ≤ 1 - η n := by linarith
    have h3 := (mul_le_mul_of_nonneg_left h hη1).trans h2
    refine le_trans (le_of_eq ?_) h3
    simp only [hι, hι₀, hη, hD, s185D]
    ring
  · filter_upwards [hεr] with n hrq r
    exact hrq _
  · -- the far pairs
    filter_upwards [hF, s059_tendsto_L.eventually_ge_atTop (4 * τ / (1 - τ) + 1)] with n F hLb
      ω hω ω' hω' hi
    have hL0 := s184_L_nonneg n
    have hM : (0 : ℝ) < s059L n + 1 := by linarith
    have h := s184_card_AA_le hω hω' sc.s hτ hτ0 hM (fun t => F.kκ t)
    have hi' : ((ω sc.s ∩ ω' sc.s).card : ℝ) ≤ ε₁ * s059L n := by
      have : ((ω sc.s ∩ ω' sc.s).card : ℝ) ≤ (i₁ n : ℝ) := by exact_mod_cast hi
      exact this.trans (Nat.floor_le (by positivity))
    have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
    have hcoef : 2 * ((ω sc.s ∩ ω' sc.s).card : ℝ) + τ * (s059L n + 1) ≤ c * s059L n := by
      have h1 : τ ≤ (1 - τ) / 4 * s059L n := by
        have : 4 * τ / (1 - τ) ≤ s059L n := by linarith
        rw [div_le_iff₀ (by linarith)] at this
        nlinarith
      rw [hc]; rw [hε₁] at hi'; nlinarith
    have hcard : (((D n).A ω ∩ (D n).A ω').card : ℝ) ≤
        c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hcoef hU0)
    unfold s184θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard
  · exact hmap
  · exact hEv

/-- **`s185r_present_of_data` with any target frame.** -/
theorem s187b_present_of_data185 (RF : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RF] (r : Fin m → ℕ) (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (d : ℕ)
    (hd : 0 < d) (A : Fin m → ℤ)
    (hr : ∀ g, 2 ≤ r g →
      ¬ sc.Crit g ∧ 0 ≤ A (sc.par g) ∧ r g ^ d < 2 ^ (A (sc.par g)).toNat)
    (u : ℕ → ℚ) (hu : s184rTab d u) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hΦ : ∀ J : Fin d, φ₀ ≤ s184rLow sc d u (s184rE d A J) ∧
      φ₀ ≤ s184rLow sc d u (fun t => s184rE d A J t + 1))
    (κN : Fin m → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (hκ : ∀ t, (1 : ℚ) ≤ (κN t : ℚ) / κD ∧
      (¬ sc.Crit t → s184rU d u (A (sc.par t) + d) ≤ (κN t : ℚ) / κD))
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD)
    {β : Type*} (RG : β → β → Prop) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s184k sc (fun t => (A t : ℝ) / d) n),
      s185Good RF sc r ω x → Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG) :
    Modal.Present (1 / 2) RG := by
  have hcert := s184_overlap_certN RF sc.s κN κD hκD τN τD hτD (s184wf wL) (s184gf gL) DN hDN
    hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s187b_S185_gen RF r sc hsc (fun t => (A t : ℝ) / d)
    (fun g hg => ?_) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀)
    (s184r_Phi_rat sc d hd A u hu φ₀ hΦ) (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun t => s184r_κ_le sc hd hu A κN κD hκ t) RG Ev hEv hmap
  · obtain ⟨hc, h0, hlt⟩ := hr g hg
    exact ⟨hc, s184r_lt_rpow hd (r g) h0 hlt⟩
  · rw [div_lt_one hτD']; exact_mod_cast hτ1

end Modal.Random
