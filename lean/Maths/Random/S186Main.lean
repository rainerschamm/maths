import Maths.Random.S186Glue

/-!
# S186 (general), part 17: Theorem 186 (one chosen cluster), at `p = 1/2`

`s186g_ratio_G`: for large `n`, `E[W²]/E[W]² ≤ GF(n) + 3 e^{-φ₀ L/4}` with `GF → 1`;
**`S186g`**: a frame with a scheme with one choice (no leaf groups), window starts `a`, `ξ > 1`
(`ξ ≥ 2` when the remainder is a leaf) satisfying (C1)–(C3) with a margin `φ₀ > 0` for large
`n`, and an overlap constant `τ < 1` (with the remainder, or `Q`, as a cluster of size
`(ξ - 1) L`) is present at `p = 1/2`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {ξ : ℝ}

/-- `ι = 1 - 2m T ε`. -/
noncomputable def s186gIota (ch : S186gScheme m) (a : Fin m → ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * s186gEps m a ξ n

lemma s186g_half_m0 {n : ℕ} (hL : 1 ≤ s059L n) :
    (1 / 2 : ℝ) ^ s186gM0 n ≤ 1 / s059L n ^ 2 := by
  have hL0 : 0 < s059L n := by linarith
  have h := s062_half_pow_le (i := s186gM0 n) (x := 2 * Real.logb 2 (s059L n))
    (Nat.le_ceil _)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  refine h.trans (le_of_eq ?_)
  rw [show -(2 * Real.logb 2 (s059L n)) = Real.logb 2 (s059L n) * (-2) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0,
    Real.rpow_neg hL0.le, Real.rpow_two, one_div]

/-- `ι → 1`. -/
lemma s186g_iota_tendsto (hξ : 1 < ξ) (hcf : ∀ᶠ n in atTop, S186gFacts ch a ξ n) :
    Tendsto (s186gIota ch a ξ) atTop (𝓝 1) := by
  set R : ℝ := ((m + m : ℕ) : ℝ)
  set K := s186gKK m a ξ
  set Kt := s186gKt m a ξ
  have hKt := s186g_Kt_pos (m := m) (a := a) hξ
  have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos (R * Kt * K)
  have hK0 : 0 ≤ K := by
    have := (s186g_KK_ge (m := m) (a := a) hξ).2
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hb : ∀ᶠ n : ℕ in atTop, |s186gIota ch a ξ n - 1| ≤
      R * Kt * K * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) := by
    filter_upwards [hcf] with n F
    have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
    have hT : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ≤ Kt * s059L n := s186g_T_le F hξ
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-s059L n) := s062_inv_n F.F.n1
    have e : s186gIota ch a ξ n - 1 = -(R * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) *
        (K * s059L n * (n : ℝ)⁻¹)) := by
      simp only [s186gIota, s186gEps]; ring
    have h0 : 0 ≤ ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [e, abs_neg, abs_of_nonneg (by positivity), hinv, one_mul]
    have : R * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * (K * s059L n) ≤
        R * Kt * K * s059L n ^ 2 := by
      have hR : 0 ≤ R := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hT hR
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K * s059L n by positivity)
      calc R * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * (K * s059L n) ≤
          R * (Kt * s059L n) * (K * s059L n) := h2
        _ = R * Kt * K * s059L n ^ 2 := by ring
    calc R * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * (K * s059L n * (2 : ℝ) ^ (-s059L n))
        = R * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * (K * s059L n) * (2 : ℝ) ^ (-s059L n) := by
          ring
      _ ≤ R * Kt * K * s059L n ^ 2 * (2 : ℝ) ^ (-s059L n) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [hb] with n h
  simpa [Real.norm_eq_abs] using h

set_option maxHeartbeats 1600000 in
/-- **The second moment at a fixed `n`**, from explicit numerical facts. -/
theorem s186g_ratio_fixed (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) {n : ℕ}
    (F : S186gFacts ch a ξ n) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) {φ₀ : ℝ} (i₁ : ℕ)
    (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc) ^ 2 ≤ 1)
    (hε1 : s186gEps m a ξ n ≤ 1) (hRε : ((m + m : ℕ) : ℝ) * s186gEps m a ξ n ≤ 1 / 4)
    (hι : 1 / 2 ≤ s186gIota ch a ξ n)
    (h1 : 4 * ((m + m : ℕ) : ℝ) * s186gKK m a ξ *
      (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h2 : s186gKK m a ξ ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h3 : 2 * s186gKK m a ξ * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h4 : 4 * s186gKK m a ξ ^ 2 * (s059L n ^ 2 *
      (2 : ℝ) ^ (-((1 - (1 + τ) / 2) / 2 * s059L n))) ≤ 1)
    (hci : 2 * (i₁ : ℝ) + τ * s186gMM a ξ n ≤ (1 + τ) / 2 * s059L n)
    (hm0 : (2 : ℝ) ^ (s184Aa a + 1) * s059L n * (1 / 2 : ℝ) ^ s186gM0 n ≤ 1)
    (hnε : ((m + m : ℕ) : ℝ) ^ 2 * (n * s186gEps m a ξ n ^ 2) ≤ 1)
    (h4δ : 4 * (((m + m : ℕ) : ℝ) * s186gEps m a ξ n) *
      (2 * m * (2 : ℝ) ^ s184Aa a * s059L n + 2 * m + 3 + 2 * ((m + m : ℕ) : ℝ) ^ 2) ≤ 1)
    (hm0k : s186gM0 n + 1 ≤ s184k ch.sc a n ch.c)
    (hkn2 : 4 * (2 : ℝ) ^ s184Aa a * s059L n ≤ n)
    (hexp : (m : ℝ) * (4 * ((2 : ℝ) ^ s184Aa a) ^ 3 * s059L n * (1 / 2 : ℝ) ^ s186gM0 n) ≤
      1 / 2)
    (hr : 2 * s186gKK m a ξ * s059L n ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 1 / 4)
    (he2κ : ((2 * ∑ t ∈ s186gCh ch, s186gk ch a ξ n t.castSucc : ℕ) : ℝ) *
      (((m + m : ℕ) : ℝ) * s186gEps m a ξ n) ≤ 1 / 2)
    (heks : (s186gk ch a ξ n ch.sc.s.castSucc : ℝ) *
      (((m + m : ℕ) : ℝ) * s186gEps m a ξ n) ≤ 1 / 2)
    (htn : 2 * (∑ i, s186gk ch a ξ n i) + s186gk ch a ξ n ch.sc.s.castSucc +
      ∑ t ∈ s186gCh ch, s186gk ch a ξ n t.castSucc ≤ n)
    (ht2 : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 < n)
    (hkn : ∀ t ∈ s186gCh ch, s186gk ch a ξ n t.castSucc < n)
    (hB1 : Real.log (256 * s186gKK m a ξ ^ 2) + 3 * Real.log (s059L n) + s186gErr ch a ξ n ≤
      3 / 4 * φ₀ * s059L n)
    (hB2 : Real.log 16 + Real.log ((s186gM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186gM0 n) +
      s186gErr ch a ξ n + s186gErrH ch a ξ n ≤ 7 / 4 * φ₀ * s059L n)
    (hB3 : Real.log 32 + (2 * m + 3 + 2 * ((m + m : ℕ) : ℝ) ^ 2) +
      (m * s184err a (s059L n) + |Real.log (s184β a ch.Y n * s059L n / s186gB ξ n)| +
        Real.log (2 * Real.exp 1 * s186gB ξ n)) ≤ 3 / 4 * φ₀ * s059L n)
    (hc1 : φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hc12 : 2 * φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n) + s186gH ξ +
      s186gPhiS ch (fun t => s184β a t n))
    (hc3 : φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n)) :
    ex (1 / 2) (fun x => s186gW RF ch (s186gk ch a ξ n) (n := n) x ^ 2) /
        ex (1 / 2) (s186gW RF ch (s186gk ch a ξ n) (n := n)) ^ 2 ≤
      s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s186gIota ch a ξ n) (s059L n) +
        3 * Real.exp (-(φ₀ / 4 * s059L n)) := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hn1 : 1 ≤ n := F.F.n1
  obtain ⟨-, hKW⟩ := s186g_KK_ge (m := m) (a := a) hξ
  have hK0 : 0 < s186gKK m a ξ := by
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hε0 : 0 ≤ s186gEps m a ξ n := le_trans (by positivity) (s186g_hε hsc F hξ ch.sc.s)
  have he0 := s186g_e0_ge hsc F hξ hε1
  have he0pos : 0 < s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) := by linarith
  have hΛ := s186g_hΛ hsc F hc hξ hτ0 hτ hci
  have hθ : 0 ≤ s184θ ((1 + τ) / 2) n := by unfold s184θ; positivity
  have hθ' : 1 ≤ s184θ' ((1 + τ) / 2) n := by
    unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by
      have : 0 ≤ (1 - (1 + τ) / 2) / 2 := by linarith
      positivity)
  have hιpos : 0 < 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) *
      s186gEps m a ξ n := by
    have : s186gIota ch a ξ n = 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) *
      s186gEps m a ξ n := rfl
    linarith
  have hN : 0 < (s062Cfg n (s186gk ch a ξ n)).card := by
    have hEL := s186g_EL_ge (RF := RF) hsc F hc hξ hb2 hT2 hsm
    have hCb : 0 < ((s186gB ξ n).choose (s184k ch.sc a n ch.c) : ℝ) := by
      have : 0 < (s186gB ξ n).choose (s184k ch.sc a n ch.c) := Nat.choose_pos (by
        have := F.kcb; omega)
      exact_mod_cast this
    have hpos : 0 < ((s062Cfg n (s186gk ch a ξ n)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186gk ch a ξ n) *
          s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ (n - ∑ i, s186gk ch a ξ n i)) :=
      lt_of_lt_of_le (by positivity) hEL
    have : (0 : ℝ) < (s062Cfg n (s186gk ch a ξ n)).card := by
      by_contra h
      push Not at h
      have h0 : ((s062Cfg n (s186gk ch a ξ n)).card : ℝ) = 0 :=
        le_antisymm h (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hpos
      exact lt_irrefl _ hpos
    exact_mod_cast this
  have hr' := s186g_ratio_le (RF := RF) hsc s186g_k_Q (ε := s186gEps m a ξ n) (η := 2 / n)
    (θ := s184θ ((1 + τ) / 2) n) (θ' := s184θ' ((1 + τ) / 2) n) (δ := s186gDel ch a ξ n)
    (s062x0 n) i₁ (s186gM0 n) hε0 (s186g_hε hsc F hξ) (by positivity)
    (s186g_hη hsc F) hθ hθ' he0pos hΛ le_rfl hιpos htn ht2 hN
  refine hr'.trans ?_
  -- far
  have hTK : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ≤ s186gKK m a ξ * s059L n := by
    have h1 := s186g_T_le F hξ
    obtain ⟨h, -⟩ := s186g_KK_ge (m := m) (a := a) hξ
    have : s186gKt m a ξ * s059L n ≤ s186gKK m a ξ * s059L n :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hF := s186g_farB_le (n := n) (t := ∑ i, s186gk ch a ξ n i) (R := m + m)
    (K := s186gKK m a ξ) (ι := s186gIota ch a ξ n) (e0 := s186gE ch (1 - 1 / 2) (s186gk ch a ξ n))
    (ε := s186gEps m a ξ n) (c := (1 + τ) / 2) hn1 hK0 (by linarith) (by linarith)
    (by linarith) hTK rfl he0 (s186g_E_bounds ch _).2 (by linarith) h1 h2 h3 h4
  -- close, near, same
  have hC := s186g_close_bd (RF := RF) hsc F hc hξ hb2 hT2 hsm hι
    (s186g_e0_pow hsc F hξ _ hε1 hRε heks) hr hc3 hB1
  have hNe := s186g_near_bd (RF := RF) hsc F hc hξ hb2 hT2 hsm hι (s186gM0 n) hc12 hB2
  have hS := s186g_samefar_bd (RF := RF) hsc F hc hξ hb2 hT2 (C₂ := 2 * m + 3 +
    2 * ((m + m : ℕ) : ℝ) ^ 2) (s186gM0 n) (by
      have := (s186g_E_bounds ch (s186gk ch a ξ n)).1
      unfold s186gDel
      have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
        (by split_ifs <;> positivity : (0 : ℝ) ≤ (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (s186gk ch a ξ n ch.c.castSucc + s186gM0 n + 1)
          else (1 - 1 / 2 : ℝ) ^ s186gk ch a ξ n (s186gCl (finSumFinEquiv.symm r)).castSucc))
      positivity) hι
    (s186g_e0_pow hsc F hξ _ hε1 hRε he2κ)
    (s186g_hδn hsc F hc hξ hε1 hRε hm0 hnε h4δ) hkn
    (s186g_hP hsc F hc hm0k hkn2 hexp) hc1 hB3
  have e : s186gIota ch a ξ n = 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) *
      s186gEps m a ξ n := rfl
  rw [e] at hF hC hNe hS
  have e3 : 3 * Real.exp (-(φ₀ / 4 * s059L n)) = Real.exp (-(φ₀ / 4 * s059L n)) +
      Real.exp (-(φ₀ / 4 * s059L n)) + Real.exp (-(φ₀ / 4 * s059L n)) := by ring
  rw [e3, e]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The second moment for large `n`.** -/
theorem s186g_ratio_G (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    ∀ᶠ n : ℕ in atTop,
      ex (1 / 2) (fun x => s186gW RF ch (s186gk ch a ξ n) (n := n) x ^ 2) /
          ex (1 / 2) (s186gW RF ch (s186gk ch a ξ n) (n := n)) ^ 2 ≤
        s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s186gIota ch a ξ n) (s059L n) +
          3 * Real.exp (-(φ₀ / 4 * s059L n)) := by
  classical
  set c : ℝ := (1 + τ) / 2 with hcdef
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  set K := s186gKK m a ξ with hKdef
  set Kt := s186gKt m a ξ with hKtdef
  set A := s184Aa a with hAdef
  set W : ℝ := (2 : ℝ) ^ A with hWdef
  set R : ℝ := ((m + m : ℕ) : ℝ) with hRdef
  have hA1 : 1 ≤ A := s184_A_pos a
  have hW1 : 1 ≤ W := Real.one_le_rpow (by norm_num) (by linarith)
  have hKt0 : 0 < Kt := s186g_Kt_pos hξ
  obtain ⟨hKKt, hKW⟩ := s186g_KK_ge (m := m) (a := a) hξ
  have h2A1 : (2 : ℝ) ^ (A + 1) = 2 * W := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [← hAdef, h2A1] at hKW
  have hK0 : 0 < K := by linarith
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set C₂ : ℝ := 2 * m + 3 + 2 * R ^ 2 with hC₂
  -- the constants of the errors
  set C₀E : ℝ := 2 * m * (A * s184Bb a + s184Bb a + 3) + (A + 3 + Real.log (ξ + 1)) +
    2 * m + 2 + (A + 1) + 2 + 1
  set C₁E : ℝ := 2 * m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * W)) +
    2 * Real.sqrt (2 * Real.exp 1 * (ξ + 1)) +
    (6 + 24 * (ξ + 1) ^ (1 / 4 : ℝ) + 4 * (ξ + 1) ^ (1 / 4 : ℝ) * (A + 1)) +
    (1 + Real.sqrt (ξ + 1)) + (12 + 104 * (ξ + 1) ^ (1 / 4 : ℝ)) + 6
  set Cbig : ℝ := 2 * (ξ + 1) ^ 2 + 2 * Kt ^ 2 + 4 * m * K ^ 2 + K + 4 * R * K +
    4 * R * Kt * K + R ^ 2 * K ^ 2 + 4 * R * K * (2 * m * W + 2 * m + 3 + 2 * R ^ 2) +
    4 * W + 4 * Kt + 1 with hCbigdef
  have hCbig : 0 < Cbig := by positivity
  have p1 : 0 ≤ 2 * (ξ + 1) ^ 2 := by positivity
  have p2 : 0 ≤ 2 * Kt ^ 2 := by positivity
  have p3 : 0 ≤ 4 * m * K ^ 2 := by positivity
  have p4 : 0 ≤ K := hK0.le
  have p5 : 0 ≤ 4 * R * K := by positivity
  have p6 : 0 ≤ 4 * R * Kt * K := by positivity
  have p7 : 0 ≤ R ^ 2 * K ^ 2 := by positivity
  have p8 : 0 ≤ 4 * R * K * (2 * m * W + 2 * m + 3 + 2 * R ^ 2) := by positivity
  have p9 : 0 ≤ 4 * W := by positivity
  have p10 : 0 ≤ 4 * Kt := by positivity
  have q1 : 2 * (ξ + 1) ^ 2 ≤ Cbig := by rw [hCbigdef]; linarith
  have q2 : 2 * Kt ^ 2 ≤ Cbig := by rw [hCbigdef]; linarith
  have q3 : 4 * m * K ^ 2 ≤ Cbig := by rw [hCbigdef]; linarith
  have q4 : K ≤ Cbig := by rw [hCbigdef]; linarith
  have q5 : 4 * R * K ≤ Cbig := by rw [hCbigdef]; linarith
  have q6 : 4 * R * Kt * K ≤ Cbig := by rw [hCbigdef]; linarith
  have q7 : R ^ 2 * K ^ 2 ≤ Cbig := by rw [hCbigdef]; linarith
  have q8 : 4 * R * K * (2 * m * W + 2 * m + 3 + 2 * R ^ 2) ≤ Cbig := by rw [hCbigdef]; linarith
  have q9 : 4 * W ≤ Cbig := by rw [hCbigdef]; linarith
  have q10 : 4 * Kt ≤ Cbig := by rw [hCbigdef]; linarith
  -- eventual facts
  have ebig := s062_ev_small 2 (b := 1) one_pos (4 * Cbig) (c := 1) one_pos
  have e1 := s062_ev_small 1 (b := 1) one_pos (4 * R * K) (c := 1 / 2) (by norm_num)
  have e2 := s062_ev_small 2 (b := 1) one_pos (K ^ 2) (c := 1 / 2) (by norm_num)
  have e3 := s062_ev_small 1 (b := 1) one_pos (2 * K) (c := 1 / 2) (by norm_num)
  have e4 := s062_ev_small 2 (b := (1 - c) / 2) (by rw [hcdef]; linarith) (4 * K ^ 2) (c := 1)
    one_pos
  have eir := s062_ev_small 2 (b := ε₁) hε₁0 (4 * K) (c := 1 / 4) (by norm_num)
  have eci := s184_ev_sqrt (τ * (1 + (A + 1) / (ξ - 1))) (3 * τ / (ξ - 1))
    (φ := (1 - τ) / 4) (by linarith)
  have elog := s184_ev_sqrt (A + 2) 9 (φ := 1) one_pos
  have ebud := s184_ev_sqrt (C₀E + |Real.log (256 * K ^ 2)| + Real.log 16 + Real.log 32 + C₂)
    C₁E (φ := 3 / 4 * φ₀) (by positivity)
  have eL := s059_tendsto_L.eventually_ge_atTop (max (2 * W) (8 * m * W ^ 3 + 1))
  filter_upwards [s186g_facts (a := a) hc hξ hξ2, ebig, e1, e2, e3, e4, eir, eci, elog, ebud,
    eL, hC1, hC2, hC3] with n F hbig h1 h2 h3 h4 hir hci hlg hbd hLb hc1 hc2 hc3
  set L := s059L n with hLdef
  have hn1 : 1 ≤ n := F.F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn1
  have hsmall : Cbig * L ^ 2 ≤ n / 4 := by
    rw [one_mul, ← hinv] at hbig
    have : 4 * Cbig * L ^ 2 ≤ n := by
      have := mul_le_mul_of_nonneg_right hbig hn0.le
      have e : L ^ 2 * (n : ℝ)⁻¹ * n = L ^ 2 := by field_simp
      rw [mul_assoc, e] at this
      linarith
    linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hpc : ∀ X : ℝ, 0 ≤ X → X ≤ Cbig → X * L ^ 2 ≤ n / 4 := fun X _ hX =>
    (mul_le_mul_of_nonneg_right hX (by positivity)).trans hsmall
  have hpc1 : ∀ X : ℝ, 0 ≤ X → X ≤ Cbig → X * L ≤ n / 4 := fun X hX0 hX =>
    (mul_le_mul_of_nonneg_left hLL hX0).trans (hpc X hX0 hX)
  set k := s186gk ch a ξ n with hkdef
  set T : ℕ := ∑ i, k i with hTdef
  set ε := s186gEps m a ξ n with hεdef
  set ι := s186gIota ch a ξ n with hιdef
  have hT : (T : ℝ) ≤ Kt * L := s186g_T_le F hξ
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hεL : ε * n = K * L := by rw [hεdef]; unfold s186gEps; rw [div_mul_cancel₀ _ hn0.ne']
  have hε0 : 0 ≤ ε := by rw [hεdef]; unfold s186gEps; positivity
  -- the numeric facts
  have hb2 : 2 * s186gB ξ n ^ 2 ≤ n := by
    have hb : (s186gB ξ n : ℝ) ≤ (ξ + 1) * L := by have := F.bL'; nlinarith
    have : (2 * s186gB ξ n ^ 2 : ℕ) ≤ (n : ℝ) := by
      push_cast
      have : (s186gB ξ n : ℝ) ^ 2 ≤ ((ξ + 1) * L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb 2
      have h1 := hpc _ p1 q1
      have e : ((ξ + 1) * L) ^ 2 = 2 * (ξ + 1) ^ 2 * L ^ 2 / 2 := by ring
      linarith only [this, h1, e]
    exact_mod_cast this
  have hT2 : (T : ℝ) ^ 2 ≤ n / 2 := by
    have : (T : ℝ) ^ 2 ≤ (Kt * L) ^ 2 := pow_le_pow_left₀ hT0 hT 2
    have h1 := hpc _ p2 q2
    have e : (Kt * L) ^ 2 = 2 * Kt ^ 2 * L ^ 2 / 2 := by ring
    linarith only [this, h1, e, hn0]
  have hε1 : ε ≤ 1 := by
    have : ε * n ≤ 1 * n := by rw [hεL]; have := hpc1 _ p4 q4; linarith only [this, hn0]
    exact le_of_mul_le_mul_right this hn0
  have hRε : R * ε ≤ 1 / 4 := by
    have : R * ε * n ≤ 1 / 4 * n := by
      rw [mul_assoc, hεL]; have h1 := hpc1 _ p5 q5
      have e : R * (K * L) = 4 * R * K * L / 4 := by ring
      linarith only [h1, e, hn0]
    exact le_of_mul_le_mul_right this hn0
  have hRTε : R * T * ε ≤ 1 / 16 := by
    have : R * T * ε * n ≤ 1 / 16 * n := by
      rw [mul_assoc, hεL]
      have h1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ R by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K * L by positivity)
      have := hpc _ p6 q6
      calc R * T * (K * L) ≤ R * (Kt * L) * (K * L) := h2
        _ = 4 * R * Kt * K * L ^ 2 / 4 := by ring
        _ ≤ 1 / 16 * n := by linarith
    exact le_of_mul_le_mul_right this hn0
  have hι : 1 / 2 ≤ ι := by
    have e : ι = 1 - R * (T : ℝ) * ε := rfl
    rw [e]; linarith
  -- the sizes inside `T`
  have hsubT : ∀ (s' : Finset (Fin m)), (∑ t ∈ s', k t.castSucc : ℕ) ≤ T := by
    intro s'
    calc (∑ t ∈ s', k t.castSucc : ℕ) ≤ ∑ t : Fin m, k t.castSucc :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ ≤ T := by rw [hTdef, Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
  have hksT : k ch.sc.s.castSucc ≤ T := by
    have := hsubT {ch.sc.s}; simpa using this
  have hκT := hsubT (s186gCh ch)
  -- `hsm`
  have hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ k t.castSucc) ^ 2 ≤ 1 := by
    have hpt : ∀ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ k t.castSucc) ^ 2 ≤ K ^ 2 * L ^ 2 / n := by
      intro t
      have h := s186g_nx hsc F hξ t
      have h0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k t.castSucc := by positivity
      rw [le_div_iff₀ hn0]
      calc (n : ℝ) * ((1 / 2 : ℝ) ^ k t.castSucc) ^ 2 * n =
            ((n : ℝ) * (1 / 2 : ℝ) ^ k t.castSucc) ^ 2 := by ring
        _ ≤ (K * L) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = K ^ 2 * L ^ 2 := by ring
    have hs : ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ k t.castSucc) ^ 2 ≤ m * (K ^ 2 * L ^ 2 / n) :=
      (Finset.sum_le_sum fun t _ => hpt t).trans (by simp)
    have := hpc _ p3 q3
    have e : 4 * (m * (K ^ 2 * L ^ 2 / n)) = (4 * m * K ^ 2 * L ^ 2) / n := by ring
    have : (4 * m * K ^ 2 * L ^ 2) / n ≤ 1 := by rw [div_le_one hn0]; linarith
    linarith
  -- the far pairs
  have hlogL := s184_logb_le_sqrt hL1
  have hsqrt1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  set i₁ : ℕ := ⌊ε₁ * L⌋₊ with hi₁
  have hi₁le : (i₁ : ℝ) ≤ ε₁ * L := Nat.floor_le (by positivity)
  have hci' : 2 * (i₁ : ℝ) + τ * s186gMM a ξ n ≤ (1 + τ) / 2 * L := by
    unfold s186gMM
    have hξ1 : 0 < ξ - 1 := by linarith
    have e1 : (Real.logb 2 L + A + 1) / (ξ - 1) ≤
        (A + 1) / (ξ - 1) + 3 / (ξ - 1) * Real.sqrt L := by
      have e : (A + 1) / (ξ - 1) + 3 / (ξ - 1) * Real.sqrt L =
          (A + 1 + 3 * Real.sqrt L) / (ξ - 1) := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hξ1.le
    have e2 : τ * ((Real.logb 2 L + A + 1) / (ξ - 1)) ≤
        τ * ((A + 1) / (ξ - 1)) + 3 * τ / (ξ - 1) * Real.sqrt L := by
      have := mul_le_mul_of_nonneg_left e1 hτ0
      have e3 : τ * ((A + 1) / (ξ - 1) + 3 / (ξ - 1) * Real.sqrt L) =
          τ * ((A + 1) / (ξ - 1)) + 3 * τ / (ξ - 1) * Real.sqrt L := by ring
      linarith
    rw [hε₁] at hi₁le
    linarith only [hi₁le, e2, hci]
  -- `m₀`
  have hhm := s186g_half_m0 hL1
  have hm0 : (2 : ℝ) ^ (A + 1) * L * (1 / 2 : ℝ) ^ s186gM0 n ≤ 1 := by
    rw [h2A1]
    have hLb : 2 * W ≤ L := le_trans (le_max_left _ _) hLb
    calc 2 * W * L * (1 / 2 : ℝ) ^ s186gM0 n ≤ 2 * W * L * (1 / L ^ 2) :=
          mul_le_mul_of_nonneg_left hhm (by positivity)
      _ = 2 * W / L := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hLb
  have hexp : (m : ℝ) * (4 * W ^ 3 * L * (1 / 2 : ℝ) ^ s186gM0 n) ≤ 1 / 2 := by
    have hLb : 8 * m * W ^ 3 + 1 ≤ L := le_trans (le_max_right _ _) hLb
    calc (m : ℝ) * (4 * W ^ 3 * L * (1 / 2 : ℝ) ^ s186gM0 n) ≤
          (m : ℝ) * (4 * W ^ 3 * L * (1 / L ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhm (by positivity)) hm0'
      _ = 4 * m * W ^ 3 / L := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hm0k : s186gM0 n + 1 ≤ s184k ch.sc a n ch.c := by
    obtain ⟨-, hkc⟩ := F.F.crit_L _ hc
    have h1 : (s186gM0 n : ℝ) < 2 * Real.logb 2 L + 1 :=
      Nat.ceil_lt_add_one (by have := Real.logb_nonneg (b := 2) (by norm_num) hL1; positivity)
    have : ((s186gM0 n + 1 : ℕ) : ℝ) ≤ s184k ch.sc a n ch.c := by
      push_cast; linarith only [h1, hkc, hlogL, hlg]
    exact_mod_cast this
  -- the remaining numerical facts
  have hnε : R ^ 2 * (n * ε ^ 2) ≤ 1 := by
    have e : R ^ 2 * (n * ε ^ 2) = R ^ 2 * K ^ 2 * L ^ 2 / n := by
      have : ε = K * L / n := by rw [hεdef]; rfl
      rw [this]; field_simp
    rw [e, div_le_one hn0]; have := hpc _ p7 q7; linarith
  have h4δ : 4 * (R * ε) * (2 * m * W * L + 2 * m + 3 + 2 * R ^ 2) ≤ 1 := by
    have e : 4 * (R * ε) * (2 * m * W * L + 2 * m + 3 + 2 * R ^ 2) =
        4 * R * K * (2 * m * W * L ^ 2 + (2 * m + 3 + 2 * R ^ 2) * L) / n := by
      have : ε = K * L / n := by rw [hεdef]; rfl
      rw [this]; field_simp; ring
    have hle : 4 * R * K * (2 * m * W * L ^ 2 + (2 * m + 3 + 2 * R ^ 2) * L) ≤
        4 * R * K * (2 * m * W + 2 * m + 3 + 2 * R ^ 2) * L ^ 2 := by
      have : (2 * m + 3 + 2 * R ^ 2) * L ≤ (2 * m + 3 + 2 * R ^ 2) * L ^ 2 :=
        mul_le_mul_of_nonneg_left hLL (by positivity)
      have h0 : 0 ≤ 4 * R * K := by positivity
      have h5 := mul_le_mul_of_nonneg_left this h0
      have e5 : 4 * R * K * (2 * m * W * L ^ 2 + (2 * m + 3 + 2 * R ^ 2) * L) =
          4 * R * K * (2 * m * W * L ^ 2) + 4 * R * K * ((2 * m + 3 + 2 * R ^ 2) * L) := by ring
      have e6 : 4 * R * K * (2 * m * W + 2 * m + 3 + 2 * R ^ 2) * L ^ 2 =
          4 * R * K * (2 * m * W * L ^ 2) + 4 * R * K * ((2 * m + 3 + 2 * R ^ 2) * L ^ 2) := by
        ring
      rw [e5, e6]; linarith only [h5]
    rw [e, div_le_one hn0]; have := hpc _ p8 q8; linarith
  have hkn2 : 4 * W * L ≤ n := by have := hpc1 _ p9 q9; linarith
  have hr : 2 * K * L ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 1 / 4 := by
    have h := s062_half_pow_le (i := i₁) (x := ε₁ * L - 1)
      (by have := Nat.lt_floor_add_one (ε₁ * L); rw [← hi₁] at this; linarith)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    have e : (2 : ℝ) ^ (-(ε₁ * L - 1)) = 2 * (2 : ℝ) ^ (-(ε₁ * L)) := by
      rw [show -(ε₁ * L - 1) = -(ε₁ * L) + 1 by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]; ring
    rw [e] at h
    calc 2 * K * L ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 2 * K * L ^ 2 * (2 * (2 : ℝ) ^ (-(ε₁ * L))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4 * K * (L ^ 2 * (2 : ℝ) ^ (-(ε₁ * L))) := by ring
      _ ≤ 1 / 4 := hir
  have hTL : (T : ℝ) ≤ n / 16 := by have := hpc1 _ p10 q10; linarith only [hT, this]
  have he2κ : ((2 * ∑ t ∈ s186gCh ch, k t.castSucc : ℕ) : ℝ) * (R * ε) ≤ 1 / 2 := by
    have : ((2 * ∑ t ∈ s186gCh ch, k t.castSucc : ℕ) : ℝ) ≤ 2 * T := by
      exact_mod_cast Nat.mul_le_mul_left 2 hκT
    have h0 : 0 ≤ R * ε := by positivity
    calc _ ≤ 2 * (T : ℝ) * (R * ε) := mul_le_mul_of_nonneg_right this h0
      _ = 2 * (R * T * ε) := by ring
      _ ≤ 1 / 2 := by linarith
  have heks : (k ch.sc.s.castSucc : ℝ) * (R * ε) ≤ 1 / 2 := by
    have : (k ch.sc.s.castSucc : ℝ) ≤ T := by exact_mod_cast hksT
    have h0 : 0 ≤ R * ε := by positivity
    calc _ ≤ (T : ℝ) * (R * ε) := mul_le_mul_of_nonneg_right this h0
      _ = R * T * ε := by ring
      _ ≤ 1 / 2 := by linarith
  have htn : 2 * T + k ch.sc.s.castSucc + ∑ t ∈ s186gCh ch, k t.castSucc ≤ n := by
    have : ((2 * T + k ch.sc.s.castSucc + ∑ t ∈ s186gCh ch, k t.castSucc : ℕ) : ℝ) ≤ n := by
      have h1 : ((2 * T + k ch.sc.s.castSucc + ∑ t ∈ s186gCh ch, k t.castSucc : ℕ) : ℝ) ≤
          4 * T := by
        have : 2 * T + k ch.sc.s.castSucc + ∑ t ∈ s186gCh ch, k t.castSucc ≤ 4 * T := by omega
        exact_mod_cast this
      linarith
    exact_mod_cast this
  have ht2 : (T : ℝ) ^ 2 < n := by linarith
  have hkn : ∀ t ∈ s186gCh ch, k t.castSucc < n := by
    intro t ht
    have h1 : k t.castSucc ≤ T := by
      have := hsubT {t}; simpa using this
    have : (k t.castSucc : ℝ) < n := by
      have : (k t.castSucc : ℝ) ≤ T := by exact_mod_cast h1
      linarith
    exact_mod_cast this
  -- the budgets
  have hes : s186gErr ch a ξ n + s186gErrH ch a ξ n +
      Real.log ((s186gM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186gM0 n) + 3 * Real.log L ≤
      C₀E + C₁E * Real.sqrt L := s186g_err_sqrt hsc F hξ hc
  have herr0 := s186g_err_nonneg a hL1
  have hErr0 : 0 ≤ s186gErr ch a ξ n := by
    unfold s186gErr
    have hb1' : (1 : ℝ) ≤ s186gB ξ n := by
      have := F.kcb; exact_mod_cast (show 1 ≤ s186gB ξ n by omega)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hm := mul_le_mul he1 hb1' zero_le_one (by positivity)
    have : 0 ≤ Real.log (2 * Real.exp 1 * s186gB ξ n) := Real.log_nonneg (by
      rw [mul_assoc]; linarith only [hm])
    positivity
  have hEH0 : 0 ≤ s186gErrH ch a ξ n := by
    unfold s186gErrH
    have hr1 : (1 : ℝ) ≤ ((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ) := by
      have := F.kcb; exact_mod_cast (show 1 ≤ s186gB ξ n - s184k ch.sc a n ch.c by omega)
    have hk1 : (1 : ℝ) ≤ s184k ch.sc a n ch.c := by exact_mod_cast F.F.k1 ch.c
    have : 0 ≤ Real.log ((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ) := Real.log_nonneg hr1
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
    have : 0 ≤ Real.log (√(s184k ch.sc a n ch.c : ℝ) *
        √((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ)) := Real.log_nonneg (by
      have h1 : 1 ≤ √(s184k ch.sc a n ch.c : ℝ) := by rw [Real.one_le_sqrt]; exact hk1
      have h2 : 1 ≤ √((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]; exact hr1
      exact one_le_mul_of_one_le_of_one_le h1 h2)
    positivity
  have hN0 : 0 ≤ Real.log ((s186gM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186gM0 n) := by
    have : (1 : ℝ) ≤ s186gB ξ n := by have := F.kcb; exact_mod_cast (show 1 ≤ s186gB ξ n by omega)
    have h1 : (1 : ℝ) ≤ ((s186gB ξ n : ℝ) ^ 2) ^ s186gM0 n :=
      one_le_pow₀ (one_le_pow₀ this)
    have h2 : (1 : ℝ) ≤ (s186gM0 n : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (s186gM0 n); linarith
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le h2 h1)
  have hL3 : 0 ≤ 3 * Real.log L := by have := Real.log_nonneg hL1; linarith
  have habs := le_abs_self (Real.log (256 * K ^ 2))
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hl32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hC20 : 0 ≤ C₂ := by positivity
  have hErrD : m * s184err a L + |Real.log (s184β a ch.Y n * L / s186gB ξ n)| +
      Real.log (2 * Real.exp 1 * s186gB ξ n) ≤ s186gErr ch a ξ n := by
    unfold s186gErr
    have := mul_nonneg hm0' herr0
    linarith only [this, hm0']
  have hB1 : Real.log (256 * K ^ 2) + 3 * Real.log L + s186gErr ch a ξ n ≤ 3 / 4 * φ₀ * L := by
    linarith only [hes, hbd, habs, hEH0, hN0, hl16, hl32, hC20]
  have hB2 : Real.log 16 + Real.log ((s186gM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186gM0 n) +
      s186gErr ch a ξ n + s186gErrH ch a ξ n ≤ 7 / 4 * φ₀ * L := by
    have hφL : 0 ≤ φ₀ * L := by positivity
    have h0 : 0 ≤ |Real.log (256 * K ^ 2)| := abs_nonneg _
    linarith only [hes, hbd, hL3, hl32, hC20, hφL, h0]
  have hB3 : Real.log 32 + C₂ + (m * s184err a L +
      |Real.log (s184β a ch.Y n * L / s186gB ξ n)| + Real.log (2 * Real.exp 1 * s186gB ξ n)) ≤
      3 / 4 * φ₀ * L := by
    have h0 : 0 ≤ |Real.log (256 * K ^ 2)| := abs_nonneg _
    linarith only [hes, hbd, hErrD, hEH0, hN0, hL3, hl16, h0]
  exact s186g_ratio_fixed hsc hc hξ F hτ0 hτ1 hτ i₁ hb2 hT2 hsm hε1 hRε hι h1 h2 h3 h4 hci'
    hm0 hnε h4δ hm0k hkn2 hexp hr he2κ heks htn ht2 hkn hB1 hB2 hB3 hc1 (by linarith) hc3

/-- The numerical facts for the first moment and the partition. -/
lemma s186g_ev_basic (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) :
    ∀ᶠ n : ℕ in atTop, S186gFacts ch a ξ n ∧
      ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 < n ∧ ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) < n ∧
      s186gEps m a ξ n ≤ 1 ∧ ((m + m : ℕ) : ℝ) * s186gEps m a ξ n ≤ 1 / 4 ∧
      ((m + m : ℕ) : ℝ) * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * s186gEps m a ξ n ≤ 1 / 2 := by
  set K := s186gKK m a ξ
  set Kt := s186gKt m a ξ
  set R : ℝ := ((m + m : ℕ) : ℝ)
  have hKt0 : 0 < Kt := s186g_Kt_pos hξ
  have hK0 : 0 < K := by
    have := (s186g_KK_ge (m := m) (a := a) hξ).2
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  set C := 4 * (Kt ^ 2 + Kt + K + R * K + R * Kt * K) + 1 with hCdef
  have hC0 : 0 < C := by positivity
  have hb := s062_ev_small 2 (b := 1) one_pos (4 * C) (c := 1) one_pos
  filter_upwards [s186g_facts (a := a) hc hξ hξ2, hb] with n F hbn
  have hn1 : 1 ≤ n := F.F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set L := s059L n
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn1
  have hsm : C * L ^ 2 ≤ n / 4 := by
    rw [one_mul, ← hinv] at hbn
    have := mul_le_mul_of_nonneg_right hbn hn0.le
    have e : L ^ 2 * (n : ℝ)⁻¹ * n = L ^ 2 := by field_simp
    rw [mul_assoc, mul_assoc, e] at this
    linarith
  have hT : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ≤ Kt * L := s186g_T_le F hξ
  have hT0 : (0 : ℝ) ≤ ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hεL : s186gEps m a ξ n * n = K * L := by
    unfold s186gEps; rw [div_mul_cancel₀ _ hn0.ne']
  have r1 := mul_nonneg hR0 hK0.le
  have r2 := mul_nonneg (mul_nonneg hR0 hKt0.le) hK0.le
  have r3 := sq_nonneg Kt
  have g1 : 4 * Kt ≤ C := by rw [hCdef]; linarith
  have g2 : 4 * K ≤ C := by rw [hCdef]; linarith
  have g3 : 4 * R * K ≤ C := by rw [hCdef]; linarith
  have g4 : 4 * Kt ^ 2 ≤ C := by rw [hCdef]; linarith
  have g5 : 4 * R * Kt * K ≤ C := by rw [hCdef]; linarith
  have hpc : ∀ X : ℝ, 0 ≤ X → X ≤ C → X * L ≤ n / 4 := fun X hX0 hX =>
    ((mul_le_mul_of_nonneg_left hLL hX0).trans
      (mul_le_mul_of_nonneg_right hX (by positivity))).trans hsm
  have c1 : 4 * Kt ^ 2 * L ^ 2 ≤ n / 4 :=
    (mul_le_mul_of_nonneg_right g4 (by positivity)).trans hsm
  have c2 : 4 * Kt * L ≤ n / 4 := hpc _ (by positivity) g1
  have c3 : 4 * K * L ≤ n / 4 := hpc _ (by positivity) g2
  have c4 : 4 * R * K * L ≤ n / 4 := hpc _ (by positivity) g3
  have c5 : 4 * R * Kt * K * L ^ 2 ≤ n / 4 :=
    (mul_le_mul_of_nonneg_right g5 (by positivity)).trans hsm
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 ≤ (Kt * L) ^ 2 := pow_le_pow_left₀ hT0 hT 2
    nlinarith
  · nlinarith
  · have : s186gEps m a ξ n * n ≤ 1 * n := by rw [hεL]; nlinarith
    exact le_of_mul_le_mul_right this hn0
  · have : R * s186gEps m a ξ n * n ≤ 1 / 4 * n := by rw [mul_assoc, hεL]; nlinarith
    exact le_of_mul_le_mul_right this hn0
  · have : R * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * s186gEps m a ξ n * n ≤ 1 / 2 * n := by
      rw [mul_assoc, hεL]
      have h1 := mul_le_mul_of_nonneg_left hT hR0
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K * L by positivity)
      calc R * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) * (K * L) ≤ R * (Kt * L) * (K * L) := h2
        _ = 4 * R * Kt * K * L ^ 2 / 4 := by ring
        _ ≤ 1 / 2 * n := by linarith
    exact le_of_mul_le_mul_right this hn0

/-- **Theorem 186** (schemes with one choice, without leaf groups or large points), at
`p = 1/2`. -/
theorem S186g (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ) {ξ : ℝ}
    (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    Modal.Present (1 / 2) RF := by
  classical
  set T : ℕ → ℕ := fun n => ∑ i, s186gk ch a ξ n i with hTdef
  refine gsm_present_of_ratio RF (by norm_num) (by norm_num)
    (fun n => s186gW RF ch (s186gk ch a ξ n) (n := n)) (fun n x => Deg (T n) x) ?_ ?_
    (fun n => s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s186gIota ch a ξ n) (s059L n) +
      3 * Real.exp (-(φ₀ / 4 * s059L n)))
    (s186g_ratio_G hsc hc hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ) ?_ ?_
  · filter_upwards [s186g_ev_basic (ch := ch) (a := a) hc hξ hξ2] with n ⟨F, _, hTn, _⟩ x hx hdg
    unfold s186gW at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    have hcard := (s062_mem_cfg.1 hω).1
    have hU : (s062U ω).card = T n := s062_card_U hω
    have hTlt : T n < n := by exact_mod_cast hTn
    refine s186g_mapsOnto hsc hω hg (fun t => ?_) ?_ ?_
    · rw [← card_pos, hcard]
      by_cases hut : ch.u = some t
      · rw [s186g_k_cs, if_pos hut]; have := F.kcb; omega
      · rw [s186g_k_t hsc hut]; exact F.F.k1 t
    · by_contra h
      push Not at h
      have : (univ : Finset (Fin n)) ⊆ s062U ω := fun v _ => h v
      have := card_le_card this
      rw [card_univ, Fintype.card_fin, hU] at this
      omega
    · exact s059_out_of_deg hTlt.le hdg _ hU.le
  · filter_upwards [s186g_ev_basic (ch := ch) (a := a) hc hξ hξ2] with n ⟨F, hT2, _, hε1, hRε, hRTε⟩
    unfold s186gW; rw [gsm_ex_W]
    have he0 := s186g_e0_ge hsc F hξ hε1
    have he0pos : 0 < s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) := by linarith
    have hn1 : 1 ≤ n := F.F.n1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hcard := s062_card_cfg_ge (s186gk ch a ξ n) hn1
    have hsum : ∑ i, (s186gk ch a ξ n i : ℝ) = ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hsum] at hcard
    have hfr : 0 < 1 - ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one hn0]; exact hT2
    have hN : (0 : ℝ) < (s062Cfg n (s186gk ch a ξ n)).card :=
      lt_of_lt_of_le (mul_pos (Finset.prod_pos fun i _ => by
        have : 0 < n.choose (s186gk ch a ξ n i) := Nat.choose_pos (by
          have : ((s186gk ch a ξ n i : ℕ) : ℝ) ≤ ((∑ j, s186gk ch a ξ n j : ℕ) : ℝ) := by
            exact_mod_cast Finset.single_le_sum (f := s186gk ch a ξ n)
              (fun _ _ => Nat.zero_le _) (mem_univ i)
          have : ((∑ j, s186gk ch a ξ n j : ℕ) : ℝ) ≤ n := by
            nlinarith [sq_nonneg (((∑ j, s186gk ch a ξ n j : ℕ) : ℝ) - 1)]
          exact_mod_cast (show ((s186gk ch a ξ n i : ℕ) : ℝ) ≤ n by linarith))
        exact_mod_cast this) hfr) hcard
    have hpos : 0 < ((s062Cfg n (s186gk ch a ξ n)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186gk ch a ξ n) *
          s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ (n - ∑ i, s186gk ch a ξ n i) *
          (1 - (m + m : ℕ) * (∑ i, s186gk ch a ξ n i : ℕ) * s186gEps m a ξ n)) := by
      have : 0 < 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) *
          s186gEps m a ξ n := by linarith
      positivity
    refine lt_of_lt_of_le hpos ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [one_mul]
    exact s186g_pr_ge hω (le_trans (by positivity) (s186g_hε hsc F hξ ch.sc.s))
      (s186g_hε hsc F hξ)
  · have hι := s186g_iota_tendsto (ch := ch) (a := a) hξ (s186g_facts (a := a) hc hξ hξ2)
    have h := (s186g_GF_tendsto (m + m) (c := (1 + τ) / 2) (K := s186gKK m a ξ)
      (by linarith) _ hι).add ((Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (s059_tendsto_L.const_mul_atTop (by positivity : (0 : ℝ) < φ₀ / 4))))).const_mul 3)
    simpa using h
  · have hdeg := s184_deg_tendsto (s186gKt m a ξ) (s186g_Kt_pos hξ) T (by
      filter_upwards [s186g_facts (a := a) hc hξ hξ2] with n F
      exact s186g_T_le F hξ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => pr_not_deg_le (by norm_num) (by norm_num) _)

end Modal.GenSM
