import Maths.Random.S186PGlue

/-!
# S186P, part 8: Theorem 186 (one chosen cluster), at `p = 1/2`

`s186q_ratio_G`: for large `n`, `E[W²]/E[W]² ≤ GF(n) + 3 e^{-φ₀ L/4}` with `GF → 1`;
**`S186q`**: a frame with a scheme with one choice (no leaf groups), window starts `a`, `ξ > 1`
(`ξ ≥ 2` when the remainder is a leaf) satisfying (C1)–(C3) with a margin `φ₀ > 0` for large
`n`, and an overlap constant `τ < 1` (with the remainder, or `Q`, as a cluster of size
`(ξ - 1) L`) is present at `p = 1/2`.

*S186P copy.* Monograph chapter 6 (`\stno{186}`), statement file
`186-determined-schemes-with-one-choice.md`. This file is a copy of `S186Main` with the sizes of
`S185P` (`s185pk`, a group gets `⌈r (L + log₂ L)⌉` points in the Poisson regime) in place of
Theorem 184's (`s184k`), the group sizes `rg` as an extra argument, `s186g` renamed `s186q`,
the facts `S185PFacts` (with `hr1 : ∀ g, 1 ≤ rg g` stored in `S186qFacts`), the cluster
exponents and errors of `S185P` (`s185ph`, `s185perr`, group term `ℓ_r`), the size bound
`s185pKk` in `Kt` and in the factors of Lemma E, and the scale `L + log₂ L + 1 + …` of the
overlap bound. Otherwise the statements and proofs are those of `S186Main`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {rg : Fin m → ℕ} {ξ : ℝ}

/-- `ι = 1 - 2m T ε`. -/
noncomputable def s186qIota (ch : S186gScheme m) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (n : ℕ)
    : ℝ :=
  1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * s186qEps m a rg ξ n

lemma s186q_half_m0 {n : ℕ} (hL : 1 ≤ s059L n) :
    (1 / 2 : ℝ) ^ s186qM0 n ≤ 1 / s059L n ^ 2 := by
  have hL0 : 0 < s059L n := by linarith
  have h := s062_half_pow_le (i := s186qM0 n) (x := 2 * Real.logb 2 (s059L n))
    (Nat.le_ceil _)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  refine h.trans (le_of_eq ?_)
  rw [show -(2 * Real.logb 2 (s059L n)) = Real.logb 2 (s059L n) * (-2) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0,
    Real.rpow_neg hL0.le, Real.rpow_two, one_div]

/-- `ι → 1`. -/
lemma s186q_iota_tendsto (hξ : 1 < ξ) (hcf : ∀ᶠ n in atTop, S186qFacts ch a rg ξ n) :
    Tendsto (s186qIota ch a rg ξ) atTop (𝓝 1) := by
  set R : ℝ := ((m + m : ℕ) : ℝ)
  set K := s186qKK m a rg ξ
  set Kt := s186qKt m a rg ξ
  have hKt := s186q_Kt_pos (m := m) (a := a) (rg := rg) hξ
  have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos (R * Kt * K)
  have hK0 : 0 ≤ K := by
    have := (s186q_KK_ge (m := m) (a := a) (rg := rg) hξ).2
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hb : ∀ᶠ n : ℕ in atTop, |s186qIota ch a rg ξ n - 1| ≤
      R * Kt * K * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) := by
    filter_upwards [hcf] with n F
    have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
    have hT : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ≤ Kt * s059L n := s186q_T_le F hξ
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-s059L n) := s062_inv_n F.F.n1
    have e : s186qIota ch a rg ξ n - 1 = -(R * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) *
        (K * s059L n * (n : ℝ)⁻¹)) := by
      simp only [s186qIota, s186qEps]; ring
    have h0 : 0 ≤ ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [e, abs_neg, abs_of_nonneg (by positivity), hinv, one_mul]
    have : R * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * (K * s059L n) ≤
        R * Kt * K * s059L n ^ 2 := by
      have hR : 0 ≤ R := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hT hR
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K * s059L n by positivity)
      calc R * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * (K * s059L n) ≤
          R * (Kt * s059L n) * (K * s059L n) := h2
        _ = R * Kt * K * s059L n ^ 2 := by ring
    calc R * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * (K * s059L n * (2 : ℝ) ^ (-s059L n))
        = R * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * (K * s059L n) * (2 : ℝ) ^ (-s059L n) := by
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
theorem s186q_ratio_fixed (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) {n : ℕ}
    (F : S186qFacts ch a rg ξ n) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186qκ ch a rg ξ) τ) {φ₀ : ℝ} (i₁ : ℕ)
    (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc) ^ 2 ≤ 1)
    (hε1 : s186qEps m a rg ξ n ≤ 1) (hRε : ((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n ≤ 1 / 4)
    (hι : 1 / 2 ≤ s186qIota ch a rg ξ n)
    (h1 : 4 * ((m + m : ℕ) : ℝ) * s186qKK m a rg ξ *
      (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h2 : s186qKK m a rg ξ ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h3 : 2 * s186qKK m a rg ξ * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h4 : 4 * s186qKK m a rg ξ ^ 2 * (s059L n ^ 2 *
      (2 : ℝ) ^ (-((1 - (1 + τ) / 2) / 2 * s059L n))) ≤ 1)
    (hci : 2 * (i₁ : ℝ) + τ * s186qMM a rg ξ n ≤ (1 + τ) / 2 * s059L n)
    (hm0 : (2 : ℝ) ^ (s184Aa a + 1) * s059L n * (1 / 2 : ℝ) ^ s186qM0 n ≤ 1)
    (hnε : ((m + m : ℕ) : ℝ) ^ 2 * (n * s186qEps m a rg ξ n ^ 2) ≤ 1)
    (h4δ : 4 * (((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n) *
      (2 * m * (2 : ℝ) ^ s184Aa a * s059L n + 2 * m + 3 + 2 * ((m + m : ℕ) : ℝ) ^ 2) ≤ 1)
    (hm0k : s186qM0 n + 1 ≤ s185pk ch.sc a rg n ch.c)
    (hkn2 : 4 * s185pKk a rg * s059L n ≤ n)
    (hexp : (m : ℝ) * (4 * (s185pKk a rg) ^ 3 * s059L n * (1 / 2 : ℝ) ^ s186qM0 n) ≤
      1 / 2)
    (hr : 2 * s186qKK m a rg ξ * s059L n ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 1 / 4)
    (he2κ : ((2 * ∑ t ∈ s186gCh ch, s186qk ch a rg ξ n t.castSucc : ℕ) : ℝ) *
      (((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n) ≤ 1 / 2)
    (heks : (s186qk ch a rg ξ n ch.sc.s.castSucc : ℝ) *
      (((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n) ≤ 1 / 2)
    (htn : 2 * (∑ i, s186qk ch a rg ξ n i) + s186qk ch a rg ξ n ch.sc.s.castSucc +
      ∑ t ∈ s186gCh ch, s186qk ch a rg ξ n t.castSucc ≤ n)
    (ht2 : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ^ 2 < n)
    (hkn : ∀ t ∈ s186gCh ch, s186qk ch a rg ξ n t.castSucc < n)
    (hB1 : Real.log (256 * s186qKK m a rg ξ ^ 2) + 3 * Real.log (s059L n) + s186qErr ch a rg ξ n ≤
      3 / 4 * φ₀ * s059L n)
    (hB2 : Real.log 16 + Real.log ((s186qM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186qM0 n) +
      s186qErr ch a rg ξ n + s186qErrH ch a rg ξ n ≤ 7 / 4 * φ₀ * s059L n)
    (hB3 : Real.log 32 + (2 * m + 3 + 2 * ((m + m : ℕ) : ℝ) ^ 2) +
      (m * s185perr a rg (s059L n) + |Real.log (s184β a ch.Y n * s059L n / s186gB ξ n)| +
        Real.log (2 * Real.exp 1 * s186gB ξ n)) ≤ 3 / 4 * φ₀ * s059L n)
    (hc1 : φ₀ ≤ s186qPhiD ch rg ξ (fun t => s184β a t n))
    (hc12 : 2 * φ₀ ≤ s186qPhiD ch rg ξ (fun t => s184β a t n) + s186gH ξ +
      s186qPhiS ch rg (fun t => s184β a t n))
    (hc3 : φ₀ ≤ Real.log 2 + s186qPhiD ch rg ξ (fun t => s184β a t n) +
      s186qPhiS ch rg (fun t => s184β a t n)) :
    ex (1 / 2) (fun x => s186gW RF ch (s186qk ch a rg ξ n) (n := n) x ^ 2) /
        ex (1 / 2) (s186gW RF ch (s186qk ch a rg ξ n) (n := n)) ^ 2 ≤
      s186gGF (m + m) ((1 + τ) / 2) (s186qKK m a rg ξ) (s186qIota ch a rg ξ n) (s059L n) +
        3 * Real.exp (-(φ₀ / 4 * s059L n)) := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hn1 : 1 ≤ n := F.F.n1
  obtain ⟨-, hKW⟩ := s186q_KK_ge (m := m) (a := a) (rg := rg) hξ
  have hK0 : 0 < s186qKK m a rg ξ := by
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hε0 : 0 ≤ s186qEps m a rg ξ n := le_trans (by positivity) (s186q_hε hsc F hξ ch.sc.s)
  have he0 := s186q_e0_ge hsc F hξ hε1
  have he0pos : 0 < s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) := by linarith
  have hΛ := s186q_hΛ hsc F hc hξ hτ0 hτ hci
  have hθ : 0 ≤ s184θ ((1 + τ) / 2) n := by unfold s184θ; positivity
  have hθ' : 1 ≤ s184θ' ((1 + τ) / 2) n := by
    unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by
      have : 0 ≤ (1 - (1 + τ) / 2) / 2 := by linarith
      positivity)
  have hιpos : 0 < 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) *
      s186qEps m a rg ξ n := by
    have : s186qIota ch a rg ξ n = 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) *
      s186qEps m a rg ξ n := rfl
    linarith
  have hN : 0 < (s062Cfg n (s186qk ch a rg ξ n)).card := by
    have hEL := s186q_EL_ge (RF := RF) hsc F hc hξ hb2 hT2 hsm
    have hCb : 0 < ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ) := by
      have : 0 < (s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) := Nat.choose_pos (by
        have := F.kcb; omega)
      exact_mod_cast this
    have hpos : 0 < ((s062Cfg n (s186qk ch a rg ξ n)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186qk ch a rg ξ n) *
          s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^ (n - ∑ i, s186qk ch a rg ξ n i)) :=
      lt_of_lt_of_le (by positivity) hEL
    have : (0 : ℝ) < (s062Cfg n (s186qk ch a rg ξ n)).card := by
      by_contra h
      push Not at h
      have h0 : ((s062Cfg n (s186qk ch a rg ξ n)).card : ℝ) = 0 :=
        le_antisymm h (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hpos
      exact lt_irrefl _ hpos
    exact_mod_cast this
  have hr' := s186g_ratio_le (RF := RF) hsc s186q_k_Q (ε := s186qEps m a rg ξ n) (η := 2 / n)
    (θ := s184θ ((1 + τ) / 2) n) (θ' := s184θ' ((1 + τ) / 2) n) (δ := s186qDel ch a rg ξ n)
    (s062x0 n) i₁ (s186qM0 n) hε0 (s186q_hε hsc F hξ) (by positivity)
    (s186q_hη hsc F) hθ hθ' he0pos hΛ le_rfl hιpos htn ht2 hN
  refine hr'.trans ?_
  -- far
  have hTK : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ≤ s186qKK m a rg ξ * s059L n := by
    have h1 := s186q_T_le F hξ
    obtain ⟨h, -⟩ := s186q_KK_ge (m := m) (a := a) (rg := rg) hξ
    have : s186qKt m a rg ξ * s059L n ≤ s186qKK m a rg ξ * s059L n :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hF := s186g_farB_le (n := n) (t := ∑ i, s186qk ch a rg ξ n i) (R := m + m)
    (K := s186qKK m a rg ξ) (ι := s186qIota ch a rg ξ n) (e0 := s186gE ch (1 - 1 / 2) (s186qk ch
        a rg ξ n))
    (ε := s186qEps m a rg ξ n) (c := (1 + τ) / 2) hn1 hK0 (by linarith) (by linarith)
    (by linarith) hTK rfl he0 (s186g_E_bounds ch _).2 (by linarith) h1 h2 h3 h4
  -- close, near, same
  have hC := s186q_close_bd (RF := RF) hsc F hc hξ hb2 hT2 hsm hι
    (s186q_e0_pow hsc F hξ _ hε1 hRε heks) hr hc3 hB1
  have hNe := s186q_near_bd (RF := RF) hsc F hc hξ hb2 hT2 hsm hι (s186qM0 n) hc12 hB2
  have hS := s186q_samefar_bd (RF := RF) hsc F hc hξ hb2 hT2 (C₂ := 2 * m + 3 +
    2 * ((m + m : ℕ) : ℝ) ^ 2) (s186qM0 n) (by
      have := (s186g_E_bounds ch (s186qk ch a rg ξ n)).1
      unfold s186qDel
      have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
        (by split_ifs <;> positivity : (0 : ℝ) ≤ (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (s186qk ch a rg ξ n ch.c.castSucc + s186qM0 n + 1)
          else (1 - 1 / 2 : ℝ) ^ s186qk ch a rg ξ n (s186gCl (finSumFinEquiv.symm r)).castSucc))
      positivity) hι
    (s186q_e0_pow hsc F hξ _ hε1 hRε he2κ)
    (s186q_hδn hsc F hc hξ hε1 hRε hm0 hnε h4δ) hkn
    (s186q_hP hsc F hc hm0k hkn2 hexp) hc1 hB3
  have e : s186qIota ch a rg ξ n = 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) *
      s186qEps m a rg ξ n := rfl
  rw [e] at hF hC hNe hS
  have e3 : 3 * Real.exp (-(φ₀ / 4 * s059L n)) = Real.exp (-(φ₀ / 4 * s059L n)) +
      Real.exp (-(φ₀ / 4 * s059L n)) + Real.exp (-(φ₀ / 4 * s059L n)) := by ring
  rw [e3, e]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The second moment for large `n`.** -/
theorem s186q_ratio_G (hr1 : ∀ g, 1 ≤ rg g) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (hξ : 1
    < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186qPhiD ch rg ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186qPhiS ch rg (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186qPhiD ch rg ξ (fun t => s184β a t n) +
      s186qPhiS ch rg (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186qκ ch a rg ξ) τ) :
    ∀ᶠ n : ℕ in atTop,
      ex (1 / 2) (fun x => s186gW RF ch (s186qk ch a rg ξ n) (n := n) x ^ 2) /
          ex (1 / 2) (s186gW RF ch (s186qk ch a rg ξ n) (n := n)) ^ 2 ≤
        s186gGF (m + m) ((1 + τ) / 2) (s186qKK m a rg ξ) (s186qIota ch a rg ξ n) (s059L n) +
          3 * Real.exp (-(φ₀ / 4 * s059L n)) := by
  classical
  set c : ℝ := (1 + τ) / 2 with hcdef
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  set K := s186qKK m a rg ξ with hKdef
  set Kt := s186qKt m a rg ξ with hKtdef
  set A := s184Aa a with hAdef
  set W : ℝ := (2 : ℝ) ^ A with hWdef
  set R : ℝ := ((m + m : ℕ) : ℝ) with hRdef
  set V : ℝ := s185pKk a rg with hVdef
  have hA1 : 1 ≤ A := s184_A_pos a
  have hW1 : 1 ≤ W := Real.one_le_rpow (by norm_num) (by linarith)
  have hV1 : 1 ≤ V := by
    rw [hVdef]; unfold s185pKk; have := s185p_R_nonneg rg; rw [← hAdef]; nlinarith
  have hKt0 : 0 < Kt := s186q_Kt_pos hξ
  obtain ⟨hKKt, hKW⟩ := s186q_KK_ge (m := m) (a := a) (rg := rg) hξ
  have h2A1 : (2 : ℝ) ^ (A + 1) = 2 * W := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [← hAdef, h2A1] at hKW
  have hK0 : 0 < K := by linarith
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set C₂ : ℝ := 2 * m + 3 + 2 * R ^ 2 with hC₂
  -- the constants of the errors
  set C₀E : ℝ := 2 * m * (A * s184Bb a + s184Bb a + 3 + 2 * s185pR rg * W +
    Real.log (s185pKk a rg + 1)) + (A + 3 + Real.log (ξ + 1)) +
    2 * m + 2 + (A + 1) + 2 + 1
  set C₁E : ℝ := 2 * m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * W) +
    3 * s185pR rg * (2 * s185pR rg * W)) +
    2 * Real.sqrt (2 * Real.exp 1 * (ξ + 1)) +
    (6 + 24 * (ξ + 1) ^ (1 / 4 : ℝ) + 4 * (ξ + 1) ^ (1 / 4 : ℝ) * (A + 1)) +
    (1 + Real.sqrt (ξ + 1)) + (12 + 104 * (ξ + 1) ^ (1 / 4 : ℝ)) + 6
  set Cbig : ℝ := 2 * (ξ + 1) ^ 2 + 2 * Kt ^ 2 + 4 * m * K ^ 2 + K + 4 * R * K +
    4 * R * Kt * K + R ^ 2 * K ^ 2 + 4 * R * K * (2 * m * W + 2 * m + 3 + 2 * R ^ 2) +
    4 * W + 4 * Kt + 4 * V + 1 with hCbigdef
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
  have p11 : 0 ≤ 4 * V := by positivity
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
  have q11 : 4 * V ≤ Cbig := by rw [hCbigdef]; linarith
  -- eventual facts
  have ebig := s062_ev_small 2 (b := 1) one_pos (4 * Cbig) (c := 1) one_pos
  have e1 := s062_ev_small 1 (b := 1) one_pos (4 * R * K) (c := 1 / 2) (by norm_num)
  have e2 := s062_ev_small 2 (b := 1) one_pos (K ^ 2) (c := 1 / 2) (by norm_num)
  have e3 := s062_ev_small 1 (b := 1) one_pos (2 * K) (c := 1 / 2) (by norm_num)
  have e4 := s062_ev_small 2 (b := (1 - c) / 2) (by rw [hcdef]; linarith) (4 * K ^ 2) (c := 1)
    one_pos
  have eir := s062_ev_small 2 (b := ε₁) hε₁0 (4 * K) (c := 1 / 4) (by norm_num)
  have eci := s184_ev_sqrt (τ * (1 + (A + 1) / (ξ - 1))) (3 * τ / (ξ - 1) + 3 * τ)
    (φ := (1 - τ) / 4) (by linarith)
  have elog := s184_ev_sqrt (A + 2) 9 (φ := 1) one_pos
  have ebud := s184_ev_sqrt (C₀E + |Real.log (256 * K ^ 2)| + Real.log 16 + Real.log 32 + C₂)
    C₁E (φ := 3 / 4 * φ₀) (by positivity)
  have eL := s059_tendsto_L.eventually_ge_atTop (max (2 * W) (8 * m * V ^ 3 + 1))
  filter_upwards [s186q_facts (a := a) (rg := rg) hr1 hc hξ hξ2, ebig, e1, e2, e3, e4, eir, eci,
      elog, ebud,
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
  set k := s186qk ch a rg ξ n with hkdef
  set T : ℕ := ∑ i, k i with hTdef
  set ε := s186qEps m a rg ξ n with hεdef
  set ι := s186qIota ch a rg ξ n with hιdef
  have hT : (T : ℝ) ≤ Kt * L := s186q_T_le F hξ
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hεL : ε * n = K * L := by rw [hεdef]; unfold s186qEps; rw [div_mul_cancel₀ _ hn0.ne']
  have hε0 : 0 ≤ ε := by rw [hεdef]; unfold s186qEps; positivity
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
      have h := s186q_nx hsc F hξ t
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
  have hci' : 2 * (i₁ : ℝ) + τ * s186qMM a rg ξ n ≤ (1 + τ) / 2 * L := by
    unfold s186qMM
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
    have e4 : τ * s185pG n ≤ 3 * τ * Real.sqrt L :=
      by have := mul_le_mul_of_nonneg_left (s184_logb_le_sqrt hL1) hτ0; unfold s185pG; linarith
    rw [hε₁] at hi₁le
    linarith only [hi₁le, e2, hci, e4]
  -- `m₀`
  have hhm := s186q_half_m0 hL1
  have hm0 : (2 : ℝ) ^ (A + 1) * L * (1 / 2 : ℝ) ^ s186qM0 n ≤ 1 := by
    rw [h2A1]
    have hLb : 2 * W ≤ L := le_trans (le_max_left _ _) hLb
    calc 2 * W * L * (1 / 2 : ℝ) ^ s186qM0 n ≤ 2 * W * L * (1 / L ^ 2) :=
          mul_le_mul_of_nonneg_left hhm (by positivity)
      _ = 2 * W / L := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hLb
  have hexp : (m : ℝ) * (4 * V ^ 3 * L * (1 / 2 : ℝ) ^ s186qM0 n) ≤ 1 / 2 := by
    have hLb : 8 * m * V ^ 3 + 1 ≤ L := le_trans (le_max_right _ _) hLb
    calc (m : ℝ) * (4 * V ^ 3 * L * (1 / 2 : ℝ) ^ s186qM0 n) ≤
          (m : ℝ) * (4 * V ^ 3 * L * (1 / L ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhm (by positivity)) hm0'
      _ = 4 * m * V ^ 3 / L := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hm0k : s186qM0 n + 1 ≤ s185pk ch.sc a rg n ch.c := by
    obtain ⟨-, hkc⟩ := F.F.crit_L _ hc
    have h1 : (s186qM0 n : ℝ) < 2 * Real.logb 2 L + 1 :=
      Nat.ceil_lt_add_one (by have := Real.logb_nonneg (b := 2) (by norm_num) hL1; positivity)
    have : ((s186qM0 n + 1 : ℕ) : ℝ) ≤ s185pk ch.sc a rg n ch.c := by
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
  have hkn2 : 4 * V * L ≤ n := by have := hpc1 _ p11 q11; linarith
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
  have hes : s186qErr ch a rg ξ n + s186qErrH ch a rg ξ n +
      Real.log ((s186qM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186qM0 n) + 3 * Real.log L ≤
      C₀E + C₁E * Real.sqrt L := s186q_err_sqrt hsc F hξ hc
  have herr0 := s186q_err_nonneg a rg hL1
  have hErr0 : 0 ≤ s186qErr ch a rg ξ n := by
    unfold s186qErr
    have hb1' : (1 : ℝ) ≤ s186gB ξ n := by
      have := F.kcb; exact_mod_cast (show 1 ≤ s186gB ξ n by omega)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hm := mul_le_mul he1 hb1' zero_le_one (by positivity)
    have : 0 ≤ Real.log (2 * Real.exp 1 * s186gB ξ n) := Real.log_nonneg (by
      rw [mul_assoc]; linarith only [hm])
    positivity
  have hEH0 : 0 ≤ s186qErrH ch a rg ξ n := by
    unfold s186qErrH
    have hr1 : (1 : ℝ) ≤ ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) := by
      have := F.kcb; exact_mod_cast (show 1 ≤ s186gB ξ n - s185pk ch.sc a rg n ch.c by omega)
    have hk1 : (1 : ℝ) ≤ s185pk ch.sc a rg n ch.c := by exact_mod_cast F.F.k1 ch.c
    have : 0 ≤ Real.log ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) := Real.log_nonneg hr1
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
    have : 0 ≤ Real.log (√(s185pk ch.sc a rg n ch.c : ℝ) *
        √((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ)) := Real.log_nonneg (by
      have h1 : 1 ≤ √(s185pk ch.sc a rg n ch.c : ℝ) := by rw [Real.one_le_sqrt]; exact hk1
      have h2 : 1 ≤ √((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]; exact hr1
      exact one_le_mul_of_one_le_of_one_le h1 h2)
    positivity
  have hN0 : 0 ≤ Real.log ((s186qM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186qM0 n) := by
    have : (1 : ℝ) ≤ s186gB ξ n := by have := F.kcb; exact_mod_cast (show 1 ≤ s186gB ξ n by omega)
    have h1 : (1 : ℝ) ≤ ((s186gB ξ n : ℝ) ^ 2) ^ s186qM0 n :=
      one_le_pow₀ (one_le_pow₀ this)
    have h2 : (1 : ℝ) ≤ (s186qM0 n : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (s186qM0 n); linarith
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le h2 h1)
  have hL3 : 0 ≤ 3 * Real.log L := by have := Real.log_nonneg hL1; linarith
  have habs := le_abs_self (Real.log (256 * K ^ 2))
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hl32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hC20 : 0 ≤ C₂ := by positivity
  have hErrD : m * s185perr a rg L + |Real.log (s184β a ch.Y n * L / s186gB ξ n)| +
      Real.log (2 * Real.exp 1 * s186gB ξ n) ≤ s186qErr ch a rg ξ n := by
    unfold s186qErr
    have := mul_nonneg hm0' herr0
    linarith only [this, hm0']
  have hB1 : Real.log (256 * K ^ 2) + 3 * Real.log L + s186qErr ch a rg ξ n ≤ 3 / 4 * φ₀ * L := by
    linarith only [hes, hbd, habs, hEH0, hN0, hl16, hl32, hC20]
  have hB2 : Real.log 16 + Real.log ((s186qM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186qM0 n) +
      s186qErr ch a rg ξ n + s186qErrH ch a rg ξ n ≤ 7 / 4 * φ₀ * L := by
    have hφL : 0 ≤ φ₀ * L := by positivity
    have h0 : 0 ≤ |Real.log (256 * K ^ 2)| := abs_nonneg _
    linarith only [hes, hbd, hL3, hl32, hC20, hφL, h0]
  have hB3 : Real.log 32 + C₂ + (m * s185perr a rg L +
      |Real.log (s184β a ch.Y n * L / s186gB ξ n)| + Real.log (2 * Real.exp 1 * s186gB ξ n)) ≤
      3 / 4 * φ₀ * L := by
    have h0 : 0 ≤ |Real.log (256 * K ^ 2)| := abs_nonneg _
    linarith only [hes, hbd, hErrD, hEH0, hN0, hL3, hl16, h0]
  exact s186q_ratio_fixed hsc hc hξ F hτ0 hτ1 hτ i₁ hb2 hT2 hsm hε1 hRε hι h1 h2 h3 h4 hci'
    hm0 hnε h4δ hm0k hkn2 hexp hr he2κ heks htn ht2 hkn hB1 hB2 hB3 hc1 (by linarith) hc3

/-- The numerical facts for the first moment and the partition. -/
lemma s186q_ev_basic (hr1 : ∀ g, 1 ≤ rg g) (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) (hξ2 : ch.u ≠ none
    → 2 ≤ ξ) :
    ∀ᶠ n : ℕ in atTop, S186qFacts ch a rg ξ n ∧
      ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ^ 2 < n ∧ ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) < n ∧
      s186qEps m a rg ξ n ≤ 1 ∧ ((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n ≤ 1 / 4 ∧
      ((m + m : ℕ) : ℝ) * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * s186qEps m a rg ξ n ≤ 1 / 2 := by
  set K := s186qKK m a rg ξ
  set Kt := s186qKt m a rg ξ
  set R : ℝ := ((m + m : ℕ) : ℝ)
  have hKt0 : 0 < Kt := s186q_Kt_pos hξ
  have hK0 : 0 < K := by
    have := (s186q_KK_ge (m := m) (a := a) (rg := rg) hξ).2
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  set C := 4 * (Kt ^ 2 + Kt + K + R * K + R * Kt * K) + 1 with hCdef
  have hC0 : 0 < C := by positivity
  have hb := s062_ev_small 2 (b := 1) one_pos (4 * C) (c := 1) one_pos
  filter_upwards [s186q_facts (a := a) (rg := rg) hr1 hc hξ hξ2, hb] with n F hbn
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
  have hT : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ≤ Kt * L := s186q_T_le F hξ
  have hT0 : (0 : ℝ) ≤ ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hεL : s186qEps m a rg ξ n * n = K * L := by
    unfold s186qEps; rw [div_mul_cancel₀ _ hn0.ne']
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
  · have : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ^ 2 ≤ (Kt * L) ^ 2 := pow_le_pow_left₀ hT0 hT 2
    nlinarith
  · nlinarith
  · have : s186qEps m a rg ξ n * n ≤ 1 * n := by rw [hεL]; nlinarith
    exact le_of_mul_le_mul_right this hn0
  · have : R * s186qEps m a rg ξ n * n ≤ 1 / 4 * n := by rw [mul_assoc, hεL]; nlinarith
    exact le_of_mul_le_mul_right this hn0
  · have : R * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * s186qEps m a rg ξ n * n ≤ 1 / 2 * n := by
      rw [mul_assoc, hεL]
      have h1 := mul_le_mul_of_nonneg_left hT hR0
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K * L by positivity)
      calc R * ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) * (K * L) ≤ R * (Kt * L) * (K * L) := h2
        _ = 4 * R * Kt * K * L ^ 2 / 4 := by ring
        _ ≤ 1 / 2 * n := by linarith
    exact le_of_mul_le_mul_right this hn0

end Modal.GenSM
