import Maths.Random.S186Par

/-!
# S186 (general), part 15: the three small terms at a fixed `n`

With the facts at `n`, the hypotheses (C1)–(C3) at `β(n)` and explicit "budget" inequalities
(`O(√L)` errors at most a fraction of `φ₀ L`):
* `s186g_close_bd`: close pairs, `≤ e^{-φ₀ L / 4}` (by (C3), `Φ_det + Φ_sub > -ln 2`);
* `s186g_near_bd`: near choices with the same seed, `≤ e^{-φ₀ L / 4}` (by (C1) + (C2));
* `s186g_samefar_bd`: far choices with the same seed, `≤ e^{-φ₀ L / 4}` (by (C1)).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {ξ : ℝ} {n : ℕ}

lemma s186g_n_exp (hn : 1 ≤ n) : (n : ℝ) = Real.exp (s059L n * Real.log 2) := by
  rw [← s059_two_pow_L hn, Real.rpow_def_of_pos (by norm_num), mul_comm]

/-- The chosen-set binomial in two forms. -/
lemma s186g_Cb_eq (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) :
    ((s186gk ch a ξ n ch.c.castSucc + s186gk ch a ξ n (s186gRi ch)).choose
      (s186gk ch a ξ n ch.c.castSucc) : ℝ) =
      ((s186gB ξ n).choose (s184k ch.sc a n ch.c) : ℝ) := by
  have hkc : s186gk ch a ξ n ch.c.castSucc = s184k ch.sc a n ch.c := s186g_k_c hsc
  have hb : s186gk ch a ξ n ch.c.castSucc + s186gk ch a ξ n (s186gRi ch) = s186gB ξ n := by
    rw [hkc, s186g_k_R]; have := F.kcb; omega
  rw [hb, hkc]

/-- **Close pairs.** -/
theorem s186g_close_bd (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc) ^ 2 ≤ 1)
    {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (heks : 1 / 2 ≤ s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ s186gk ch a ξ n ch.sc.s.castSucc)
    {i₁ : ℕ} (hr : 2 * s186gKK m a ξ * s059L n ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 1 / 4) {φ₀ : ℝ}
    (hC3 : φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    (hB : Real.log (256 * s186gKK m a ξ ^ 2) + 3 * Real.log (s059L n) + s186gErr ch a ξ n ≤
      3 / 4 * φ₀ * s059L n) :
    ((s186gk ch a ξ n ch.c.castSucc + s186gk ch a ξ n (s186gRi ch)).choose
        (s186gk ch a ξ n ch.c.castSucc) : ℝ) *
        (1 - 1 / 2) ^ (s186gk ch a ξ n ch.sc.s.castSucc * s186gk ch a ξ n ch.sc.s.castSucc) *
        s186gSigC n (s186gk ch a ξ n ch.sc.s.castSucc) (∑ i, s186gk ch a ξ n i) i₁ /
        (((s062Cfg n (s186gk ch a ξ n)).card *
          ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186gk ch a ξ n) *
            s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ (n - ∑ i, s186gk ch a ξ n i)) * ι) * ι *
          s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ s186gk ch a ξ n ch.sc.s.castSucc) ≤
      Real.exp (-(φ₀ / 4 * s059L n)) := by
  set k := s186gk ch a ξ n with hkdef
  set L := s059L n
  set KK := s186gKK m a ξ
  set ks := k ch.sc.s.castSucc
  set T := ∑ i, k i
  set Cb := ((s186gB ξ n).choose (s184k ch.sc a n ch.c) : ℝ)
  set EL := ((s062Cfg n k).card : ℝ) *
    ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * s186gE ch (1 - 1 / 2) k ^ (n - T))
  set Er := s186gErr ch a ξ n
  set PP := s186gPhiD ch ξ (fun t => s184β a t n) + s186gPhiS ch (fun t => s184β a t n)
  have hn1 : 1 ≤ n := F.F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  obtain ⟨hKt, hKK⟩ := s186g_KK_ge (m := m) (a := a) hξ
  have hKK0 : 0 < KK := by have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
                           linarith
  rw [s186g_Cb_eq hsc F]
  have hEL := s186g_EL_ge (RF := RF) hsc F hc hξ hb2 hT2 hsm
  have hCb : 0 < Cb := by
    have : 0 < (s186gB ξ n).choose (s184k ch.sc a n ch.c) := Nat.choose_pos (by
      have := F.kcb; omega)
    show (0 : ℝ) < ((s186gB ξ n).choose (s184k ch.sc a n ch.c) : ℝ)
    exact_mod_cast this
  -- the close sum
  have hs : ch.u ≠ some ch.sc.s := fun h => (hsc.rem_some h).1 rfl
  have hUs := s186g_nx hsc F hξ ch.sc.s
  have hks : (ks : ℝ) ≤ L := by
    show (k ch.sc.s.castSucc : ℝ) ≤ L
    rw [hkdef, s186g_k_t hsc hs]; exact (F.F.crit_L _ (Or.inl rfl)).1
  have hTK : (T : ℝ) ≤ KK * L := by
    have := s186g_T_le F hξ; nlinarith
  have hsig := s186g_SigC_le (n := n) (k := ks) (T := T) (i₁ := i₁) hL1 hKK0.le hUs hks hTK hr
  have hq : (1 / 2 : ℝ) ^ ks ≤ KK * L / n := by rw [le_div_iff₀ hn0, mul_comm]; exact hUs
  -- assemble
  have hden : 1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 2) * (1 / 2) * (1 / 2) ≤
      EL * ι * ι * s186gE ch (1 - 1 / 2) k ^ ks := by
    have hE0 : 0 ≤ 1 / 4 * Cb * Real.exp (L * PP - Er) := by positivity
    calc 1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 2) * (1 / 2) * (1 / 2)
        ≤ EL * (1 / 2) * (1 / 2) * (1 / 2) := by gcongr
      _ ≤ EL * ι * ι * s186gE ch (1 - 1 / 2) k ^ ks := by
          have hEL0 : 0 ≤ EL := hE0.trans hEL
          gcongr
  have hdpos : 0 < 1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 2) * (1 / 2) * (1 / 2) := by
    positivity
  have hnum0 : 0 ≤ Cb * (1 - 1 / 2 : ℝ) ^ (ks * ks) * s186gSigC n ks T i₁ := by
    unfold s186gSigC
    have := Finset.sum_nonneg fun i (_ : i ∈ Ioo i₁ ks) =>
      (by positivity : (0 : ℝ) ≤ 2 ^ (i * i) * ((ks.choose i : ℝ) *
        (((n : ℝ) + T * 2 ^ ks) ^ (ks - i) / (ks - i).factorial)))
    positivity
  have hnexp := s186g_n_exp hn1
  calc Cb * (1 - 1 / 2 : ℝ) ^ (ks * ks) * s186gSigC n ks T i₁ /
        (EL * ι * ι * s186gE ch (1 - 1 / 2) k ^ ks)
      ≤ Cb * (1 - 1 / 2 : ℝ) ^ (ks * ks) * s186gSigC n ks T i₁ /
        (1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 2) * (1 / 2) * (1 / 2)) :=
        div_le_div_of_nonneg_left hnum0 hdpos hden
    _ ≤ Cb * (8 * KK * L ^ 2 * (KK * L / n)) /
        (1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 2) * (1 / 2) * (1 / 2)) := by
        refine div_le_div_of_nonneg_right ?_ hdpos.le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsig.trans (mul_le_mul_of_nonneg_left hq
          (by positivity))) hCb.le
    _ = Real.exp (Real.log (256 * KK ^ 2) + 3 * Real.log L) *
          (Real.exp Er / (Real.exp (L * Real.log 2) * Real.exp (L * PP))) := by
        rw [Real.exp_add, Real.exp_log (by positivity),
          show 3 * Real.log L = Real.log (L ^ 3) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by positivity), ← hnexp, Real.exp_sub]
        field_simp
        ring
    _ = Real.exp (Real.log (256 * KK ^ 2) + 3 * Real.log L - (L * Real.log 2 + L * PP) + Er) := by
        rw [← Real.exp_add (L * Real.log 2), ← Real.exp_sub, ← Real.exp_add]
        congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        nlinarith

/-- The error of the choices. -/
noncomputable def s186gErrH (ch : S186gScheme m) (a : Fin m → ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  (1 + Real.log ((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ)) *
    (Real.logb 2 (s059L n) + s184Aa a + 1) + 2 +
    Real.log (√(s184k ch.sc a n ch.c : ℝ) * √((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ))

/-- **Near choices with the same seed.** -/
theorem s186g_near_bd (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc) ^ 2 ≤ 1)
    {ι : ℝ} (hι : 1 / 2 ≤ ι) (m₀ : ℕ) {φ₀ : ℝ}
    (hC12 : 2 * φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n) + s186gH ξ +
      s186gPhiS ch (fun t => s184β a t n))
    (hB : Real.log 16 + Real.log ((m₀ + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ m₀) +
      s186gErr ch a ξ n + s186gErrH ch a ξ n ≤ 7 / 4 * φ₀ * s059L n) :
    s077bNcl (s186gk ch a ξ n ch.c.castSucc)
        (s186gk ch a ξ n ch.c.castSucc + s186gk ch a ξ n (s186gRi ch)) m₀ /
        (((s062Cfg n (s186gk ch a ξ n)).card *
          ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186gk ch a ξ n) *
            s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ (n - ∑ i, s186gk ch a ξ n i)) * ι) * ι) ≤
      Real.exp (-(φ₀ / 4 * s059L n)) := by
  set k := s186gk ch a ξ n with hkdef
  set L := s059L n
  set T := ∑ i, k i
  set Cb := ((s186gB ξ n).choose (s184k ch.sc a n ch.c) : ℝ)
  set EL := ((s062Cfg n k).card : ℝ) *
    ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * s186gE ch (1 - 1 / 2) k ^ (n - T))
  set Er := s186gErr ch a ξ n
  set EH := s186gErrH ch a ξ n
  set PP := s186gPhiD ch ξ (fun t => s184β a t n) + s186gPhiS ch (fun t => s184β a t n)
  have hkc : k ch.c.castSucc = s184k ch.sc a n ch.c := s186g_k_c hsc
  have hb : k ch.c.castSucc + k (s186gRi ch) = s186gB ξ n := by
    rw [hkc, hkdef, s186g_k_R]; have := F.kcb; omega
  rw [hb, hkc]
  have hEL := s186g_EL_ge (RF := RF) hsc F hc hξ hb2 hT2 hsm
  have hE3 := s186g_E3 (RF := RF) hsc F hc hξ
  have hNcl := s186g_Ncl_le (k := s184k ch.sc a n ch.c) (b := s186gB ξ n) (m₀ := m₀)
    (by have := F.kcb; omega) (by have := F.kcb; omega)
  have hCb : 0 < Cb := lt_of_lt_of_le (Real.exp_pos _) hE3
  have hden : 1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 4) ≤ EL * ι * ι := by
    have hE0 : 0 ≤ 1 / 4 * Cb * Real.exp (L * PP - Er) := by positivity
    have hι2 : 1 / 4 ≤ ι * ι := by nlinarith
    calc 1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 4) ≤ EL * (ι * ι) :=
          mul_le_mul hEL hι2 (by norm_num) (hE0.trans hEL)
      _ = EL * ι * ι := by ring
  have hdpos : 0 < 1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 4) := by positivity
  have hN0 : 0 ≤ s077bNcl (s184k ch.sc a n ch.c) (s186gB ξ n) m₀ := s077b_Ncl_nonneg _ _ _
  have hM0 : (0 : ℝ) < (m₀ + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ m₀ := by
    have : (1 : ℝ) ≤ s186gB ξ n := by have := F.kcb; exact_mod_cast (show 1 ≤ s186gB ξ n by omega)
    positivity
  calc s077bNcl (s184k ch.sc a n ch.c) (s186gB ξ n) m₀ / (EL * ι * ι)
      ≤ s077bNcl (s184k ch.sc a n ch.c) (s186gB ξ n) m₀ /
          (1 / 4 * Cb * Real.exp (L * PP - Er) * (1 / 4)) :=
        div_le_div_of_nonneg_left hN0 hdpos hden
    _ ≤ (m₀ + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ m₀ /
          (1 / 4 * Real.exp (L * s186gH ξ - EH) * Real.exp (L * PP - Er) * (1 / 4)) := by
        gcongr
        exact hE3
    _ = Real.exp (Real.log 16 + Real.log ((m₀ + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ m₀)) *
          Real.exp (Er + EH) / (Real.exp (L * s186gH ξ) * Real.exp (L * PP)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hM0, Real.exp_sub,
          Real.exp_sub, Real.exp_add]
        field_simp
        ring
    _ = Real.exp (Real.log 16 + Real.log ((m₀ + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ m₀) -
          L * (PP + s186gH ξ) + Er + EH) := by
        rw [← Real.exp_add, ← Real.exp_add (L * s186gH ξ), ← Real.exp_sub]
        congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have hL0 : 0 ≤ L := by linarith [F.F.L2]
        nlinarith

/-- **Far choices with the same seed.** -/
theorem s186g_samefar_bd (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2) {δ ι C₂ : ℝ} (m₀ : ℕ) (hδ0 : 0 ≤ δ)
    (hι : 1 / 2 ≤ ι)
    (he : 1 / 2 ≤ s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^
      (2 * ∑ t ∈ s186gCh ch, s186gk ch a ξ n t.castSucc))
    (hδn : (n : ℝ) * (δ / s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ 2) ≤
      s059L n * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) +
        s059L n * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) + C₂)
    (hkn : ∀ t ∈ s186gCh ch, s186gk ch a ξ n t.castSucc < n)
    (hP : ∏ t ∈ s186gCh ch, (1 + s186gk ch a ξ n t.castSucc *
      2 ^ (s186gk ch a ξ n ch.c.castSucc - (m₀ + 1)) /
        ((n - s186gk ch a ξ n t.castSucc : ℕ) : ℝ)) ^ s186gk ch a ξ n t.castSucc ≤ 2) {φ₀ : ℝ}
    (hC1 : φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hB : Real.log 32 + C₂ + (m * s184err a (s059L n) +
      |Real.log (s184β a ch.Y n * s059L n / s186gB ξ n)| +
        Real.log (2 * Real.exp 1 * s186gB ξ n)) ≤ 3 / 4 * φ₀ * s059L n) :
    2 ^ (s186gAl RF ch (s186gk ch a ξ n) - s186gAlc ch (s186gk ch a ξ n)) *
        (1 + δ / s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ 2) ^ n *
        ((s186gk ch a ξ n ch.c.castSucc + s186gk ch a ξ n (s186gRi ch)).choose
          (s186gk ch a ξ n ch.c.castSucc) : ℝ) *
        (∏ t ∈ s186gCh ch, s186gSigD n (s186gk ch a ξ n t.castSucc)
          (s186gk ch a ξ n ch.c.castSucc - (m₀ + 1))) /
        ((s062Cfg n (s186gk ch a ξ n)).card *
          s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^
            (2 * ∑ t ∈ s186gCh ch, s186gk ch a ξ n t.castSucc) * ι ^ 2) ≤
      Real.exp (-(φ₀ / 4 * s059L n)) := by
  refine (s186g_same_le hsc F hc hξ hb2 hT2 m₀ hδ0 hι he hδn hkn hP).trans ?_
  rw [show (32 : ℝ) = Real.exp (Real.log 32) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hL0 : 0 ≤ s059L n := by linarith [F.F.L2]
  nlinarith

end Modal.GenSM
