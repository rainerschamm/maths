import Maths.Random.S187DTerm

/-!
# S187D, part 9: the second moment at a fixed `n`, with the tiny cluster

`s187d_ratio_fixed`: with the sizes `k⁺ = (k, j)` (the old sizes of Theorem 186 and `j = |P_t|`),
`E[W⁺²]/E[W⁺]² ≤ GF(ι⁺) + 3 e^{-φ₀ L/8}`, from the numerical facts of `s186g_ratio_fixed` and
the facts about `j`: `ι⁺ ≥ 1/2`, `2i₁ + τM + 2j ≤ cL` (Lemma C with the tiny cluster),
`T + j ≤ K L`, the count `n 2^{-k_Y} ≥ 1/2`, and `2^{2j²} ≤ e^{φ₀ L/8}`. The close, near and
same-seed terms are those of Theorem 186 times at most `2^{2j²}` (`s187d_N_ge`).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {ξ : ℝ} {Y : Fin m} {lp : Bool}

/-- `ι⁺ = 1 - (T + j)(2m ε + 2^{-j})`. -/
noncomputable def s187dIota (ch : S186gScheme m) (a : Fin m → ℝ) (ξ : ℝ) (n j : ℕ) : ℝ :=
  1 - ((∑ i, s186gk ch a ξ n i + j : ℕ) : ℝ) *
    (((m + m : ℕ) : ℝ) * s186gEps m a ξ n + (1 - 1 / 2 : ℝ) ^ j)

lemma s187d_Ko_S (j : ℕ) (kk : Fin (m + 1) → ℕ) : s187dKo (s187cS j kk) = kk := by
  funext i; simp [s187dKo]

set_option maxHeartbeats 1600000 in
/-- **The second moment at a fixed `n`, with the tiny cluster.** -/
theorem s187d_ratio_fixed (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) {n : ℕ}
    (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    (F : S186gFacts ch a ξ n) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) {φ₀ : ℝ} (i₁ j : ℕ)
    (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc) ^ 2 ≤ 1)
    (hε1 : s186gEps m a ξ n ≤ 1) (hRε : ((m + m : ℕ) : ℝ) * s186gEps m a ξ n ≤ 1 / 4)
    (h1 : 4 * ((m + m : ℕ) : ℝ) * s186gKK m a ξ *
      (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h2 : s186gKK m a ξ ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h3 : 2 * s186gKK m a ξ * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h4 : 4 * s186gKK m a ξ ^ 2 * (s059L n ^ 2 *
      (2 : ℝ) ^ (-((1 - (1 + τ) / 2) / 2 * s059L n))) ≤ 1)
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
      s186gPhiS ch (fun t => s184β a t n))
    -- the facts about `j`
    (hιp : 1 / 2 ≤ s187dIota ch a ξ n j)
    (hcij : 2 * (i₁ : ℝ) + τ * s186gMM a ξ n + 2 * j ≤ (1 + τ) / 2 * s059L n)
    (htnj : 2 * (∑ i, s186gk ch a ξ n i + j) + s186gk ch a ξ n ch.sc.s.castSucc +
      ∑ t ∈ s186gCh ch, s186gk ch a ξ n t.castSucc ≤ n)
    (ht2j : ((∑ i, s186gk ch a ξ n i + j : ℕ) : ℝ) ^ 2 < n)
    (hTKj : ((∑ i, s186gk ch a ξ n i + j : ℕ) : ℝ) ≤ s186gKK m a ξ * s059L n)
    (hN2 : (n : ℝ) / 2 ≤ ((n - ∑ i, s186gk ch a ξ n i : ℕ) : ℝ)) (hj4 : 4 * (j : ℝ) ≤ n)
    (hY : 1 / 2 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s186gk ch a ξ n Y.castSucc) (h8 : 8 * j ≤ 2 ^ j)
    (hj1 : 1 ≤ j)
    (hjexp : Real.exp (-(φ₀ / 8 * s059L n)) ≤ (1 / 2 : ℝ) ^ (2 * (j * j))) :
    0 < ex (1 / 2) (s187dW RF ch Y lp (s187cS j (s186gk ch a ξ n)) (n := n)) ∧
    ex (1 / 2) (fun x => s187dW RF ch Y lp (s187cS j (s186gk ch a ξ n)) (n := n) x ^ 2) /
        ex (1 / 2) (s187dW RF ch Y lp (s187cS j (s186gk ch a ξ n)) (n := n)) ^ 2 ≤
      s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s187dIota ch a ξ n j) (s059L n) +
        3 * Real.exp (-(φ₀ / 8 * s059L n)) := by
  classical
  set kk := s186gk ch a ξ n with hkk
  set L := s059L n with hL
  set q : ℝ := 1 - 1 / 2 with hq
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have hn1 : 1 ≤ n := F.F.n1
  obtain ⟨-, hKW⟩ := s186g_KK_ge (m := m) (a := a) hξ
  have hK0 : 0 < s186gKK m a ξ := by
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hε0 : 0 ≤ s186gEps m a ξ n := le_trans (by positivity) (s186g_hε hsc F hξ ch.sc.s)
  have he0 := s186g_e0_ge hsc F hξ hε1
  have he0pos : 0 < s186gE ch q kk := by rw [hq, hkk]; linarith
  have hKo := s187d_Ko_S j kk
  have hE0 : s187dE0 ch (s187cS j kk) = s186gE ch q kk := by
    show s186gE ch (1 - 1 / 2) (s187dKo (s187cS j kk)) = s186gE ch q kk
    rw [hKo]
  have hsumS : ∑ i, s187cS j kk i = ∑ i, kk i + j := s187c_sum_S j kk
  have hθ : 0 ≤ s184θ ((1 + τ) / 2) n := by unfold s184θ; positivity
  have hθ' : 1 ≤ s184θ' ((1 + τ) / 2) n := by
    unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by
      have : 0 ≤ (1 - (1 + τ) / 2) / 2 := by linarith
      positivity)
  have hΛ := s187d_hΛ (Y := Y) (lp := lp) hsc F hc hξ hτ0 hτ hcij
  -- the old first moment is positive
  have hEL := s186g_EL_ge (RF := RF) hsc F hc hξ hb2 hT2 hsm
  have hCb : 0 < ((s186gB ξ n).choose (s184k ch.sc a n ch.c) : ℝ) := by
    have : 0 < (s186gB ξ n).choose (s184k ch.sc a n ch.c) := Nat.choose_pos (by
      have := F.kcb; omega)
    exact_mod_cast this
  set N0 : ℝ := ((s062Cfg n kk).card : ℝ) with hN0
  set P0 : ℝ := q ^ s186gAl RF ch kk * s186gE ch q kk ^ (n - ∑ i, kk i) with hP0
  have hNP0 : 0 < N0 * P0 := lt_of_lt_of_le (by positivity) hEL
  have hP0pos : 0 < P0 := by rw [hP0]; positivity
  have hN0pos : 0 < N0 := by
    by_contra h; push Not at h; nlinarith
  -- the count with the tiny cluster
  set N1 : ℝ := ((s062Cfg n (s187cS j kk)).card : ℝ) with hN1
  set En := s187dEn Y lp (s187cS j kk) with hEn
  set Γ : ℝ := ((1 / 2 : ℝ) ^ (2 * (j * j)))⁻¹ with hΓ
  have hΓ0 : 0 < Γ := by positivity
  have hNge := s187d_N_ge (n := n) Y lp kk hN2 hj4 hY h8 hj1
  rw [← hN1, ← hEn, ← hN0, ← hq] at hNge
  have hNq : N0 ≤ Γ * (N1 * q ^ En) := by
    rw [hΓ, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
  have hN1pos : 0 < N1 := by
    have : 0 < N1 * q ^ En := by
      exact lt_of_lt_of_le
        (mul_pos (show (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * (j * j)) by positivity) hN0pos) hNge
    by_contra h; push Not at h
    have : N1 * q ^ En ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  -- `P₀⁺ ≥ q^{|E|} P₀`
  set P1 : ℝ := q ^ s187dAl RF ch Y lp (s187cS j kk) *
    s186gE ch q kk ^ (n - ∑ i, s187cS j kk i) with hP1
  have hP1ge : q ^ En * P0 ≤ P1 := by
    rw [hP1, hP0, hsumS]
    unfold s187dAl
    rw [hKo, pow_add, ← hEn]
    have he1 := (s186g_E_bounds ch kk).2
    have hpw : s186gE ch q kk ^ (n - ∑ i, kk i) ≤ s186gE ch q kk ^ (n - (∑ i, kk i + j)) :=
      pow_le_pow_of_le_one he0pos.le he1 (by omega)
    calc q ^ En * (q ^ s186gAl RF ch kk * s186gE ch q kk ^ (n - ∑ i, kk i))
        = q ^ En * q ^ s186gAl RF ch kk * s186gE ch q kk ^ (n - ∑ i, kk i) := by ring
      _ ≤ q ^ En * q ^ s186gAl RF ch kk * s186gE ch q kk ^ (n - (∑ i, kk i + j)) :=
          mul_le_mul_of_nonneg_left hpw (by positivity)
      _ = _ := by ring
  have hNP : N0 * P0 ≤ Γ * (N1 * P1) := by
    calc N0 * P0 ≤ Γ * (N1 * q ^ En) * P0 := mul_le_mul_of_nonneg_right hNq hP0pos.le
      _ = Γ * N1 * (q ^ En * P0) := by ring
      _ ≤ Γ * N1 * P1 := mul_le_mul_of_nonneg_left hP1ge (by positivity)
      _ = Γ * (N1 * P1) := by ring
  have hP1pos : 0 < P1 := lt_of_lt_of_le (by positivity) hP1ge
  -- the ratio
  have hιj : s187dIota ch a ξ n j = 1 - ((∑ i, s187cS j kk i : ℕ) : ℝ) *
      (((m + m : ℕ) : ℝ) * s186gEps m a ξ n + q ^ s187cS j kk (Fin.last (m + 1))) := by
    rw [hsumS, s187cS_last]; rfl
  have hιpos : 0 < 1 - ((∑ i, s187cS j kk i : ℕ) : ℝ) *
      (((m + m : ℕ) : ℝ) * s186gEps m a ξ n + q ^ s187cS j kk (Fin.last (m + 1))) := by
    rw [← hιj]; linarith
  have hr' := s187d_ratio_le (RF := RF) (Y := Y) (lp := lp) hsc hYn hYZ (k := s187cS j kk)
    (by rw [s187cS_cs]; exact s186g_k_Q) (ε := s186gEps m a ξ n)
    (εj := q ^ s187cS j kk (Fin.last (m + 1))) (η := 2 / n)
    (θ := s184θ ((1 + τ) / 2) n) (θ' := s184θ' ((1 + τ) / 2) n) (δ := s186gDel ch a ξ n)
    (s062x0 n) i₁ (s186gM0 n) hε0 (fun t => by rw [s187cS_cs]; exact s186g_hε hsc F hξ t)
    (by positivity) le_rfl (by positivity)
    (fun t ht htc => by rw [s187cS_cs]; exact s186g_hη hsc F t ht htc) hθ hθ'
    (by rw [hE0]; exact he0pos) hΛ (by simp only [s187cS_cs]; exact le_rfl) hιpos
    (by simp only [s187cS_cs]; rw [hsumS]; exact htnj) (by rw [hsumS]; exact ht2j)
    (by have := hN1pos; rw [hN1] at this; exact_mod_cast this)
  -- the first moment is positive
  have hEW : 0 < ex (1 / 2) (s187dW RF ch Y lp (s187cS j kk) (n := n)) := by
    have hι0 : 0 < s187dIota ch a ξ n j := by linarith
    unfold s187dW; rw [gsm_ex_W]
    refine lt_of_lt_of_le (show 0 < N1 * (P1 * s187dIota ch a ξ n j) by positivity) ?_
    rw [hN1, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [one_mul]
    have h := s187d_pr_ge (RF := RF) (ch := ch) (Y := Y) (lp := lp) hω hε0
      (εj := q ^ s187cS j kk (Fin.last (m + 1))) (by positivity)
      (fun t => by rw [s187cS_cs]; exact s186g_hε hsc F hξ t) le_rfl
    rw [hE0] at h
    refine le_trans (le_of_eq ?_) h
    rw [hιj]
  refine ⟨hEW, ?_⟩
  rw [← hιj] at hr'
  simp only [s187cS_cs, hE0, hKo] at hr'
  rw [← hq, ← hN1, ← hP1] at hr'
  refine hr'.trans ?_
  set ι := s187dIota ch a ξ n j with hιdef
  have hι0 : 0 < ι := by linarith
  -- far
  have hF := s186g_farB_le (n := n) (t := ∑ i, s187cS j kk i) (R := m + m)
    (K := s186gKK m a ξ) (ι := ι) (e0 := s186gE ch q kk)
    (ε := s186gEps m a ξ n) (c := (1 + τ) / 2) hn1 hK0 (by linarith) (by linarith)
    (by linarith) (by rw [hsumS]; exact hTKj) rfl he0 (s186g_E_bounds ch _).2 hι0 h1 h2 h3 h4
  -- close
  have hC := s187d_close_bd (RF := RF) hsc F hc hξ hb2 hT2 hsm hιp
    (s186g_e0_pow hsc F hξ _ hε1 hRε heks) hr hc3 hB1 (T' := ∑ i, s187cS j kk i)
    (by rw [hsumS]; exact hTKj)
  have hNe := s186g_near_bd (RF := RF) hsc F hc hξ hb2 hT2 hsm hιp (s186gM0 n) hc12 hB2
  have hS := s186g_samefar_bd (RF := RF) hsc F hc hξ hb2 hT2 (C₂ := 2 * m + 3 +
    2 * ((m + m : ℕ) : ℝ) ^ 2) (s186gM0 n) (by
      have := (s186g_E_bounds ch (s186gk ch a ξ n)).1
      unfold s186gDel
      have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
        (by split_ifs <;> positivity : (0 : ℝ) ≤ (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (s186gk ch a ξ n ch.c.castSucc + s186gM0 n + 1)
          else (1 - 1 / 2 : ℝ) ^ s186gk ch a ξ n (s186gCl (finSumFinEquiv.symm r)).castSucc))
      positivity) hιp
    (s186g_e0_pow hsc F hξ _ hε1 hRε he2κ)
    (s186g_hδn hsc F hc hξ hε1 hRε hm0 hnε h4δ) hkn
    (s186g_hP hsc F hc hm0k hkn2 hexp) hc1 hB3
  rw [← hN0, ← hP0] at hC hNe
  rw [← hN0] at hS
  -- the transfer
  have hΓe : Γ * Real.exp (-(φ₀ / 4 * L)) ≤ Real.exp (-(φ₀ / 8 * L)) := by
    have hq2 : 0 < (1 / 2 : ℝ) ^ (2 * (j * j)) := by positivity
    have e : Real.exp (-(φ₀ / 4 * L)) = Real.exp (-(φ₀ / 8 * L)) * Real.exp (-(φ₀ / 8 * L)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, hΓ, ← mul_assoc]
    have : ((1 / 2 : ℝ) ^ (2 * (j * j)))⁻¹ * Real.exp (-(φ₀ / 8 * L)) ≤ 1 := by
      rw [inv_mul_le_iff₀ hq2, mul_one]; exact hjexp
    have h0 : 0 < Real.exp (-(φ₀ / 8 * L)) := Real.exp_pos _
    nlinarith
  have he0k : 0 < s186gE ch q kk ^ kk ch.sc.s.castSucc := pow_pos he0pos _
  have he0κ : 0 < s186gE ch q kk ^ (2 * ∑ t ∈ s186gCh ch, kk t.castSucc) := pow_pos he0pos _
  have hι2 : 0 < ι ^ 2 := by positivity
  set Cb := ((kk ch.c.castSucc + kk (s186gRi ch)).choose (kk ch.c.castSucc) : ℝ) with hCbdef
  have hCb0 : 0 ≤ Cb := Nat.cast_nonneg _
  -- close
  have hC' : Cb * q ^ (kk ch.sc.s.castSucc * kk ch.sc.s.castSucc) *
      s186gSigC n (kk ch.sc.s.castSucc) (∑ a, s187cS j kk a) i₁ /
      (N1 * P1 * ι * ι * s186gE ch q kk ^ kk ch.sc.s.castSucc) ≤
      Real.exp (-(φ₀ / 8 * L)) := by
    have hX : 0 ≤ Cb * q ^ (kk ch.sc.s.castSucc * kk ch.sc.s.castSucc) *
        s186gSigC n (kk ch.sc.s.castSucc) (∑ a, s187cS j kk a) i₁ := by
      unfold s186gSigC
      have := Finset.sum_nonneg fun i (_ : i ∈ Ioo i₁ (kk ch.sc.s.castSucc)) =>
        (by positivity : (0 : ℝ) ≤ 2 ^ (i * i) * (((kk ch.sc.s.castSucc).choose i : ℝ) *
          (((n : ℝ) + (∑ a, s187cS j kk a : ℕ) * 2 ^ (kk ch.sc.s.castSucc)) ^
            (kk ch.sc.s.castSucc - i) / (kk ch.sc.s.castSucc - i).factorial)))
      positivity
    refine (s187d_div_transfer hX (by positivity) (by positivity) ?_).trans
      ((mul_le_mul_of_nonneg_left hC hΓ0.le).trans hΓe)
    have := mul_le_mul_of_nonneg_right hNP
      (show 0 ≤ ι * ι * s186gE ch q kk ^ kk ch.sc.s.castSucc by positivity)
    calc N0 * P0 * ι * ι * s186gE ch q kk ^ kk ch.sc.s.castSucc
        = N0 * P0 * (ι * ι * s186gE ch q kk ^ kk ch.sc.s.castSucc) := by ring
      _ ≤ Γ * (N1 * P1) * (ι * ι * s186gE ch q kk ^ kk ch.sc.s.castSucc) := this
      _ = Γ * (N1 * P1 * ι * ι * s186gE ch q kk ^ kk ch.sc.s.castSucc) := by ring
  -- near
  have hNe' : s077bNcl (kk ch.c.castSucc) (kk ch.c.castSucc + kk (s186gRi ch)) (s186gM0 n) /
      (N1 * P1 * ι * ι) ≤ Real.exp (-(φ₀ / 8 * L)) := by
    refine (s187d_div_transfer (s077b_Ncl_nonneg _ _ _) (by positivity) (by positivity) ?_).trans
      ((mul_le_mul_of_nonneg_left hNe hΓ0.le).trans hΓe)
    have := mul_le_mul_of_nonneg_right hNP (show 0 ≤ ι * ι by positivity)
    calc N0 * P0 * ι * ι = N0 * P0 * (ι * ι) := by ring
      _ ≤ Γ * (N1 * P1) * (ι * ι) := this
      _ = Γ * (N1 * P1 * ι * ι) := by ring
  -- same seed, far choices
  set SD := ∏ t ∈ s186gCh ch, s186gSigD n (kk t.castSucc) (kk ch.c.castSucc - (s186gM0 n + 1))
  have hSD : 0 ≤ SD := Finset.prod_nonneg fun t _ => s186g_SigD_nonneg _ _ _
  have hS' : 2 ^ (s186gAl RF ch kk - s186gAlc ch kk) *
      (1 + s186gDel ch a ξ n / s186gE ch q kk ^ 2) ^ n * Cb * SD /
      (N1 * q ^ En * s186gE ch q kk ^ (2 * ∑ t ∈ s186gCh ch, kk t.castSucc) * ι ^ 2) ≤
      Real.exp (-(φ₀ / 8 * L)) := by
    have hδ0 : 0 ≤ s186gDel ch a ξ n := by
      unfold s186gDel
      have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
        (by split_ifs <;> positivity : (0 : ℝ) ≤ (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (s186gk ch a ξ n ch.c.castSucc + s186gM0 n + 1)
          else (1 - 1 / 2 : ℝ) ^ s186gk ch a ξ n (s186gCl (finSumFinEquiv.symm r)).castSucc))
      positivity
    have hX : 0 ≤ 2 ^ (s186gAl RF ch kk - s186gAlc ch kk) *
        (1 + s186gDel ch a ξ n / s186gE ch q kk ^ 2) ^ n * Cb * SD := by positivity
    refine (s187d_div_transfer hX (by positivity) (by positivity) ?_).trans
      ((mul_le_mul_of_nonneg_left hS hΓ0.le).trans hΓe)
    have := mul_le_mul_of_nonneg_right hNq
      (show 0 ≤ s186gE ch q kk ^ (2 * ∑ t ∈ s186gCh ch, kk t.castSucc) * ι ^ 2 by positivity)
    calc N0 * s186gE ch q kk ^ (2 * ∑ t ∈ s186gCh ch, kk t.castSucc) * ι ^ 2
        = N0 * (s186gE ch q kk ^ (2 * ∑ t ∈ s186gCh ch, kk t.castSucc) * ι ^ 2) := by ring
      _ ≤ Γ * (N1 * q ^ En) *
          (s186gE ch q kk ^ (2 * ∑ t ∈ s186gCh ch, kk t.castSucc) * ι ^ 2) := this
      _ = Γ * (N1 * q ^ En * s186gE ch q kk ^ (2 * ∑ t ∈ s186gCh ch, kk t.castSucc) *
          ι ^ 2) := by ring
  have e3 : 3 * Real.exp (-(φ₀ / 8 * L)) = Real.exp (-(φ₀ / 8 * L)) +
      Real.exp (-(φ₀ / 8 * L)) + Real.exp (-(φ₀ / 8 * L)) := by ring
  rw [e3]
  linarith

end Modal.GenSM
