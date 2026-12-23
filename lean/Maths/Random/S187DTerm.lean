import Maths.Random.S187DMoment
import Maths.Random.S187CFirst

/-!
# S187D, part 8: the terms of the ratio with the tiny cluster

* `s187d_close_bd`: `s186g_close_bd` with the total size `T'` in the close sum a parameter
  (`T' ≤ K L`; used with `T' = T + j`);
* `s187d_div_transfer`: a term with a denominator at least `Γ⁻¹` times the old one is at most
  `Γ` times the old term;
* `s187d_N_ge`: `N q^{|E|} ≥ 2^{-2j²} N_old` and `N P₀⁺ ≥ 2^{-2j²} N_old P₀` (the count of the
  tiny cluster, `s187c_card_cfg_ge` and `s187c_X_ge`).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {ξ : ℝ} {n : ℕ}

/-- **Close pairs.** -/
theorem s187d_close_bd (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc) ^ 2 ≤ 1)
    {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (heks : 1 / 2 ≤ s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ s186gk ch a ξ n ch.sc.s.castSucc)
    {i₁ : ℕ} (hr : 2 * s186gKK m a ξ * s059L n ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 1 / 4) {φ₀ : ℝ}
    (hC3 : φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    (hB : Real.log (256 * s186gKK m a ξ ^ 2) + 3 * Real.log (s059L n) + s186gErr ch a ξ n ≤
      3 / 4 * φ₀ * s059L n) {T' : ℕ} (hT' : (T' : ℝ) ≤ s186gKK m a ξ * s059L n) :
    ((s186gk ch a ξ n ch.c.castSucc + s186gk ch a ξ n (s186gRi ch)).choose
        (s186gk ch a ξ n ch.c.castSucc) : ℝ) *
        (1 - 1 / 2) ^ (s186gk ch a ξ n ch.sc.s.castSucc * s186gk ch a ξ n ch.sc.s.castSucc) *
        s186gSigC n (s186gk ch a ξ n ch.sc.s.castSucc) T' i₁ /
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
  have hTK : (T' : ℝ) ≤ KK * L := hT'
  have hsig := s186g_SigC_le (n := n) (k := ks) (T := T') (i₁ := i₁) hL1 hKK0.le hUs hks hTK hr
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
  have hnum0 : 0 ≤ Cb * (1 - 1 / 2 : ℝ) ^ (ks * ks) * s186gSigC n ks T' i₁ := by
    unfold s186gSigC
    have := Finset.sum_nonneg fun i (_ : i ∈ Ioo i₁ ks) =>
      (by positivity : (0 : ℝ) ≤ 2 ^ (i * i) * ((ks.choose i : ℝ) *
        (((n : ℝ) + T' * 2 ^ ks) ^ (ks - i) / (ks - i).factorial)))
    positivity
  have hnexp := s186g_n_exp hn1
  calc Cb * (1 - 1 / 2 : ℝ) ^ (ks * ks) * s186gSigC n ks T' i₁ /
        (EL * ι * ι * s186gE ch (1 - 1 / 2) k ^ ks)
      ≤ Cb * (1 - 1 / 2 : ℝ) ^ (ks * ks) * s186gSigC n ks T' i₁ /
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

/-- A term whose denominator is at least `Γ⁻¹` times the old one. -/
lemma s187d_div_transfer {X D D' Γ : ℝ} (hX : 0 ≤ X) (hD : 0 < D) (hD' : 0 < D')
    (hΓ : D ≤ Γ * D') : X / D' ≤ Γ * (X / D) := by
  calc X / D' = X / D * (D / D') := by field_simp
    _ ≤ X / D * Γ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD').2 hΓ) (div_nonneg hX hD.le)
    _ = Γ * (X / D) := mul_comm _ _

/-- **The count with the tiny cluster**: `2^{-2j²} N_old ≤ N q^{|E|}`. -/
lemma s187d_N_ge (Y : Fin m) (lp : Bool) (kk : Fin (m + 1) → ℕ) {j : ℕ}
    (hN : (n : ℝ) / 2 ≤ ((n - ∑ c, kk c : ℕ) : ℝ)) (hj : 4 * (j : ℝ) ≤ n)
    (hY : 1 / 2 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ kk Y.castSucc) (h8 : 8 * j ≤ 2 ^ j) (hj1 : 1 ≤ j) :
    (1 / 2 : ℝ) ^ (2 * (j * j)) * (s062Cfg n kk).card ≤
      (s062Cfg n (s187cS j kk)).card * (1 - 1 / 2 : ℝ) ^ s187dEn Y lp (s187cS j kk) := by
  have hX := s187c_X_ge (N := n - ∑ c, kk c) (kY := kk Y.castSucc) hN hj hY h8 hj1
  have hc := s187c_card_cfg_ge (n := n) j kk
  have hEn : (1 / 2 : ℝ) ^ (j * kk Y.castSucc + j * j) ≤
      (1 - 1 / 2 : ℝ) ^ s187dEn Y lp (s187cS j kk) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    unfold s187dEn
    simp only [s187cS_last, s187cS_cs]
    split_ifs <;> omega
  have hN0 : (0 : ℝ) ≤ (s062Cfg n kk).card := Nat.cast_nonneg _
  calc (1 / 2 : ℝ) ^ (2 * (j * j)) * (s062Cfg n kk).card
      ≤ (((n - ∑ c, kk c).choose j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j * kk Y.castSucc + j * j) *
          (s062Cfg n kk).card := mul_le_mul_of_nonneg_right hX hN0
    _ = ((s062Cfg n kk).card * (((n - ∑ c, kk c).choose j : ℕ) : ℝ)) *
          (1 / 2 : ℝ) ^ (j * kk Y.castSucc + j * j) := by ring
    _ ≤ (s062Cfg n (s187cS j kk)).card * (1 - 1 / 2 : ℝ) ^ s187dEn Y lp (s187cS j kk) :=
        mul_le_mul hc hEn (by positivity) (Nat.cast_nonneg _)

end Modal.GenSM
