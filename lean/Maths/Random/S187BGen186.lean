import Maths.Random.S186Rat

/-!
# S187B, part 5: Theorem 186 with any target frame

`s187b_S186_gen` is the proof of `S186g` (Maths/Random/S186Main.lean) with its last step
replaced, as `s187b_S184_gen` does for Theorem 184: a good configuration of the scheme with one
choice of a frame `RF` and any event `Ev` with `Pr(¬Ev) → 0` are assumed to give a partition
onto a frame `RG`. The second moment is unchanged (copied verbatim). `s187b_present_of_data186`
is `s186g_present_of_data` (closed decidable data) with the same change.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}

/-- **Theorem 186 with any target frame.** -/
theorem s187b_S186_gen (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ) {ξ : ℝ}
    (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ)
    {β : Type*} (RG : β → β → Prop) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s186gk ch a ξ n), s186gG RF ch ω x →
      Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG) :
    Modal.Present (1 / 2) RG := by
  classical
  refine gsm_present_of_ratio RG (by norm_num) (by norm_num)
    (fun n => s186gW RF ch (s186gk ch a ξ n) (n := n)) Ev ?_ ?_
    (fun n => s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s186gIota ch a ξ n) (s059L n) +
      3 * Real.exp (-(φ₀ / 4 * s059L n)))
    (s186g_ratio_G hsc hc hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ) ?_ hEv
  · filter_upwards [hmap] with n hm x hx hev
    unfold s186gW at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    exact hm x ω hω hg hev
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

/-- **`s186g_present_of_data` with any target frame.** -/
theorem s187b_present_of_data186 (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (d : ℕ) (hd : 0 < d)
    (A : Fin m → ℤ) (u : ℕ → ℚ) (hu : s184rTab d u) (ξ : ℚ) (hξ : 1 < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) (k₁ k₂ : ℤ) (N : ℕ) (hx1 : |1 - ξ / 2 ^ k₁| ≤ 1 / 2)
    (hx2 : |1 - (ξ - 1) / 2 ^ k₂| ≤ 1 / 2) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hD : ∀ J : Fin d, φ₀ ≤ s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) ∧
      φ₀ ≤ s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N))
    (hS : ∀ J : Fin d, φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (h3 : ∀ J : Fin d, φ₀ ≤ s184rLo + s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ s184rLo + s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (hκD : 0 < κD) (hκ : ∀ i, s186gκOK ch d u A ξ κN κD i)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F (s186gRF RF ch), ∀ ab' ∈ s184F (s186gRF RF ch),
      ¬ ((ab.1 = ch.sc.s.castSucc ∧ ab'.1 = ch.sc.s.castSucc) ∨
        (ab.2 = ch.sc.s.castSucc ∧ ab'.2 = ch.sc.s.castSucc)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD)
    {β : Type*} (RG : β → β → Prop) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s186gk ch (fun t => (A t : ℝ) / d) ξ n),
      s186gG RF ch ω x → Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG) :
    Modal.Present (1 / 2) RG := by
  have hξr : (1 : ℝ) < ξ := by exact_mod_cast hξ
  have hξ0 : (0 : ℚ) ≤ ξ := by linarith
  have hln1 := s186g_ln_bounds ξ k₁ N (by linarith) hx1
  have hln2 := s186g_ln_bounds (ξ - 1) k₂ N (by linarith) hx2
  push_cast at hln2
  have hYc : ch.sc.Crit ch.Y := Or.inr ⟨ch.c, hsc.c_ne, rfl⟩
  -- the three exponents
  have hH := s186g_H_ge hξr hln1.1 hln2.2
  have hC1 := s186g_ev_chord ch.sc d hd A (s186gPhiD ch ξ)
    (fun β β' h => s186g_PhiD_congr hYc h)
    (fun c μ hc hμ0 hμ1 => s186g_chordD ch (by positivity) c (by positivity) hc hμ0 hμ1)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨le_trans (by exact_mod_cast (hD J).1)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2), le_trans (by exact_mod_cast (hD J).2)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2)⟩
  have hC2 := s186g_ev_chord ch.sc d hd A (fun β => s186gH ξ + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have := s186g_chordS ch c (by positivity) hc hμ0 hμ1; nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (hS J).1
      push_cast at h' this
      linarith, by
      have := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (hS J).2
      rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at h'
      linarith⟩
  have hl2 : ((s184rLo : ℚ) : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; unfold s184rLo; push_cast; linarith
  have hC3 := s186g_ev_chord ch.sc d hd A
    (fun β => Real.log 2 + s186gPhiD ch ξ β + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiD_congr hYc h, s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have h1 := s186g_chordD ch (ξ := ξ) (by positivity) c (by positivity) hc hμ0 hμ1
      have h2 := s186g_chordS ch c (by positivity) hc hμ0 hμ1
      nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have a1 := s186g_lowD_le ch hd hu (s184rE d A J) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (h3 J).1
      push_cast at h' a1 a2
      linarith, by
      have a1 := s186g_lowD_le ch hd hu (fun t => s184rE d A J t + 1) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (h3 J).2
      linarith⟩
  -- the overlap constant
  have hcert := s184_overlap_certN (s186gRF RF ch) ch.sc.s.castSucc κN κD hκD τN τD hτD
    (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s187b_S186_gen RF ch hsc hc (fun t => (A t : ℝ) / d) (ξ := (ξ : ℝ)) hξr
    (fun h => by exact_mod_cast hξ2 h) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) hC1 hC2 hC3
    (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun i => s186g_κ_le ch hd hu A ξ κN κD hκ i) RG Ev hEv hmap
  rw [div_lt_one hτD']; exact_mod_cast hτ1

end Modal.GenSM
