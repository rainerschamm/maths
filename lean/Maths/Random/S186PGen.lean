import Maths.Random.S186PRat
import Maths.Random.S186BGen

/-!
# S186P, part 10: Theorem 186 with leaf groups in all regimes

Monograph chapter 6 (`\stno{186}`, Theorem 6.56), statement file
`186-determined-schemes-with-one-choice.md`.

As `S186BGen`, but with the sizes of `S185P` (`s185pk`: `⌈r (L + log₂ L)⌉` points for a group
whose source has `β_Y L < r (L + log₂ L)`, `⌊β_Y L⌋` otherwise) in place of Theorem 184's, so the
restriction `r < 2^{a_Y}` is gone: the group term of the exponents is the book's
`ℓ_r(β_Y) = r (1 + ln(β_Y / r)) - β_Y` for `β_Y < r` (`s186qPhiD`, `s186qPhiS`), and the
overlap bound of a group is `max(r, 2^{a_Y + 1})` (`s186qκ`). The configurations, the event with
parts (`s186bG`), `W' ≤ W`, Harris and the partition are those of `S186BGen`; the parts are
large (`η → 0`) by `s185p_eta_tendsto`; the second moment is the copy of `S186g`'s in
`S186PEv` to `S186PMain` with the new sizes (`s186q_ratio_G`).

`S186Pgen`: the theorem; `s186p_present_of_data`: the same with closed rational data.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}

omit [DecidableRel RF] in
/-- `η` of the configurations of Theorem 186 is `η` of the sizes of `S185P` (the groups are not
the remainder). -/
lemma s186q_eta_eq (hsc : S186gIs RF ch) (r : Fin m → ℕ) (a : Fin m → ℝ) (ξ : ℝ) (n : ℕ)
    (hr : ∀ g, 2 ≤ r g → ch.u ≠ some g) :
    s185η (1 - 1 / 2) r (fun g => s186qk ch a r ξ n g.castSucc) n =
      s185η (1 - 1 / 2) r (s185pk ch.sc a r n) n := by
  unfold s185η
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with h
  · dsimp only; rw [s186q_k_t hsc (hr g h)]
  · rfl

/-- **Theorem 186 with leaf groups in all regimes** (every group a leaf, not the remainder; no
large points), at `p = 1/2`. -/
theorem S186Pgen {m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ)
    (hr : ∀ g, 2 ≤ r g → ¬ ch.sc.Crit g ∧ ch.u ≠ some g)
    {ξ : ℝ} (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186qPhiD ch r ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186qPhiS ch r (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186qPhiD ch r ξ (fun t => s184β a t n) +
      s186qPhiS ch r (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186qκ ch a r ξ) τ) :
    Modal.Present (1 / 2) RF' := by
  classical
  set T : ℕ → ℕ := fun n => ∑ i, s186qk ch a r ξ n i with hTdef
  set η : ℕ → ℝ := fun n => s185η (1 - 1 / 2) r (s185pk ch.sc a r n) n with hηdef
  have hr' : ∀ g, 2 ≤ r g → ¬ ch.sc.Crit g := fun g hg => (hr g hg).1
  have hηlim : Tendsto η atTop (𝓝 0) := s185p_eta_tendsto ch.sc a r hr1 hr'
  have hηe : ∀ n, s185η (1 - 1 / 2) r (fun g => s186qk ch a r ξ n g.castSucc) n = η n :=
    fun n => s186q_eta_eq hsc r a ξ n fun g hg => (hr g hg).2
  set GF : ℕ → ℝ := fun n =>
    s186gGF (m + m) ((1 + τ) / 2) (s186qKK m a r ξ) (s186qIota ch a r ξ n) (s059L n) +
      3 * Real.exp (-(φ₀ / 4 * s059L n)) with hGFdef
  have hGF1 : Tendsto GF atTop (𝓝 1) := by
    have hι := s186q_iota_tendsto (ch := ch) (a := a) hξ (s186q_facts (a := a) hr1 hc hξ hξ2)
    have h := (s186g_GF_tendsto (m + m) (c := (1 + τ) / 2) (K := s186qKK m a r ξ)
      (by linarith) _ hι).add ((Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (s059_tendsto_L.const_mul_atTop (by positivity : (0 : ℝ) < φ₀ / 4))))).const_mul 3)
    simpa using h
  -- `E[W] > 0` (the proof of `S186g`)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ex (1 / 2) (s186gW RF ch (s186qk ch a r ξ n) (n := n)) := by
    filter_upwards [s186q_ev_basic (ch := ch) (a := a) hr1 hc hξ hξ2] with n ⟨F, hT2, _, hε1,
        hRε, hRTε⟩
    unfold s186gW; rw [gsm_ex_W]
    have he0 := s186q_e0_ge hsc F hξ hε1
    have he0pos : 0 < s186gE ch (1 - 1 / 2) (s186qk ch a r ξ n) := by linarith
    have hn1 : 1 ≤ n := F.F.n1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hcard := s062_card_cfg_ge (s186qk ch a r ξ n) hn1
    have hsum : ∑ i, (s186qk ch a r ξ n i : ℝ) = ((∑ i, s186qk ch a r ξ n i : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hsum] at hcard
    have hfr : 0 < 1 - ((∑ i, s186qk ch a r ξ n i : ℕ) : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one hn0]; exact hT2
    have hN : (0 : ℝ) < (s062Cfg n (s186qk ch a r ξ n)).card :=
      lt_of_lt_of_le (mul_pos (Finset.prod_pos fun i _ => by
        have : 0 < n.choose (s186qk ch a r ξ n i) := Nat.choose_pos (by
          have : ((s186qk ch a r ξ n i : ℕ) : ℝ) ≤ ((∑ j, s186qk ch a r ξ n j : ℕ) : ℝ) := by
            exact_mod_cast Finset.single_le_sum (f := s186qk ch a r ξ n)
              (fun _ _ => Nat.zero_le _) (mem_univ i)
          have : ((∑ j, s186qk ch a r ξ n j : ℕ) : ℝ) ≤ n := by
            nlinarith [sq_nonneg (((∑ j, s186qk ch a r ξ n j : ℕ) : ℝ) - 1)]
          exact_mod_cast (show ((s186qk ch a r ξ n i : ℕ) : ℝ) ≤ n by linarith))
        exact_mod_cast this) hfr) hcard
    have hpos : 0 < ((s062Cfg n (s186qk ch a r ξ n)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186qk ch a r ξ n) *
          s186gE ch (1 - 1 / 2) (s186qk ch a r ξ n) ^ (n - ∑ i, s186qk ch a r ξ n i) *
          (1 - (m + m : ℕ) * (∑ i, s186qk ch a r ξ n i : ℕ) * s186qEps m a r ξ n)) := by
      have : 0 < 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186qk ch a r ξ n i : ℕ) : ℝ) *
          s186qEps m a r ξ n := by linarith
      positivity
    refine lt_of_lt_of_le hpos ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [one_mul]
    exact s186g_pr_ge hω (le_trans (by positivity) (s186q_hε hsc F hξ ch.sc.s))
      (s186q_hε hsc F hξ)
  have hηh : ∀ᶠ n in atTop, η n ≤ 1 / 2 := hηlim.eventually (ge_mem_nhds (by norm_num))
  refine gsm_present_of_ratio RF' (by norm_num) (by norm_num)
    (fun n => s186bW RF ch r (s186qk ch a r ξ n) (n := n)) (fun n x => Deg (T n) x) ?_ ?_
    (fun n => GF n / (1 - η n) ^ 2) ?_ ?_ ?_
  · -- the partition
    filter_upwards [s186q_ev_basic (ch := ch) (a := a) hr1 hc hξ hξ2,
      s185p_r_le_k ch.sc a r hr1 hr'] with n ⟨F, _, hTn, _⟩ hrk x hx hdg
    unfold s186bW at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    have hU : (s062U ω).card = T n := s062_card_U hω
    have hTlt : T n < n := by exact_mod_cast hTn
    refine s186b_mapsOnto hsc π idx r hbl hidx hinj hsurj hr1 hω hg (fun g => ?_) ?_ ?_
    · by_cases h2 : 2 ≤ r g
      · rw [s186q_k_t hsc (hr g h2).2]; exact hrk g
      · have : r g = 1 := by have := hr1 g; omega
        rw [this]
        by_cases hut : ch.u = some g
        · rw [s186q_k_cs]; simp only [hut, ↓reduceIte]; have := F.kcb; omega
        · rw [s186q_k_t hsc hut]; exact F.F.k1 g
    · by_contra h
      push Not at h
      have : (univ : Finset (Fin n)) ⊆ s062U ω := fun v _ => h v
      have := card_le_card this
      rw [card_univ, Fintype.card_fin, hU] at this
      omega
    · exact s059_out_of_deg hTlt.le hdg _ hU.le
  · -- `E[W'] > 0`
    filter_upwards [hpos, hηh] with n hp hη
    have h := s186b_ex_ge (RF := RF) (ch := ch) r (s186qk ch a r ξ n) (n := n)
    rw [hηe] at h
    have : 0 < (1 - η n) * ex (1 / 2) (s186gW RF ch (s186qk ch a r ξ n) (n := n)) :=
      mul_pos (by linarith) hp
    exact lt_of_lt_of_le this h
  · -- the ratio
    filter_upwards [hpos, hηh, s186q_ratio_G hr1 hsc hc hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ]
      with n hp hη hrat
    have h := s186b_ex_ge (RF := RF) (ch := ch) r (s186qk ch a r ξ n) (n := n)
    rw [hηe] at h
    refine s186b_ratio_aux hp (by linarith) h (s186b_ex_sq_le r _) ?_ hrat
    unfold ex
    exact Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  · -- the limit
    have h1 : Tendsto (fun n => (1 - η n) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim).pow 2
    have h2 := hGF1.div h1 one_ne_zero
    rw [div_one] at h2
    exact h2
  · have hdeg := s184_deg_tendsto (s186qKt m a r ξ) (s186q_Kt_pos hξ) T (by
      filter_upwards [s186q_facts (a := a) hr1 hc hξ hξ2] with n F
      exact s186q_T_le F hξ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => pr_not_deg_le (by norm_num) (by norm_num) _)

/-! ## From the data to presence -/

/-- **Theorem 186 with leaf groups in all regimes, from closed data**: as
`s186b_present_of_data` without the restriction `r < 2^{a_Y}`, with the group terms `ℓ_r` in
the rational lower bounds (`s186qLowD`, `s186qLowS`, with `ln r ≤ (p/q) ln 2` from the data
`lq`) and `r ≤ κN/κD` for a group in the overlap bounds. -/
theorem s186p_present_of_data {m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (d : ℕ) (hd : 0 < d)
    (A : Fin m → ℤ)
    (hr : ∀ g, 2 ≤ r g → ¬ ch.sc.Crit g ∧ ch.u ≠ some g) (lq : ℕ → ℕ × ℕ)
    (hlq : s185pLq r lq) (u : ℕ → ℚ) (hu : s184rTab d u) (ξ : ℚ) (hξ : 1 < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) (k₁ k₂ : ℤ) (N : ℕ) (hx1 : |1 - ξ / 2 ^ k₁| ≤ 1 / 2)
    (hx2 : |1 - (ξ - 1) / 2 ^ k₂| ≤ 1 / 2) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hD : ∀ J : Fin d, φ₀ ≤ s186qLowD ch r lq d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) ∧
      φ₀ ≤ s186qLowD ch r lq d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N))
    (hS : ∀ J : Fin d, φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186qLowS ch r lq d u (s184rE d A J) ∧
      φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186qLowS ch r lq d u (fun t => s184rE d A J t + 1))
    (h3 : ∀ J : Fin d, φ₀ ≤ s184rLo + s186qLowD ch r lq d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
        s186qLowS ch r lq d u (s184rE d A J) ∧
      φ₀ ≤ s184rLo + s186qLowD ch r lq d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
        s186qLowS ch r lq d u (fun t => s184rE d A J t + 1))
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (hκD : 0 < κD) (hκ : ∀ i, s186qκOK ch r d u A ξ κN κD i)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F (s186gRF RF ch), ∀ ab' ∈ s184F (s186gRF RF ch),
      ¬ ((ab.1 = ch.sc.s.castSucc ∧ ab'.1 = ch.sc.s.castSucc) ∨
        (ab.2 = ch.sc.s.castSucc ∧ ab'.2 = ch.sc.s.castSucc)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RF' := by
  have hξr : (1 : ℝ) < ξ := by exact_mod_cast hξ
  have hξ0 : (0 : ℚ) ≤ ξ := by linarith
  have hln1 := s186g_ln_bounds ξ k₁ N (by linarith) hx1
  have hln2 := s186g_ln_bounds (ξ - 1) k₂ N (by linarith) hx2
  push_cast at hln2
  have hYc : ch.sc.Crit ch.Y := Or.inr ⟨ch.c, hsc.c_ne, rfl⟩
  -- the three exponents
  have hH := s186g_H_ge hξr hln1.1 hln2.2
  have hC1 := s186g_ev_chord ch.sc d hd A (s186qPhiD ch r ξ)
    (fun β β' h => s186q_PhiD_congr hYc h)
    (fun c μ hc hμ0 hμ1 => s186q_chordD ch hr1 (by positivity) c (by positivity) hc hμ0 hμ1)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨le_trans (by exact_mod_cast (hD J).1)
      (s186q_lowD_le ch hr1 hlq hd hu _ hξ0 hln1.2), le_trans (by exact_mod_cast (hD J).2)
      (s186q_lowD_le ch hr1 hlq hd hu _ hξ0 hln1.2)⟩
  have hC2 := s186g_ev_chord ch.sc d hd A (fun β => s186gH ξ + s186qPhiS ch r β)
    (fun β β' h => by beta_reduce; rw [s186q_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have := s186q_chordS ch hr1 c (by positivity) hc hμ0 hμ1; nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have := s186q_lowS_le ch hr1 hlq hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186qLowS ch r lq d u (s184rE d A J) := by exact_mod_cast (hS J).1
      push_cast at h' this
      linarith, by
      have := s186q_lowS_le ch hr1 hlq hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186qLowS ch r lq d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (hS J).2
      rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at h'
      linarith⟩
  have hl2 : ((s184rLo : ℚ) : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; unfold s184rLo; push_cast; linarith
  have hC3 := s186g_ev_chord ch.sc d hd A
    (fun β => Real.log 2 + s186qPhiD ch r ξ β + s186qPhiS ch r β)
    (fun β β' h => by beta_reduce; rw [s186q_PhiD_congr hYc h, s186q_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have h1 := s186q_chordD ch hr1 (ξ := ξ) (by positivity) c (by positivity) hc hμ0 hμ1
      have h2 := s186q_chordS ch hr1 c (by positivity) hc hμ0 hμ1
      nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have a1 := s186q_lowD_le ch hr1 hlq hd hu (s184rE d A J) hξ0 hln1.2
      have a2 := s186q_lowS_le ch hr1 hlq hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186qLowD ch r lq d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
          s186qLowS ch r lq d u (s184rE d A J) := by exact_mod_cast (h3 J).1
      push_cast at h' a1 a2
      linarith, by
      have a1 := s186q_lowD_le ch hr1 hlq hd hu (fun t => s184rE d A J t + 1) hξ0 hln1.2
      have a2 := s186q_lowS_le ch hr1 hlq hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186qLowD ch r lq d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
          s186qLowS ch r lq d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (h3 J).2
      linarith⟩
  -- the overlap constant
  have hcert := s184_overlap_certN (s186gRF RF ch) ch.sc.s.castSucc κN κD hκD τN τD hτD
    (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S186Pgen RF' RF π idx r hbl hidx hinj hsurj hr1 ch hsc hc (fun t => (A t : ℝ) / d) hr
    (ξ := (ξ : ℝ)) hξr
    (fun h => by exact_mod_cast hξ2 h) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) hC1 hC2 hC3
    (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun i => s186q_κ_le ch r hd hu A ξ κN κD hκ i)
  rw [div_lt_one hτD']; exact_mod_cast hτ1

end Modal.GenSM
