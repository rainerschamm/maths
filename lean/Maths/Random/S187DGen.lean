import Maths.Random.S187DMain

/-!
# S187D, part 11: Theorem 186 with a tiny cluster, for any target frame

`s187d_S186_gen`: let `ch` be a scheme with one choice (Theorem 186) of a frame `RF`
(conditions (C1)–(C3) with a margin `φ₀ > 0`, overlap constant `τ < 1`), and let `Y` be a point
that is not in the chosen part, has no `Z`-child, and satisfies `n 2^{-k_Y} ≥ 1/2` for large
`n`. Add a cluster `P_t` of `j = 2⌊log₂⌊log₂ n⌋⌋ + 2` points with requirements: every point of
`P_t` misses `X_Y` (and `P_t` itself when `lp = false`), every point of `U` sees a point of
`P_t`, and the requirement of `Y` is waived at `P_t` (`s187dSpec`). If a good configuration and
an event `Ev` with `Pr(¬Ev) → 0` give a partition onto `RG`, then `RG` is present at `p = 1/2`.

This is the source mechanism of Theorem 187 (book Theorem 6.60, `S187C`) added to the second
moment of Theorem 186 (book Theorem 6.59). Not reviewed by a person.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {ξ : ℝ}

/-- `ι⁺ → 1`. -/
lemma s187d_iota_tendsto (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) :
    Tendsto (fun n => s187dIota ch a ξ n (s187bJ n)) atTop (𝓝 1) := by
  set R : ℝ := ((m + m : ℕ) : ℝ)
  set K := s186gKK m a ξ
  set Kt := s186gKt m a ξ
  obtain ⟨hKKt, hKW⟩ := s186g_KK_ge (m := m) (a := a) hξ
  have hK0 : 0 < K := by
    have : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    linarith
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (R * K ^ 2)
  have t2 : Tendsto (fun n => K / s059L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop s059_tendsto_L
  have hz := t1.add t2
  rw [add_zero] at hz
  have hlo : Tendsto (fun n : ℕ => 1 - (R * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) +
      K / s059L n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [s186g_facts (a := a) hc hξ hξ2, s187b_J_facts] with n F hJ
    obtain ⟨hj1, hjj, hjL2⟩ := hJ
    set L := s059L n
    set j := s187bJ n
    set T := ∑ i, s186gk ch a ξ n i
    set ε := s186gEps m a ξ n
    set y : ℝ := (1 - 1 / 2 : ℝ) ^ j with hy
    have hn1 : 1 ≤ n := F.F.n1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hL1 : 1 ≤ L := by linarith [F.F.L2]
    have hT : (T : ℝ) ≤ Kt * L := s186g_T_le F hξ
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjL : (j : ℝ) ≤ L := by
      have := mul_le_mul_of_nonneg_left hj1' (Nat.cast_nonneg (α := ℝ) j)
      linarith only [this, hjj, hL1]
    have hTj : ((T + j : ℕ) : ℝ) ≤ K * L := by
      push_cast
      have : (Kt + 1) * L ≤ K * L :=
        mul_le_mul_of_nonneg_right (by linarith only [hKKt]) (by linarith only [hL1])
      linarith only [hT, hjL, this]
    have hTj0 : (0 : ℝ) ≤ ((T + j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hy0 : 0 ≤ y := by positivity
    have hyL : y * L ^ 2 ≤ 1 := by
      rw [hy, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; exact hjL2
    have hε : ε = K * L * (2 : ℝ) ^ (-(1 * L)) := by
      simp only [ε, s186gEps]; rw [one_mul, ← s062_inv_n hn1, div_eq_mul_inv]
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have h1 : ((T + j : ℕ) : ℝ) * (R * ε) ≤ R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by
      have := mul_le_mul_of_nonneg_right hTj (show 0 ≤ R * ε by positivity)
      rw [hε] at this ⊢
      have e : K * L * (R * (K * L * (2 : ℝ) ^ (-(1 * L)))) =
          R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by ring
      linarith only [this, e]
    have h2 : ((T + j : ℕ) : ℝ) * y ≤ K / L := by
      rw [le_div_iff₀ (by linarith only [hL1])]
      have := mul_le_mul_of_nonneg_right hTj hy0
      have e : K * L * y * L = K * (y * L ^ 2) := by ring
      have h3 : K * (y * L ^ 2) ≤ K * 1 := mul_le_mul_of_nonneg_left hyL hK0.le
      have h4 := mul_le_mul_of_nonneg_right this (show 0 ≤ L by linarith only [hL1])
      linarith only [h4, e, h3]
    show 1 - _ ≤ 1 - ((T + j : ℕ) : ℝ) * (R * ε + y)
    have e : ((T + j : ℕ) : ℝ) * (R * ε + y) = ((T + j : ℕ) : ℝ) * (R * ε) +
        ((T + j : ℕ) : ℝ) * y := by ring
    rw [e]
    linarith only [h1, h2]
  · filter_upwards with n
    show 1 - _ ≤ (1 : ℝ)
    have : (0 : ℝ) ≤ ((∑ i, s186gk ch a ξ n i + s187bJ n : ℕ) : ℝ) *
        (((m + m : ℕ) : ℝ) * s186gEps m a ξ n + (1 - 1 / 2 : ℝ) ^ s187bJ n) := by
      have : 0 ≤ s186gEps m a ξ n := by
        unfold s186gEps; have := s184_L_nonneg n; positivity
      positivity
    linarith

/-- **Theorem 186 with a tiny cluster, for any target frame.** -/
theorem s187d_S186_gen (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ) {ξ : ℝ}
    (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) (Y : Fin m) (lp : Bool) (hYn : ¬ ch.InSub Y)
    (hYZ : ¬ ch.sc.HasZ Y)
    (hYk : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s186gk ch a ξ n Y.castSucc)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ)
    {β : Type*} (RG : β → β → Prop) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s187cS (s187bJ n) (s186gk ch a ξ n)),
      s187dG RF ch Y lp ω x → Ev n x →
        Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG) :
    Modal.Present (1 / 2) RG := by
  classical
  have hG := s187d_ratio_G (lp := lp) hsc hc hξ hYn hYZ hYk hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ
  refine gsm_present_of_ratio RG (by norm_num) (by norm_num)
    (fun n => s187dW RF ch Y lp (s187cS (s187bJ n) (s186gk ch a ξ n)) (n := n)) Ev ?_
    (hG.mono fun n h => h.1)
    (fun n => s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s187dIota ch a ξ n (s187bJ n))
      (s059L n) + 3 * Real.exp (-(φ₀ / 8 * s059L n)))
    (hG.mono fun n h => h.2) ?_ hEv
  · filter_upwards [hmap] with n hm x hx hev
    unfold s187dW at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    exact hm x ω hω hg hev
  · have hι := s187d_iota_tendsto (ch := ch) (a := a) hc hξ hξ2
    have h := (s186g_GF_tendsto (m + m) (c := (1 + τ) / 2) (K := s186gKK m a ξ)
      (by linarith) _ hι).add ((Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (s059_tendsto_L.const_mul_atTop (by positivity : (0 : ℝ) < φ₀ / 8))))).const_mul 3)
    simpa using h

end Modal.GenSM
