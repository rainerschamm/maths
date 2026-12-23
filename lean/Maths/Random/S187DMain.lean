import Maths.Random.S187DFix
import Maths.Random.S187CGen

/-!
# S187D, part 10: Theorem 186 with the tiny cluster, for large `n`

`s187d_ratio_G`: the proof of `s186g_ratio_G` with the facts about `j = |P_t|` added
(`ε₁ = (1 - τ)/16` in place of `(1 - τ)/8`, so that `2i₁ + τM + 2j ≤ cL`), ending in
`s187d_ratio_fixed`. `s187d_iota_tendsto`: `ι⁺ → 1`. `s187d_S186_gen`: Theorem 186 with the
tiny cluster `P_t` of a source `Y` (not in the chosen part, without a `Z`-child, with
`n 2^{-k_Y} ≥ 1/2`) for any target frame, as `s187b_S186_gen`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {ξ : ℝ} {Y : Fin m} {lp : Bool}

set_option maxHeartbeats 1600000 in
/-- **The second moment for large `n`, with the tiny cluster.** -/
theorem s187d_ratio_G (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ)
    (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    (hYk : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s186gk ch a ξ n Y.castSucc)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    ∀ᶠ n : ℕ in atTop,
      0 < ex (1 / 2) (s187dW RF ch Y lp (s187cS (s187bJ n) (s186gk ch a ξ n)) (n := n)) ∧
      ex (1 / 2) (fun x => s187dW RF ch Y lp (s187cS (s187bJ n) (s186gk ch a ξ n)) (n := n) x ^ 2) /
          ex (1 / 2) (s187dW RF ch Y lp (s187cS (s187bJ n) (s186gk ch a ξ n)) (n := n)) ^ 2 ≤
        s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s187dIota ch a ξ n (s187bJ n)) (s059L n) +
          3 * Real.exp (-(φ₀ / 8 * s059L n)) := by
  classical
  set c : ℝ := (1 + τ) / 2 with hcdef
  set ε₁ : ℝ := (1 - τ) / 16 with hε₁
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
  have eL2 := s059_tendsto_L.eventually_ge_atTop (16 * Kt + 16)
  have ebig2 := s062_ev_small 2 (b := 1) one_pos (4 * K ^ 2 + 4) (c := 1) one_pos
  have ejj := s187c_jj_le (δ := (1 - τ) / 16) (by linarith)
  have ejs := s187c_J_small (δ := φ₀ / 8) (by positivity)
  filter_upwards [s186g_facts (a := a) hc hξ hξ2, ebig, e1, e2, e3, e4, eir, eci, elog, ebud,
    eL, hC1, hC2, hC3, eL2, ebig2, ejj, ejs, s187b_J_facts, s187c_J4, hYk]
    with n F hbig h1 h2 h3 h4 hir hci hlg hbd hLb hc1 hc2 hc3 hL16 hbig2 hjj hjs hJ hJ4 hYn'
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
  -- the size of the tiny cluster
  set j := s187bJ n with hjdef
  obtain ⟨hj1, hjjL, hjL2⟩ := hJ
  obtain ⟨hj6, -⟩ := hJ4
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjj' : (j : ℝ) ≤ (j : ℝ) * j := by
    have := mul_le_mul_of_nonneg_left hj1' (Nat.cast_nonneg (α := ℝ) j)
    linarith only [this]
  have hjL : (j : ℝ) ≤ L := by linarith only [hjj', hjjL, hL1]
  have h2j : 2 * (j : ℝ) ≤ (1 - τ) / 16 * L := by linarith only [hjj', hjj]
  have hτL : 0 ≤ (1 - τ) * L := mul_nonneg (by linarith) (by linarith)
  have hcij : 2 * (i₁ : ℝ) + τ * s186gMM a ξ n + 2 * j ≤ (1 + τ) / 2 * L := by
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
    linarith only [hi₁le, e2, hci, h2j, hτL]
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
  -- the facts about `j`
  have hbn : (4 * K ^ 2 + 4) * L ^ 2 ≤ n := by
    rw [one_mul, ← hinv] at hbig2
    have := mul_le_mul_of_nonneg_right hbig2 hn0.le
    have e : L ^ 2 * (n : ℝ)⁻¹ * n = L ^ 2 := by field_simp
    rw [mul_assoc, e] at this
    linarith
  have hL16 : 16 * Kt + 16 ≤ L := hL16
  have hTKj : ((T + j : ℕ) : ℝ) ≤ K * L := by
    push_cast
    have : (Kt + 1) * L ≤ K * L :=
      mul_le_mul_of_nonneg_right (by linarith only [hKKt]) (by linarith only [hL1])
    linarith only [hT, hjL, this]
  have hιp : 1 / 2 ≤ s187dIota ch a ξ n j := by
    set y := (1 - 1 / 2 : ℝ) ^ j with hy
    have hy0 : 0 ≤ y := by positivity
    have hyL : y * L ^ 2 ≤ 1 := by
      rw [hy, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; exact hjL2
    have hTy : (T : ℝ) * y ≤ 1 / 16 := by
      have h1 : (T : ℝ) * y ≤ Kt * L * y := mul_le_mul_of_nonneg_right hT hy0
      have h2 : Kt * (y * L ^ 2) ≤ Kt * 1 := mul_le_mul_of_nonneg_left hyL hKt0.le
      have h3 : Kt * L * y ≤ 1 / 16 := by
        by_contra hc; push Not at hc
        have : 1 / 16 * L < Kt * L * y * L := mul_lt_mul_of_pos_right hc (by linarith only [hL1])
        have e' : Kt * L * y * L = Kt * (y * L ^ 2) := by ring
        linarith only [this, h2, hL16, e']
      linarith
    have hjy : (j : ℝ) * y ≤ 1 / 16 := by
      have h1 : (j : ℝ) * y ≤ L * y := mul_le_mul_of_nonneg_right hjL hy0
      have h3 : L * y ≤ 1 / 16 := by
        by_contra hc; push Not at hc
        have : 1 / 16 * L < L * y * L := mul_lt_mul_of_pos_right hc (by linarith only [hL1])
        have e' : L * y * L = y * L ^ 2 := by ring
        linarith only [this, hyL, e', hL16, hKt0]
      linarith
    have hRjε : R * j * ε ≤ 1 / 16 := by
      have : R * j * ε * n ≤ 1 / 16 * n := by
        rw [mul_assoc, hεL]
        have h1 := hpc _ p5 q5
        have h2 : R * j * (K * L) ≤ R * L * (K * L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjL hR0) (by positivity)
        have e : R * L * (K * L) = 4 * R * K * L ^ 2 / 4 := by ring
        linarith only [h1, h2, e, hn0]
      exact le_of_mul_le_mul_right this hn0
    have e : s187dIota ch a ξ n j = 1 - ((T + j : ℕ) : ℝ) * (R * ε + y) := rfl
    rw [e, Nat.cast_add]
    have e2 : ((T : ℝ) + j) * (R * ε + y) = R * T * ε + R * j * ε + T * y + j * y := by ring
    rw [e2]
    linarith only [hRTε, hRjε, hTy, hjy]
  have hK2 : 0 ≤ K ^ 2 * L ^ 2 := by positivity
  have hjn : 4 * (j : ℝ) ≤ n := by linarith only [hjL, hLL, hbn, hK2]
  have htnj : 2 * (T + j) + k ch.sc.s.castSucc + ∑ t ∈ s186gCh ch, k t.castSucc ≤ n := by
    have h1 : ((2 * (T + j) + k ch.sc.s.castSucc + ∑ t ∈ s186gCh ch, k t.castSucc : ℕ) : ℝ) ≤
        n := by
      push_cast
      have a1 : ((k ch.sc.s.castSucc : ℕ) : ℝ) ≤ T := by exact_mod_cast hksT
      have a2 : ((∑ t ∈ s186gCh ch, k t.castSucc : ℕ) : ℝ) ≤ T := by exact_mod_cast hκT
      push_cast at a2
      linarith only [a1, a2, hTL, hjL, hLL, hbn, hK2, hn0]
    exact_mod_cast h1
  have ht2j : ((T + j : ℕ) : ℝ) ^ 2 < n := by
    have h0 : (0 : ℝ) ≤ ((T + j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((T + j : ℕ) : ℝ) ^ 2 ≤ (K * L) ^ 2 := pow_le_pow_left₀ h0 hTKj 2
    have : 0 < L ^ 2 := by positivity
    linarith only [h1, hbn, this, hK2]
  have hN2 : (n : ℝ) / 2 ≤ ((n - T : ℕ) : ℝ) := by
    have hTn : T ≤ n := by
      have : (T : ℝ) ≤ n := by linarith only [hTL, hn0]
      exact_mod_cast this
    rw [Nat.cast_sub hTn]; push_cast; linarith only [hTL, hn0]
  exact s187d_ratio_fixed (Y := Y) (lp := lp) hsc hc hξ hYn hYZ F hτ0 hτ1 hτ i₁ j hb2 hT2 hsm
    hε1 hRε h1 h2 h3 h4 hm0 hnε h4δ hm0k hkn2 hexp hr he2κ heks hkn hB1 hB2 hB3 hc1
    (by linarith only [hc1, hc2]) hc3 hιp hcij htnj ht2j hTKj hN2 hjn hYn' (s187c_8j _ hj6) hj1 hjs
end Modal.GenSM
