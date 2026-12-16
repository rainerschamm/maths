import Maths.Random.S091LeavesSum

/-!
# S106, S145: the theorems

The bound `F₁₀₆(L)` for the set `S₀` (uniform in `j ≤ M`), its limit, and Theorems 106 and 145.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section bound

/-- `c = log(20/7)`, so `q^k = e^{-ck}`. -/
noncomputable def s106c : ℝ := Real.log (20 / 7)

/-- **The bound for `S₀`** in Theorems 106 and 145, as a function of `L = log₂ n`. -/
noncomputable def s106Fb (M : ℕ) (L : ℝ) : ℝ :=
  Real.exp (-(Real.log 2 * L)) +
    2 ^ 10 * 170 * ((5 + Real.log (s091τm M L) / Real.log 2) ^ 3 * (1 / √(Real.pi * L)) ^ 3) +
    s088bmax (1 / 2) M L ^ 3 * 2 ^ 14 * (170 * Real.exp (-(s106c / 2 * L)) +
      Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
        Real.exp (2 * s106c / Real.log 2 * Real.log (s091τm M L)))

lemma s106c_facts : 1.04 < s106c ∧ 2 * s106c - Real.log 4 > 0.6 := by
  have h1 : (1.04 : ℝ) < s106c := by
    unfold s106c
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    have h : Real.exp 1.04 = Real.exp 1 * Real.exp 0.04 := by rw [← Real.exp_add]; norm_num
    have h2 : Real.exp 0.04 ≤ 1 / (1 - 0.04) := by
      rw [le_div_iff₀ (by norm_num)]
      have := Real.add_one_le_exp (-0.04 : ℝ)
      have h3 : Real.exp 0.04 * Real.exp (-0.04) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 0.04]
    rw [h]
    have : Real.exp 1 * Real.exp 0.04 ≤ 2.7182818286 * (1 / (1 - 0.04)) :=
      mul_le_mul this.le h2 (Real.exp_pos _).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) * (1 / (1 - 0.04)) < 20 / 7 by norm_num]
  refine ⟨h1, ?_⟩
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have := Real.log_two_lt_d9
  rw [h4]; linarith

lemma s106Fb_tendsto {M : ℕ} (hM : 1 ≤ M) : Tendsto (s106Fb M) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hc1, hc2⟩ := s106c_facts
  have hcτ := s091cτ_pos hM
  set cτ := s088cτ (1 / 2) M
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1)
  have hcb : 0 ≤ cb := by
    have := s088c1_nonneg (M := M) (p := 1 / 2) (by norm_num) (by norm_num); positivity
  have t1 : Tendsto (fun L : ℝ => Real.exp (-(Real.log 2 * L))) atTop (𝓝 0) := by
    simpa using s091_poly_exp 1 0 hl2
  have hlogτ : ∀ L : ℝ, 0 < L → Real.log (s091τm M L) =
      Real.log cτ + ((M : ℝ) + 3) * Real.log L := fun L hL => by
    unfold s091τm
    rw [Real.log_mul hcτ.ne' (by positivity), Real.log_pow]; push_cast; ring
  have t2 : Tendsto (fun L : ℝ => 2 ^ 10 * 170 * ((5 + Real.log (s091τm M L) / Real.log 2) ^ 3 *
      (1 / √(Real.pi * L)) ^ 3)) atTop (𝓝 0) := by
    have hsp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have h := ((s091_log_div_sqrt ((5 + Real.log cτ / Real.log 2) / √Real.pi)
      (((M : ℝ) + 3) / Real.log 2 / √Real.pi)).pow 3).const_mul (2 ^ 10 * 170)
    rw [zero_pow (by norm_num), mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [hlogτ L hL, Real.sqrt_mul Real.pi_pos.le, div_pow]
    have hsL : 0 < √L := Real.sqrt_pos.2 hL
    field_simp
    ring
  have t3 : Tendsto (fun L : ℝ => s088bmax (1 / 2) M L ^ 3 * 2 ^ 14 *
      (170 * Real.exp (-(s106c / 2 * L)))) atTop (𝓝 0) := by
    have h := s091_poly_exp (2 ^ 14 * 170 * cb ^ 3) (3 * (M + 2)) (show 0 < s106c / 2 by linarith)
    refine h.congr fun L => ?_
    simp only [s088bmax, cb]; ring
  have t4 : Tendsto (fun L : ℝ => s088bmax (1 / 2) M L ^ 3 * 2 ^ 14 *
      (Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
        Real.exp (2 * s106c / Real.log 2 * Real.log (s091τm M L)))) atTop (𝓝 0) := by
    set β := 2 * s106c / Real.log 2
    have h := s091_quasi (C := 2 ^ 14 * cb ^ 3 * Real.exp 1) (by positivity) (3 * (M + 2))
      (show 0 < (2 * s106c - Real.log 4) / 2 by linarith) (β * Real.log cτ)
      (β * ((M : ℝ) + 3)) (e := 1) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      have : 0 ≤ s088bmax (1 / 2) M L := by unfold s088bmax; positivity
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [hlogτ L hL]
      have hy : ∀ y : ℝ, Real.exp y ≤ Real.exp 1 * Real.exp (1 * y ^ 2) := fun y => by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (y - 1 / 2)])
      have := hy (β * Real.log cτ + β * ((M : ℝ) + 3) * Real.log L)
      have hb : s088bmax (1 / 2) M L ^ 3 = cb ^ 3 * L ^ (3 * (M + 2)) := by
        simp only [s088bmax, cb]; rw [mul_pow, ← pow_mul]; ring_nf
      rw [hb]
      calc cb ^ 3 * L ^ (3 * (M + 2)) * 2 ^ 14 * (Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
            Real.exp (β * (Real.log cτ + ((M : ℝ) + 3) * Real.log L)))
          = 2 ^ 14 * cb ^ 3 * L ^ (3 * (M + 2)) * Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
            Real.exp (β * Real.log cτ + β * ((M : ℝ) + 3) * Real.log L) := by ring_nf
        _ ≤ 2 ^ 14 * cb ^ 3 * L ^ (3 * (M + 2)) * Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
            (Real.exp 1 * Real.exp (1 * (β * Real.log cτ + β * ((M : ℝ) + 3) * Real.log L) ^ 2)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
  have := t1.add (t2.add (t3.add t4))
  simp only [add_zero] at this
  refine this.congr fun L => ?_
  simp only [s106Fb]
  ring

end bound

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]
variable {h1 h2 b l1 l2 : V} {Dh : Finset (Fin 3 × Fin 3)}

lemma s106_q_pow (k : ℕ) : s106q ^ k = Real.exp (-(s106c * k)) := by
  rw [show -(s106c * (k : ℝ)) = (k : ℝ) * Real.log (7 / 20) by
    unfold s106c; rw [show (7 / 20 : ℝ) = (20 / 7)⁻¹ by norm_num, Real.log_inv]; ring,
    Real.exp_natCast_mul, Real.exp_log (by norm_num), s106q]

set_option maxHeartbeats 2000000 in
/-- **Theorems 106 and 145, the set `S₀`**, given the bound for each term. -/
theorem s106_S0_gen (H : S106Gen RF h1 h2 b l1 l2 Dh)
    (hpt : ∀ {n K K1 bb : ℕ} {L τ : ℝ}, S106Facts n K K1 bb L τ → ∀ a : Fin 3 → ℕ,
      (∀ i, a i ∈ Icc K1 bb) → (∏ i, (n.choose (a i) : ℝ)) * s106Phi n K1 Dh a ≤
        (if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) + s106Atiny K K1 L) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob (1 / 2) (s091Ev RF (1 / 2) {h1, h2, b, l1, l2} n j) ≤
        s106Fb (Fintype.card V) (s087L (1 - 1 / 2) n) := by
  set M := Fintype.card V with hMdef
  have hM5 : 5 ≤ M := by
    have := Finset.card_le_univ ({h1, h2, b, l1, l2} : Finset V)
    rw [Finset.card_insert_of_notMem (by simp [H.d12, H.d1b, H.d1l, H.d1m]),
      Finset.card_insert_of_notMem (by simp [H.d2b, H.d2l, H.d2m]),
      Finset.card_insert_of_notMem (by simp [H.dbl, H.dbm]),
      Finset.card_insert_of_notMem (by simp [H.dlm]), Finset.card_singleton] at this
    exact this
  have hM : 1 ≤ M := by omega
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hc1, hc2⟩ := s106c_facts
  have hcτ := s091cτ_pos hM
  set cτ := s088cτ (1 / 2) M
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1)
  have hcb : 0 ≤ cb := by
    have := s088c1_nonneg (M := M) (p := 1 / 2) (by norm_num) (by norm_num); positivity
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ L : ℝ in atTop, 16 ≤ L ∧ 8 * (cτ * L ^ (M + 3)) ≤ Real.exp (Real.log 2 * L) ∧
      (27 * cb * cτ + 8 * cτ ^ 2) * L ^ (2 * M + 6) ≤ Real.log 2 * Real.exp (Real.log 2 * L) ∧
      (6 * cb * cτ + 4 * cτ) * L ^ (2 * M + 6) ≤ Real.log 2 * Real.exp (Real.log 2 * L) := by
    have p1 := s088_poly_le_exp (8 * cτ) (M + 3) hl2
    have p2 := s088_poly_le_exp ((27 * cb * cτ + 8 * cτ ^ 2) / Real.log 2) (2 * M + 6) hl2
    have p3 := s088_poly_le_exp ((6 * cb * cτ + 4 * cτ) / Real.log 2) (2 * M + 6) hl2
    filter_upwards [p1, p2, p3, eventually_ge_atTop (16 : ℝ)] with L e1 e2 e3 e4
    refine ⟨e4, by linarith, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hl2] at e2; linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hl2] at e3; linarith
  filter_upwards [s091_reduce_good (p := 1 / 2) (by norm_num) (by norm_num) hM
      (RF := RF) {h1, h2, b, l1, l2}, hLt.eventually hsmall] with n hred hLs
  intro j hj
  obtain ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMb, hprob⟩ := hred j hj
  obtain ⟨hL16, hs1, hs2, hs3⟩ := hLs
  have hh : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hh] at hL4 hτK1 hτmax hbmax hK1half hK1K hK1ge hL16 hs1 hs2 hs3 ⊢
  rw [hh] at hb3
  set L := s087L (1 / 2) n with hL
  set bb := s088B (1 / 2) M n j with hbb
  set τ := s088τ (1 / 2) M n j with hτ
  set K1 := s088K1 (1 / 2) M n j with hK1
  set K := s087K (1 / 2) n with hK
  set τm := s091τm M L with hτm
  have hτmdef : τm = cτ * L ^ (M + 3) := rfl
  rw [← hτmdef] at hτmax hs1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (Real.log 2 * L) := by
    rw [← s091ω_half]
    have := s088_n_eq (p := 1 / 2) (by norm_num) (by norm_num) hn1
    rw [hh] at this; exact this
  rw [← hn] at hs1 hs2 hs3
  rw [s091ω_half] at hK1ge
  obtain ⟨hKL, huK1, huK2⟩ := s091_K_facts hn1 (by linarith)
  have hq : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = Real.exp (-(Real.log 2 * m)) := fun m => by
    rw [show -(Real.log 2 * (m : ℝ)) = (m : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hK4 : (K : ℝ) + 4 ≤ L := by
    by_contra hc
    push Not at hc
    have : (n : ℝ) * (1 / 2 : ℝ) ^ K < 16 := by
      rw [hn, hq, ← Real.exp_add]
      calc Real.exp (Real.log 2 * L + -(Real.log 2 * K)) < Real.exp (Real.log 16) :=
            Real.exp_lt_exp.2 (by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; nlinarith)
        _ = 16 := Real.exp_log (by norm_num)
    linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hq1 : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ := by simpa using hτK1
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hK11 : 1 ≤ K1 := by
    have : (1 : ℝ) ≤ K1 := by linarith
    exact_mod_cast this
  have hbb0 : (0 : ℝ) ≤ bb := Nat.cast_nonneg _
  have hbm : (bb : ℝ) ≤ cb * L ^ (M + 2) := hbmax
  have hLpow : ∀ d e : ℕ, d ≤ e → L ^ d ≤ L ^ e := fun d e hde => pow_le_pow_right₀ hL1 hde
  have hτm0 : 0 ≤ τm := by linarith
  -- the facts
  have F : S106Facts n K K1 bb L τ := by
    refine ⟨hn1, hK11, le_trans hK11 hK1K, hL1, hK1half, huK1, huK2, hK4, hq1, hτ1, by linarith,
      ?_, ?_, ?_⟩
    · have : ((3 * bb : ℕ) : ℝ) ≤ n := by
        have hM5' : (5 : ℝ) ≤ M := by exact_mod_cast hM5
        push_cast; nlinarith
      exact_mod_cast this
    · rw [← add_div, div_le_iff₀ hnpos]
      have e1 : ((3 * bb : ℕ) : ℝ) * τ ≤ 3 * (cb * L ^ (M + 2)) * τm := by
        push_cast; exact mul_le_mul (by linarith) hτmax hτ0 (by positivity)
      have e2 : τ ^ 2 ≤ τm ^ 2 := pow_le_pow_left₀ hτ0 hτmax 2
      have e3 : (27 * cb * cτ + 8 * cτ ^ 2) * L ^ (2 * M + 6) ≥
          9 * (3 * (cb * L ^ (M + 2)) * τm) + 8 * τm ^ 2 := by
        rw [hτmdef]
        have h5 : L ^ (M + 2) * L ^ (M + 3) ≤ L ^ (2 * M + 6) := by
          rw [← pow_add]; exact hLpow _ _ (by omega)
        have h6 : (L ^ (M + 3)) ^ 2 ≤ L ^ (2 * M + 6) := by
          rw [← pow_mul]; exact hLpow _ _ (by omega)
        nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 27 * cb * cτ),
          mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 8 * cτ ^ 2)]
      nlinarith
    · rw [mul_div_assoc', div_le_iff₀ hnpos]
      have hK' : (K : ℝ) ≤ L := hKL
      have e1 : ((3 * bb + 2 * K : ℕ) : ℝ) * (2 * τ) ≤
          (3 * (cb * L ^ (M + 2)) + 2 * L) * (2 * τm) := by
        push_cast
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have e3 : (6 * cb * cτ + 4 * cτ) * L ^ (2 * M + 6) ≥
          (3 * (cb * L ^ (M + 2)) + 2 * L) * (2 * τm) := by
        rw [hτmdef]
        have h5 : L ^ (M + 2) * L ^ (M + 3) ≤ L ^ (2 * M + 6) := by
          rw [← pow_add]; exact hLpow _ _ (by omega)
        have h6 : L * L ^ (M + 3) ≤ L ^ (2 * M + 6) := by
          rw [← pow_succ']; exact hLpow _ _ (by omega)
        nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 6 * cb * cτ),
          mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 4 * cτ)]
      nlinarith
  -- the sum
  have hgood := s106_good_le H (n := n) (K1 := K1) (bb := bb)
    (B' := s088B (1 / 2) M n (j + 1))
  have htot := s106_total F Dh (hpt F)
  -- the final comparison
  have hcnt : (((K + 5 - K1 : ℕ) : ℝ)) ≤ 5 + Real.log τm / Real.log 2 := by
    have h1 : ((K + 5 - K1 : ℕ) : ℝ) = K + 5 - K1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : Real.log τ ≤ Real.log τm := Real.log_le_log (by linarith) hτmax
    have h3 : Real.log τ / Real.log 2 ≤ Real.log τm / Real.log 2 :=
      div_le_div_of_nonneg_right h2 hl2.le
    rw [h1]; linarith
  have hsq : 1 / √(2 * Real.pi * K1) ≤ 1 / √(Real.pi * L) := by
    have hL0 : 0 < Real.pi * L := by have := Real.pi_pos; nlinarith
    gcongr ?_ / ?_
    · exact le_refl _
    · exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hT := s106_TK_le (L := L) (le_trans hK11 hK1K) hKL
  have hTK0 := s106TK_nonneg K L
  have hW : ((K + 5 - K1 : ℕ) : ℝ) ^ 3 * s106W K K1 L ≤
      2 ^ 10 * 170 * ((5 + Real.log τm / Real.log 2) ^ 3 * (1 / √(Real.pi * L)) ^ 3) := by
    have h4 : (2 : ℝ) ^ (2 * K + 8) = 2 ^ 8 * 4 ^ K := by
      rw [pow_add, pow_mul]; norm_num; ring
    unfold s106W
    rw [h4]
    have h0 : (0 : ℝ) ≤ ((K + 5 - K1 : ℕ) : ℝ) ^ 3 := by positivity
    have h5 : ((K + 5 - K1 : ℕ) : ℝ) ^ 3 ≤ (5 + Real.log τm / Real.log 2) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcnt 3
    have h6 : (1 / √(2 * Real.pi * K1)) ^ 3 ≤ (1 / √(Real.pi * L)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsq 3
    calc ((K + 5 - K1 : ℕ) : ℝ) ^ 3 * (4 * (2 ^ 8 * 4 ^ K) * (1 / √(2 * Real.pi * K1)) ^ 3 *
          s106TK K L)
        = 2 ^ 10 * (((K + 5 - K1 : ℕ) : ℝ) ^ 3 * (1 / √(2 * Real.pi * K1)) ^ 3) *
          (4 ^ K * s106TK K L) := by ring
      _ ≤ 2 ^ 10 * ((5 + Real.log τm / Real.log 2) ^ 3 * (1 / √(Real.pi * L)) ^ 3) * 170 := by
          have h55 : 0 ≤ (5 + Real.log τm / Real.log 2) ^ 3 := le_trans h0 h5
          gcongr
      _ = _ := by ring
  have hA : (bb : ℝ) ^ 3 * s106Atiny K K1 L ≤ s088bmax (1 / 2) M L ^ 3 * 2 ^ 14 *
      (170 * Real.exp (-(s106c / 2 * L)) + Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
        Real.exp (2 * s106c / Real.log 2 * Real.log τm)) := by
    unfold s106Atiny
    have e1 : s106q ^ K1 ≤ Real.exp (-(s106c / 2 * L)) := by
      rw [s106_q_pow]; exact Real.exp_le_exp.2 (by nlinarith)
    have e2 : (4 : ℝ) ^ K * s106q ^ (2 * K1) ≤ Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
        Real.exp (2 * s106c / Real.log 2 * Real.log τm) := by
      have h4 : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      rw [h4, s106_q_pow, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hlt : Real.log τ / Real.log 2 ≤ Real.log τm / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hτmax) hl2.le
      have hK1' : (K : ℝ) - Real.log τm / Real.log 2 ≤ K1 := by linarith
      have hKL2 : L / 2 ≤ (K : ℝ) := le_trans hK1half (by exact_mod_cast hK1K)
      have hl4 : 0 < 2 * s106c - Real.log 4 := by linarith
      push_cast
      have : 2 * s106c / Real.log 2 * Real.log τm = 2 * s106c * (Real.log τm / Real.log 2) := by
        ring
      rw [this]
      nlinarith
    have hb3' : (bb : ℝ) ^ 3 ≤ s088bmax (1 / 2) M L ^ 3 := pow_le_pow_left₀ hbb0 hbmax 3
    have hq0 : (0 : ℝ) ≤ s106q ^ K1 := by unfold s106q; positivity
    calc (bb : ℝ) ^ 3 * (2 ^ 14 * (s106q ^ K1 * (4 ^ K * s106TK K L) + 4 ^ K * s106q ^ (2 * K1)))
        ≤ s088bmax (1 / 2) M L ^ 3 * (2 ^ 14 * (Real.exp (-(s106c / 2 * L)) * 170 +
          Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
            Real.exp (2 * s106c / Real.log 2 * Real.log τm))) := by
          have hq2 : (0 : ℝ) ≤ s106q ^ (2 * K1) := by unfold s106q; positivity
          have hin : s106q ^ K1 * (4 ^ K * s106TK K L) + 4 ^ K * s106q ^ (2 * K1) ≤
              Real.exp (-(s106c / 2 * L)) * 170 + Real.exp (-((2 * s106c - Real.log 4) / 2 * L)) *
                Real.exp (2 * s106c / Real.log 2 * Real.log τm) :=
            add_le_add (mul_le_mul e1 hT (by positivity) (Real.exp_pos _).le) e2
          have h0 : (0 : ℝ) ≤ s106q ^ K1 * (4 ^ K * s106TK K L) + 4 ^ K * s106q ^ (2 * K1) := by
            positivity
          exact mul_le_mul hb3' (mul_le_mul_of_nonneg_left hin (by norm_num))
            (by positivity) (pow_nonneg (le_trans hbb0 hbmax) 3)
      _ = _ := by ring
  calc prob (1 / 2) (s091Ev RF (1 / 2) {h1, h2, b, l1, l2} n j)
      ≤ 1 / n + (((K + 5 - K1 : ℕ) : ℝ) ^ 3 * s106W K K1 L + (bb : ℝ) ^ 3 * s106Atiny K K1 L) :=
        hprob.trans (add_le_add le_rfl (hgood.trans htot))
    _ ≤ _ := by
        rw [s106Fb, ← hτm]
        have hinv : 1 / (n : ℝ) = Real.exp (-(Real.log 2 * L)) := by
          rw [hn, one_div, ← Real.exp_neg]
        rw [hinv]
        linarith

end main

section theorems

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- **The hypotheses of Theorem 106** (`thm:two-leaves-tie`), for `p = 1/2`:
(1) `S₀ = {s, c, b, l₁, l₂}` (five distinct points) is not excluded and all five of its points
are forced; (2) `s ↛ s`; `c ↛ s` or `s ↛ c`; `c ↛ b` or `b ↛ c`; `b ↛ l₁`, `b ↛ l₂`; (3) every
other `S ⊊ V` is excluded, crudely bounded or sharply bounded with leaves (Theorem 90). -/
structure S106Hyp (RF : V → V → Prop) [DecidableRel RF] (s c b l1 l2 : V) : Prop where
  dsc : s ≠ c
  dsb : s ≠ b
  dsl : s ≠ l1
  dsm : s ≠ l2
  dcb : c ≠ b
  dcl : c ≠ l1
  dcm : c ≠ l2
  dbl : b ≠ l1
  dbm : b ≠ l2
  dlm : l1 ≠ l2
  notExcl : ¬ s088Excluded RF {s, c, b, l1, l2}
  forced : ∀ t ∈ ({s, c, b, l1, l2} : Finset V), t ∈ s088Forced RF {s, c, b, l1, l2}
  loop : ¬ RF s s
  cs : ¬ RF c s ∨ ¬ RF s c
  cb : ¬ RF c b ∨ ¬ RF b c
  bl1 : ¬ RF b l1
  bl2 : ¬ RF b l2
  others : ∀ S : Finset V, S ≠ univ → S ≠ {s, c, b, l1, l2} →
    s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S

/-- **The hypotheses of Theorem 145** (`thm:pair-two-leaves-tie`), for `p = 1/2`: as Theorem 106
with the head `s, c` replaced by a mutual pair `r, q` (no arrow between them in either
direction) and `q ↛ b` or `b ↛ q`. -/
structure S145Hyp (RF : V → V → Prop) [DecidableRel RF] (r q b l1 l2 : V) : Prop where
  drq : r ≠ q
  drb : r ≠ b
  drl : r ≠ l1
  drm : r ≠ l2
  dqb : q ≠ b
  dql : q ≠ l1
  dqm : q ≠ l2
  dbl : b ≠ l1
  dbm : b ≠ l2
  dlm : l1 ≠ l2
  notExcl : ¬ s088Excluded RF {r, q, b, l1, l2}
  forced : ∀ t ∈ ({r, q, b, l1, l2} : Finset V), t ∈ s088Forced RF {r, q, b, l1, l2}
  rq : ¬ RF r q
  qr : ¬ RF q r
  qb : ¬ RF q b ∨ ¬ RF b q
  bl1 : ¬ RF b l1
  bl2 : ¬ RF b l2
  others : ∀ S : Finset V, S ≠ univ → S ≠ {r, q, b, l1, l2} →
    s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S

/-- The head pairs of Theorem 106. -/
def s106Dh (RF : V → V → Prop) [DecidableRel RF] (s c b : V) : Finset (Fin 3 × Fin 3) :=
  {(0, 0), if ¬ RF c s then (1, 0) else (0, 1), if ¬ RF c b then (1, 2) else (2, 1)}

/-- The head pairs of Theorem 145. -/
def s145Dh (RF : V → V → Prop) [DecidableRel RF] (q b : V) : Finset (Fin 3 × Fin 3) :=
  {(0, 1), (1, 0), if ¬ RF q b then (1, 2) else (2, 1)}

variable {s c b l1 l2 r q : V}

lemma s106Dh_sum (s c b : V) (a : Fin 3 → ℕ) :
    ∑ e ∈ s106Dh RF s c b, a e.1 * a e.2 = a 0 * a 0 + a 1 * a 0 + a 1 * a 2 := by
  unfold s106Dh
  split_ifs <;> rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] <;> simp <;> ring

lemma s145Dh_sum (q b : V) (a : Fin 3 → ℕ) :
    ∑ e ∈ s145Dh RF q b, a e.1 * a e.2 = a 0 * a 1 + a 1 * a 0 + a 1 * a 2 := by
  unfold s145Dh
  split_ifs <;> rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] <;> simp <;> ring

lemma S106Hyp.gen (H : S106Hyp RF s c b l1 l2) : S106Gen RF s c b l1 l2 (s106Dh RF s c b) where
  d12 := H.dsc
  d1b := H.dsb
  d1l := H.dsl
  d1m := H.dsm
  d2b := H.dcb
  d2l := H.dcl
  d2m := H.dcm
  dbl := H.dbl
  dbm := H.dbm
  dlm := H.dlm
  notExcl := H.notExcl
  forced := H.forced
  bl1 := H.bl1
  bl2 := H.bl2
  head := by
    intro e he
    unfold s106Dh at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | h | h
    · exact H.loop
    · split_ifs at h with hcs <;> subst h
      · exact H.cs.resolve_left (not_not.2 hcs)
      · exact hcs
    · split_ifs at h with hcb <;> subst h
      · exact H.cb.resolve_left (not_not.2 hcb)
      · exact hcb

lemma S145Hyp.gen (H : S145Hyp RF r q b l1 l2) : S106Gen RF r q b l1 l2 (s145Dh RF q b) where
  d12 := H.drq
  d1b := H.drb
  d1l := H.drl
  d1m := H.drm
  d2b := H.dqb
  d2l := H.dql
  d2m := H.dqm
  dbl := H.dbl
  dbm := H.dbm
  dlm := H.dlm
  notExcl := H.notExcl
  forced := H.forced
  bl1 := H.bl1
  bl2 := H.bl2
  head := by
    intro e he
    unfold s145Dh at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | h
    · exact H.rq
    · exact H.qr
    · split_ifs at h with hqb <;> subst h
      · exact H.qb.resolve_left (not_not.2 hqb)
      · exact hqb

/-- **Theorem 106 with a bound**: `Pr(𝒢_n ↠ ℱ) ≤ (M + 1) F(log₂ n) + n^{-η}`. -/
theorem s106_rate (H : S106Hyp RF s c b l1 l2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s106Fb (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := by
  have h0 := s106_S0_gen H.gen (fun F a ha => s106_point F _ (s106Dh_sum s c b) a ha)
  refine s091_bound_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) _ H.others _ ?_ h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

/-- **Theorem 106**: the frame is absent for `p = 1/2`. -/
theorem s106_absent (H : S106Hyp RF s c b l1 l2) : Absent (1 / 2) RF := by
  have h0 := s106_S0_gen H.gen (fun F a ha => s106_point F _ (s106Dh_sum s c b) a ha)
  have hM : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨s⟩
  refine s091_absent_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) _ H.others
    (fun n => s106Fb (Fintype.card V) (s087L (1 - 1 / 2) n)) ?_
    ((s106Fb_tendsto hM).comp (s087_L_tendsto (by norm_num) (by norm_num))) h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

/-- **Theorem 145 with a bound.** -/
theorem s145_rate (H : S145Hyp RF r q b l1 l2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s106Fb (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := by
  have h0 := s106_S0_gen H.gen (fun F a ha => s145_point F _ (s145Dh_sum q b) a ha)
  refine s091_bound_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) _ H.others _ ?_ h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

/-- **Theorem 145**: the frame is absent for `p = 1/2`. -/
theorem s145_absent (H : S145Hyp RF r q b l1 l2) : Absent (1 / 2) RF := by
  have h0 := s106_S0_gen H.gen (fun F a ha => s145_point F _ (s145Dh_sum q b) a ha)
  have hM : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  refine s091_absent_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) _ H.others
    (fun n => s106Fb (Fintype.card V) (s087L (1 - 1 / 2) n)) ?_
    ((s106Fb_tendsto hM).comp (s087_L_tendsto (by norm_num) (by norm_num))) h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

end theorems

end Modal.Random
