import Maths.Random.S224Lim

/-!
# S224: the bound of Lemma B tends to `0` along `n_k = ⌈θ k 2^k⌉`
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

lemma cast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

lemma cast_sub_le (a b : ℕ) : ((a - b : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.sub_le a b

lemma tendsto_exp_neg_nat (c : ℝ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => Real.exp (-(c * k))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
    (by rw [Real.exp_lt_one_iff]; linarith)
  refine h.congr fun k => ?_
  rw [← Real.exp_natCast_mul]; ring_nf

/-- The key growth: `E2((1 - η/2) k) 2^k = g^k` with `g > 1`. -/
lemma E2_L1 (η : ℝ) (k : ℕ) : E2 ((1 - η / 2) * k) * 2 ^ k = E2 (-(η / 2)) ^ k := by
  have e : (1 - η / 2) * (k : ℝ) = -(η / 2) * k + k := by ring
  rw [e, E2_add, mul_assoc, E2_one_nat, mul_one, E2_mul_nat]

/-- The common lower bound for the exponents of (P5), (P6). -/
lemma X_ge {θ η c B : ℝ} {n k s : ℕ} (hθ : 0 ≤ θ) (hη : η ≤ 1) (hn : θ * k * 2 ^ k ≤ n) :
    θ * k * E2 (-(η / 2)) ^ k - (k + s + B + c) ≤
      E2 ((1 - η / 2) * k) * (((n - (k + s) : ℕ) : ℝ) - B - c) ∨ k + s + B + c < 0 := by
  by_cases hneg : k + s + B + c < 0
  · exact Or.inr hneg
  left
  push Not at hneg
  have hE0 := (E2_pos ((1 - η / 2) * k)).le
  have hE1 : E2 ((1 - η / 2) * k) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 - η / 2) * k := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have : 0 ≤ 1 - η / 2 := by linarith
      positivity
    have := E2_mono this; unfold E2 at this ⊢; simpa using this
  have h1 := cast_sub_ge n (k + s)
  push_cast at h1
  have h2 : E2 ((1 - η / 2) * k) * (θ * k * 2 ^ k) = θ * k * E2 (-(η / 2)) ^ k := by
    rw [← E2_L1]; ring
  have h3 : E2 ((1 - η / 2) * k) * ((n : ℝ) - (k + s) - B - c) ≤
      E2 ((1 - η / 2) * k) * (((n - (k + s) : ℕ) : ℝ) - B - c) :=
    mul_le_mul_of_nonneg_left (by linarith) hE0
  have h4 : E2 ((1 - η / 2) * k) * (θ * k * 2 ^ k) - (k + s + B + c) ≤
      E2 ((1 - η / 2) * k) * ((n : ℝ) - (k + s) - B - c) := by
    have : E2 ((1 - η / 2) * k) * (k + s + B + c) ≤ k + s + B + c := by
      calc E2 ((1 - η / 2) * k) * (k + s + B + c) ≤ 1 * (k + s + B + c) :=
            mul_le_mul_of_nonneg_right hE1 hneg
        _ = _ := one_mul _
    have : E2 ((1 - η / 2) * k) * (θ * k * 2 ^ k) ≤ E2 ((1 - η / 2) * k) * n :=
      mul_le_mul_of_nonneg_left hn hE0
    nlinarith
  linarith

/-- **The bound of Lemma B tends to `0`.** -/
theorem boundB_tendsto {θ ε η : ℝ} (hp : Par d θ ε η) (hη1 : η ≤ 1) :
    Tendsto (fun k => BoundB d θ ε η (nk θ k) k) atTop (𝓝 0) := by
  have hθ := hp.θpos
  have hη : 0 < η := by
    have h1 := hp.εη
    have : 0 < ((parts d).card + (Pi d).card : ℝ) * ε := by
      have := parts_card_pos d; have := hp.εpos; positivity
    linarith
  set s := Fintype.card ι
  set NP : ℝ := ((Pi d).card : ℝ)
  set NT : ℝ := ((Tri d θ).card : ℝ)
  set NB2 : ℝ := ((BadP d θ).card : ℝ)
  have hNP : 0 ≤ NP := Nat.cast_nonneg _
  have hNT : 0 ≤ NT := Nat.cast_nonneg _
  have hNB2 : 0 ≤ NB2 := Nat.cast_nonneg _
  set c₀ := c0 ι
  have hc₀ := c0_pos (ι := ι)
  set g := E2 (-(η / 2))
  have hg : 1 < g := one_lt_E2 (by linarith)
  have hgk := tendsto_pow_atTop_atTop_of_one_lt hg
  -- the Chebyshev part
  have tC : Tendsto (fun k : ℕ => ChebB d θ ε k) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat
      ((parts d).card * (1 / 2 : ℝ) ^ (P0 d).card / ε ^ 2)).add
      (tendsto_const_div_atTop_nhds_zero_nat (NP * (θ + 1) * 4 / ε ^ 2))
    rw [add_zero] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun k hk => ?_)
    have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
    have := hp.εpos
    unfold ChebB
    field_simp
    ring
  -- (P3), (P4)
  have t1 : Tendsto (fun k : ℕ => (k * NP + NP * ((θ + 1) * k) * NP + s * (parts d).card) *
      E2 (c1 d θ * k)) atTop (𝓝 0) :=
    (tendsto_poly_E2 (c1_pos hθ) (NP + NP * (θ + 1) * NP) (s * (parts d).card)).congr
      fun k => by ring
  -- (P5)
  have e2 : ∀ᶠ k : ℕ in atTop, c₀ * θ * g ^ k ≥ 1 + c₀ * (2 + NP * (θ + 1)) :=
    (hgk.eventually_ge_atTop ((1 + c₀ * (2 + NP * (θ + 1))) / (c₀ * θ))).mono fun k hk => by
      rw [div_le_iff₀ (by positivity)] at hk; linarith
  have t2 : Tendsto (fun k : ℕ => NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) *
      (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k))))) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_nat 1 one_pos).const_mul NT
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hlim
    filter_upwards [e2, eventually_ge_atTop (max 1 s)] with k hk hks
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hks
    have hsk : (s : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hks
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hNT
    rcases X_ge (c := 0) (B := NP * ((θ + 1) * k)) (s := s) hθ.le hη1 (nk_ge θ k) with h | h
    · have h' : θ * k * g ^ k - (k + s + NP * ((θ + 1) * k)) ≤
          E2 ((1 - η / 2) * k) * (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k)) := by
        simpa using h
      have : (k : ℝ) ≤ c₀ * (θ * k * g ^ k - (k + s + NP * ((θ + 1) * k))) := by nlinarith
      nlinarith
    · exfalso; have : (0 : ℝ) ≤ NP * ((θ + 1) * k) := by positivity
      linarith
  -- (P6)
  have e3 : ∀ᶠ k : ℕ in atTop, c₀ / 2 * θ * g ^ k ≥ 2 + c₀ / 2 * (3 + NP * (θ + 1)) :=
    (hgk.eventually_ge_atTop ((2 + c₀ / 2 * (3 + NP * (θ + 1))) / (c₀ / 2 * θ))).mono
      fun k hk => by rw [div_le_iff₀ (by positivity)] at hk; linarith
  have t3 : Tendsto (fun k : ℕ => (nk θ k : ℝ) * NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
      (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1)))) atTop (𝓝 0) := by
    have hr : 2 * Real.exp (-2) < 1 := by
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      rw [Real.exp_neg]
      rw [mul_inv_lt_iff₀ (Real.exp_pos 2)]; linarith
    have hlim := ((tendsto_self_mul_const_pow_of_lt_one (by positivity) hr).const_mul (θ * NT)).add
      ((tendsto_exp_neg_nat 2 two_pos).const_mul NT)
    rw [mul_zero, mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hlim
    filter_upwards [e3, eventually_ge_atTop (max 1 s)] with k hk hks
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hks
    have hsk : (s : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hks
    have hX : Real.exp (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
        (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1))) ≤ Real.exp (-(2 * k)) := by
      refine Real.exp_le_exp.2 ?_
      rcases X_ge (c := 1) (B := NP * ((θ + 1) * k)) (s := s) hθ.le hη1 (nk_ge θ k) with h | h
      · have : 2 * (k : ℝ) ≤ c₀ / 2 * (θ * k * g ^ k - (k + s + NP * ((θ + 1) * k) + 1)) := by
          nlinarith
        nlinarith
      · exfalso; have : (0 : ℝ) ≤ NP * ((θ + 1) * k) := by positivity
        linarith
    have hn := nk_lt hθ.le k
    have e : Real.exp (-(2 * k)) * 2 ^ k = (2 * Real.exp (-2)) ^ k := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_comm]; ring_nf
    calc (nk θ k : ℝ) * NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
          (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1)))
        ≤ (θ * k * 2 ^ k + 1) * NT * Real.exp (-(2 * k)) := by
          have := Real.exp_pos (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
            (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1)))
          gcongr
      _ = θ * NT * (k * (2 * Real.exp (-2)) ^ k) + NT * Real.exp (-(2 * k)) := by
          rw [← e]; ring
  -- the labels with `δ ≥ 1`
  have t4 : Tendsto (fun k : ℕ => ((nk θ k - (k + s) : ℕ) : ℝ) * NB2 *
      (2 * E2 ((1 + η / 2) * k))) atTop (𝓝 0) := by
    set h := E2 (η / 2)
    have hh0 := (E2_pos (η / 2)).le
    have hh1 : h < 1 := E2_lt_one (by linarith)
    have hlim := ((tendsto_self_mul_const_pow_of_lt_one hh0 hh1).const_mul (2 * NB2 * θ)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hh0 hh1).const_mul (2 * NB2))
    rw [mul_zero, mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun k => by
      have := E2_pos ((1 + η / 2) * k); positivity) (Eventually.of_forall fun k => ?_) hlim
    have hn := nk_lt hθ.le k
    have hO := cast_sub_le (nk θ k) (k + s)
    have hE : E2 ((1 + η / 2) * k) = E2 k * h ^ k := by
      rw [show (1 + η / 2) * (k : ℝ) = k + η / 2 * k by ring, E2_add, E2_mul_nat]
    have hE1 : E2 k * 2 ^ k = 1 := E2_one_nat k
    have hEk : E2 k ≤ 1 := by
      have := E2_mono (Nat.cast_nonneg k : (0 : ℝ) ≤ k); unfold E2 at this ⊢; simpa using this
    have hEp := E2_pos (k : ℝ)
    have hhk : 0 ≤ h ^ k := pow_nonneg hh0 k
    calc ((nk θ k - (k + s) : ℕ) : ℝ) * NB2 * (2 * E2 ((1 + η / 2) * k))
        ≤ (θ * k * 2 ^ k + 1) * NB2 * (2 * (E2 k * h ^ k)) := by
          rw [hE]; gcongr; linarith
      _ = 2 * NB2 * θ * (k * h ^ k) * (E2 k * 2 ^ k) + 2 * NB2 * (E2 k * h ^ k) := by ring
      _ ≤ 2 * NB2 * θ * (k * h ^ k) * 1 + 2 * NB2 * (1 * h ^ k) := by
          rw [hE1]; gcongr
      _ = _ := by ring
  have := tC.add (((t1.add t2).add t3).add t4)
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  unfold BoundB Bexpr
  ring

end Modal.S224
