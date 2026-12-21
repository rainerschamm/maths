import Maths.Random.S235Moment

/-!
# S235, part 5: the moments at `n = 2 k 2^k` with `|E| = k + ⌊log₂ k⌋ + 1`

Throughout: `k = a + 1`, `l = ⌊log₂ k⌋` (so `2^l ≤ k < 2^{l+1}`), `m = k + l + 1 = j + 2`,
`n = k 2^{k+1}`, `i₀ = k - l - 8`, and `k ≥ 64`, `6144 k⁶ ≤ 2^k`. With `N` the number of cores
and `π = P(F_ω)`:

* `s235_first`: `E[Y] = N π ≥ e^{-4}/8` (Lemma 2 as a lower bound);
* `s235_KF_le`: the far pairs, `K_F ≤ 12 N`;
* `s235_cand_frac`: the factor of the event of `Z` is at least `e^{-4}/16`;
* `s235_Z_pos`: `P(Z ≠ 0) ≥ e^{-12}/8192`, for each of the three types.

The estimates of `Maths/Random/S229BLim.lean` are reused where the quantities agree (`π`, `S_A`,
`(1 - 2^{-m})^{n-k-m} ≥ e^{-4}`, the first-moment core estimate).
-/

namespace Modal.S235

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B

section params

variable {a l j n i0 : ℕ}

/-- **The number of cores**: `N ≥ ½ n^{k+m}/((k-1)! (m-1)!)`. -/
lemma s235_card_lower (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hjk : j + 2 ≤ 2 * (a + 1)) (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) :
    1 / 2 * ((n : ℝ) ^ (a + 1 + (j + 2)) / ((a.factorial : ℝ) * (j + 1).factorial)) ≤
      ((s062Cfg n (s235_sz (a + 1) (j + 2))).card : ℝ) := by
  obtain ⟨-, -, hb1⟩ := s229b_real_facts hk hbig
  have hnc := s229b_n_cast hn
  push_cast at hb1 hnc
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h2k : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
  have hn0 : (0 : ℝ) < n := by rw [hnc]; positivity
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hjk' : (j : ℝ) + 2 ≤ 2 * ((a : ℝ) + 1) := by exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ht : ((a : ℝ) + j + 3) ^ 2 / n ≤ 1 / 8 := by
    rw [div_le_iff₀ hn0, hnc]
    have : ((a : ℝ) + j + 3) ^ 2 ≤ 9 * ((a : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hkn : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [hnc]; nlinarith
    exact_mod_cast this
  have hjn : j + 1 ≤ n := by
    have : (j : ℝ) + 1 ≤ n := by rw [hnc]; nlinarith
    exact_mod_cast this
  have hck := s229b_choose_lower hkn hnpos (t := 1 / 8) (le_trans (by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    nlinarith) ht)
  have hcj := s229b_choose_lower hjn hnpos (t := 1 / 8) (le_trans (by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    push_cast
    nlinarith) ht)
  have hcard := s062_card_cfg_ge (n := n) (s235_sz (a + 1) (j + 2)) hnpos
  have hprod : ∏ b, (n.choose (s235_sz (a + 1) (j + 2) b) : ℝ) =
      (n.choose a : ℝ) * (n.choose (j + 1) : ℝ) * n * n := by
    rw [Fin.prod_univ_four]
    simp [s235_sz]
  have hsum : ∑ b, (s235_sz (a + 1) (j + 2) b : ℝ) = (a : ℝ) + j + 3 := by
    rw [Fin.sum_univ_four]
    simp [s235_sz]; ring
  rw [hprod, hsum] at hcard
  refine le_trans ?_ hcard
  have hfk : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hfj : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos (j + 1)
  have h1 : (n : ℝ) ^ a * (1 - 1 / 8) / a.factorial *
      ((n : ℝ) ^ (j + 1) * (1 - 1 / 8) / (j + 1).factorial) * n * n * (1 - 1 / 8) ≤
      (n.choose a : ℝ) * (n.choose (j + 1) : ℝ) * n * n * (1 - ((a : ℝ) + j + 3) ^ 2 / n) := by
    have hA : 0 ≤ (n : ℝ) ^ a * (1 - 1 / 8) / a.factorial := by positivity
    have hB : 0 ≤ (n : ℝ) ^ (j + 1) * (1 - 1 / 8) / (j + 1).factorial := by positivity
    have hC : (0 : ℝ) ≤ n.choose a := Nat.cast_nonneg _
    have hD : (0 : ℝ) ≤ n.choose (j + 1) := Nat.cast_nonneg _
    refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hck hcj hB hC) hn0.le) hn0.le) (by linarith) (by norm_num) (by positivity)
  refine le_trans ?_ h1
  have e : (n : ℝ) ^ a * (1 - 1 / 8) / a.factorial *
      ((n : ℝ) ^ (j + 1) * (1 - 1 / 8) / (j + 1).factorial) * n * n * (1 - 1 / 8) =
      343 / 512 * ((n : ℝ) ^ (a + 1 + (j + 2)) / ((a.factorial : ℝ) * (j + 1).factorial)) := by
    have e' : (n : ℝ) ^ (a + 1 + (j + 2)) = (n : ℝ) ^ a * (n : ℝ) ^ (j + 1) * n * n := by ring
    rw [e']
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **The first moment**: `E[Y] = N π ≥ e^{-4}/8`. -/
theorem s235_first (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl3 : (l + 1) ^ 2 ≤ a + 1) (hm : a + 1 + (l + 1) = j + 2)
    (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) :
    exp (-4) / 8 ≤ ((s062Cfg n (s235_sz (a + 1) (j + 2))).card : ℝ) *
      s235_pi n (a + 1) (j + 2) := by
  have hl : l + 1 ≤ a + 1 := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hN := s235_card_lower (j := j) hk hbig (by omega) hn
  have hπ := s229b_pi_lower (j := j) hk hbig hn
  rw [← s235_pi_eq (by omega)] at hπ
  have hcore := s229b_first_core (k := a + 1) (d := l + 1) (j := j) (by omega) hm
    (by rw [pow_succ]; omega) hl3 (by omega)
  rw [← s229b_n_cast hn] at hcore
  refine le_trans ?_ (mul_le_mul hN hπ (by positivity) (Nat.cast_nonneg _))
  have hfa : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hfj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hjk : (j : ℝ) + 1 ≤ 2 * ((a : ℝ) + 1) := by
    have : j + 1 ≤ 2 * (a + 1) := by omega
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  -- `T/2 ≤ T'`
  have hT : 1 / 2 * ((n : ℝ) ^ (a + 1 + (j + 2)) / (((a + 1).factorial : ℝ) * j.factorial)) ≤
      (n : ℝ) ^ (a + 1 + (j + 2)) / ((a.factorial : ℝ) * (j + 1).factorial) := by
    rw [Nat.factorial_succ a, Nat.factorial_succ j]
    push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hP : (0 : ℝ) ≤ (n : ℝ) ^ (a + 1 + (j + 2)) * (a.factorial * j.factorial) := by
      positivity
    nlinarith
  set X : ℝ := (1 / 2 : ℝ) ^ ((a + 1 + (j + 2)) * (a + 1) + 2 * (j + 2)) *
    exp (-(2 * ((a + 1 : ℕ) : ℝ) + 1)) with hX
  have hX0 : 0 ≤ X := by positivity
  calc exp (-4) / 8 = 1 / 2 * (exp (-4) / 4) := by ring
    _ ≤ 1 / 2 * (1 / 2 * ((n : ℝ) ^ (a + 1 + (j + 2)) /
          (((a + 1).factorial : ℝ) * j.factorial)) * X) :=
        mul_le_mul_of_nonneg_left hcore (by norm_num)
    _ = 1 / 2 * (1 / 2 * ((n : ℝ) ^ (a + 1 + (j + 2)) /
          (((a + 1).factorial : ℝ) * j.factorial))) * X := by ring
    _ ≤ 1 / 2 * ((n : ℝ) ^ (a + 1 + (j + 2)) / ((a.factorial : ℝ) * (j + 1).factorial)) * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num)) hX0

/-- **The far pairs**: `K_F ≤ 12 N`. -/
theorem s235_KF_le (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hjk : j + 2 ≤ 2 * (a + 1))
    (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) (hi0 : i0 + (l + 8) = a + 1) :
    s235_KF n (a + 1) (j + 2) i0 ≤
      12 * ((s062Cfg n (s235_sz (a + 1) (j + 2))).card : ℝ) := by
  obtain ⟨hb6, hb3, hb1⟩ := s229b_real_facts hk hbig
  have hnc := s229b_n_cast hn
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = ((a + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hkdef] at hb6 hb3 hb1 hnc
  have hk0 : (0 : ℝ) < k := by rw [hkdef]; positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
  have hn0 : (0 : ℝ) < n := by rw [hnc]; positivity
  have hjk' : (j : ℝ) + 2 ≤ 2 * k := by rw [hkdef]; exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hfk : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hfj : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos (j + 1)
  have hN := s235_card_lower (j := j) hk hbig hjk hn
  have hl1' : (2 : ℝ) ^ l ≤ k := by rw [hkdef]; exact_mod_cast hl1
  have hl2' : k ≤ 2 * 2 ^ l := by
    have : a + 1 ≤ 2 * 2 ^ l := by rw [pow_succ] at hl2; omega
    rw [hkdef]; exact_mod_cast this
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  -- `ε`
  have hε1 := s229b_eps_pow hk hbig (N := 1) (by omega)
  rw [pow_one] at hε1
  have hε2 := s229b_eps_pow hk hbig (N := 2 * (a + 1 + (j + 2))) (by omega)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 - (1 / 2 : ℝ) ^ (a + 1) := ⟨_, rfl⟩
  rw [← hεdef] at hε1 hε2
  -- `θ`
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (2 : ℝ) ^ (i0 + 4) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  have hθ : θ * (8 * k) ≤ 2 ^ (a + 1) := by
    have e : θ * (16 * 2 ^ l) = 2 ^ (a + 1) := by
      rw [hθdef, ← hi0, show i0 + (l + 8) = (i0 + 4) + l + 4 by omega, pow_add, pow_add]
      ring
    nlinarith
  -- `B^n ≤ e^{1/16}`
  have hB : (1 + (1 / 2 : ℝ) ^ (2 * (a + 1) - i0) / ε ^ 2) ^ n ≤ exp (1 / 16) := by
    have hz : (n : ℝ) * ((1 / 2 : ℝ) ^ (2 * (a + 1) - i0) / ε ^ 2) ≤ 1 / 16 := by
      have e1 : 2 * (a + 1) - i0 = a + 1 + (l + 8) := by omega
      have e2 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * (a + 1) - i0) = 2 * k * (1 / 2 : ℝ) ^ (l + 8) := by
        rw [e1, hnc, pow_add]
        have : (2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (a + 1) = 1 := by rw [← mul_pow]; norm_num
        linear_combination 2 * k * (1 / 2 : ℝ) ^ (l + 8) * this
      have e3 : (2 : ℝ) * k * (1 / 2 : ℝ) ^ (l + 8) ≤ 1 / 64 := by
        have : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
        rw [pow_add]; norm_num
        nlinarith
      have hε2' : (1 : ℝ) / 4 ≤ ε ^ 2 := by nlinarith
      rw [← mul_div_assoc, e2, div_le_iff₀ (by linarith)]
      nlinarith
    calc (1 + (1 / 2 : ℝ) ^ (2 * (a + 1) - i0) / ε ^ 2) ^ n
        ≤ exp ((1 / 2 : ℝ) ^ (2 * (a + 1) - i0) / ε ^ 2) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have := add_one_le_exp ((1 / 2 : ℝ) ^ (2 * (a + 1) - i0) / ε ^ 2)
          linarith
      _ = exp ((n : ℝ) * ((1 / 2 : ℝ) ^ (2 * (a + 1) - i0) / ε ^ 2)) :=
          (exp_natCast_mul _ _).symm
      _ ≤ exp (1 / 16) := exp_le_exp.2 hz
  -- the polynomial `P`
  have hP : s062P n (s235_sz (a + 1) (j + 2)) θ ≤
      (n : ℝ) ^ (a + 1 + (j + 2)) / ((a.factorial : ℝ) * (j + 1).factorial) * exp (9 / 16) := by
    have hsum : ∑ b, (s235_sz (a + 1) (j + 2) b : ℝ) = k + j + 2 := by
      rw [Fin.sum_univ_four, hkdef]
      simp [s235_sz]; ring
    have hQ : s062P n (s235_sz (a + 1) (j + 2)) θ =
        ((n : ℝ) + (k + j + 2) * θ) ^ (a + 1 + (j + 2)) /
          ((a.factorial : ℝ) * (j + 1).factorial) := by
      unfold s062P
      rw [hsum, Fin.prod_univ_four]
      simp only [s235_sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.add_sub_cancel,
        Nat.factorial_one, Nat.cast_one, div_one, pow_one]
      rw [show a + 1 + (j + 2) = a + (j + 1) + 1 + 1 by omega, pow_succ, pow_succ, pow_add,
        show j + 2 - 1 = j + 1 by omega]
      field_simp
    rw [hQ]
    have hy : (k + j + 2) * ((k + j + 2) * θ / n) ≤ 9 / 16 := by
      rw [← mul_div_assoc, div_le_iff₀ hn0, hnc]
      have h3k : k + j + 2 ≤ 3 * k := by linarith
      have : (k + j + 2) * ((k + j + 2) * θ) ≤ 9 * k ^ 2 * θ := by
        have : (k + j + 2) * (k + j + 2) ≤ 9 * k ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have hpow : ((n : ℝ) + (k + j + 2) * θ) ^ (a + 1 + (j + 2)) ≤
        (n : ℝ) ^ (a + 1 + (j + 2)) * exp (9 / 16) := by
      have e : (n : ℝ) + (k + j + 2) * θ = n * (1 + (k + j + 2) * θ / n) := by
        field_simp
      rw [e, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + (k + j + 2) * θ / n) ^ (a + 1 + (j + 2))
          ≤ exp ((k + j + 2) * θ / n) ^ (a + 1 + (j + 2)) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := add_one_le_exp ((k + j + 2) * θ / n)
            linarith
        _ = exp (((a + 1 + (j + 2) : ℕ) : ℝ) * ((k + j + 2) * θ / n)) :=
            (exp_natCast_mul _ _).symm
        _ ≤ exp (9 / 16) := by
            refine exp_le_exp.2 ?_
            have : ((a + 1 + (j + 2) : ℕ) : ℝ) = k + j + 2 := by rw [hkdef]; push_cast; ring
            rw [this]; exact hy
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hpow (by positivity)
  have hP0 : 0 ≤ s062P n (s235_sz (a + 1) (j + 2)) θ := s062P_nonneg _ hθ0.le
  have hexp : exp (1 / 16) * exp (9 / 16) ≤ 3 := by
    rw [← exp_add]
    have h1 : exp (1 / 16 + 9 / 16) ≤ exp 1 := exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  unfold s235_KF
  rw [← hεdef, ← hθdef]
  set T : ℝ := (n : ℝ) ^ (a + 1 + (j + 2)) / ((a.factorial : ℝ) * (j + 1).factorial) with hT
  have hT0 : 0 ≤ T := by positivity
  calc (1 + (1 / 2 : ℝ) ^ (2 * (a + 1) - i0) / ε ^ 2) ^ n / ε ^ (2 * (a + 1 + (j + 2))) *
        s062P n (s235_sz (a + 1) (j + 2)) θ
      ≤ exp (1 / 16) / (1 / 2) * (T * exp (9 / 16)) := by
        refine mul_le_mul ?_ hP hP0 (by positivity)
        exact div_le_div₀ (by positivity) hB (by norm_num) hε2
    _ = 2 * (exp (1 / 16) * exp (9 / 16)) * T := by ring
    _ ≤ 2 * 3 * T := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hT0
    _ = 12 * (1 / 2 * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by norm_num)

end params

/-! ## The candidates -/

/-- The probability that a point is a candidate is at least `2^{-(m+2)}`, unless both flags are
set (the type `υ₁`). -/
lemma s235_q_lower {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {fD fE : Bool}
    (hf : ¬ (fD = true ∧ fE = true)) :
    (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 2 * (s235_q fD (k - 1) * s235_q fE (m - 1)) := by
  have hk1 : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hm1 : (1 / 2 : ℝ) ^ (m - 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (m - 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hkpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - 1) := by positivity
  have hmpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m - 1) := by positivity
  have hmm : (1 / 2 : ℝ) ^ m = 1 / 2 * (1 / 2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hkm' : (1 / 2 : ℝ) ^ (m - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmain : (1 / 2 : ℝ) ^ m ≤ s235_q fD (k - 1) * s235_q fE (m - 1) := by
    rw [hmm]
    cases fD <;> cases fE
    · simp only [s235_q, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · simp only [s235_q, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · simp only [s235_q, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · exact absurd ⟨rfl, rfl⟩ hf
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

section params2

variable {a l j n i0 : ℕ}

/-- **The factor of the event of `Z`** is at least `e^{-4}/16`. -/
theorem s235_cand_frac (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hm : a + 1 + (l + 1) = j + 2)
    (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) :
    s235_pi n (a + 1) (j + 2) * (exp (-4) / 16) ≤
      (1 / 2 : ℝ) ^ ((a + 1 + (j + 2)) * (a + 1) + 2 * (j + 2)) *
        (((1 - (1 / 2 : ℝ) ^ (a + 1)) * (1 - (1 / 2 : ℝ) ^ (j + 2))) ^ (n - (a + 1 + (j + 2))) *
            (1 - ((a + 1 + (j + 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2)) -
          ((1 - (1 / 2 : ℝ) ^ (a + 1)) * (1 - (1 / 2 : ℝ) ^ (j + 2)) -
            (1 / 2 : ℝ) ^ 2 * (s235_q fD (a + 1 - 1) * s235_q fE (j + 2 - 1))) ^
              (n - (a + 1 + (j + 2)))) := by
  obtain ⟨-, -, hb1⟩ := s229b_real_facts hk hbig
  have hnc := s229b_n_cast hn
  have hc := s229b_cstar (j := j) hk hl2 hm hn
  have hql := s235_q_lower (k := a + 1) (m := j + 2) (by omega) (by omega) hf
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (1 / 2 : ℝ) ^ 2 *
    (s235_q fD (a + 1 - 1) * s235_q fE (j + 2 - 1)) := ⟨_, rfl⟩
  have hq1 : q ≤ 1 / 4 := by
    rw [hqdef]
    have h1 : s235_q fD (a + 1 - 1) ≤ 1 := by
      unfold s235_q; split_ifs
      · exact pow_le_one₀ (by norm_num) (by norm_num)
      · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1 - 1) := by positivity
        linarith
    have h2 : s235_q fE (j + 2 - 1) ≤ 1 := by
      unfold s235_q; split_ifs
      · exact pow_le_one₀ (by norm_num) (by norm_num)
      · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 2 - 1) := by positivity
        linarith
    have h3 := s235_q_nonneg fD (a + 1 - 1)
    have h4 := s235_q_nonneg fE (j + 2 - 1)
    nlinarith
  unfold s235_pi
  rw [← hqdef] at hql ⊢
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = n - (a + 1 + (j + 2)) := ⟨_, rfl⟩
  rw [← htdef] at hc ⊢
  have hε1 := s229b_eps_pow hk hbig (N := 1) (by omega)
  rw [pow_one] at hε1
  have hεle : 1 - (1 / 2 : ℝ) ^ (a + 1) ≤ 1 := s229b_eps_le_one
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 - (1 / 2 : ℝ) ^ (a + 1) := ⟨_, rfl⟩
  rw [← hεdef] at hε1 hεle ⊢
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ (j + 2) := ⟨_, rfl⟩
  rw [← hxdef] at hc ⊢
  obtain ⟨μ, hμx⟩ : ∃ μ : ℝ, μ = 1 - x := ⟨_, rfl⟩
  rw [← hμx] at hc ⊢
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hx4 : x ≤ 1 / 4 := by
    rw [hxdef]
    calc (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hμ34 : 3 / 4 ≤ μ := by linarith
  have hμ1 : μ ≤ 1 := by linarith
  -- `q ≥ x/4`
  have hqx : x / 4 ≤ q := by
    have : (1 / 2 : ℝ) ^ (j + 2 + 2) = x / 4 := by rw [pow_add, hxdef]; norm_num; ring
    rw [← this]; exact hql
  -- the number of outside points
  have h2m : 2 ^ (j + 2) ≤ n := by
    rw [hn, ← hm, show a + 1 + (l + 1) = l + (a + 1 + 1) by omega, pow_add]
    exact Nat.mul_le_mul_right _ hl1
  have hsmall : 2 * (a + 1 + (j + 2)) ≤ n := by
    have h4 : 6 ≤ 2 ^ (a + 1 + 1) := by
      calc 6 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (a + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : j + 2 ≤ 2 * (a + 1) := by
      have := Nat.lt_two_pow_self (n := l)
      omega
    rw [hn]; nlinarith
  have ht2 : 2 ^ (j + 2) ≤ 2 * t := by omega
  have htx : (1 : ℝ) / 2 ≤ t * x := by
    have h1 : (2 : ℝ) ^ (j + 2) ≤ 2 * t := by exact_mod_cast ht2
    have h2 : (2 : ℝ) ^ (j + 2) * x = 1 := by rw [hxdef, ← mul_pow]; norm_num
    nlinarith
  -- `(1 - q)^t ≤ 8/9`
  have hq0 : 0 ≤ q := by linarith
  have hpow : (1 - q) ^ t ≤ 8 / 9 := by
    have h1 : 1 - q ≤ exp (-q) := by have := add_one_le_exp (-q); linarith
    calc (1 - q) ^ t ≤ exp (-q) ^ t := pow_le_pow_left₀ (by linarith) h1 t
      _ = exp ((t : ℝ) * -q) := (exp_natCast_mul _ _).symm
      _ ≤ exp (-(1 / 8)) := exp_le_exp.2 (by nlinarith)
      _ ≤ 8 / 9 := by
          rw [exp_neg]
          have := add_one_le_exp (1 / 8 : ℝ)
          rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
          linarith
  -- `δ ≤ 1/64`
  have hδ : ((a + 1 + (j + 2) : ℕ) : ℝ) * x ≤ 1 / 64 := by
    have h1 : ((a + 1 + (j + 2) : ℕ) : ℝ) ≤ n / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (a + 1 + (j + 2)) * 2 ≤ n)
    have h3 : ((a + 1 + (j + 2) : ℕ) : ℝ) ≤ 3 * ((a + 1 : ℕ) : ℝ) := by
      have : j + 2 ≤ 2 * (a + 1) := by
        have := Nat.lt_two_pow_self (n := l)
        omega
      exact_mod_cast (by omega : a + 1 + (j + 2) ≤ 3 * (a + 1))
    have h4 : x ≤ (1 / 2 : ℝ) ^ (a + 1) := by
      rw [hxdef]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h5 : (2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (a + 1) = 1 := by rw [← mul_pow]; norm_num
    have h6 : (0 : ℝ) < (1 / 2 : ℝ) ^ (a + 1) := by positivity
    have h7 : ((a + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a + 1) ≤ 1 / 6144 := by nlinarith
    have h8 : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- `(P - q)^t ≤ P^t (1 - q)^t`
  have hP0 : 0 ≤ ε * μ - q := by nlinarith
  have hPq : (ε * μ - q) ^ t ≤ (ε * μ) ^ t * (1 - q) ^ t := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hP0 ?_ t
    have : ε * μ ≤ 1 := by nlinarith
    nlinarith
  have hεμ0 : 0 ≤ (ε * μ) ^ t := by
    have : 0 ≤ ε * μ := by nlinarith
    positivity
  have hεt0 : 0 ≤ ε ^ t := by
    have : 0 ≤ ε := by linarith
    positivity
  have hmain : ε ^ t * (exp (-4) / 16) ≤
      (ε * μ) ^ t * (1 - ((a + 1 + (j + 2) : ℕ) : ℝ) * x) - (ε * μ - q) ^ t := by
    have h1 : (ε * μ) ^ t * (1 / 16) ≤
        (ε * μ) ^ t * (1 - ((a + 1 + (j + 2) : ℕ) : ℝ) * x) - (ε * μ - q) ^ t := by
      have : (ε * μ) ^ t * (1 - q) ^ t ≤ (ε * μ) ^ t * (8 / 9) :=
        mul_le_mul_of_nonneg_left hpow hεμ0
      nlinarith
    refine le_trans ?_ h1
    rw [mul_pow]
    have : ε ^ t * exp (-4) ≤ ε ^ t * μ ^ t := mul_le_mul_of_nonneg_left hc hεt0
    linarith
  calc (1 / 2 : ℝ) ^ ((a + 1 + (j + 2)) * (a + 1) + 2 * (j + 2)) * ε ^ t * (exp (-4) / 16)
      = (1 / 2 : ℝ) ^ ((a + 1 + (j + 2)) * (a + 1) + 2 * (j + 2)) *
          (ε ^ t * (exp (-4) / 16)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)

/-- **The lower bound for `P(Z ≠ 0)`** at `n = k 2^{k+1}`, `m = k + l + 1`. -/
theorem s235_Z_pos (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ a + 1)
    (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) :
    exp (-12) / 8192 ≤
      pr (1 / 2) (fun x => s235_Z fD fE n (a + 1) (a + 1 + l + 1) x ≠ 0) := by
  have hl : l + 1 ≤ a + 1 := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hl8 : l + 8 ≤ a + 1 := by
    by_cases h : 3 ≤ l
    · have : l + 8 ≤ (l + 1) ^ 2 := by nlinarith
      omega
    · omega
  obtain ⟨j, hj⟩ : ∃ j, a + 1 + l + 1 = j + 2 := ⟨a + 1 + l - 1, by omega⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 + (l + 8) = a + 1 := ⟨a + 1 - (l + 8), by omega⟩
  rw [hj]
  have hm : a + 1 + (l + 1) = j + 2 := by omega
  have hjk : j + 2 ≤ 2 * (a + 1) := by omega
  have hk1 : 1 ≤ a + 1 := by omega
  have hm1 : 1 ≤ j + 2 := by omega
  have hnn : 2 * (a + 1) + (j + 2) ≤ n := by
    have : 4 ≤ 2 ^ (a + 1 + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (a + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hn]; nlinarith
  have hfirst := s235_first (j := j) hk hbig hl1 hl3 hm hn
  have hfrac := s235_cand_frac (j := j) hk hbig hl1 hl2 hm hn hf
  have hSA := s229b_SA_le (j := j) hk hbig hl1 hjk hn hi0
  have hKF := s235_KF_le (j := j) hk hbig hl1 hl2 hjk hn hi0
  have hsec := s235_second (n := n) hk1 hm1 hnn i0
  have hpz := s235_pz (n := n) fD fE (a + 1) (j + 2)
  have hZ := s235_ex_Z_ge (n := n) hk1 hm1 fD fE
  have hSA0 : 0 ≤ s229b_SA n (a + 1) (j + 2) i0 := by
    unfold s229b_SA
    refine Finset.sum_nonneg fun i _ => ?_
    have := s229b_eps_pos hk1
    have : 0 < (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ (a + 1) := by positivity
    positivity
  have hkm : (((a + 1) * (j + 2) : ℕ) : ℝ) ≤ (((j + 2) * (j + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (j + 2) (by omega : a + 1 ≤ j + 2)
  have hmm : (((a + 1) * (j + 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := by
    have h1 : (j + 2) * (j + 2) ≤ 2 ^ (j + 2) := by
      have := s229b_sq_le_two_pow (j + 1) (by omega)
      calc (j + 2) * (j + 2) = (j + 1 + 1) ^ 2 := by ring
        _ ≤ 2 ^ (j + 1) := this
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (((j + 2) * (j + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ (j + 2) = 1 := by
      rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2) := by positivity
    nlinarith
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s235_sz (a + 1) (j + 2))).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s235_pi n (a + 1) (j + 2) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s235_Z fD fE n (a + 1) (j + 2) x ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s235_Y n (a + 1) (j + 2) x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨EZ, hEZdef⟩ : ∃ EZ : ℝ, EZ = ex (1 / 2) (s235_Z fD fE n (a + 1) (j + 2)) := ⟨_, rfl⟩
  obtain ⟨SA, hSAdef⟩ : ∃ SA : ℝ, SA = s229b_SA n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨KM, hKMdef⟩ : ∃ KM : ℝ, KM = (((a + 1) * (j + 2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨MM, hMMdef⟩ : ∃ MM : ℝ, MM = (((j + 2) * (j + 2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (1 / 2 : ℝ) ^ (j + 2) := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s235_KF n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (1 / 2 : ℝ) ^ ((a + 1 + (j + 2)) * (a + 1) + 2 * (j + 2)) *
        (((1 - (1 / 2 : ℝ) ^ (a + 1)) * (1 - (1 / 2 : ℝ) ^ (j + 2))) ^ (n - (a + 1 + (j + 2))) *
            (1 - ((a + 1 + (j + 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2)) -
          ((1 - (1 / 2 : ℝ) ^ (a + 1)) * (1 - (1 / 2 : ℝ) ^ (j + 2)) -
            (1 / 2 : ℝ) ^ 2 * (s235_q fD (a + 1 - 1) * s235_q fE (j + 2 - 1))) ^
              (n - (a + 1 + (j + 2)))) := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hsec
  rw [← hNdef, ← hLdef, ← hEZdef] at hZ
  rw [← hLdef, ← hπdef] at hfrac
  rw [← hPdef, ← hS2def, ← hEZdef] at hpz
  rw [← hPdef]
  rw [← hS2def, ← hSAdef, ← hKMdef, ← hXdef, ← hKFdef] at hsec
  rw [← hSAdef, ← hMMdef] at hSA
  rw [← hSAdef] at hSA0
  rw [← hKMdef, ← hMMdef] at hkm
  rw [← hKMdef, ← hXdef] at hmm
  rw [← hKFdef, ← hNdef] at hKF
  have hπ0 : 0 ≤ pp := by rw [hπdef]; exact s235_pi_nonneg hk1
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  have hKM0 : 0 ≤ KM := by rw [hKMdef]; exact Nat.cast_nonneg _
  clear hNdef hπdef hPdef hS2def hEZdef hSAdef hKMdef hMMdef hXdef hKFdef hLdef
  -- `E[Y²] ≤ 3a + 24a²`
  have hS : S2 ≤ 3 * (N * pp) + 24 * (N * pp) ^ 2 := by
    have hKS : KM * SA ≤ 1 := (mul_le_mul_of_nonneg_right hkm hSA0).trans hSA
    have h1 : pp * (1 + KM * X + KM * SA) ≤ 3 * pp := by nlinarith
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (24 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc S2 ≤ N * (pp * (1 + KM * X + KM * SA) + pp ^ 2 * KF) := hsec
      _ ≤ N * (3 * pp + pp ^ 2 * (24 * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hEZ : N * pp * (exp (-4) / 16) ≤ EZ := by
    calc N * pp * (exp (-4) / 16) = N * (pp * (exp (-4) / 16)) := by ring
      _ ≤ N * L := mul_le_mul_of_nonneg_left hfrac hN0
      _ ≤ EZ := hZ
  have hmain : (N * pp * (exp (-4) / 16)) ^ 2 ≤ (3 * (N * pp) + 24 * (N * pp) ^ 2) * P := by
    calc (N * pp * (exp (-4) / 16)) ^ 2 ≤ EZ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hEZ 2
      _ ≤ S2 * P := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s229b_final (a := N * pp) (c := exp (-4) / 16) (P := P) (e0 := exp (-4) / 8)
    (c0 := exp (-4) / 16) (by positivity) hfirst (by positivity) le_rfl hmain
  refine le_trans ?_ hfin
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    linarith
  have he12 : exp (-12) = exp (-4) * exp (-4) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  rw [le_div_iff₀ (by positivity), he12]
  have : exp (-4) * exp (-4) ^ 2 / 8192 * (3 + 24 * (exp (-4) / 8)) ≤
      exp (-4) * exp (-4) ^ 2 / 8192 * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end params2

end Modal.S235
