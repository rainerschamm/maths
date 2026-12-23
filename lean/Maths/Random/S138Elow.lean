import Maths.Random.S138First

/-!
# S138, part 6: the first moment

Theorem 138 (book: appendix A1), the first moment, analytically (the book: numerically, the
exponent `0.355 L`):

* `s138_Elow`: `E_low ≥ e^{L/3 - 50(1 + ln L)}`. With `ξ = n 2^{-r} = ρL`, the factors are grouped
  as in the book: `C(n,r) 2^{-r·r}`, `C(n,r-1) 2^{-r(r-1)}` with `x = 2^{-r}` (`nx = ρL`),
  `C(n,r) 2^{-(r-1)r}`, `C(n,r+1) 2^{-(r-1)(r+1)}` with `x = 2^{-(r-1)}` (`nx = 2ρL`),
  `C(n,v) 2^{-(r+1)v}` with `x = 2^{-(r+1)}` (`nx = ρL/2`); each is at least
  `e^{s(1 + ln(nx/L)) - ln(2es)}` (`s062_T_ge`, as `v ≤ L`), and `e₀ⁿ ≥ e^{-5ρL - 3}`. The exponent
  is `L(ln 2 + 5(1 + ln ρ - ρ)) - O(1 + ln L) ≥ L/3 - O(1 + ln L)` on `ρ ∈ [1/√2, √2]`.
* `s138_tendsto`: `E_low → ∞`.
-/

namespace Modal.Random

open Finset Filter Topology

set_option maxHeartbeats 1600000 in
/-- **The first moment.** -/
theorem s138_Elow (P : Fin 5 → Fin 5 × Fin 5) (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) : ∀ᶠ n : ℕ in atTop,
    Real.exp (1 / 3 * s059L n - 50 * (1 + Real.log (s059L n))) ≤
      s062Elow (1 / 2) (s138D P n (s n)) (s138α (s138r n) (s138v n)) (s138ι n) := by
  filter_upwards [s138_sizes, s138_ι_tendsto.eventually (lt_mem_nhds
    (by norm_num : (1 / 2 : ℝ) < 1))] with n hs' hι
  obtain ⟨hL, hn, hnL, hr2, hr1L, hr3, c4, c5, hv1, hv1', hv2, -⟩ := hs'
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  obtain ⟨hPc, hE0⟩ := s138_vec_facts (hs n)
  set L := s059L n
  set r := s138r n
  set v := s138v n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r := by omega
  have hrr : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hr1' : 1 ≤ r - 1 := by omega
  set y : ℝ := (1 / 2 : ℝ) ^ r with hy
  set z : ℝ := (1 / 2 : ℝ) ^ (r - 1) with hz
  set w : ℝ := (1 / 2 : ℝ) ^ (r + 1) with hw
  set q : ℝ := (1 / 2 : ℝ) ^ v with hqdef
  have hzy : z = 2 * y := by
    rw [hy, hz, show r = r - 1 + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]; ring
  have hwy : w = y / 2 := by rw [hw, hy, pow_succ]; ring
  have hy0 : 0 ≤ y := by positivity
  set ρ : ℝ := n * y / L with hρ
  have hny : (n : ℝ) * y = ρ * L := by rw [hρ]; field_simp
  have hρ1 : √2 / 2 ≤ ρ := by rw [hρ, le_div_iff₀ hL0]; linarith
  have hρ2 : ρ ≤ √2 := by rw [hρ, div_le_iff₀ hL0]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hnz : (n : ℝ) * z = 2 * ρ * L := by rw [hzy]; linarith
  have hnw : (n : ℝ) * w = ρ / 2 * L := by rw [hwy]; linarith
  -- `q ≤ 2/n`
  have hq2 : (n : ℝ) * q ≤ 2 := by
    have h1 := s062_half_pow_le (i := v) (x := L - 1) hv1'
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    have h2 : (n : ℝ) * (2 : ℝ) ^ (-(L - 1)) = 2 := by
      rw [show -(L - 1) = -L + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one,
        ← s062_inv_n hn]
      field_simp
    exact (mul_le_mul_of_nonneg_left h1 hn0.le).trans h2.le
  have hq0 : 0 ≤ q := by positivity
  -- sizes
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ L → 2 * s ^ 2 ≤ n := fun s hs => by
    have : (2 * s ^ 2 : ℝ) ≤ n := by
      have h1 : (s : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      have h2 : L ^ 2 ≤ L ^ 3 := by nlinarith
      nlinarith
    exact_mod_cast this
  have hrL : (r : ℝ) ≤ L := by linarith
  have hr1L : ((r - 1 : ℕ) : ℝ) ≤ L := by rw [hrr]; linarith
  have hrpL : ((r + 1 : ℕ) : ℝ) ≤ L := by push_cast; linarith
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  -- the five factors
  have F1 := s062_T_ge (n := n) (s := r) (x := y) (ρ := ρ) (L := L) hy0 hr1 (hsn r hrL) hρ0
    hny hrL
  have F2 := s062_T_ge (n := n) (s := r - 1) (x := y) (ρ := ρ) (L := L) hy0 hr1'
    (hsn _ hr1L) hρ0 hny hr1L
  have F3 := s062_T_ge (n := n) (s := r) (x := z) (ρ := 2 * ρ) (L := L) (by positivity) hr1
    (hsn r hrL) (by positivity) hnz hrL
  have F4 := s062_T_ge (n := n) (s := r + 1) (x := z) (ρ := 2 * ρ) (L := L) (by positivity)
    (by omega) (hsn _ hrpL) (by positivity) hnz hrpL
  have F5 := s062_T_ge (n := n) (s := v) (x := w) (ρ := ρ / 2) (L := L) (by positivity) hv1
    (hsn v hv2) (by positivity) hnw hv2
  -- `e₀ⁿ`
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hyL : (n : ℝ) * y ≤ 2 * L := by nlinarith
  have hy2 : y ≤ 1 / 8 := by
    have : (n : ℝ) * y ≤ n * (1 / 8) := by nlinarith
    exact le_of_mul_le_mul_left this hn0
  have hq12 : q ≤ 1 / 2 := by
    have : (n : ℝ) * q ≤ n * (1 / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hn0
  have ey := s062_one_sub_pow_ge' hy0 (by linarith) n
  have ez := s062_one_sub_pow_ge' (x := z) (by positivity) (by linarith) n
  have ew := s062_one_sub_pow_ge' (x := w) (by positivity) (by linarith) n
  have eq := s062_one_sub_pow_ge' hq0 hq12 n
  have hsq : (n : ℝ) * (2 * y ^ 2) * 2 + n * (2 * z ^ 2) + n * (2 * w ^ 2) * 2 +
      n * (2 * q ^ 2) ≤ 1 := by
    rw [hzy, hwy]
    have hL2 : 240 * L ^ 2 ≤ 64 * L ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg L) (by linarith : 0 ≤ 64 * L - 240)]
    have hyy : ((n : ℝ) * y) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hyL 2
    have hqq : ((n : ℝ) * q) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hq2 2
    have a1 : (n : ℝ) * ((n : ℝ) * y ^ 2 * 60) ≤ n * 1 := by nlinarith
    have a2 : (n : ℝ) * ((n : ℝ) * q ^ 2 * 8) ≤ n * 1 := by nlinarith
    have b1 := le_of_mul_le_mul_left a1 hn0
    have b2 := le_of_mul_le_mul_left a2 hn0
    have e : (n : ℝ) * (2 * y ^ 2) * 2 + n * (2 * (2 * y) ^ 2) + n * (2 * (y / 2) ^ 2) * 2 +
        n * (2 * q ^ 2) = 13 * (n * y ^ 2) + 2 * (n * q ^ 2) := by ring
    rw [e]; linarith
  have he0n : Real.exp (-(5 * ρ * L) - 3) ≤ s062e0 (1 - 1 / 2) (s n) s138rq ^ n := by
    rw [hE0]
    simp only [mul_pow]
    calc Real.exp (-(5 * ρ * L) - 3)
        ≤ Real.exp (-(n * (y + 2 * y ^ 2))) * Real.exp (-(n * (y + 2 * y ^ 2))) *
            Real.exp (-(n * (z + 2 * z ^ 2))) * Real.exp (-(n * (w + 2 * w ^ 2))) *
            Real.exp (-(n * (w + 2 * w ^ 2))) * Real.exp (-(n * (q + 2 * q ^ 2))) := by
          simp only [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith
      _ ≤ _ := by
          have h1 : 0 ≤ 1 - y := by linarith
          have h2 : 0 ≤ 1 - z := by rw [hzy]; linarith
          have h3 : 0 ≤ 1 - w := by rw [hwy]; linarith
          gcongr
  -- assembling
  have hcfg := s062_card_cfg_ge (s n) hn
  have hsum := s138_sum (hs n) hr1
  have hsumR : ∑ a, ((s n) a : ℝ) = ((∑ a, (s n) a : ℕ) : ℝ) := by push_cast; rfl
  have huL : ((∑ a, (s n) a : ℕ) : ℝ) ≤ 5 * L := by
    rw [hsum]; push_cast; linarith
  have hfr : 1 / 2 ≤ 1 - (∑ a, ((s n) a : ℝ)) ^ 2 / n := by
    rw [hsumR]
    have h0 : (0 : ℝ) ≤ ((∑ a, (s n) a : ℕ) : ℝ) := by positivity
    have h1 : ((∑ a, (s n) a : ℕ) : ℝ) ^ 2 ≤ (5 * L) ^ 2 := pow_le_pow_left₀ h0 huL 2
    have h2 : (5 * L) ^ 2 * 2 ≤ 64 * L ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg L) (by linarith : 0 ≤ 64 * L - 50)]
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  have hprod : (∏ a, (n.choose ((s n) a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s138α r v =
      ((n.choose r : ℝ) * y ^ r) * ((n.choose (r - 1) : ℝ) * y ^ (r - 1)) *
        ((n.choose r : ℝ) * z ^ r) * ((n.choose (r + 1) : ℝ) * z ^ (r + 1)) *
        ((n.choose v : ℝ) * w ^ v) := by
    have e2 : (1 - 1 / 2 : ℝ) ^ s138α r v = y ^ r * y ^ (r - 1) * z ^ r * z ^ (r + 1) *
        w ^ v := by
      rw [hy, hz, hw, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add, ← pow_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      congr 1; unfold s138α
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk]; simp only [Nat.add_sub_cancel]; ring
    rw [hPc, e2]; ring
  have hιe : (1 - 1 / 2 : ℝ) ^ s138α r v * s138ι n * s062e0 (1 - 1 / 2) (s n) s138rq ^ n ≤
      (1 - 1 / 2 : ℝ) ^ s138α r v * s138ι n * s062e0 (1 - 1 / 2) (s n) s138rq ^
        (n - ∑ a, (s n) a) := by
    have h0 := s062e0_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s n) s138rq
    have h1 := s062e0_le_one (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s n) s138rq
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (Nat.sub_le _ _))
      (mul_nonneg (by positivity) (by linarith))
  -- the exponent
  set ℓ := Real.log L
  have hlg1 := s121_lg (s := (r : ℝ)) (L := L) (by linarith) (by linarith) hrL
  have hr2R : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hlg2 := s121_lg (s := ((r - 1 : ℕ) : ℝ)) (L := L) (by rw [hrr]; linarith) (by linarith)
    hr1L
  have hlg4 := s121_lg (s := ((r + 1 : ℕ) : ℝ)) (L := L) (by push_cast; linarith)
    (by linarith) hrpL
  have hlg5 := s121_lg (s := (v : ℝ)) (L := L) hvR (by linarith) hv2
  have hm := s138_main hρ1 hρ2
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
  have hlρ1 := Real.log_le_log (by positivity) hρ1
  have hlρ2 := Real.log_le_log hρ0 hρ2
  rw [e1] at hlρ1
  rw [s062_log_sqrt2] at hlρ2
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  have e2ρ : Real.log (2 * ρ) = Real.log 2 + Real.log ρ := Real.log_mul (by norm_num) hρ0.ne'
  have eρ2 : Real.log (ρ / 2) = Real.log ρ - Real.log 2 := Real.log_div hρ0.ne' (by norm_num)
  have hX := s138_exp (L := L) (ℓ := ℓ) (r := r) (v := v) (a1 := 1 + Real.log ρ)
    (a2 := 1 + Real.log (2 * ρ)) (a3 := 1 + Real.log (ρ / 2)) (ρ := ρ) hL0.le hℓ hr3 hv1'
    hv2 (by linarith) (by linarith) (by rw [e2ρ]; linarith) (by rw [e2ρ]; linarith)
    (by rw [eρ2]; linarith) (by rw [eρ2]; linarith) hm
  rw [hrr] at F2 hlg2
  push_cast at F4 hlg4
  set Y := (r * (1 + Real.log ρ) - Real.log (2 * Real.exp 1 * r)) +
    ((r - 1) * (1 + Real.log ρ) - Real.log (2 * Real.exp 1 * (r - 1))) +
    (r * (1 + Real.log (2 * ρ)) - Real.log (2 * Real.exp 1 * r)) +
    ((r + 1) * (1 + Real.log (2 * ρ)) - Real.log (2 * Real.exp 1 * (r + 1))) +
    (v * (1 + Real.log (ρ / 2)) - Real.log (2 * Real.exp 1 * v)) + (-(5 * ρ * L) - 3)
  have hY : 1 / 3 * L - 50 * (1 + ℓ) + Real.log 4 ≤ Y := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    simp only [Y]
    linarith
  have hexpY : Real.exp Y = Real.exp (r * (1 + Real.log ρ) -
      Real.log (2 * Real.exp 1 * r)) * Real.exp ((r - 1) * (1 + Real.log ρ) -
      Real.log (2 * Real.exp 1 * (r - 1))) * Real.exp (r * (1 + Real.log (2 * ρ)) -
      Real.log (2 * Real.exp 1 * r)) * Real.exp ((r + 1) * (1 + Real.log (2 * ρ)) -
      Real.log (2 * Real.exp 1 * (r + 1))) * Real.exp (v * (1 + Real.log (ρ / 2)) -
      Real.log (2 * Real.exp 1 * v)) * Real.exp (-(5 * ρ * L) - 3) := by
    simp only [Y, Real.exp_add]
  have hP : Real.exp Y ≤ ((n.choose r : ℝ) * y ^ r) * ((n.choose (r - 1) : ℝ) * y ^ (r - 1)) *
      ((n.choose r : ℝ) * z ^ r) * ((n.choose (r + 1) : ℝ) * z ^ (r + 1)) *
      ((n.choose v : ℝ) * w ^ v) * s062e0 (1 - 1 / 2) (s n) s138rq ^ n := by
    rw [hexpY]
    gcongr
  have hιpos : 1 / 2 < s138ι n := hι
  have hcard0 : (0 : ℝ) ≤ ∏ a, (n.choose ((s n) a) : ℝ) := by positivity
  have hpow0 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s138α r v := by positivity
  have he00 : (0 : ℝ) ≤ s062e0 (1 - 1 / 2) (s n) s138rq ^ n :=
    pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _
  unfold s062Elow
  change _ ≤ ((s062Cfg n (s n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s138α r v * s138ι n *
    s062e0 (1 - 1 / 2) (s n) s138rq ^ (n - ∑ a, (s n) a))
  calc Real.exp (1 / 3 * L - 50 * (1 + ℓ))
      = 1 / 4 * Real.exp (1 / 3 * L - 50 * (1 + ℓ) + Real.log 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
    _ ≤ 1 / 4 * Real.exp Y := by gcongr
    _ ≤ (1 / 2) * (1 / 2) * ((∏ a, (n.choose ((s n) a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s138α r v *
          s062e0 (1 - 1 / 2) (s n) s138rq ^ n) := by
        have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 2))
        rw [hprod]; linarith
    _ ≤ (1 - (∑ a, ((s n) a : ℝ)) ^ 2 / n) * s138ι n *
          ((∏ a, (n.choose ((s n) a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s138α r v *
          s062e0 (1 - 1 / 2) (s n) s138rq ^ n) := by
        gcongr
    _ = ((∏ a, (n.choose ((s n) a) : ℝ)) * (1 - (∑ a, ((s n) a : ℝ)) ^ 2 / n)) *
          ((1 - 1 / 2 : ℝ) ^ s138α r v * s138ι n *
          s062e0 (1 - 1 / 2) (s n) s138rq ^ n) := by ring
    _ ≤ ((s062Cfg n (s n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s138α r v * s138ι n *
          s062e0 (1 - 1 / 2) (s n) s138rq ^ (n - ∑ a, (s n) a)) := by
        gcongr

/-- **The first moment tends to infinity.** -/
theorem s138_tendsto (P : Fin 5 → Fin 5 × Fin 5) (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) :
    Tendsto (fun n => s062Elow (1 / 2) (s138D P n (s n)) (s138α (s138r n) (s138v n))
      (s138ι n)) atTop atTop :=
  s123_tendsto (a := 1 / 3) (b := 50) (by norm_num) (by norm_num) (s138_Elow P s hs)

end Modal.Random
