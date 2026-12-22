import Maths.Random.S231Moment
import Maths.Random.S235Lim

/-!
# S231, part 2: the moments at `n = 2 k 2^k` with `m = k + ⌊log₂ k⌋ + 1`

Throughout: `k = a + 1`, `l = ⌊log₂ k⌋` (so `2^l ≤ k < 2^{l+1}`), `m = k + l + 1 = j + 2`,
`n = k 2^{k+1}`, `i₀ = k - l - 8`, and `k ≥ 64`, `6144 k⁶ ≤ 2^k` (the parameters of Theorems 229
and 235 in Lean). With `N` the number of configurations and `π = P(F_ω)`:

* `s231_cM_le`, `s231_cS_le`: the factors of the close pairs, `c_M ≤ 10 m²`, `c_S ≤ 16`;
* `s231_window`: `E[Y] = N π ≥ e^{-4}/8` and `E[Y²] ≤ 27 E[Y] + 24 E[Y]²` (with `s235_first`,
  `s229b_SA_le`, `s235_KF_le` of Theorems 229 and 235);
* `s231_Zfrac`: `(1 - 2^{-(m-1)})^{n-k-m} ≥ e^{-12}`, so `E[Z] ≥ e^{-12} E[Y]`;
* `s231_Z_pos`: `P(Z ≠ 0) ≥ e^{-28}/224`, for both types.
-/

namespace Modal.S231

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235

/-- `c_M ≤ 10 m²` at `n = k 2^{k+1}`. -/
lemma s231_cM_le {n k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hn : n = k * 2 ^ (k + 1)) :
    s231_cM n k m ≤ 10 * ((m * m : ℕ) : ℝ) := by
  have hnc := s229b_n_cast hn
  have hε := s229b_eps_pos hk
  have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hpow : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKM : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hX : (n : ℝ) * ((1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) ≤ 8 * k := by
    rw [← mul_div_assoc, div_le_iff₀ hε]
    have e : (n : ℝ) * (1 / 2 : ℝ) ^ (k - 1) = 4 * k := by
      rw [hnc, hpow]; linear_combination 4 * (k : ℝ) * h2
    rw [e]; nlinarith
  unfold s231_cM
  push_cast
  have h1 : (k : ℝ) * ((k : ℝ) + m +
      (n : ℝ) * ((1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k))) ≤ (k : ℝ) * (10 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (k : ℝ) * (10 * m) ≤ (m : ℝ) * (10 * m) :=
    mul_le_mul_of_nonneg_right hKM (by linarith)
  linarith

/-- `c_S ≤ 16` at `n = k 2^{k+1}`. -/
lemma s231_cS_le {n k m : ℕ} (f : Bool) (hk : 1 ≤ k) (hkm : k ≤ m) (hm2 : m * m ≤ 2 ^ m)
    (hn : n = k * 2 ^ (k + 1)) : s231_cS f n k m ≤ 16 := by
  have hnc := s229b_n_cast hn
  have hε := s229b_eps_pos hk
  have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2m : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hpm : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have hpk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hpowm : (1 / 2 : ℝ) ^ (m - 1) = 2 * (1 / 2 : ℝ) ^ m := by
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKM : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hMM : (m : ℝ) * m ≤ (2 : ℝ) ^ m := by exact_mod_cast hm2
  have hkm2 : (k : ℝ) * m ≤ (2 : ℝ) ^ m := le_trans (by nlinarith) hMM
  have hkk2 : (k : ℝ) * k ≤ (2 : ℝ) ^ m := le_trans (by nlinarith) hMM
  cases f
  · simp only [s231_cS, Bool.false_eq_true, ↓reduceIte]
    have hpow : (1 / 2 : ℝ) ^ (k + m - 2) = 4 * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m) := by
      obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
      rw [show b + 1 + (c + 1) - 2 = b + c by omega, pow_add, pow_succ, pow_succ]; ring
    rw [← mul_div_assoc, div_le_iff₀ hε]
    have e : ((k * n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + m - 2) =
        8 * ((k : ℝ) * k * (1 / 2 : ℝ) ^ m) := by
      push_cast
      rw [hnc, hpow]; linear_combination 8 * (k : ℝ) * k * (1 / 2 : ℝ) ^ m * h2
    have h3 : (k : ℝ) * k * (1 / 2 : ℝ) ^ m ≤ 1 := by
      calc (k : ℝ) * k * (1 / 2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hkk2 hpm.le
        _ = 1 := h2m
    rw [e]; nlinarith
  · simp only [s231_cS, ↓reduceIte]
    push_cast
    rw [hpowm]
    have h3 : (k : ℝ) * m * (1 / 2 : ℝ) ^ m ≤ 1 := by
      calc (k : ℝ) * m * (1 / 2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hkm2 hpm.le
        _ = 1 := h2m
    nlinarith

/-- The final arithmetic. -/
lemma s231_final {a c P e0 c0 : ℝ} (he0 : 0 < e0) (ha : e0 ≤ a) (hc0 : 0 ≤ c0) (hc : c0 ≤ c)
    (h : (a * c) ^ 2 ≤ (27 * a + 24 * a ^ 2) * P) :
    e0 * c0 ^ 2 / (27 + 24 * e0) ≤ P := by
  have ha0 : 0 < a := lt_of_lt_of_le he0 ha
  have h1 : a * c ^ 2 ≤ (27 + 24 * a) * P := by
    have : a * (a * c ^ 2) ≤ a * ((27 + 24 * a) * P) := by nlinarith
    exact le_of_mul_le_mul_left this ha0
  have h2 : c0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc0 hc 2
  rw [div_le_iff₀ (by positivity)]
  have h3 : a * c0 ^ 2 ≤ (27 + 24 * a) * P := (mul_le_mul_of_nonneg_left h2 ha0.le).trans h1
  have hP : 0 ≤ P := by
    by_contra hneg
    push Not at hneg
    have : (27 + 24 * a) * P < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith [mul_nonneg ha0.le (sq_nonneg c0)]
  nlinarith [mul_nonneg hP (sub_nonneg.2 ha), mul_nonneg (sq_nonneg c0) (sub_nonneg.2 ha),
    mul_nonneg (mul_nonneg hP he0.le) (sub_nonneg.2 ha), sq_nonneg c0]

section params

variable {a l j n : ℕ}

/-- `(1 - 2^{-(m-1)})^{n-k-m} ≥ e^{-12}`. -/
lemma s231_Zfrac (hk : 64 ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hm : a + 1 + (l + 1) = j + 2)
    (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) :
    exp (-12) ≤ (1 - (1 / 2 : ℝ) ^ (j + 2 - 1)) ^ (n - (a + 1 + (j + 2))) := by
  have h := s229b_cstar (k := a + 1) (l := l) (j := j) (n := n) hk hl2 hm hn
  set x : ℝ := (1 / 2 : ℝ) ^ (j + 2) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 4 := by
    calc x ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have e : (1 / 2 : ℝ) ^ (j + 2 - 1) = 2 * x := by
    rw [hx, show j + 2 - 1 = j + 1 by omega, pow_succ (1 / 2 : ℝ) (j + 1)]; ring
  rw [e]
  have h3 : (1 - x) ^ 3 ≤ 1 - 2 * x := by nlinarith [mul_pos hx0 hx0]
  have he : exp (-12) = exp (-4) ^ 3 := by
    rw [← exp_natCast_mul]; norm_num
  calc exp (-12) = exp (-4) ^ 3 := he
    _ ≤ ((1 - x) ^ (n - (a + 1 + (j + 2)))) ^ 3 := pow_le_pow_left₀ (exp_pos _).le h 3
    _ = ((1 - x) ^ 3) ^ (n - (a + 1 + (j + 2))) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (1 - 2 * x) ^ (n - (a + 1 + (j + 2))) :=
        pow_le_pow_left₀ (pow_nonneg (by linarith) 3) h3 _

/-- **The moments of `Y` in the window**: `E[Y] = N π ≥ e^{-4}/8` and
`E[Y²] ≤ 27 E[Y] + 24 E[Y]²`. -/
theorem s231_window (f : Bool) (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ a + 1)
    (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) :
    exp (-4) / 8 ≤ ((s062Cfg n (s235_sz (a + 1) (a + 1 + l + 1))).card : ℝ) *
        s235_pi n (a + 1) (a + 1 + l + 1) ∧
      ex (1 / 2) (fun x => s231_Y f n (a + 1) (a + 1 + l + 1) x ^ 2) ≤
        27 * (((s062Cfg n (s235_sz (a + 1) (a + 1 + l + 1))).card : ℝ) *
          s235_pi n (a + 1) (a + 1 + l + 1)) +
        24 * (((s062Cfg n (s235_sz (a + 1) (a + 1 + l + 1))).card : ℝ) *
          s235_pi n (a + 1) (a + 1 + l + 1)) ^ 2 := by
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
  have hnn : 2 * (a + 1) + (j + 2) + 1 ≤ n := by
    have : 8 ≤ 2 ^ (a + 1 + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (a + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hn]; nlinarith
  have hfirst := s235_first (j := j) hk hbig hl1 hl3 hm hn
  have hSA := s229b_SA_le (j := j) hk hbig hl1 hjk hn hi0
  have hKF := s235_KF_le (j := j) hk hbig hl1 hl2 hjk hn hi0
  have hsec := s231_second (n := n) (f := f) hk1 hm1 hnn i0
  have hSA0 : 0 ≤ s229b_SA n (a + 1) (j + 2) i0 := by
    unfold s229b_SA
    refine Finset.sum_nonneg fun i _ => ?_
    have := s229b_eps_pos hk1
    have : 0 < (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ (a + 1) := by positivity
    positivity
  have hm2 : (j + 2) * (j + 2) ≤ 2 ^ (j + 2) := by
    have := s229b_sq_le_two_pow (j + 1) (by omega)
    calc (j + 2) * (j + 2) = (j + 1 + 1) ^ 2 := by ring
      _ ≤ 2 ^ (j + 1) := this
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcM := s231_cM_le (n := n) (k := a + 1) (m := j + 2) hk1 (by omega) hn
  have hcS := s231_cS_le (n := n) (k := a + 1) (m := j + 2) f hk1 (by omega) hm2 hn
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s235_sz (a + 1) (j + 2))).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s235_pi n (a + 1) (j + 2) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ,
      S2 = ex (1 / 2) (fun x => s231_Y f n (a + 1) (j + 2) x ^ 2) := ⟨_, rfl⟩
  obtain ⟨SA, hSAdef⟩ : ∃ SA : ℝ, SA = s229b_SA n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨MM, hMMdef⟩ : ∃ MM : ℝ, MM = (((j + 2) * (j + 2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s235_KF n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨cM, hcMdef⟩ : ∃ cM : ℝ, cM = s231_cM n (a + 1) (j + 2) := ⟨_, rfl⟩
  obtain ⟨cS, hcSdef⟩ : ∃ cS : ℝ, cS = s231_cS f n (a + 1) (j + 2) := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hsec ⊢
  rw [← hS2def, ← hSAdef, ← hKFdef, ← hcMdef, ← hcSdef] at hsec
  rw [← hS2def]
  rw [← hSAdef, ← hMMdef] at hSA
  rw [← hSAdef] at hSA0
  rw [← hKFdef, ← hNdef] at hKF
  rw [← hcMdef, ← hMMdef] at hcM
  rw [← hcSdef] at hcS
  have hπ0 : 0 ≤ pp := by rw [hπdef]; exact s235_pi_nonneg hk1
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  clear hNdef hπdef hS2def hSAdef hMMdef hKFdef hcMdef hcSdef
  refine ⟨hfirst, ?_⟩
  have hKS : cM * SA ≤ 10 := by
    calc cM * SA ≤ 10 * MM * SA := mul_le_mul_of_nonneg_right hcM hSA0
      _ = 10 * (MM * SA) := by ring
      _ ≤ 10 * 1 := mul_le_mul_of_nonneg_left hSA (by norm_num)
      _ = 10 := by norm_num
  have h1 : pp * (1 + cS + cM * SA) ≤ 27 * pp := by nlinarith
  have h2 : pp ^ 2 * (2 * KF) ≤ pp ^ 2 * (24 * N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc S2 ≤ N * (pp * (1 + cS + cM * SA) + pp ^ 2 * (2 * KF)) := hsec
    _ ≤ N * (27 * pp + pp ^ 2 * (24 * N)) :=
        mul_le_mul_of_nonneg_left (by linarith) hN0
    _ = _ := by ring

/-- **The lower bound for `P(Z ≠ 0)`** at `n = k 2^{k+1}`, `m = k + l + 1`. -/
theorem s231_Z_pos (f : Bool) (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ a + 1)
    (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) :
    exp (-28) / 224 ≤
      pr (1 / 2) (fun x => s231_Z f n (a + 1) (a + 1 + l + 1) x ≠ 0) := by
  have hl : l + 1 ≤ a + 1 := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  obtain ⟨hfirst, hS⟩ := s231_window (n := n) f hk hbig hl1 hl2 hl3 hn
  obtain ⟨j, hj⟩ : ∃ j, a + 1 + l + 1 = j + 2 := ⟨a + 1 + l - 1, by omega⟩
  rw [hj] at hfirst hS ⊢
  have hm : a + 1 + (l + 1) = j + 2 := by omega
  have hk1 : 1 ≤ a + 1 := by omega
  have hm1 : 1 ≤ j + 2 := by omega
  have hfrac := s231_Zfrac (j := j) hk hl2 hm hn
  have hpz := s231_pz_Z (n := n) f (a + 1) (j + 2)
  have hZ := s231_ex_Z (n := n) f hk1 hm1
  have hε := s229b_eps_pos hk1
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s235_sz (a + 1) (j + 2))).card : ℝ) :=
    ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hπ0 := s235_pi_nonneg (n := n) (m := j + 2) hk1
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s231_Z f n (a + 1) (j + 2) x ≠ 0) :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  -- `E[Z] ≥ e^{-12} E[Y]`
  have hEZ : N * s235_pi n (a + 1) (j + 2) * exp (-12) ≤
      ex (1 / 2) (s231_Z f n (a + 1) (j + 2)) := by
    rw [hZ, ← hNdef, mul_pow, ← mul_assoc ((1 / 2 : ℝ) ^ _)]
    have e : (1 / 2 : ℝ) ^ ((a + 1 + (j + 2)) * (a + 1) + 2 * (j + 2)) *
        (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ (n - (a + 1 + (j + 2))) = s235_pi n (a + 1) (j + 2) := rfl
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac hπ0) hN0
  rw [← hNdef] at hfirst hS
  rw [← hPdef] at hpz ⊢
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = N * s235_pi n (a + 1) (j + 2) := ⟨_, rfl⟩
  rw [← hA] at hfirst hS hEZ
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hmain : (A * exp (-12)) ^ 2 ≤ (27 * A + 24 * A ^ 2) * P := by
    calc (A * exp (-12)) ^ 2 ≤ ex (1 / 2) (s231_Z f n (a + 1) (j + 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hEZ 2
      _ ≤ _ := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s231_final (a := A) (c := exp (-12)) (P := P) (e0 := exp (-4) / 8)
    (c0 := exp (-12)) (by positivity) hfirst (by positivity) le_rfl hmain
  refine le_trans ?_ hfin
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    linarith
  have he28 : exp (-28) = exp (-4) * exp (-12) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  have hpos12 : 0 < exp (-12) := exp_pos _
  rw [le_div_iff₀ (by positivity), he28]
  have h1 : exp (-4) * exp (-12) ^ 2 / 224 * (27 + 24 * (exp (-4) / 8)) ≤
      exp (-4) * exp (-12) ^ 2 / 224 * 28 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h1.trans (le_of_eq ?_)
  ring

end params

end Modal.S231
