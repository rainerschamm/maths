import Maths.Random.S234Lim
import Maths.Random.S234Moment

/-!
# S234, part 9: the good configurations for `ψ₁` exist with probability near `1`

Under the standing hypotheses `s234_Par` (`m = ⌈9k/8⌉`, `n = ⌈2.4 k 2^k⌉`), with the deviation
`h = ⌊k/128⌋` of the class sizes and the margin `q = ⌊k/128⌋`:

* `s234_eK`: the error terms of the key are at most `δ₁(k) = 1572864/k + 12 k (7/8)^k`;
* `s234_e3`: the error terms of the bulk are at most `δ₂(k) = 32768 (5/k² + e^{-k})` (a class
  with `s(M) ≥ k + q` is empty, a class with `s(M) ≤ k - q` is hit by every point);
* `s234_W_ge`: `P(W ≠ 0) ≥ s234_gb k`, where `W` is the number of good configurations, and
  `s234_gb_tendsto`: `s234_gb k → 1`.
-/

namespace Modal.S234

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S233

/-- The bound for the error terms of the key. -/
noncomputable def s234_d1 (k : ℕ) : ℝ := 1572864 / (k : ℝ) + 12 * (k : ℝ) * (7 / 8 : ℝ) ^ k

/-- The bound for the error terms of the bulk. -/
noncomputable def s234_d2 (k : ℕ) : ℝ := 32768 * (5 / (k : ℝ) ^ 2 + exp (-(k : ℝ)))

/-- The lower bound for `P(W ≠ 0)`. -/
noncomputable def s234_gb (k : ℕ) : ℝ :=
  (1 - s234_d1 k - s234_d2 k) ^ 2 /
    ((1 + 102 / (k : ℝ) + 135 * (k : ℝ) ^ 7) / ((7 / 4 : ℝ) ^ k / 11664) +
      exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6)

section par

variable {k l m i0 n : ℕ} (P : s234_Par k l m i0 n)
include P

/-- **The error terms of the key.** -/
lemma s234_eK :
    (64 * (k : ℝ) + 16 * ((m - 1 : ℕ) : ℝ)) / (((k / 128 : ℕ) : ℝ) + 1) ^ 2 +
      4 * ((k + (m - 1) : ℕ) : ℝ) * (7 / 8 : ℝ) ^ (m - 1) ≤ s234_d1 k := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hm1 : ((m - 1 : ℕ) : ℝ) ≤ 2 * k := by
    have : m - 1 ≤ 2 * k := by have := P.m_le; omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh : (k : ℝ) / 128 ≤ ((k / 128 : ℕ) : ℝ) + 1 := by
    have h1 : k < 128 * (k / 128 + 1) := Nat.lt_mul_div_succ k (by norm_num)
    have h2 : (k : ℝ) < 128 * (((k / 128 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    linarith
  unfold s234_d1
  refine add_le_add ?_ ?_
  · calc (64 * (k : ℝ) + 16 * ((m - 1 : ℕ) : ℝ)) / (((k / 128 : ℕ) : ℝ) + 1) ^ 2
        ≤ (96 * (k : ℝ)) / ((k : ℝ) / 128) ^ 2 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (pow_le_pow_left₀ (by positivity) hh 2)
      _ = 1572864 / (k : ℝ) := by field_simp; ring
  · have h1 : ((k + (m - 1) : ℕ) : ℝ) ≤ 3 * k := by push_cast; linarith
    have h2 : (7 / 8 : ℝ) ^ (m - 1) ≤ (7 / 8 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := P.m_ge; omega)
    calc 4 * ((k + (m - 1) : ℕ) : ℝ) * (7 / 8 : ℝ) ^ (m - 1)
        ≤ 4 * (3 * (k : ℝ)) * (7 / 8 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
            (by positivity)
      _ = 12 * (k : ℝ) * (7 / 8 : ℝ) ^ k := by ring

/-- **The error terms of the bulk.** -/
lemma s234_e3 :
    32768 * (((n - (k + m + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + k / 128) *
        (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + 1) - 1)) +
      n * ((1 - (1 / 2 : ℝ) ^ k) - (1 / 2 : ℝ) ^ (k - k / 128 + 16)) ^ (n - (k + m + 1))) ≤
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + 1)) * s234_d2 k := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hnlo := P.nlo'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = k / 128 := ⟨_, rfl⟩
  rw [← hq]
  have hqk : q ≤ k := by rw [hq]; exact Nat.div_le_self k 128
  have hq3 : (k : ℝ) ^ 3 ≤ 2 ^ q := by rw [hq]; exact_mod_cast P.hq3
  -- `T ≥ k 2^k`
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = n - (k + m + 1) := ⟨_, rfl⟩
  rw [← hTdef]
  have h2k16 : (16 : ℝ) ≤ 2 ^ k := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hTr : (T : ℝ) = n - ((k : ℝ) + m + 1) := by
    have hle : k + m + 1 ≤ n := by
      have h1 : (k : ℝ) + m + 1 ≤ 4 * k := by
        have : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
        linarith
      have h2 : (4 : ℝ) * k ≤ n := by nlinarith
      have : ((k + m + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    rw [hTdef, Nat.cast_sub hle]; push_cast; ring
  have hTlo : (k : ℝ) * 2 ^ k ≤ T := by
    have h1 : (k : ℝ) + m + 1 ≤ 4 * k := by
      have : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
      linarith
    rw [hTr]; nlinarith
  have hTn : (T : ℝ) ≤ n := by rw [hTr]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (by nlinarith) hTlo
    exact_mod_cast this
  -- `g`
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  rw [← hg]
  have hg2 : 1 / 2 ≤ g := by
    have := P.eps_half (N := 1) (by omega)
    rw [pow_one] at this; rw [hg]; exact this
  have hg1 : g ≤ 1 := by rw [hg]; exact s229b_eps_le_one
  have hgT : 0 ≤ g ^ T := by positivity
  -- part 1
  have hp1 : (T : ℝ) * ((1 / 2 : ℝ) ^ (k + q) * g ^ (T - 1)) ≤ g ^ T * (5 / (k : ℝ) ^ 2) := by
    have e1 : g ^ T = g ^ (T - 1) * g := by rw [← pow_succ]; congr 1; omega
    have h1 : g ^ (T - 1) ≤ 2 * g ^ T := by
      have : 0 ≤ g ^ (T - 1) := by positivity
      rw [e1]; nlinarith
    have hq' : (1 / 2 : ℝ) ^ q ≤ 1 / (k : ℝ) ^ 3 := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hq3
    have h2 : (T : ℝ) * (1 / 2 : ℝ) ^ (k + q) ≤ 5 / 2 / (k : ℝ) ^ 2 := by
      rw [pow_add, ← mul_assoc]
      calc (T : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ q
          ≤ (5 / 2 * k) * (1 / (k : ℝ) ^ 3) := by
            refine mul_le_mul ?_ hq' (by positivity) (by positivity)
            exact le_trans (mul_le_mul_of_nonneg_right hTn (by positivity)) P.uhi
        _ = 5 / 2 / (k : ℝ) ^ 2 := by field_simp
    calc (T : ℝ) * ((1 / 2 : ℝ) ^ (k + q) * g ^ (T - 1))
        = ((T : ℝ) * (1 / 2 : ℝ) ^ (k + q)) * g ^ (T - 1) := by ring
      _ ≤ (5 / 2 / (k : ℝ) ^ 2) * (2 * g ^ T) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = g ^ T * (5 / (k : ℝ) ^ 2) := by ring
  -- part 2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 / 2 : ℝ) ^ (k - q + 16) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 / 2 := by
    rw [ha]
    calc (1 / 2 : ℝ) ^ (k - q + 16) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have haT : 3 * (k : ℝ) ≤ a * T := by
    have e : a * (2 : ℝ) ^ (k - q + 16) = 1 := by
      rw [ha, ← mul_pow]; norm_num
    have h1 : (2 : ℝ) ^ (k - q + 16) * (3 * k) ≤ T := by
      have e2 : (2 : ℝ) ^ k = 2 ^ (k - q) * 2 ^ q := by rw [← pow_add]; congr 1; omega
      have h3 : (3 : ℝ) * 65536 ≤ 2 ^ q := by
        have : (1024 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hK 3
        norm_num at this
        linarith
      have h4 : (0 : ℝ) < (2 : ℝ) ^ (k - q) := by positivity
      calc (2 : ℝ) ^ (k - q + 16) * (3 * k) = k * (2 ^ (k - q) * (3 * 65536)) := by
            rw [pow_add]; ring
        _ ≤ k * (2 ^ (k - q) * 2 ^ q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4.le) hK0.le
        _ = k * 2 ^ k := by rw [e2]
        _ ≤ T := hTlo
    calc 3 * (k : ℝ) = a * ((2 : ℝ) ^ (k - q + 16) * (3 * k)) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ a * T := mul_le_mul_of_nonneg_left h1 ha0.le
  have hp2 : (n : ℝ) * (g - a) ^ T ≤ g ^ T * exp (-(k : ℝ)) := by
    have hga0 : 0 ≤ g - a := by linarith
    have h1 : (g - a) ^ T ≤ g ^ T * exp (-(a * T)) := by
      have h2 : g - a ≤ g * exp (-a) := by
        have := add_one_le_exp (-a)
        nlinarith
      calc (g - a) ^ T ≤ (g * exp (-a)) ^ T := pow_le_pow_left₀ hga0 h2 T
        _ = g ^ T * exp (-(a * T)) := by
            rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
    have hn : (n : ℝ) ≤ exp (2 * (k : ℝ)) := by
      have he2 : (2 : ℝ) ^ k ≤ exp (k : ℝ) := by
        rw [s229b_exp_nat]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
      have h5 : 5 / 2 * (k : ℝ) ≤ 2 ^ k := by
        have : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
          calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      calc (n : ℝ) ≤ 5 / 2 * k * 2 ^ k := P.nhi
        _ ≤ 2 ^ k * 2 ^ k := mul_le_mul_of_nonneg_right h5 h2k.le
        _ ≤ exp (k : ℝ) * exp (k : ℝ) := mul_le_mul he2 he2 h2k.le (exp_pos _).le
        _ = exp (2 * (k : ℝ)) := by rw [← exp_add]; congr 1; ring
    calc (n : ℝ) * (g - a) ^ T ≤ exp (2 * (k : ℝ)) * (g ^ T * exp (-(a * T))) :=
          mul_le_mul hn h1 (pow_nonneg hga0 _) (exp_pos _).le
      _ = g ^ T * exp (2 * (k : ℝ) - a * T) := by
          rw [sub_eq_add_neg, exp_add]; ring
      _ ≤ g ^ T * exp (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hgT
  unfold s234_d2
  calc 32768 * ((T : ℝ) * ((1 / 2 : ℝ) ^ (k + q) * g ^ (T - 1)) + n * (g - a) ^ T)
      ≤ 32768 * (g ^ T * (5 / (k : ℝ) ^ 2) + g ^ T * exp (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by norm_num)
    _ = g ^ T * (32768 * (5 / (k : ℝ) ^ 2 + exp (-(k : ℝ)))) := by ring

/-- **The lower bound for `P(W ≠ 0)`**: the random frame with `n = ⌈2.4 k 2^k⌉` points has a
good configuration with probability at least `s234_gb k`. -/
theorem s234_W_ge (hδ : 0 ≤ 1 - s234_d1 k - s234_d2 k) :
    s234_gb k ≤ pr (1 / 2) (fun x => s234_W n k m x ≠ 0) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ m := by have := P.m_ge; omega
  have hnn : 2 * k + m + 1 ≤ n := by
    have h1 := P.hlo
    have h0 := P.hk
    have h2 : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : k * 16 ≤ k * 2 ^ k := Nat.mul_le_mul_left k h2
    have h4 := P.m_le
    omega
  have hfirst := s234_first P false
  have ha := s234_a_le P
  have hb := s234_b_le P
  have hKF := s234_KF_le P false
  have hSA0 := s234_SA_nonneg P
  have hsec := s233_second (t := false) (n := n) hk1 hm1 hnn i0
  have hpz := s234_pz (n := n) k m
  have hgood : ∀ ω ∈ s062Cfg n (s233_sz false k m),
      s233_pi false n k m * (1 - s234_d1 k - s234_d2 k) ≤ pr (1 / 2) (s234_Good ω) :=
    fun ω hω => s234_pr_good hk1 hm1 hω (h := k / 128) (q := k / 128) P.hm1
      (by have := P.hm2; omega) (by have := P.hk; omega) (s234_eK P) (s234_e3 P)
  have hEW := s234_ex_W_ge hgood
  have hπ0 := s233_pi_nonneg (t := false) (n := n) (m := m) hk1
  have hε := s229b_eps_pos hk1
  have ha0 : 0 ≤ ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) := by
    positivity
  have hb0 : 0 ≤ ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 :=
    mul_nonneg (Nat.cast_nonneg _) hSA0
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s233_sz false k m)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s233_pi false n k m := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 - s234_d1 k - s234_d2 k := ⟨_, rfl⟩
  obtain ⟨Pp, hPdef⟩ : ∃ Pp : ℝ, Pp = pr (1 / 2) (fun x => s234_W n k m x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s233_Y false n k m x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨EW, hEWdef⟩ : ∃ EW : ℝ, EW = ex (1 / 2) (s234_W n k m) := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = ((n * (k + m) : ℕ) : ℝ) *
      ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s233_KF false n k m i0 := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (7 / 4 : ℝ) ^ k / 11664 := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hGdef]
    have : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hK
      linarith
    positivity
  have hL0 : 0 < L := by rw [hLdef]; positivity
  unfold s234_gb
  rw [← hNdef, ← hπdef] at hfirst hEW hsec
  rw [← hcdef] at hδ hEW ⊢
  rw [← hPdef] at hpz ⊢
  rw [← hS2def] at hpz hsec
  rw [← hEWdef] at hpz hEW
  rw [← hadef] at ha ha0 hsec
  rw [← hbdef] at hb hb0 hsec
  rw [← hKFdef] at hKF hsec
  rw [← hNdef, ← hGdef] at hKF
  rw [← hLdef] at hfirst ⊢
  rw [← hGdef]
  rw [← hπdef] at hπ0
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ Pp := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  clear hNdef hπdef hcdef hPdef hS2def hEWdef hadef hbdef hKFdef hGdef hLdef hgood
  have hS : S2 ≤ N * pp * (1 + a + b) + (N * pp) ^ 2 * G := by
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (N * G) := mul_le_mul_of_nonneg_left hKF (by positivity)
    calc S2 ≤ N * (pp * (1 + a + b) + pp ^ 2 * KF) := hsec
      _ ≤ N * (pp * (1 + a + b) + pp ^ 2 * (N * G)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hmain : (N * pp * c) ^ 2 ≤ (N * pp * (1 + a + b) + (N * pp) ^ 2 * G) * Pp := by
    have h0 : 0 ≤ N * (pp * c) := by positivity
    calc (N * pp * c) ^ 2 = (N * (pp * c)) ^ 2 := by ring
      _ ≤ EW ^ 2 := pow_le_pow_left₀ h0 hEW 2
      _ ≤ S2 * Pp := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  exact s233_final hL0 hfirst hδ le_rfl (by linarith) (by linarith) hG0 hmain

end par

/-- `δ₁(k) → 0`. -/
lemma s234_d1_tendsto : Filter.Tendsto s234_d1 Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (1572864 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (by rw [abs_of_nonneg (by norm_num)]; norm_num : |(7 / 8 : ℝ)| < 1)).const_mul 12
  have := h1.add h2
  simp only [mul_zero, add_zero, pow_one] at this
  refine this.congr fun k => ?_
  unfold s234_d1; ring

/-- `δ₂(k) → 0`. -/
lemma s234_d2_tendsto : Filter.Tendsto s234_d2 Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (5 : ℝ) / (k : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have a := tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)
    have b := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := a.mul b
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    rw [div_mul_div_comm, mul_one, sq]
  have h2 : Filter.Tendsto (fun k : ℕ => exp (-(k : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have := (h1.add h2).const_mul 32768
  simp only [add_zero, mul_zero] at this
  exact this

/-- `s234_gb k → 1`. -/
theorem s234_gb_tendsto : Filter.Tendsto s234_gb Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hc : ∀ c : ℝ, Filter.Tendsto (fun k : ℕ => c / (k : ℝ)) Filter.atTop (nhds 0) :=
    fun c => tendsto_const_div_atTop_nhds_zero_nat c
  have hnum : Filter.Tendsto (fun k : ℕ => (1 - s234_d1 k - s234_d2 k) ^ 2) Filter.atTop
      (nhds 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub s234_d1_tendsto).sub
      s234_d2_tendsto).pow 2
    simpa using this
  have hD2 : Filter.Tendsto (fun k : ℕ => exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6)
      Filter.atTop (nhds 1) := by
    have e1 : Filter.Tendsto (fun k : ℕ => exp (2112 / (k : ℝ))) Filter.atTop (nhds 1) := by
      have := (Real.continuous_exp.tendsto 0).comp (hc 2112)
      rw [Real.exp_zero] at this
      exact this
    have e2 : Filter.Tendsto (fun k : ℕ => (1 - 1 / (k : ℝ)) ^ 6) Filter.atTop (nhds 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 6
      simpa using this
    have := e1.div e2 (by norm_num)
    rw [div_one] at this
    exact this
  have hD1 : Filter.Tendsto (fun k : ℕ => (1 + 102 / (k : ℝ) + 135 * (k : ℝ) ^ 7) /
      ((7 / 4 : ℝ) ^ k / 11664)) Filter.atTop (nhds 0) := by
    have hq : (1 : ℝ) < 7 / 4 := by norm_num
    have t0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hq
    have t7 := (tendsto_pow_const_div_const_pow_of_one_lt 7 hq).const_mul 1574640
    have t1 := ((hc 1189728).mul t0)
    have hsum := ((t0.const_mul 11664).add t1).add t7
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hq0 : (0 : ℝ) < (7 / 4 : ℝ) ^ k := by positivity
    field_simp
    ring
  have hden := hD1.add hD2
  rw [zero_add] at hden
  have := hnum.div hden (by norm_num)
  rw [div_one] at this
  exact this

end Modal.S234
