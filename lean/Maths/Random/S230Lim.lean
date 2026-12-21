import Maths.Random.S230Moment

/-!
# S230, part 8: in the window some good configuration exists with positive probability

At `n = k 2^{k+1} = ⌈2 k 2^k⌉`, `m = k + l + 1` with `2^l ≤ k < 2^{l+1}` (the sizes of Theorem
229 in Lean), with the thresholds `s₀ = k - 15`, `s₁ = k + l + 17` and `w = 4096 (l + 32)`:

* `s230_epsK_le`: the key is bad or N2 fails with probability at most `1/4`;
* `s230_eps3_le`: the bound of `s230_pr_fail3` is at most `g^{|T|}/4`;
* `s230_cprime`: `(1 - 2^{-(m-2)})^{n-k-m} ≥ e^{-16}` (the book's (S3), factor `e^{-4a}`);
* `s230_W_pos`: `P(W ≠ 0) ≥ e^{-36}/64`, by Paley–Zygmund with Theorem 229's second moment
  `E[Y²] ≤ 3 E[Y] + 24 E[Y]²` and `E[W] ≥ E[Y] e^{-16}/2`.
-/

namespace Modal.S230

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Real

variable {n k l j : ℕ}

/-- `2^28 (l + 32)² ≤ 2^l` for `l ≥ 60`. -/
lemma s230_log_big (l : ℕ) (hl : 60 ≤ l) : 2 ^ 28 * (l + 32) ^ 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h1 : (l + 1 + 32) ^ 2 ≤ 2 * (l + 32) ^ 2 := by nlinarith
    calc 2 ^ 28 * (l + 1 + 32) ^ 2 ≤ 2 ^ 28 * (2 * (l + 32) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ 28 * (l + 32) ^ 2) := by ring
      _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (l + 1) := by ring

/-- The key and N2. -/
lemma s230_epsK_le (hk : 64 ≤ k) (hl1 : 2 ^ l ≤ k) (hm : k + (l + 1) = j + 2)
    (h78 : (k : ℝ) * (7 / 8 : ℝ) ^ k ≤ 1 / 160) (hl0 : 1 ≤ l) :
    4 * (3 / 4 : ℝ) ^ k + 4 * (3 / 4 : ℝ) ^ (j + 2 - 2) +
      256 * ((k + l + 17 - (k - 15) : ℕ) : ℝ) * (2 / ((4096 * (l + 32) : ℕ) : ℝ)) +
      4 * ((k + (j + 2 - 2) : ℕ) : ℝ) * (7 / 8 : ℝ) ^ (j + 2 - 2) ≤ 1 / 4 := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hjk : k ≤ j := by omega
  have hj2 : j ≤ 2 * k := by omega
  simp only [Nat.add_sub_cancel]
  have e1 : k + l + 17 - (k - 15) = l + 32 := by omega
  rw [e1]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hX0 : (0 : ℝ) < (7 / 8 : ℝ) ^ k := by positivity
  have h34 : (3 / 4 : ℝ) ^ k ≤ (7 / 8 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h34j : (3 / 4 : ℝ) ^ j ≤ (7 / 8 : ℝ) ^ k :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk).trans h34
  have h78j : (7 / 8 : ℝ) ^ j ≤ (7 / 8 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
  have hkj : (((k + j : ℕ)) : ℝ) ≤ 3 * k := by
    have : k + j ≤ 3 * k := by omega
    exact_mod_cast this
  have hmid : 256 * (((l + 32 : ℕ)) : ℝ) * (2 / ((4096 * (l + 32) : ℕ) : ℝ)) = 1 / 8 := by
    push_cast
    have : ((l : ℝ) + 32) ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hmid]
  have h4 : 4 * (((k + j : ℕ)) : ℝ) * (7 / 8 : ℝ) ^ j ≤ 12 * (k * (7 / 8 : ℝ) ^ k) := by
    have : (((k + j : ℕ)) : ℝ) * (7 / 8 : ℝ) ^ j ≤ 3 * k * (7 / 8 : ℝ) ^ k :=
      mul_le_mul hkj h78j (by positivity) (by positivity)
    linarith
  have h5 : (7 / 8 : ℝ) ^ k ≤ k * (7 / 8 : ℝ) ^ k := by nlinarith
  linarith

/-- The classes. -/
lemma s230_eps3_le (hk : 64 ≤ k) (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1))
    (hm : k + (l + 1) = j + 2) (hn : n = k * 2 ^ (k + 1)) :
    2048 * (((n - (k + (j + 2)) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + l + 17) *
        ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (j + 2 - 2))) ^ (n - (k + (j + 2)) - 1)) +
      n * ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (j + 2 - 2)) -
        (1 / 2 : ℝ) ^ (k - 15 + 12)) ^ (n - (k + (j + 2)))) ≤
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (j + 2 - 2))) ^ (n - (k + (j + 2))) / 4 := by
  simp only [Nat.add_sub_cancel]
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- the number of bulk points
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = n - (k + (j + 2)) := ⟨_, rfl⟩
  have h2k : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 64 * k ≤ k * 2 ^ k := by nlinarith
  have hn2 : n = 2 * (k * 2 ^ k) := by rw [hn, pow_succ]; ring
  have hNlow : k * 2 ^ k ≤ N := by omega
  have hNn : N ≤ n := by omega
  have hN1 : 1 ≤ N := by nlinarith
  rw [← hNdef]
  have hNlowR : (k : ℝ) * 2 ^ k ≤ N := by exact_mod_cast hNlow
  have hNnR : (N : ℝ) ≤ n := by exact_mod_cast hNn
  -- `g`
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ j) := ⟨_, rfl⟩
  rw [← hgdef]
  have ha : (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hb : (1 / 2 : ℝ) ^ j ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have ha0 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hb0 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hg1 : g ≤ 1 := by rw [hgdef]; nlinarith
  have hg2 : 1 / 2 ≤ g := by rw [hgdef]; nlinarith
  have hgN : g ^ N = g ^ (N - 1) * g := by
    rw [← pow_succ]; congr 1; omega
  have hgN0 : 0 ≤ g ^ (N - 1) := pow_nonneg (by linarith) _
  -- the first term
  have hfirst : (N : ℝ) * ((1 / 2 : ℝ) ^ (k + l + 17) * g ^ (N - 1)) ≤ g ^ N / 2 ^ 14 := by
    have h1 : (N : ℝ) ≤ 2 ^ (k + l + 2) := by
      have : n ≤ 2 ^ (k + l + 2) := by
        rw [hn]
        calc k * 2 ^ (k + 1) ≤ 2 ^ (l + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hl2.le
          _ = 2 ^ (k + l + 2) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast hNn.trans this
    have h2 : (2 : ℝ) ^ (k + l + 2) * (1 / 2 : ℝ) ^ (k + l + 2) = 1 := by
      rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ (k + l + 17) = (1 / 2 : ℝ) ^ (k + l + 2) * (1 / 2) ^ 15 := by
      rw [← pow_add]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + l + 2) := by positivity
    have h4 : (N : ℝ) * (1 / 2 : ℝ) ^ (k + l + 17) ≤ (1 / 2) ^ 15 := by
      rw [h3]
      have : (N : ℝ) * (1 / 2 : ℝ) ^ (k + l + 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 hp.le).trans (le_of_eq h2)
      nlinarith [(by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 15)]
    rw [hgN]
    have h5 : (N : ℝ) * (1 / 2 : ℝ) ^ (k + l + 17) ≤ g / 2 ^ 14 := by
      refine h4.trans ?_
      rw [le_div_iff₀ (by positivity)]
      norm_num
      linarith
    calc (N : ℝ) * ((1 / 2 : ℝ) ^ (k + l + 17) * g ^ (N - 1))
        = g ^ (N - 1) * ((N : ℝ) * (1 / 2 : ℝ) ^ (k + l + 17)) := by ring
      _ ≤ g ^ (N - 1) * (g / 2 ^ 14) := mul_le_mul_of_nonneg_left h5 hgN0
      _ = g ^ (N - 1) * g / 2 ^ 14 := by ring
  -- the second term
  have hsecond : (n : ℝ) * (g - (1 / 2 : ℝ) ^ (k - 15 + 12)) ^ N ≤ g ^ N / 2 ^ 14 := by
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (1 / 2 : ℝ) ^ (k - 15 + 12) := ⟨_, rfl⟩
    rw [← hqdef]
    have hq0 : 0 < q := by rw [hqdef]; positivity
    have hq1 : q ≤ 1 / 4 := by
      rw [hqdef]
      calc (1 / 2 : ℝ) ^ (k - 15 + 12) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hq8 : (2 : ℝ) ^ k * q = 8 := by
      rw [hqdef, show k = (k - 15 + 12) + 3 by omega, pow_add,
        show k - 15 + 12 + 3 - 15 + 12 = k - 15 + 12 by omega]
      have : (2 : ℝ) ^ (k - 15 + 12) * (1 / 2 : ℝ) ^ (k - 15 + 12) = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination 8 * this
    have h1 : (g - q) ^ N ≤ (g * (1 - q)) ^ N :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) N
    have h2 : (1 - q) ^ N ≤ exp (-(8 * k)) := by
      have h3 : 1 - q ≤ exp (-q) := by
        have := Real.add_one_le_exp (-q); linarith
      calc (1 - q) ^ N ≤ exp (-q) ^ N := pow_le_pow_left₀ (by linarith) h3 N
        _ = exp (-(N * q)) := by rw [← exp_natCast_mul, mul_neg]
        _ ≤ exp (-(8 * k)) := by
            refine exp_le_exp.2 (neg_le_neg ?_)
            calc (8 : ℝ) * k = k * (2 ^ k * q) := by rw [hq8]; ring
              _ = k * 2 ^ k * q := by ring
              _ ≤ N * q := mul_le_mul_of_nonneg_right hNlowR hq0.le
    have h4 : (n : ℝ) * 2 ^ 14 ≤ exp (8 * k) := by
      have he : (2 : ℝ) ≤ exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
      calc (n : ℝ) * 2 ^ 14 = k * 2 ^ (k + 15) := by rw [hnc]; ring
        _ ≤ 2 ^ k * 2 ^ (k + 15) := mul_le_mul_of_nonneg_right hk2 (by positivity)
        _ = 2 ^ (2 * k + 15) := by rw [← pow_add]; congr 1; omega
        _ ≤ exp 1 ^ (2 * k + 15) := pow_le_pow_left₀ (by norm_num) he _
        _ = exp ((2 * k + 15 : ℕ) : ℝ) := by rw [← exp_natCast_mul, mul_one]
        _ ≤ exp (8 * k) := by
            refine exp_le_exp.2 ?_
            have : ((2 * k + 15 : ℕ) : ℝ) ≤ ((8 * k : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * k + 15 ≤ 8 * k)
            push_cast at this ⊢; linarith
    have hgNpos : 0 ≤ g ^ N := pow_nonneg (by linarith) _
    have h5 : exp (8 * (k : ℝ)) * exp (-(8 * k)) = 1 := by rw [← exp_add]; simp
    have hexp0 : 0 < exp (-(8 * (k : ℝ))) := exp_pos _
    have h6 : (n : ℝ) * exp (-(8 * k)) ≤ 1 / 2 ^ 14 := by
      rw [le_div_iff₀ (by positivity)]
      calc (n : ℝ) * exp (-(8 * k)) * 2 ^ 14 = (n : ℝ) * 2 ^ 14 * exp (-(8 * k)) := by ring
        _ ≤ exp (8 * k) * exp (-(8 * k)) := mul_le_mul_of_nonneg_right h4 hexp0.le
        _ = 1 := h5
    calc (n : ℝ) * (g - q) ^ N ≤ (n : ℝ) * (g ^ N * exp (-(8 * k))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [mul_pow] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hgNpos)
      _ = g ^ N * ((n : ℝ) * exp (-(8 * k))) := by ring
      _ ≤ g ^ N * (1 / 2 ^ 14) := mul_le_mul_of_nonneg_left h6 hgNpos
      _ = g ^ N / 2 ^ 14 := by ring
  have : (2048 : ℝ) * (g ^ N / 2 ^ 14 + g ^ N / 2 ^ 14) = g ^ N / 4 := by ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num)

/-- **(S3)**: `(1 - 2^{-(m-2)})^{n-k-m} ≥ e^{-16}`. -/
lemma s230_cprime (hk : 64 ≤ k) (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1))
    (hm : k + (l + 1) = j + 2) (hn : n = k * 2 ^ (k + 1)) :
    exp (-16) ≤ (1 - (1 / 2 : ℝ) ^ (j + 2 - 2)) ^ (n - (k + (j + 2))) := by
  simp only [Nat.add_sub_cancel]
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hxle : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hx0 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have h1 := s229b_pow_ge_exp (x := (1 / 2 : ℝ) ^ j) (by linarith) n
  have h2 : (1 - (1 / 2 : ℝ) ^ j) ^ n ≤ (1 - (1 / 2 : ℝ) ^ j) ^ (n - (k + (j + 2))) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
  refine le_trans (exp_le_exp.2 ?_) (h1.trans h2)
  rw [neg_le_neg_iff]
  have hnx : (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 8 := by
    have hj : j = l + (k - 1) := by omega
    have e : (n : ℝ) * (1 / 2 : ℝ) ^ j = 4 * (k * (1 / 2 : ℝ) ^ l) := by
      rw [hnc, hj, pow_add]
      have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - 1) = 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [show k - 1 + 1 - 1 = k - 1 by omega]
        have : (2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k - 1) = 1 := by rw [← mul_pow]; norm_num
        linear_combination 2 * this
      linear_combination 2 * (k : ℝ) * (1 / 2 : ℝ) ^ l * this
    rw [e]
    have hl2' : (k : ℝ) ≤ 2 * 2 ^ l := by
      have : k ≤ 2 * 2 ^ l := by rw [pow_succ] at hl2; omega
      exact_mod_cast this
    have : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
    nlinarith
  have hdiv : (1 / 2 : ℝ) ^ j / (1 - (1 / 2 : ℝ) ^ j) ≤ 2 * (1 / 2 : ℝ) ^ j := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc (n : ℝ) * ((1 / 2 : ℝ) ^ j / (1 - (1 / 2 : ℝ) ^ j))
      ≤ (n : ℝ) * (2 * (1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ j) := by ring
    _ ≤ 16 := by linarith

/-- **Some good configuration exists with probability at least `e^{-36}/64`.** -/
theorem s230_W_pos (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) (hl1 : 2 ^ l ≤ k)
    (hl2 : k < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ k) (hl60 : 60 ≤ l)
    (h78 : (k : ℝ) * (7 / 8 : ℝ) ^ k ≤ 1 / 160) (hn : n = k * 2 ^ (k + 1)) :
    exp (-36) / 64 ≤ pr (1 / 2) (fun x => s230_W n k (k + l + 1) x ≠ 0) := by
  have hl : l + 1 ≤ k := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hl8 : l + 8 ≤ k := by
    have : l + 8 ≤ (l + 1) ^ 2 := by nlinarith
    omega
  obtain ⟨j, hj⟩ : ∃ j, k + l + 1 = j + 2 := ⟨k + l - 1, by omega⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 + (l + 8) = k := ⟨k - (l + 8), by omega⟩
  rw [hj]
  have hm : k + (l + 1) = j + 2 := by omega
  have hjk : j + 2 ≤ 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hm2 : 2 ≤ j + 2 := by omega
  have hnn : 2 * k + (j + 2) ≤ n := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hn]; nlinarith
  have hfirst := s229b_first (j := j) hk hbig hl1 hl3 hm hn
  have hc := s230_cprime (j := j) hk hl1 hl2 hm hn
  have hSA := s229b_SA_le (j := j) hk hbig hl1 hjk hn hi0
  have hKF := s229b_KF_le (j := j) hk hbig hl1 hl2 hjk hn hi0
  have hsec := s229b_second (n := n) hk1 hm2 hnn i0
  have hpz := s230_pz (n := n) k (j + 2)
  -- every configuration is good with probability at least `π c'/2`
  have hw : 0 < 4096 * (l + 32) := by positivity
  have hkw : 16 * (4096 * (l + 32)) ^ 2 ≤ k := by
    calc 16 * (4096 * (l + 32)) ^ 2 = 2 ^ 28 * (l + 32) ^ 2 := by ring
      _ ≤ 2 ^ l := s230_log_big l hl60
      _ ≤ k := hl1
  have hmw : 16 * (4096 * (l + 32)) ^ 2 ≤ j + 2 - 2 := by omega
  have hgood : ∀ ω ∈ s062Cfg n (s229b_sz k (j + 2)),
      s229b_pi n k (j + 2) * (1 - (1 / 2 : ℝ) ^ (j + 2 - 2)) ^ (n - (k + (j + 2))) / 2 ≤
        pr (1 / 2) (s230_Good ω) := fun ω hω =>
    s230_pr_good hω hm2 hw hkw hmw (k - 15) (k + l + 17)
      (s230_epsK_le hk hl1 hm h78 (by omega)) (s230_eps3_le hk hl1 hl2 hm hn)
  have hEW := s230_ex_W_ge hgood
  have hmm : (((j + 2) * (j + 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2 - 1) ≤ 1 := by
    have h1 : (j + 2) * (j + 2) ≤ 2 ^ (j + 2 - 1) := by
      have := s229b_sq_le_two_pow (j + 1) (by omega)
      calc (j + 2) * (j + 2) = (j + 1 + 1) ^ 2 := by ring
        _ ≤ 2 ^ (j + 1) := this
        _ = 2 ^ (j + 2 - 1) := by congr 1
    have h2 : (((j + 2) * (j + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 2 - 1) := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (j + 2 - 1) * (1 / 2 : ℝ) ^ (j + 2 - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2 - 1) := by positivity
    nlinarith
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s229b_sz k (j + 2))).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s229b_pi n k (j + 2) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (1 - (1 / 2 : ℝ) ^ (j + 2 - 2)) ^ (n - (k + (j + 2))) :=
    ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s230_W n k (j + 2) x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s229b_Y n k (j + 2) x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨EW, hEWdef⟩ : ∃ EW : ℝ, EW = ex (1 / 2) (s230_W n k (j + 2)) := ⟨_, rfl⟩
  obtain ⟨SA, hSAdef⟩ : ∃ SA : ℝ, SA = (((j + 2) * (j + 2) : ℕ) : ℝ) *
    s229b_SA n k (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨MM, hMMdef⟩ : ∃ MM : ℝ, MM = (((j + 2) * (j + 2) : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ (j + 2 - 1) := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s229b_KF n k (j + 2) i0 := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hsec hEW
  rw [← hcdef] at hc hEW
  rw [← hEWdef] at hEW hpz
  rw [← hPdef] at hpz ⊢
  rw [← hS2def] at hpz hsec
  rw [← hSAdef, ← hMMdef, ← hKFdef] at hsec
  rw [← hSAdef] at hSA
  rw [← hMMdef] at hmm
  rw [← hKFdef, ← hNdef] at hKF
  have hπ0 : 0 ≤ pp := by rw [hπdef]; exact s229b_pi_nonneg hk1
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  have hc0 : 0 ≤ c := (exp_pos _).le.trans hc
  clear hNdef hπdef hcdef hPdef hS2def hSAdef hMMdef hKFdef hEWdef hgood
  have hS : S2 ≤ 3 * (N * pp) + 24 * (N * pp) ^ 2 := by
    have h1 : pp * (1 + MM + SA) ≤ 3 * pp := by nlinarith
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (24 * N) := mul_le_mul_of_nonneg_left hKF (by positivity)
    calc S2 ≤ N * (pp * (1 + MM + SA) + pp ^ 2 * KF) := hsec
      _ ≤ N * (3 * pp + pp ^ 2 * (24 * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hmain : (N * pp * (c / 2)) ^ 2 ≤ (3 * (N * pp) + 24 * (N * pp) ^ 2) * P := by
    calc (N * pp * (c / 2)) ^ 2 = (N * (pp * c / 2)) ^ 2 := by ring
      _ ≤ EW ^ 2 := pow_le_pow_left₀ (by positivity) hEW 2
      _ ≤ S2 * P := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s229b_final (a := N * pp) (c := c / 2) (P := P) (e0 := exp (-4) / 4)
    (c0 := exp (-16) / 2) (by positivity) hfirst (by positivity) (by linarith) hmain
  refine le_trans ?_ hfin
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    linarith
  have he36 : exp (-36) = exp (-4) * exp (-16) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  have hpos16 : 0 < exp (-16) := exp_pos _
  rw [le_div_iff₀ (by positivity), he36]
  have : exp (-4) * exp (-16) ^ 2 / 64 * (3 + 24 * (exp (-4) / 4)) ≤
      exp (-4) * exp (-16) ^ 2 / 64 * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [this]

end Modal.S230
