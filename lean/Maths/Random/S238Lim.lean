import Maths.Random.S238Moment
import Maths.Random.S230Lim

/-!
# S238, part 7: in the window some good core exists with positive probability

At `n = k 2^{k+1} = ⌈2 k 2^k⌉`, `m = k + l + 1` with `2^l ≤ k < 2^{l+1}` (the sizes of Theorem
235 in Lean), with `j = l + 2` marked points of `E₀`, the thresholds `s₀ = k - 18`,
`s₁ = k + l + 30`, class sizes at least `smin = 2 l + 16`, `k + ⌊k/2⌋ ≤ |K| ≤ 3 k` and
`w = 2^21 (l + 49)`:

* `s238_mu_bounds`: the expected number of `K`-points is between `2 k - 1` and `(128/63) k`;
* `s238_eps_le`: the bounds for N2 and for the bulk (`s238_pr_fail3`) are at most `g^b/16`;
* `s238_good_ge`: `P(Good ω) ≥ π e^{-16}/32` for every core `ω`;
* `s238_W_pos`: `P(W ≠ 0) ≥ e^{-36}/32768`, by Paley–Zygmund with Theorem 235's second moment
  `E[Y²] ≤ 3 E[Y] + 24 E[Y]²`.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235 Modal.S230 Real

variable {n k l m : ℕ}

/-- `2^46 (l + 49)² + 2 ≤ 2^l` for `l ≥ 60`. -/
lemma s238_log_big (l : ℕ) (hl : 60 ≤ l) : 2 ^ 46 * (l + 49) ^ 2 + 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h1 : (l + 1 + 49) ^ 2 ≤ 2 * (l + 49) ^ 2 := by nlinarith
    calc 2 ^ 46 * (l + 1 + 49) ^ 2 + 2 ≤ 2 ^ 46 * (2 * (l + 49) ^ 2) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
      _ ≤ 2 * (2 ^ 46 * (l + 49) ^ 2 + 2) := by ring_nf; omega
      _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (l + 1) := by ring

/-- Bounds for `g` and `ρ`. -/
lemma s238_rho_bounds (hk : 8 ≤ k) (hkm : k ≤ m) :
    63 / 64 ≤ s238_gK k m ∧ s238_gK k m ≤ 1 ∧ 63 / 64 ≤ s238_rhoK k m ∧ s238_rhoK k m ≤ 1 ∧
      (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2)) ≤ s238_rhoK k m := by
  unfold s238_rhoK s238_gK
  have ek : k - 1 + 1 = k := by omega
  rw [ek]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 / 2 : ℝ) ^ (m - 1) := ⟨_, rfl⟩
  have e1 : (1 / 2 : ℝ) ^ (k - 1) = 2 * A := by
    rw [hA]; conv_rhs => rw [← ek, pow_succ]
    ring
  have e2 : (1 / 2 : ℝ) ^ (m - 2) = 2 * B := by
    rw [hB, show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  rw [e1, e2, ← hA, ← hB]
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hA1 : A ≤ 1 / 256 := by
    rw [hA]
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 8 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 256 := by norm_num
  have hB1 : B ≤ 1 / 128 := by
    rw [hB]
    calc (1 / 2 : ℝ) ^ (m - 1) ≤ (1 / 2) ^ 7 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 128 := by norm_num
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `n 2^{-m} = k 2^{-l} ∈ [1, 2)`. -/
lemma s238_a_bounds (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1)) (hm : m = k + l + 1)
    (hn : n = k * 2 ^ (k + 1)) :
    1 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ m ∧ (n : ℝ) * (1 / 2 : ℝ) ^ m < 2 := by
  have hnc := s229b_n_cast hn
  have e : (n : ℝ) * (1 / 2 : ℝ) ^ m = k * (1 / 2 : ℝ) ^ l := by
    rw [hnc, hm, show k + l + 1 = k + (l + 1) by ring, pow_add, pow_succ]
    have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (k : ℝ) * (1 / 2 : ℝ) ^ l * this
  rw [e]
  have h1 : ((2 : ℝ) ^ l) ≤ k := by exact_mod_cast hl1
  have h2 : (k : ℝ) < 2 * 2 ^ l := by
    have : k < 2 * 2 ^ l := by rw [pow_succ] at hl2; omega
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
  constructor <;> nlinarith

/-- The expected number of `K`-points. -/
lemma s238_mu_bounds (hk : 64 ≤ k) (hl1 : 2 ^ l ≤ k) (hm : m = k + l + 1)
    (hn : n = k * 2 ^ (k + 1)) :
    2 * (k : ℝ) - 1 ≤
      ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) ∧
    ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) ≤
      128 / 63 * k := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  obtain ⟨-, -, hρ1, hρ2, -⟩ := s238_rho_bounds (k := k) (m := m) (by omega) (by omega)
  have hnc := s229b_n_cast hn
  have ek : k - 1 + 1 = k := by omega
  rw [ek]
  have h2k : 64 * k ≤ k * 2 ^ k := by
    have : 64 ≤ 2 ^ k := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hkm1 : k + m + 1 ≤ 2 ^ k := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have : 64 ≤ 2 ^ k := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 4 * k ≤ 2 ^ k := by
      have := s229b_sq_le_two_pow k (by omega)
      nlinarith
    omega
  have hn2 : n = 2 * (k * 2 ^ k) := by rw [hn, pow_succ]; ring
  have htc : ((n - (k + m) - 1 : ℕ) : ℝ) = (n : ℝ) - ((k + m + 1 : ℕ) : ℝ) := by
    have : k + m + 1 ≤ n := by omega
    rw [show n - (k + m) - 1 = n - (k + m + 1) by omega, Nat.cast_sub this]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  rw [← hA, htc]
  have hA0 : 0 < A := by rw [hA]; positivity
  have hnA : (n : ℝ) * A = 2 * k := by
    rw [hnc, hA]
    have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination 2 * (k : ℝ) * this
  have hsm : ((k + m + 1 : ℕ) : ℝ) * A ≤ 1 := by
    have h1 : ((k + m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hkm1
    have : (2 : ℝ) ^ k * A = 1 := by rw [hA, ← mul_pow]; norm_num
    nlinarith
  have hsm0 : 0 ≤ ((k + m + 1 : ℕ) : ℝ) * A := by positivity
  have hρ0 : 0 < s238_rhoK k m := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnum : 0 ≤ ((n : ℝ) - ((k + m + 1 : ℕ) : ℝ)) * A := by nlinarith
  have e : ((n : ℝ) - ((k + m + 1 : ℕ) : ℝ)) * (A / s238_rhoK k m) =
      ((n : ℝ) - ((k + m + 1 : ℕ) : ℝ)) * A / s238_rhoK k m := by ring
  rw [e]
  constructor
  · rw [le_div_iff₀ hρ0]
    nlinarith
  · rw [div_le_iff₀ hρ0]
    nlinarith

/-- The bounds for N2 and for the bulk. -/
lemma s238_eps_le (hk : 64 ≤ k) (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1))
    (hm : m = k + l + 1) (hn : n = k * 2 ^ (k + 1)) (bb kk : ℕ)
    (hbk : bb + kk = n - (k + m) - 1) (hkk : kk ≤ 3 * k) :
    s238_gK k m ^ bb * ((4 * (((k + m : ℕ) : ℝ) + kk) + 4 +
        4 * (((k + m + 1 : ℕ) : ℝ) + kk)) * (1 / 2 : ℝ) ^ (2 * l + 16)) +
        s238_eps3 n bb (k - 18) (k + l + 30) (s238_gK k m) ≤ s238_gK k m ^ bb * (1 / 16) := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  obtain ⟨hg1, hg2, -, -, -⟩ := s238_rho_bounds (k := k) (m := m) (by omega) (by omega)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = s238_gK k m := ⟨_, rfl⟩
  rw [← hgdef] at hg1 hg2 ⊢
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h2k : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 64 * k ≤ k * 2 ^ k := by nlinarith
  have hn2 : n = 2 * (k * 2 ^ k) := by rw [hn, pow_succ]; ring
  have hbblow : k * 2 ^ k ≤ bb := by omega
  have hbbn : bb ≤ n := by omega
  have hbb1 : 1 ≤ bb := by nlinarith
  have hbblowR : (k : ℝ) * 2 ^ k ≤ bb := by exact_mod_cast hbblow
  have hgN0 : 0 ≤ g ^ bb := pow_nonneg (by linarith) _
  have hgN : g ^ bb = g ^ (bb - 1) * g := by
    rw [← pow_succ]; congr 1; omega
  have hgN1 : 0 ≤ g ^ (bb - 1) := pow_nonneg (by linarith) _
  -- N2
  have hT1 : (4 * (((k + m : ℕ) : ℝ) + kk) + 4 + 4 * (((k + m + 1 : ℕ) : ℝ) + kk)) *
      (1 / 2 : ℝ) ^ (2 * l + 16) ≤ 1 / 32 := by
    have hc1 : ((k + m : ℕ) : ℝ) ≤ 3 * k := by
      have : k + m ≤ 3 * k := by omega
      exact_mod_cast this
    have hc2 : ((k + m + 1 : ℕ) : ℝ) ≤ 3 * k + 1 := by
      have : k + m + 1 ≤ 3 * k + 1 := by omega
      exact_mod_cast this
    have hc3 : (kk : ℝ) ≤ 3 * k := by exact_mod_cast hkk
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 / 2 : ℝ) ^ l := ⟨_, rfl⟩
    have hX0 : 0 < X := by rw [hX]; positivity
    have hX1 : X ≤ 1 := by rw [hX]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hkX : (k : ℝ) * X ≤ 2 := by
      have h2 : (k : ℝ) ≤ 2 * 2 ^ l := by
        have : k ≤ 2 * 2 ^ l := by rw [pow_succ] at hl2; omega
        exact_mod_cast this
      have h3 : (2 : ℝ) ^ l * X = 1 := by rw [hX, ← mul_pow]; norm_num
      nlinarith
    have e : (1 / 2 : ℝ) ^ (2 * l + 16) = X * X * (1 / 65536) := by
      rw [hX, pow_add, two_mul, pow_add]; norm_num
    rw [e]
    have hC : 4 * (((k + m : ℕ) : ℝ) + kk) + 4 + 4 * (((k + m + 1 : ℕ) : ℝ) + kk) ≤ 56 * k := by
      linarith
    have hkXX : (k : ℝ) * (X * X) ≤ 2 := by nlinarith
    calc (4 * (((k + m : ℕ) : ℝ) + kk) + 4 + 4 * (((k + m + 1 : ℕ) : ℝ) + kk)) *
          (X * X * (1 / 65536)) ≤ 56 * k * (X * X * (1 / 65536)) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ = 56 / 65536 * (k * (X * X)) := by ring
      _ ≤ 56 / 65536 * 2 := mul_le_mul_of_nonneg_left hkXX (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  -- the first term of `eps3`
  have hfirst : (bb : ℝ) * ((1 / 2 : ℝ) ^ (k + l + 30) * g ^ (bb - 1)) ≤ g ^ bb / 2 ^ 27 := by
    have h1 : (bb : ℝ) ≤ 2 ^ (k + l + 2) := by
      have : n ≤ 2 ^ (k + l + 2) := by
        rw [hn]
        calc k * 2 ^ (k + 1) ≤ 2 ^ (l + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hl2.le
          _ = 2 ^ (k + l + 2) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast hbbn.trans this
    have h2 : (2 : ℝ) ^ (k + l + 2) * (1 / 2 : ℝ) ^ (k + l + 2) = 1 := by
      rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ (k + l + 30) = (1 / 2 : ℝ) ^ (k + l + 2) * (1 / 2) ^ 28 := by
      rw [← pow_add]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + l + 2) := by positivity
    have h4 : (bb : ℝ) * (1 / 2 : ℝ) ^ (k + l + 30) ≤ (1 / 2) ^ 28 := by
      rw [h3]
      have : (bb : ℝ) * (1 / 2 : ℝ) ^ (k + l + 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 hp.le).trans (le_of_eq h2)
      nlinarith [(by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 28)]
    rw [hgN]
    have h5 : (bb : ℝ) * (1 / 2 : ℝ) ^ (k + l + 30) ≤ g / 2 ^ 27 := by
      refine h4.trans ?_
      rw [le_div_iff₀ (by positivity)]
      norm_num
      linarith
    calc (bb : ℝ) * ((1 / 2 : ℝ) ^ (k + l + 30) * g ^ (bb - 1))
        = g ^ (bb - 1) * ((bb : ℝ) * (1 / 2 : ℝ) ^ (k + l + 30)) := by ring
      _ ≤ g ^ (bb - 1) * (g / 2 ^ 27) := mul_le_mul_of_nonneg_left h5 hgN1
      _ = g ^ (bb - 1) * g / 2 ^ 27 := by ring
  -- the second term
  have hsecond : (n : ℝ) * (g - (1 / 2 : ℝ) ^ (k - 18 + 16)) ^ bb ≤ g ^ bb / 2 ^ 21 := by
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (1 / 2 : ℝ) ^ (k - 18 + 16) := ⟨_, rfl⟩
    rw [← hqdef]
    have hq0 : 0 < q := by rw [hqdef]; positivity
    have hq1 : q ≤ 1 / 4 := by
      rw [hqdef]
      calc (1 / 2 : ℝ) ^ (k - 18 + 16) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hq4 : (2 : ℝ) ^ k * q = 4 := by
      rw [hqdef]
      have e : (2 : ℝ) ^ k = 2 ^ (k - 18 + 16) * 2 ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have : (2 : ℝ) ^ (k - 18 + 16) * (1 / 2 : ℝ) ^ (k - 18 + 16) = 1 := by
        rw [← mul_pow]; norm_num
      rw [e]
      linear_combination 4 * this
    have h1 : (g - q) ^ bb ≤ (g * (1 - q)) ^ bb :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) bb
    have h2 : (1 - q) ^ bb ≤ exp (-(4 * k)) := by
      have h3 : 1 - q ≤ exp (-q) := by
        have := Real.add_one_le_exp (-q); linarith
      calc (1 - q) ^ bb ≤ exp (-q) ^ bb := pow_le_pow_left₀ (by linarith) h3 bb
        _ = exp (-(bb * q)) := by rw [← exp_natCast_mul, mul_neg]
        _ ≤ exp (-(4 * k)) := by
            refine exp_le_exp.2 (neg_le_neg ?_)
            calc (4 : ℝ) * k = k * (2 ^ k * q) := by rw [hq4]; ring
              _ = k * 2 ^ k * q := by ring
              _ ≤ bb * q := mul_le_mul_of_nonneg_right hbblowR hq0.le
    have h4 : (n : ℝ) * 2 ^ 21 ≤ exp (4 * k) := by
      have he : (2 : ℝ) ≤ exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
      calc (n : ℝ) * 2 ^ 21 = k * 2 ^ (k + 22) := by rw [hnc]; ring
        _ ≤ 2 ^ k * 2 ^ (k + 22) := mul_le_mul_of_nonneg_right hk2 (by positivity)
        _ = 2 ^ (2 * k + 22) := by rw [← pow_add]; congr 1; omega
        _ ≤ exp 1 ^ (2 * k + 22) := pow_le_pow_left₀ (by norm_num) he _
        _ = exp ((2 * k + 22 : ℕ) : ℝ) := by rw [← exp_natCast_mul, mul_one]
        _ ≤ exp (4 * k) := by
            refine exp_le_exp.2 ?_
            have : ((2 * k + 22 : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * k + 22 ≤ 4 * k)
            push_cast at this ⊢; linarith
    have h5 : exp (4 * (k : ℝ)) * exp (-(4 * k)) = 1 := by rw [← exp_add]; simp
    have hexp0 : 0 < exp (-(4 * (k : ℝ))) := exp_pos _
    have h6 : (n : ℝ) * exp (-(4 * k)) ≤ 1 / 2 ^ 21 := by
      rw [le_div_iff₀ (by positivity)]
      calc (n : ℝ) * exp (-(4 * k)) * 2 ^ 21 = (n : ℝ) * 2 ^ 21 * exp (-(4 * k)) := by ring
        _ ≤ exp (4 * k) * exp (-(4 * k)) := mul_le_mul_of_nonneg_right h4 hexp0.le
        _ = 1 := h5
    calc (n : ℝ) * (g - q) ^ bb ≤ (n : ℝ) * (g ^ bb * exp (-(4 * k))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [mul_pow] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hgN0)
      _ = g ^ bb * ((n : ℝ) * exp (-(4 * k))) := by ring
      _ ≤ g ^ bb * (1 / 2 ^ 21) := mul_le_mul_of_nonneg_left h6 hgN0
      _ = g ^ bb / 2 ^ 21 := by ring
  unfold s238_eps3
  have h3 : (32768 : ℝ) * ((bb : ℝ) * ((1 / 2 : ℝ) ^ (k + l + 30) * g ^ (bb - 1)) +
      (n : ℝ) * (g - (1 / 2 : ℝ) ^ (k - 18 + 16)) ^ bb) ≤
      32768 * (g ^ bb / 2 ^ 27 + g ^ bb / 2 ^ 21) :=
    mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left hT1 hgN0
  have h5 : (32768 : ℝ) * (g ^ bb / 2 ^ 27 + g ^ bb / 2 ^ 21) ≤ g ^ bb * (1 / 32) := by
    have : (32768 : ℝ) * (g ^ bb / 2 ^ 27 + g ^ bb / 2 ^ 21) = g ^ bb * (65 / 4096) := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by norm_num) hgN0
  linarith

lemma s238_aux1 {x k : ℝ} (hk : 1024 ≤ k) (hx : x ≤ 128 / 63 * k) :
    x / (k / 4) ^ 2 ≤ 1 / 16 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma s238_aux2 (l : ℕ) :
    (12 * ((2 * l + 16 : ℕ) : ℝ) + 32768 * ((l + 48 : ℕ) : ℝ)) *
      (2 / ((2 ^ 21 * (l + 49) : ℕ) : ℝ)) ≤ 1 / 16 := by
  push_cast
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

lemma s238_aux3 {ρ δ T a : ℝ} (hρ : 63 / 64 ≤ ρ) (hδ : δ ≤ 3 / 16) (hT : T ≤ a) (ha : a < 2) :
    1 / 4 ≤ ρ * (1 - δ) - T * (1 / 4) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 hδ)]

lemma s238_aux4 {N' n X : ℝ} (hX : 0 ≤ X) (h1 : n ≤ 2 * N') (h2 : 1 ≤ n * X) :
    1 / 8 ≤ N' * (X * (1 / 4)) := by
  nlinarith [mul_le_mul_of_nonneg_right h1 hX]

/-- **Every core is good with probability at least `π e^{-16}/32`.** -/
theorem s238_good_ge {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) (hk : 64 ≤ k)
    (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1)) (hl60 : 60 ≤ l) (hm : m = k + l + 1)
    (hn : n = k * 2 ^ (k + 1)) {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    s235_pi n k m * (exp (-16) / 32) ≤
      pr (1 / 2) (s238_Good fD fE (l + 2) (2 * l + 16) (3 * k) (k - 18) (k + l + 30) ω) := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hlog := s238_log_big l hl60
  have hsq : l + 49 ≤ (l + 49) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hkbig : 2 ^ 46 * (l + 49) ^ 2 + 2 ≤ k := hlog.trans hl1
  have hk1024 : 1024 ≤ k := by omega
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkR : (1024 : ℝ) ≤ k := by exact_mod_cast hk1024
  have h2k : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 64 * k ≤ k * 2 ^ k := by nlinarith
  have hn2 : n = 2 * (k * 2 ^ k) := by rw [hn, pow_succ]; ring
  have hnn : k + m + 2 ≤ n := by omega
  obtain ⟨hg1, hg2, hρ1, hρ2, hρ5⟩ := s238_rho_bounds (k := k) (m := m) (by omega) (by omega)
  obtain ⟨hμa, hμb⟩ := s238_mu_bounds (n := n) (m := m) hk hl1 hm hn
  obtain ⟨ha1, ha2⟩ := s238_a_bounds (n := n) (m := m) hl1 hl2 hm hn
  -- the parameters
  have hw : 0 < 2 ^ 21 * (l + 49) := by positivity
  have hw2 : 16 * (2 ^ 21 * (l + 49)) ^ 2 = 2 ^ 46 * (l + 49) ^ 2 := by ring
  have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
  have hh0 : ((k + k / 2 : ℕ) : ℝ) ≤ 3 / 2 * k := by push_cast; linarith
  have hgood := s238_pr_good (fD := fD) (fE := fE) (j := l + 2) (smin := 2 * l + 16)
    (h1 := 3 * k) (s0 := k - 18) (s1 := k + l + 30) hω hf (by omega) (by omega) hnn (by omega)
    (w := 2 ^ 21 * (l + 49)) (h0 := k + k / 2) (s := (k : ℝ) / 4) (ε := 1 / 16) hw
    (by rw [hw2]; omega) (by rw [hw2]; omega) (by omega) (by omega) (by omega) (by positivity)
    (by linarith) (by push_cast; linarith) (by norm_num)
    (fun bb kk hbk hkk => s238_eps_le hk hl1 hl2 hm hn bb kk hbk hkk)
  refine le_trans ?_ hgood
  -- abbreviations
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = s238_rhoK k m := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = n - (k + m) - 1 := ⟨_, rfl⟩
  obtain ⟨N', hNdef⟩ : ∃ N' : ℕ, N' = n - (k + m) := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = s238_delta n k m (2 ^ 21 * (l + 49)) (2 * l + 16) (k - 18)
    (k + l + 30) ((k : ℝ) / 4) (1 / 16) := ⟨_, rfl⟩
  rw [← hρdef] at hρ1 hρ2 hρ5 hμa hμb ⊢
  rw [← htdef] at hμa hμb ⊢
  rw [← hNdef, ← hδdef]
  have ht1 : t + 1 = N' := by omega
  -- `δ ≤ 3/16`
  have hδ : δ ≤ 3 / 16 := by
    rw [hδdef]
    unfold s238_delta
    rw [← hρdef, ← htdef]
    have e1 : k + l + 30 - (k - 18) = l + 48 := by omega
    rw [e1]
    have hT1 := s238_aux1 hkR hμb
    have hT2 := s238_aux2 l
    linarith
  -- the bracket
  have hM2 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ m * (1 / 4) := by rw [pow_add]; norm_num
  have hm0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have htn : (t : ℝ) ≤ n := by
    have : t ≤ n := by omega
    exact_mod_cast this
  have hBr : 1 / 4 ≤ ρ * (1 - δ) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [hM2]
    rw [← mul_assoc]
    exact s238_aux3 hρ1 hδ (mul_le_mul_of_nonneg_right htn hm0.le) ha2
  -- `N' 2^{-(m+2)} ≥ 1/8`
  have hNM : 1 / 8 ≤ (N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [hM2]
    have hN2 : (n : ℝ) ≤ 2 * N' := by
      have : n ≤ 2 * N' := by omega
      exact_mod_cast this
    exact s238_aux4 hm0.le hN2 ha1
  -- `ρ^{t-1} ≥ (1 - 2^{-k})^{N'} e^{-16}`
  have hm2 : m - 2 + 2 = m := by omega
  have hc := s230_cprime (j := m - 2) hk hl1 hl2 (by omega) hn
  rw [hm2, ← hNdef] at hc
  have hA1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB1 : (1 / 2 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hEk0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ N' := pow_nonneg (by linarith) _
  have hRt : (1 - (1 / 2 : ℝ) ^ k) ^ N' * exp (-16) ≤ ρ ^ (t - 1) := by
    have h1 : ρ ^ N' ≤ ρ ^ (t - 1) :=
      pow_le_pow_of_le_one (by linarith) hρ2 (by omega)
    have h2 : ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ N' ≤ ρ ^ N' :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hρ5 N'
    rw [mul_pow] at h2
    exact (mul_le_mul_of_nonneg_left hc hEk0).trans (h2.trans h1)
  have hRt0 : 0 ≤ ρ ^ (t - 1) := pow_nonneg (by linarith) _
  have hNM0 : 0 ≤ (N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by positivity
  have hP0 : 0 ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) := by positivity
  have hexp0 : 0 < exp (-16 : ℝ) := exp_pos _
  unfold s235_pi
  rw [← hNdef, pow_add (1 / 2 : ℝ) ((k + m) * k + 2 * m) (m + 2)]
  calc (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * (1 - (1 / 2 : ℝ) ^ k) ^ N' * (exp (-16) / 32)
      = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
          (1 / 8 * ((1 - (1 / 2 : ℝ) ^ k) ^ N' * exp (-16) * (1 / 4))) := by ring
    _ ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * ((N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) *
          (ρ ^ (t - 1) * (ρ * (1 - δ) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hNM (mul_le_mul hRt hBr (by norm_num) hRt0)
          (by positivity) hNM0) hP0
    _ = _ := by ring

section params2

variable {a j : ℕ}

/-- **Some good core exists with probability at least `e^{-36}/32768`**, at `n = k 2^{k+1}`,
`m = k + l + 1`. -/
theorem s238_W_pos (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ a + 1)
    (hl60 : 60 ≤ l) (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) {fD fE : Bool}
    (hf : ¬ (fD = true ∧ fE = true)) :
    exp (-36) / 32768 ≤
      pr (1 / 2) (fun x => s238_W fD fE (l + 2) (2 * l + 16) (3 * (a + 1)) (a + 1 - 18)
        (a + 1 + l + 30) n (a + 1) (a + 1 + l + 1) x ≠ 0) := by
  have hl : l + 1 ≤ a + 1 := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hl8 : l + 8 ≤ a + 1 := by
    have : l + 8 ≤ (l + 1) ^ 2 := by nlinarith
    omega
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
  have hSA := s229b_SA_le (j := j) hk hbig hl1 hjk hn hi0
  have hKF := s235_KF_le (j := j) hk hbig hl1 hl2 hjk hn hi0
  have hsec := s235_second (n := n) hk1 hm1 hnn i0
  have hpz := s238_pz (n := n) (fD := fD) (fE := fE) (j := l + 2) (smin := 2 * l + 16)
    (h1 := 3 * (a + 1)) (s0 := a + 1 - 18) (s1 := a + 1 + l + 30) (k := a + 1) (m := j + 2)
  have hgood : ∀ ω ∈ s062Cfg n (s235_sz (a + 1) (j + 2)),
      s235_pi n (a + 1) (j + 2) * (exp (-16) / 32) ≤
        pr (1 / 2) (s238_Good fD fE (l + 2) (2 * l + 16) (3 * (a + 1)) (a + 1 - 18)
          (a + 1 + l + 30) ω) := fun ω hω =>
    s238_good_ge hf hk hl1 hl2 hl60 (by omega) hn hω
  have hZ := s238_ex_W_ge hgood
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
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s238_W fD fE (l + 2) (2 * l + 16)
    (3 * (a + 1)) (a + 1 - 18) (a + 1 + l + 30) n (a + 1) (j + 2) x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s235_Y n (a + 1) (j + 2) x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨EZ, hEZdef⟩ : ∃ EZ : ℝ, EZ = ex (1 / 2) (s238_W fD fE (l + 2) (2 * l + 16)
    (3 * (a + 1)) (a + 1 - 18) (a + 1 + l + 30) n (a + 1) (j + 2)) := ⟨_, rfl⟩
  obtain ⟨SA, hSAdef⟩ : ∃ SA : ℝ, SA = s229b_SA n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨KM, hKMdef⟩ : ∃ KM : ℝ, KM = (((a + 1) * (j + 2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨MM, hMMdef⟩ : ∃ MM : ℝ, MM = (((j + 2) * (j + 2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (1 / 2 : ℝ) ^ (j + 2) := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s235_KF n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hsec
  rw [← hNdef, ← hπdef, ← hEZdef] at hZ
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
  clear hNdef hπdef hPdef hS2def hEZdef hSAdef hKMdef hMMdef hXdef hKFdef hgood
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
  have hEZ : N * pp * (exp (-16) / 32) ≤ EZ := by
    calc N * pp * (exp (-16) / 32) = N * (pp * (exp (-16) / 32)) := by ring
      _ ≤ EZ := hZ
  have hmain : (N * pp * (exp (-16) / 32)) ^ 2 ≤ (3 * (N * pp) + 24 * (N * pp) ^ 2) * P := by
    calc (N * pp * (exp (-16) / 32)) ^ 2 ≤ EZ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hEZ 2
      _ ≤ S2 * P := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s229b_final (a := N * pp) (c := exp (-16) / 32) (P := P) (e0 := exp (-4) / 8)
    (c0 := exp (-16) / 32) (by positivity) hfirst (by positivity) le_rfl hmain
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
  have : exp (-4) * exp (-16) ^ 2 / 32768 * (3 + 24 * (exp (-4) / 8)) ≤
      exp (-4) * exp (-16) ^ 2 / 32768 * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [this]

end params2

end Modal.S238
