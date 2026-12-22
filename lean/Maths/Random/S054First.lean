import Maths.Random.S054Real

/-!
# S54, part 2: the sum of Proposition 30 is small where the lattice sits at a bad position

`s054EY q n` is the triple sum of Proposition 30 (the expected number of suitable sets),
`∑_{k,c} C(n,k) C(n-k,c) q^{k²+ck} (1-q^k)^{n-k-c} (1-q^c)^n · D_{k,c}` (`s054I`, `s054D`).

`s054_bound_at`: at a size `n = q^{-L}` whose lattice has a point `n q^m / L` in `[c₁, c₂]`,
with `1/2 ≤ c₁ ≤ c₂ < 1`, `c₂ q < 1/2`, `c₁ / q ≥ 2`, the sum is at most
`(7 + 1/(1-ρ₀)) L² exp (1/ℓ + 2 log L / ℓ - η L)`, `ℓ = log (1/q)`, where `-η` bounds
`max (Φ₁(c₂), Φ₁(c₁/q)) + max (Φ₂^ε(c₁), Φ₂^ε(c₂ q))` and three cruder exponents.

The proof follows Theorem 52(b) with fewer cases:
* `k > m`: `∑_c … ≤ C(n,k) q^{k²} ≤ (e U_k / k)^k ≤ ρ₀^k` (`s054I_le_pow`);
* `k ≤ m - 2`: only `D ≤ n q^c` and the exact sum over `c` (`s054I_le_far`);
* `k ∈ {m - 1, m}`: the sum over `c` is split at `m` and at `L` (`s054I_le_main`); for
  `m ≤ c ≤ L` each term is bounded with two Chernoff bounds (`s054_ab_le`,
  `s054D_le_chernoff`).
-/

namespace Modal.S054

open Finset

/-- The inner sum `∑_j` of Proposition 30. -/
noncomputable def s054D (q : ℝ) (n k c : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 n, ((n - k - c).choose j * q ^ (c * j) * (1 - q ^ c) ^ (n - k - c - j) *
    (1 - q ^ j) ^ (n - c))

/-- The sum over `c` of Proposition 30, for one `k`. -/
noncomputable def s054I (q : ℝ) (n k : ℕ) : ℝ :=
  ∑ c ∈ Icc 1 n, (n.choose k * (n - k).choose c * q ^ (k ^ 2 + c * k) *
    (1 - q ^ k) ^ (n - k - c) * (1 - q ^ c) ^ n) * s054D q n k c

/-- The sum of Proposition 30: the expected number of suitable sets. -/
noncomputable def s054EY (q : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, s054I q n k

lemma s054_qpow {q : ℝ} (hq0 : 0 < q) (c : ℕ) : q ^ c = Real.exp (c * Real.log q) := by
  rw [Real.exp_natCast_mul, Real.exp_log hq0]

lemma s054_one_sub_pow_le {x : ℝ} (h1 : x ≤ 1) (N : ℕ) :
    (1 - x) ^ N ≤ Real.exp (-(N * x)) := by
  calc (1 - x) ^ N ≤ Real.exp (-x) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) N
    _ = Real.exp (-(N * x)) := by rw [← Real.exp_natCast_mul]; ring_nf

lemma s054_cast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp only [Nat.cast_zero]; linarith

/-! ## The inner sum `D` -/

lemma s054D_eq (q : ℝ) (n k c : ℕ) : s054D q n k c =
    ∑ j ∈ Icc 1 n, s054bin (n - k - c) (q ^ c) j * (1 - q ^ j) ^ (n - c) := by
  unfold s054D s054bin
  refine sum_congr rfl fun j _ => ?_
  rw [pow_mul]

lemma s054D_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k c : ℕ) : 0 ≤ s054D q n k c := by
  rw [s054D_eq]
  refine sum_nonneg fun j _ => mul_nonneg
    (s054bin_nonneg _ (pow_nonneg hq0.le c) (pow_le_one₀ hq0.le hq1.le) j) (pow_nonneg ?_ _)
  linarith [pow_le_one₀ hq0.le hq1.le (n := j)]

lemma s054D_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k c : ℕ) : s054D q n k c ≤ 1 := by
  rw [s054D_eq]
  refine s054_bin_wsum_le _ (pow_nonneg hq0.le c) (pow_le_one₀ hq0.le hq1.le) _ _ zero_le_one
    fun j _ => pow_le_one₀ ?_ ?_
  · linarith [pow_le_one₀ hq0.le hq1.le (n := j)]
  · linarith [pow_nonneg hq0.le j]

lemma s054D_le_mu {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k c : ℕ) :
    s054D q n k c ≤ (n : ℝ) * q ^ c := by
  rw [s054D_eq]
  have hρ0 := pow_nonneg hq0.le c
  have hρ1 : q ^ c ≤ 1 := pow_le_one₀ hq0.le hq1.le
  calc ∑ j ∈ Icc 1 n, s054bin (n - k - c) (q ^ c) j * (1 - q ^ j) ^ (n - c)
      ≤ ∑ j ∈ Icc 1 n, s054bin (n - k - c) (q ^ c) j := by
        refine sum_le_sum fun j _ => mul_le_of_le_one_right (s054bin_nonneg _ hρ0 hρ1 j)
          (pow_le_one₀ ?_ ?_)
        · linarith [pow_le_one₀ hq0.le hq1.le (n := j)]
        · linarith [pow_nonneg hq0.le j]
    _ ≤ ((n - k - c : ℕ) : ℝ) * q ^ c := s054_bin_pos_sum_le _ hρ0 hρ1 n
    _ ≤ (n : ℝ) * q ^ c := by
        refine mul_le_mul_of_nonneg_right ?_ hρ0
        exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)

/-- The Chernoff bound for `D`: the classes `P` with fewer than `j₀` points are hit by all
points with small probability, and `P` has `j₀` points or more with small probability. -/
lemma s054D_le_chernoff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k c j0 : ℕ} (hn : 1 ≤ n)
    (hj0 : 1 ≤ j0) (hμ : (n : ℝ) * q ^ c ≤ j0) :
    s054D q n k c ≤ (1 - q ^ j0) ^ (n - c) +
      Real.exp (s054h j0 ((n : ℝ) * q ^ c) - (n : ℝ) * q ^ c) := by
  have hρ0 := pow_nonneg hq0.le c
  have hρ1 : q ^ c ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hj00 : (0 : ℝ) < j0 := by exact_mod_cast hj0
  have hμ0 : 0 < (n : ℝ) * q ^ c := mul_pos hn0 (pow_pos hq0 c)
  set μ := (n : ℝ) * q ^ c with hμdef
  set t := (j0 : ℝ) / μ with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hμ0]; linarith
  have ht0 : 0 < t := by linarith
  have hX0 : 0 ≤ (1 - q ^ j0) ^ (n - c) :=
    pow_nonneg (by linarith [pow_le_one₀ hq0.le hq1.le (n := j0)]) _
  set X := (1 - q ^ j0) ^ (n - c) with hX
  have hbin := fun j => s054bin_nonneg (n - k - c) hρ0 hρ1 j
  have key : ∀ j ∈ Icc 1 n, s054bin (n - k - c) (q ^ c) j * (1 - q ^ j) ^ (n - c) ≤
      s054bin (n - k - c) (q ^ c) j * X + s054bin (n - k - c) (q ^ c) j * t ^ j * (t ^ j0)⁻¹ := by
    intro j _
    have hw1 : (1 - q ^ j) ^ (n - c) ≤ 1 := pow_le_one₀
      (by linarith [pow_le_one₀ hq0.le hq1.le (n := j)]) (by linarith [pow_nonneg hq0.le j])
    have hw0 : 0 ≤ (1 - q ^ j) ^ (n - c) :=
      pow_nonneg (by linarith [pow_le_one₀ hq0.le hq1.le (n := j)]) _
    have hT0 : 0 ≤ s054bin (n - k - c) (q ^ c) j * t ^ j * (t ^ j0)⁻¹ :=
      mul_nonneg (mul_nonneg (hbin j) (pow_nonneg ht0.le j)) (inv_nonneg.2 (pow_nonneg ht0.le _))
    by_cases hj : j < j0
    · have : (1 - q ^ j) ^ (n - c) ≤ X := by
        rw [hX]
        refine pow_le_pow_left₀ (by linarith [pow_le_one₀ hq0.le hq1.le (n := j)]) ?_ _
        have := pow_le_pow_of_le_one hq0.le hq1.le hj.le
        linarith
      have := mul_le_mul_of_nonneg_left this (hbin j)
      linarith
    · push Not at hj
      have h1 : 1 ≤ t ^ j * (t ^ j0)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (pow_pos ht0 _)]
        exact pow_le_pow_right₀ ht1 hj
      have h2 : s054bin (n - k - c) (q ^ c) j * (1 - q ^ j) ^ (n - c) ≤
          s054bin (n - k - c) (q ^ c) j * (t ^ j * (t ^ j0)⁻¹) :=
        mul_le_mul_of_nonneg_left (hw1.trans h1) (hbin j)
      have h3 := mul_nonneg (hbin j) hX0
      rw [mul_assoc]
      linarith
  have hN : ((n - k - c : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hexp : (n - k - c : ℕ) * q ^ c * (t - 1) ≤ (j0 : ℝ) - μ := by
    have e : μ * (t - 1) = (j0 : ℝ) - μ := by rw [ht]; field_simp
    rw [← e, hμdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hρ0) (by linarith)
  have hfin : Real.exp ((j0 : ℝ) - μ) * (t ^ j0)⁻¹ = Real.exp (s054h j0 μ - μ) := by
    rw [Real.exp_sub (s054h _ _), s054_exp_h_nat hj0 hμ0, Real.exp_sub, ← Real.exp_one_pow j0,
      ← inv_pow, ht, inv_div, mul_div_assoc, mul_pow]
    ring
  rw [s054D_eq]
  calc ∑ j ∈ Icc 1 n, s054bin (n - k - c) (q ^ c) j * (1 - q ^ j) ^ (n - c)
      ≤ ∑ j ∈ Icc 1 n, (s054bin (n - k - c) (q ^ c) j * X +
          s054bin (n - k - c) (q ^ c) j * t ^ j * (t ^ j0)⁻¹) := sum_le_sum key
    _ = ∑ j ∈ Icc 1 n, s054bin (n - k - c) (q ^ c) j * X +
          (∑ j ∈ Icc 1 n, s054bin (n - k - c) (q ^ c) j * t ^ j) * (t ^ j0)⁻¹ := by
        rw [sum_add_distrib, sum_mul]
    _ ≤ X + Real.exp ((n - k - c : ℕ) * q ^ c * (t - 1)) * (t ^ j0)⁻¹ := by
        refine add_le_add (s054_bin_wsum_le _ hρ0 hρ1 _ _ hX0 fun _ _ => le_rfl) ?_
        exact mul_le_mul_of_nonneg_right (s054_bin_sum_le _ hρ0 hρ1 ht0.le _)
          (inv_nonneg.2 (pow_nonneg ht0.le _))
    _ ≤ X + Real.exp ((j0 : ℝ) - μ) * (t ^ j0)⁻¹ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp)
          (inv_nonneg.2 (pow_nonneg ht0.le _)))
    _ = X + Real.exp (s054h j0 μ - μ) := by rw [hfin]

/-- `(1 - q^c)^n D_{k,c}` for `c ≤ n/2`. -/
lemma s054_eD_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k c j0 : ℕ} (hn : 1 ≤ n)
    (hj0 : 1 ≤ j0) (h2c : 2 * c ≤ n) (hμ : (n : ℝ) * q ^ c ≤ j0) :
    (1 - q ^ c) ^ n * s054D q n k c ≤ Real.exp (-((n : ℝ) / 2 * q ^ j0)) +
      Real.exp (s054h j0 ((n : ℝ) * q ^ c) - 2 * ((n : ℝ) * q ^ c)) := by
  have hρ1 : q ^ c ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have he0 : 0 ≤ (1 - q ^ c) ^ n := pow_nonneg (by linarith) _
  have he1 : (1 - q ^ c) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith [pow_nonneg hq0.le c])
  have he2 : (1 - q ^ c) ^ n ≤ Real.exp (-((n : ℝ) * q ^ c)) := s054_one_sub_pow_le hρ1 n
  have hX : (1 - q ^ j0) ^ (n - c) ≤ Real.exp (-((n : ℝ) / 2 * q ^ j0)) := by
    refine (s054_one_sub_pow_le (pow_le_one₀ hq0.le hq1.le) (n - c)).trans
      (Real.exp_le_exp.2 ?_)
    have h1 : (n : ℝ) / 2 ≤ ((n - c : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - c) := by omega
      have : (n : ℝ) ≤ 2 * ((n - c : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0.le j0)
    linarith
  have hX0 : 0 ≤ (1 - q ^ j0) ^ (n - c) :=
    pow_nonneg (by linarith [pow_le_one₀ hq0.le hq1.le (n := j0)]) _
  have hD := s054D_le_chernoff hq0 hq1 (k := k) hn hj0 hμ
  set μ := (n : ℝ) * q ^ c
  calc (1 - q ^ c) ^ n * s054D q n k c
      ≤ (1 - q ^ c) ^ n * ((1 - q ^ j0) ^ (n - c) + Real.exp (s054h j0 μ - μ)) :=
        mul_le_mul_of_nonneg_left hD he0
    _ = (1 - q ^ c) ^ n * (1 - q ^ j0) ^ (n - c) +
          (1 - q ^ c) ^ n * Real.exp (s054h j0 μ - μ) := by ring
    _ ≤ 1 * Real.exp (-((n : ℝ) / 2 * q ^ j0)) +
          Real.exp (-μ) * Real.exp (s054h j0 μ - μ) :=
        add_le_add (mul_le_mul he1 hX hX0 zero_le_one)
          (mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le)
    _ = Real.exp (-((n : ℝ) / 2 * q ^ j0)) + Real.exp (s054h j0 μ - 2 * μ) := by
        rw [one_mul, ← Real.exp_add]; ring_nf

/-- `D_{k,c}` for `c > L`: three tiny terms. -/
lemma s054D_le_small {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k c j0 : ℕ} {L : ℝ} (hn : 1 ≤ n)
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hj0 : 1 ≤ j0) (hc : L < c) :
    s054D q n k c ≤ Real.exp (-((n : ℝ) / 2 * q ^ j0)) + Real.exp (s054h j0 1) +
      Real.exp (-Real.log q * L - -Real.log q * ((n : ℝ) / 2)) := by
  have hl : Real.log q < 0 := Real.log_neg hq0 hq1
  have hμeq : (n : ℝ) * q ^ c = Real.exp (-Real.log q * (L - c)) := by
    rw [hnL, s054_qpow hq0, ← Real.exp_add]; ring_nf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ0 : 0 < (n : ℝ) * q ^ c := mul_pos hn0 (pow_pos hq0 c)
  have hj00 : (1 : ℝ) ≤ j0 := by exact_mod_cast hj0
  by_cases h2c : 2 * c ≤ n
  · have hμ1 : (n : ℝ) * q ^ c ≤ 1 := by
      rw [hμeq, ← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have hD := s054D_le_chernoff hq0 hq1 (k := k) hn hj0 (hμ1.trans hj00)
    have hX : (1 - q ^ j0) ^ (n - c) ≤ Real.exp (-((n : ℝ) / 2 * q ^ j0)) := by
      refine (s054_one_sub_pow_le (pow_le_one₀ hq0.le hq1.le) (n - c)).trans
        (Real.exp_le_exp.2 ?_)
      have h1 : (n : ℝ) / 2 ≤ ((n - c : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - c) := by omega
        have : (n : ℝ) ≤ 2 * ((n - c : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0.le j0)
      linarith
    have hh : Real.exp (s054h j0 ((n : ℝ) * q ^ c) - (n : ℝ) * q ^ c) ≤
        Real.exp (s054h j0 1) := by
      refine Real.exp_le_exp.2 ?_
      have := s054h_mono_M (r := (j0 : ℝ)) (by linarith) hμ0 hμ1
      linarith
    have := Real.exp_pos (-Real.log q * L - -Real.log q * ((n : ℝ) / 2))
    linarith
  · push Not at h2c
    have hD := s054D_le_mu hq0 hq1 n k c
    have hc2 : (n : ℝ) / 2 ≤ c := by
      have : (n : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast h2c.le
      linarith
    have h3 : (n : ℝ) * q ^ c ≤ Real.exp (-Real.log q * L - -Real.log q * ((n : ℝ) / 2)) := by
      rw [hμeq]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have := Real.exp_pos (-((n : ℝ) / 2 * q ^ j0))
    have := Real.exp_pos (s054h j0 1)
    linarith

/-! ## The sum over `c` -/

lemma s054I_eq (q : ℝ) (n k : ℕ) : s054I q n k = ((n.choose k : ℝ) * q ^ (k ^ 2)) *
    ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c) := by
  unfold s054I s054bin
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [pow_add, mul_comm c k, pow_mul]
  ring

lemma s054_w_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k c : ℕ) :
    (1 - q ^ c) ^ n * s054D q n k c ≤ 1 := by
  have hρ1 : q ^ c ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have he0 : 0 ≤ (1 - q ^ c) ^ n := pow_nonneg (by linarith) _
  have he1 : (1 - q ^ c) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith [pow_nonneg hq0.le c])
  calc (1 - q ^ c) ^ n * s054D q n k c ≤ 1 * 1 :=
        mul_le_mul he1 (s054D_le_one hq0 hq1 n k c) (s054D_nonneg hq0 hq1 n k c) zero_le_one
    _ = 1 := one_mul 1

lemma s054_a_nonneg {q : ℝ} (hq0 : 0 < q) (n k : ℕ) : 0 ≤ (n.choose k : ℝ) * q ^ (k ^ 2) :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)

/-- `k > m`: the number of independent sets alone is small. -/
lemma s054I_le_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ρ0 : ℝ} (hρ : Real.exp 1 * ((n : ℝ) * q ^ k) ≤ ρ0 * k) : s054I q n k ≤ ρ0 ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hU : 0 < (n : ℝ) * q ^ k := mul_pos hn0 (pow_pos hq0 k)
  rw [s054I_eq]
  have h1 := s054_bin_wsum_le (n - k) (pow_nonneg hq0.le k) (pow_le_one₀ hq0.le hq1.le)
    (Icc 1 n) (fun c => (1 - q ^ c) ^ n * s054D q n k c) zero_le_one
    (fun c _ => s054_w_le_one hq0 hq1 n k c)
  calc (n.choose k : ℝ) * q ^ (k ^ 2) *
        ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)
      ≤ (n.choose k : ℝ) * q ^ (k ^ 2) * 1 := mul_le_mul_of_nonneg_left h1 (s054_a_nonneg hq0 n k)
    _ ≤ Real.exp (s054h k ((n : ℝ) * q ^ k)) := by
        rw [mul_one]; exact s054_choose_le hq0 hn hk
    _ = (Real.exp 1 * ((n : ℝ) * q ^ k) / k) ^ k := s054_exp_h_nat hk hU
    _ ≤ ρ0 ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [div_le_iff₀ hk0]; exact hρ

/-- `k ≤ m - 2`: with `D ≤ n q^c` the sum over `c` is exact. -/
lemma s054I_le_far {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {L Γ : ℝ} (hL : 0 < L) (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hkL : (k : ℝ) ≤ L)
    (hΓ : 1 ≤ Γ * (1 - q)) (hU : Γ * L ≤ (n : ℝ) * q ^ k) :
    s054I q n k ≤ Real.exp (L * (1 + Real.log Γ - Real.log q - (1 - q) * Γ) +
      1 / (-Real.log q)) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hΓ0 : 0 < Γ := by
    by_contra h
    push Not at h
    nlinarith
  have hΓ1 : 1 ≤ Γ := by nlinarith
  set U := (n : ℝ) * q ^ k with hUdef
  have hU0 : 0 < U := mul_pos hn0 (pow_pos hq0 k)
  have hLU : L ≤ U := by nlinarith
  have hρ0 := pow_nonneg hq0.le k
  have hρ1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have ha : (n.choose k : ℝ) * q ^ (k ^ 2) ≤ Real.exp (s054h L U) :=
    (s054_choose_le hq0 hn hk).trans (Real.exp_le_exp.2 (s054h_mono_r hk0 hkL hLU))
  -- the sum over `c`
  have hsum : ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c) ≤
      (n : ℝ) * Real.exp (-(1 - q) * U + 1 / (-Real.log q)) := by
    have hterm : ∀ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c) ≤
        (n : ℝ) * (s054bin (n - k) (q ^ k) c * q ^ c) := by
      intro c _
      have hc1 : q ^ c ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have he0 : 0 ≤ (1 - q ^ c) ^ n := pow_nonneg (by linarith) _
      have he1 : (1 - q ^ c) ^ n ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith [pow_nonneg hq0.le c])
      have hw : (1 - q ^ c) ^ n * s054D q n k c ≤ (n : ℝ) * q ^ c :=
        (mul_le_of_le_one_left (s054D_nonneg hq0 hq1 n k c) he1).trans
          (s054D_le_mu hq0 hq1 n k c)
      have := mul_le_mul_of_nonneg_left hw (s054bin_nonneg (n - k) hρ0 hρ1 c)
      linarith
    have hkq : (k : ℝ) * q ^ k ≤ 1 / (-Real.log q) := by
      rw [le_div_iff₀ hl]; exact s054_kq hq0 hq1 k
    have hNge := s054_cast_sub_ge n k
    have hexp : ((n - k : ℕ) : ℝ) * q ^ k * (q - 1) ≤ -(1 - q) * U + 1 / (-Real.log q) := by
      have h1 : ((n - k : ℕ) : ℝ) * q ^ k * (q - 1) ≤ ((n : ℝ) - k) * q ^ k * (q - 1) := by
        have := mul_le_mul_of_nonneg_right hNge hρ0
        nlinarith
      have h2 : ((n : ℝ) - k) * q ^ k * (q - 1) = -(1 - q) * U + (1 - q) * ((k : ℝ) * q ^ k) := by
        rw [hUdef]; ring
      have h3 : (1 - q) * ((k : ℝ) * q ^ k) ≤ (k : ℝ) * q ^ k := by
        have : 0 ≤ (k : ℝ) * q ^ k := mul_nonneg hk0.le hρ0
        nlinarith
      linarith
    calc ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)
        ≤ ∑ c ∈ Icc 1 n, (n : ℝ) * (s054bin (n - k) (q ^ k) c * q ^ c) := sum_le_sum hterm
      _ = (n : ℝ) * ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * q ^ c := by rw [mul_sum]
      _ ≤ (n : ℝ) * Real.exp (((n - k : ℕ) : ℝ) * q ^ k * (q - 1)) :=
          mul_le_mul_of_nonneg_left (s054_bin_sum_le _ hρ0 hρ1 hq0.le _) hn0.le
      _ ≤ (n : ℝ) * Real.exp (-(1 - q) * U + 1 / (-Real.log q)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hn0.le
  -- the exponent
  have hΓL : 0 < Γ * L := mul_pos hΓ0 hL
  have hlog := s054_mul_log_sub_le hU0 hΓL
  have hd : 0 ≤ Real.log U - Real.log (Γ * L) := sub_nonneg.2 (Real.log_le_log hΓL hU)
  have hexp2 : s054h L U + -Real.log q * L + (-(1 - q) * U + 1 / (-Real.log q)) ≤
      L * (1 + Real.log Γ - Real.log q - (1 - q) * Γ) + 1 / (-Real.log q) := by
    unfold s054h
    have e : Real.log (Γ * L) = Real.log Γ + Real.log L := Real.log_mul hΓ0.ne' hL.ne'
    -- `L d ≤ (1-q) Γ L d ≤ (1-q) (U - Γ L)`
    have h1 : L * (Real.log U - Real.log (Γ * L)) ≤
        (1 - q) * (Γ * L * (Real.log U - Real.log (Γ * L))) := by
      have := mul_le_mul_of_nonneg_right hΓ (mul_nonneg hL.le hd)
      nlinarith
    have h2 : (1 - q) * (Γ * L * (Real.log U - Real.log (Γ * L))) ≤ (1 - q) * (U - Γ * L) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    rw [e] at h1 h2
    nlinarith
  rw [s054I_eq]
  calc (n.choose k : ℝ) * q ^ (k ^ 2) *
        ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)
      ≤ Real.exp (s054h L U) * ((n : ℝ) * Real.exp (-(1 - q) * U + 1 / (-Real.log q))) :=
        mul_le_mul ha hsum (sum_nonneg fun c _ => mul_nonneg (s054bin_nonneg _ hρ0 hρ1 c)
          (mul_nonneg (pow_nonneg (by linarith [pow_le_one₀ hq0.le hq1.le (n := c)]) _)
            (s054D_nonneg hq0 hq1 n k c))) (Real.exp_pos _).le
    _ = Real.exp (s054h L U + -Real.log q * L + (-(1 - q) * U + 1 / (-Real.log q))) := by
        rw [hnL, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 hexp2

/-- One term: the number of independent sets times the probability of the class size. -/
lemma s054_ab_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k c : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hc : 1 ≤ c) :
    (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c ≤
      Real.exp (s054h k ((n : ℝ) * q ^ k) + s054h c ((n : ℝ) * q ^ k) - (n : ℝ) * q ^ k +
        1 / (-Real.log q)) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set U := (n : ℝ) * q ^ k with hUdef
  have hU0 : 0 < U := mul_pos hn0 (pow_pos hq0 k)
  have hρ0 := pow_nonneg hq0.le k
  have hρ1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
  set t := (c : ℝ) / U with ht
  have ht0 : 0 < t := div_pos hc0 hU0
  have hUt : U * t = c := by rw [ht]; field_simp
  have hch := s054_bin_le (n - k) hρ0 hρ1 ht0.le c
  have hkq : (k : ℝ) * q ^ k ≤ 1 / (-Real.log q) := by
    rw [le_div_iff₀ hl]; exact s054_kq hq0 hq1 k
  have hkq0 : 0 ≤ (k : ℝ) * q ^ k := mul_nonneg hk0.le hρ0
  have hexp : ((n - k : ℕ) : ℝ) * q ^ k * (t - 1) ≤ (c : ℝ) - U + 1 / (-Real.log q) := by
    rcases le_total 1 t with h1 | h1
    · have hN : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
      have h2 : ((n - k : ℕ) : ℝ) * q ^ k * (t - 1) ≤ (n : ℝ) * q ^ k * (t - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hρ0) (by linarith)
      have h3 : (n : ℝ) * q ^ k * (t - 1) = (c : ℝ) - U := by rw [← hUdef, ← hUt]; ring
      have := one_div_pos.2 hl
      linarith
    · have hN := s054_cast_sub_ge n k
      have h2 : ((n - k : ℕ) : ℝ) * q ^ k * (t - 1) ≤ ((n : ℝ) - k) * q ^ k * (t - 1) := by
        have := mul_le_mul_of_nonneg_right hN hρ0
        nlinarith
      have h3 : ((n : ℝ) - k) * q ^ k * (t - 1) = (c : ℝ) - U + (k : ℝ) * q ^ k * (1 - t) := by
        rw [← hUt, hUdef]; ring
      have h4 : (k : ℝ) * q ^ k * (1 - t) ≤ (k : ℝ) * q ^ k := by nlinarith
      linarith
  have htc : t ^ c * Real.exp (s054h c U) = Real.exp c := by
    rw [s054_exp_h_nat hc hU0, ← mul_pow, ← Real.exp_one_pow c]
    congr 1
    rw [ht]; field_simp
  have hb : s054bin (n - k) (q ^ k) c ≤
      Real.exp (s054h c U - U + 1 / (-Real.log q)) := by
    have h1 : s054bin (n - k) (q ^ k) c * Real.exp c ≤
        Real.exp ((c : ℝ) - U + 1 / (-Real.log q)) * Real.exp (s054h c U) := by
      rw [← htc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hch.trans (Real.exp_le_exp.2 hexp)) (Real.exp_pos _).le
    have h2 : s054bin (n - k) (q ^ k) c ≤
        Real.exp ((c : ℝ) - U + 1 / (-Real.log q)) * Real.exp (s054h c U) / Real.exp c := by
      rw [le_div_iff₀ (Real.exp_pos _)]; exact h1
    refine h2.trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
  calc (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c
      ≤ Real.exp (s054h k U) * Real.exp (s054h c U - U + 1 / (-Real.log q)) :=
        mul_le_mul (s054_choose_le hq0 hn hk) hb (s054bin_nonneg _ hρ0 hρ1 c) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma s054_count (n : ℕ) {L Z : ℝ} (hL : 0 ≤ L) (hZ : 0 ≤ Z) :
    ∑ c ∈ Icc 1 n, (if (c : ℝ) ≤ L then Z else 0) ≤ L * Z := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hZ
  have hsub : (Icc 1 n).filter (fun c : ℕ => (c : ℝ) ≤ L) ⊆ Icc 1 ⌊L⌋₊ := by
    intro c hc
    rw [mem_filter, mem_Icc] at hc
    exact mem_Icc.2 ⟨hc.1.1, Nat.le_floor hc.2⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : (((Icc 1 n).filter (fun c : ℕ => (c : ℝ) ≤ L)).card : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
    have : ((Icc 1 n).filter (fun c : ℕ => (c : ℝ) ≤ L)).card ≤ ⌊L⌋₊ := by omega
    exact_mod_cast this
  exact h2.trans (Nat.floor_le hL)

/-- `k ∈ {m - 1, m}`: the sum over `c`, split at `m` and at `L`. -/
lemma s054I_le_main {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {L H1 X W1 δ3 Y : ℝ} (hL : 0 ≤ L) (hδ0 : 0 ≤ δ3) (hY0 : 0 ≤ Y)
    (ha : s054h k ((n : ℝ) * q ^ k) ≤ H1)
    (hab : ∀ c : ℕ, m ≤ c → (c : ℝ) ≤ L →
      s054h k ((n : ℝ) * q ^ k) + s054h c ((n : ℝ) * q ^ k) - (n : ℝ) * q ^ k ≤ X)
    (hW1 : ∀ c : ℕ, 1 ≤ c → c < m → W1 ≤ (n : ℝ) * q ^ c)
    (hδ : ∀ c : ℕ, L < c → s054D q n k c ≤ δ3)
    (hd : ∀ c : ℕ, m ≤ c → (c : ℝ) ≤ L → (1 - q ^ c) ^ n * s054D q n k c ≤ Y) :
    s054I q n k ≤ Real.exp H1 * (Real.exp (-W1) + δ3) +
      L * (Real.exp (X + 1 / (-Real.log q)) * Y) := by
  have hρ0 := pow_nonneg hq0.le k
  have hρ1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have ha' : (n.choose k : ℝ) * q ^ (k ^ 2) ≤ Real.exp H1 :=
    (s054_choose_le hq0 hn hk).trans (Real.exp_le_exp.2 ha)
  have ha0 := s054_a_nonneg hq0 n k
  have hV0 : 0 ≤ Real.exp (-W1) + δ3 := by have := Real.exp_pos (-W1); linarith
  have hZ0 : 0 ≤ Real.exp (X + 1 / (-Real.log q)) * Y := mul_nonneg (Real.exp_pos _).le hY0
  have hterm : ∀ c ∈ Icc 1 n, (n.choose k : ℝ) * q ^ (k ^ 2) *
      (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)) ≤
      Real.exp H1 * (s054bin (n - k) (q ^ k) c * (Real.exp (-W1) + δ3)) +
        (if (c : ℝ) ≤ L then Real.exp (X + 1 / (-Real.log q)) * Y else 0) := by
    intro c hcmem
    have hc := (mem_Icc.1 hcmem).1
    have hb0 := s054bin_nonneg (n - k) hρ0 hρ1 c
    have hc1 : q ^ c ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have he0 : 0 ≤ (1 - q ^ c) ^ n := pow_nonneg (by linarith) _
    have he1 : (1 - q ^ c) ^ n ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [pow_nonneg hq0.le c])
    have hD0 := s054D_nonneg hq0 hq1 n k c
    have hw0 : 0 ≤ (1 - q ^ c) ^ n * s054D q n k c := mul_nonneg he0 hD0
    have hite0 : 0 ≤ (if (c : ℝ) ≤ L then Real.exp (X + 1 / (-Real.log q)) * Y else 0) := by
      split_ifs
      · exact hZ0
      · exact le_rfl
    have hfirst0 : 0 ≤ Real.exp H1 * (s054bin (n - k) (q ^ k) c * (Real.exp (-W1) + δ3)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hb0 hV0)
    -- a crude bound when the weight is small
    have crude : (1 - q ^ c) ^ n * s054D q n k c ≤ Real.exp (-W1) + δ3 →
        (n.choose k : ℝ) * q ^ (k ^ 2) *
          (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)) ≤
        Real.exp H1 * (s054bin (n - k) (q ^ k) c * (Real.exp (-W1) + δ3)) := fun hw =>
      mul_le_mul ha' (mul_le_mul_of_nonneg_left hw hb0) (mul_nonneg hb0 hw0) (Real.exp_pos _).le
    by_cases hcm : c < m
    · have hw : (1 - q ^ c) ^ n * s054D q n k c ≤ Real.exp (-W1) + δ3 := by
        have h1 : (1 - q ^ c) ^ n * s054D q n k c ≤ (1 - q ^ c) ^ n :=
          mul_le_of_le_one_right he0 (s054D_le_one hq0 hq1 n k c)
        have h2 : (1 - q ^ c) ^ n ≤ Real.exp (-((n : ℝ) * q ^ c)) := s054_one_sub_pow_le hc1 n
        have h3 : Real.exp (-((n : ℝ) * q ^ c)) ≤ Real.exp (-W1) :=
          Real.exp_le_exp.2 (by linarith [hW1 c hc hcm])
        linarith
      linarith [crude hw]
    · push Not at hcm
      by_cases hcL : (c : ℝ) ≤ L
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcL)]
        have h1 := s054_ab_le hq0 hq1 hn hk hc
        have h2 : (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c ≤
            Real.exp (X + 1 / (-Real.log q)) :=
          h1.trans (Real.exp_le_exp.2 (by linarith [hab c hcm hcL]))
        have h3 := mul_le_mul h2 (hd c hcm hcL) hw0 (Real.exp_pos _).le
        rw [← mul_assoc]
        linarith
      · push Not at hcL
        have hw : (1 - q ^ c) ^ n * s054D q n k c ≤ Real.exp (-W1) + δ3 := by
          have h1 : (1 - q ^ c) ^ n * s054D q n k c ≤ s054D q n k c :=
            mul_le_of_le_one_left hD0 he1
          have := Real.exp_pos (-W1)
          linarith [hδ c hcL]
        linarith [crude hw]
  rw [s054I_eq, mul_sum]
  calc ∑ c ∈ Icc 1 n, (n.choose k : ℝ) * q ^ (k ^ 2) *
        (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c))
      ≤ ∑ c ∈ Icc 1 n, (Real.exp H1 * (s054bin (n - k) (q ^ k) c * (Real.exp (-W1) + δ3)) +
          (if (c : ℝ) ≤ L then Real.exp (X + 1 / (-Real.log q)) * Y else 0)) :=
        sum_le_sum hterm
    _ = Real.exp H1 * ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * (Real.exp (-W1) + δ3) +
          ∑ c ∈ Icc 1 n, (if (c : ℝ) ≤ L then Real.exp (X + 1 / (-Real.log q)) * Y else 0) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ Real.exp H1 * (Real.exp (-W1) + δ3) + L * (Real.exp (X + 1 / (-Real.log q)) * Y) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (s054_bin_wsum_le _ hρ0 hρ1 _ _ hV0 fun _ _ => le_rfl) (Real.exp_pos _).le)
          (s054_count n hL hZ0)

end Modal.S054
