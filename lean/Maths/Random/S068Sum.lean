import Maths.Random.S068Prob

/-!
# S68, part 2: the union bound tends to zero

Monograph, chapter 4, Theorem `thm:two-seeds`, every `0 < p < 1`, `q = 1 - p`,
`L = log n / log(1/q)`, `K = ⌈L⌉ + 1`, `U = n q^k`, `U' = n q^{k'}`.

* `C(n,K) q^{K²} ≤ (n q^K)^K ≤ q^K ≤ 1/n` (`s068_G_le`).
* For `1 ≤ k, k' < K` the pair term is at most
  `g = (1/n) (U^{k+1}/k!) (U'^{k'+1}/k'!) e^{-z(a-1)}`, `a = n - k - k'`,
  `z = q^k (1 - q^{k'}) + q^{k'} (1 - q^k)` (`s068_term_le`): `D₁^a - D₂^a ≤ a q^{k+k'} D₁^{a-1}`.
* With a fixed `k₁` such that `log(1/(1 - q^{k₁})) ≤ log(1/q)/8`: if `k, k' ≥ k₁`, then
  `z(a-1) ≥ θ (U + U')` with `θ = (1 - q^{k₁}) β`, `β = (n - 2K - 1)/n`, and
  `U^{m} e^{-θU} ≤ m!/θ^m` gives `g ≤ K² θ^{-2K}/n`, of order `n^{-3/4} (log n)²`. If
  `k < k₁` (or `k' < k₁`), `z ≥ (q^{k₁} p + p q^{k'})/2` and `U ≤ n` give
  `g ≤ n^{k₁} e^{-p q^{k₁} β n/2} K (2/(pβ))^K`, which decays exponentially.

This is the book's route with Lemma 65 replaced by its two ingredients (the bound for
`U^m e^{-θU}` and the cut at `K ≈ L` through the independent `K`-sets), and with a fixed
`θ = (1 - q^{k₁})β` close to `1` in place of `θ = 1 - ρ`, `ρ = L³/n`; the result is
`O(n^{-3/4 + o(1)})` rather than the book's `n^{-1+o(1)}` (limit only is claimed).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

/-! ## Pure inequalities -/

lemma s068_pow_sub_pow {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (a : ℕ) :
    x ^ a - y ^ a ≤ a * (x - y) * x ^ (a - 1) := by
  rw [← (Commute.all x y).geom_sum₂_mul a]
  have hx : 0 ≤ x := hy.trans hxy
  have h : ∑ i ∈ range a, x ^ i * y ^ (a - 1 - i) ≤ a * x ^ (a - 1) := by
    calc ∑ i ∈ range a, x ^ i * y ^ (a - 1 - i) ≤ ∑ i ∈ range a, x ^ (a - 1) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          calc x ^ i * y ^ (a - 1 - i) ≤ x ^ i * x ^ (a - 1 - i) := by gcongr
            _ = x ^ (a - 1) := by rw [← pow_add]; congr 1; omega
      _ = a * x ^ (a - 1) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hxy' : 0 ≤ x - y := by linarith
  nlinarith

/-- `U^{k+1}/k! · e^{-θU} ≤ (k+1) θ^{-(k+1)}`. -/
lemma s068_pois1 {U θ : ℝ} (hU : 0 ≤ U) (hθ : 0 < θ) (k : ℕ) :
    U ^ (k + 1) / (k ! : ℝ) * Real.exp (-(θ * U)) ≤ (k + 1) * (1 / θ) ^ (k + 1) := by
  have h := s065_pow_exp_le hU hθ (k + 1)
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [Nat.factorial_succ, Nat.cast_mul] at h
  calc U ^ (k + 1) / (k ! : ℝ) * Real.exp (-(θ * U))
      = (U ^ (k + 1) * Real.exp (-(θ * U))) / (k ! : ℝ) := by ring
    _ ≤ ((k + 1 : ℕ) * (k ! : ℝ) / θ ^ (k + 1)) / (k ! : ℝ) := by gcongr
    _ = (k + 1) * (1 / θ) ^ (k + 1) := by
        rw [one_div_pow]; push_cast; field_simp

/-! ## The pair term -/

section Term

variable {p : ℝ}

/-- The pair term without the guard. -/
noncomputable def s068F' (p : ℝ) (n k k' : ℕ) : ℝ :=
  ((1 - p) ^ k * (1 - (1 - p) ^ k')) ^ k * ((1 - (1 - p) ^ k) * (1 - p) ^ k') ^ k' *
    ((1 - (1 - p) ^ k - (1 - p) ^ k' + 2 * ((1 - p) ^ k * (1 - p) ^ k')) ^ (n - k - k') -
     ((1 - (1 - p) ^ k) * (1 - (1 - p) ^ k')) ^ (n - k - k'))

/-- `z = q^k (1 - q^{k'}) + q^{k'} (1 - q^k)`. -/
noncomputable def s068z (p : ℝ) (k k' : ℕ) : ℝ :=
  (1 - p) ^ k * (1 - (1 - p) ^ k') + (1 - p) ^ k' * (1 - (1 - p) ^ k)

/-- The bound `g`. -/
noncomputable def s068g (p : ℝ) (n k k' : ℕ) : ℝ :=
  1 / n * (((n : ℝ) * (1 - p) ^ k) ^ (k + 1) / (k ! : ℝ)) *
    (((n : ℝ) * (1 - p) ^ k') ^ (k' + 1) / (k' ! : ℝ)) *
    Real.exp (-(s068z p k k' * ((n - k - k' - 1 : ℕ) : ℝ)))

lemma s068_term_le (hp0 : 0 < p) (hp1 : p < 1) {n k k' : ℕ} (hn : 1 ≤ n) (hkk : k + k' ≤ n) :
    (n.choose k : ℝ) * ((n - k).choose k' : ℝ) * s068F' p n k k' ≤ s068g p n k k' := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have a2 : q ^ k' ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have b1 : 0 ≤ 1 - q ^ k := by linarith
  have b2 : 0 ≤ 1 - q ^ k' := by linarith
  have hqk : 0 ≤ q ^ k := by positivity
  have hqk' : 0 ≤ q ^ k' := by positivity
  set D1 := 1 - q ^ k - q ^ k' + 2 * (q ^ k * q ^ k')
  set D2 := (1 - q ^ k) * (1 - q ^ k')
  set z := s068z p k k'
  have hz : D1 = 1 - z := by simp only [D1, z, s068z, ← hq]; ring
  have hD2 : 0 ≤ D2 := mul_nonneg b1 b2
  have hD12 : D2 ≤ D1 := by simp only [D1, D2]; nlinarith [mul_nonneg hqk hqk']
  have hdiff : D1 - D2 = q ^ k * q ^ k' := by simp only [D1, D2]; ring
  have hz0 : 0 ≤ z := by simp only [z, s068z, ← hq]; positivity
  set a := n - k - k'
  have hpow := s068_pow_sub_pow hD2 hD12 a
  have hD1e : D1 ^ (a - 1) ≤ Real.exp (-(z * ((n - k - k' - 1 : ℕ) : ℝ))) := by
    rw [hz]
    have h0 : 0 ≤ 1 - z := by rw [← hz]; linarith
    calc (1 - z) ^ (a - 1) ≤ Real.exp (-z) ^ (a - 1) :=
          pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg z) _
      _ = Real.exp (-(z * ((n - k - k' - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_natCast_mul]; congr 1; simp only [a]; ring
  have hA : (q ^ k * (1 - q ^ k')) ^ k ≤ q ^ (k ^ 2) := by
    rw [sq, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have hB : ((1 - q ^ k) * q ^ k') ^ k' ≤ q ^ (k' ^ 2) := by
    rw [sq, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) k'
  have hc1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := Nat.choose_le_pow_div k n
  have hc2 : ((n - k).choose k' : ℝ) ≤ (n : ℝ) ^ k' / (k' ! : ℝ) := by
    refine (Nat.choose_le_pow_div k' (n - k)).trans ?_
    gcongr; exact_mod_cast Nat.sub_le n k
  have ha : (a : ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
  have hdiffle : D1 ^ a - D2 ^ a ≤ n * (q ^ k * q ^ k') *
      Real.exp (-(z * ((n - k - k' - 1 : ℕ) : ℝ))) := by
    refine hpow.trans ?_
    rw [hdiff]
    have : 0 ≤ D1 ^ (a - 1) := pow_nonneg (hD2.trans hD12) _
    calc (a : ℝ) * (q ^ k * q ^ k') * D1 ^ (a - 1)
        ≤ n * (q ^ k * q ^ k') * D1 ^ (a - 1) := by gcongr
      _ ≤ n * (q ^ k * q ^ k') * Real.exp (-(z * ((n - k - k' - 1 : ℕ) : ℝ))) := by gcongr
  have hd0 : 0 ≤ D1 ^ a - D2 ^ a := by
    have := pow_le_pow_left₀ hD2 hD12 a; linarith
  unfold s068F' s068g
  rw [← hq]
  have hE : 0 ≤ Real.exp (-(z * ((n - k - k' - 1 : ℕ) : ℝ))) := (Real.exp_pos _).le
  have hfk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hfk' : (0 : ℝ) < k' ! := by exact_mod_cast Nat.factorial_pos k'
  calc (n.choose k : ℝ) * ((n - k).choose k' : ℝ) *
        ((q ^ k * (1 - q ^ k')) ^ k * ((1 - q ^ k) * q ^ k') ^ k' * (D1 ^ a - D2 ^ a))
      ≤ ((n : ℝ) ^ k / (k ! : ℝ)) * ((n : ℝ) ^ k' / (k' ! : ℝ)) *
        (q ^ (k ^ 2) * q ^ (k' ^ 2) * (n * (q ^ k * q ^ k') *
          Real.exp (-(z * ((n - k - k' - 1 : ℕ) : ℝ))))) := by
        gcongr
    _ = 1 / n * (((n : ℝ) * q ^ k) ^ (k + 1) / (k ! : ℝ)) *
          (((n : ℝ) * q ^ k') ^ (k' + 1) / (k' ! : ℝ)) *
          Real.exp (-(z * ((n - k - k' - 1 : ℕ) : ℝ))) := by
        have e1 : q ^ (k ^ 2) = (q ^ k) ^ k := by rw [← pow_mul, sq]
        have e2 : q ^ (k' ^ 2) = (q ^ k') ^ k' := by rw [← pow_mul, sq]
        rw [e1, e2, mul_pow, mul_pow, pow_succ (n : ℝ), pow_succ (n : ℝ), pow_succ (q ^ k'),
          pow_succ (q ^ k)]
        field_simp

end Term

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

/-! ## The regions -/

section Regions

variable {p : ℝ}

lemma s068_z_symm (p : ℝ) (k k' : ℕ) : s068z p k k' = s068z p k' k := by
  unfold s068z; ring

lemma s068_g_symm (p : ℝ) (n k k' : ℕ) : s068g p n k k' = s068g p n k' k := by
  unfold s068g
  rw [s068_z_symm, show n - k - k' - 1 = n - k' - k - 1 by omega]
  ring

lemma s068_g_nonneg (hp1 : p < 1) (n k k' : ℕ) : 0 ≤ s068g p n k k' := by
  unfold s068g
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- The cast of `a - 1`. -/
lemma s068_cast_a {n k k' K : ℕ} (hk : k < K) (hk' : k' < K) (hn : 2 * K + 1 ≤ n) :
    (n : ℝ) - 2 * K - 1 ≤ ((n - k - k' - 1 : ℕ) : ℝ) := by
  have h : k + k' + 1 ≤ n := by omega
  rw [show n - k - k' - 1 = n - (k + k' + 1) by omega, Nat.cast_sub h]
  push_cast
  have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  have : (k' : ℝ) + 1 ≤ K := by exact_mod_cast hk'
  linarith

/-- **Region (i)**: `k, k' ≥ k₁`. -/
lemma s068_region1 (hp0 : 0 < p) (hp1 : p < 1) {n k k' K k1 : ℕ} (hn : 2 * K + 2 ≤ n)
    (hk1p : 1 ≤ k1) (hk1 : k1 ≤ k) (hk1' : k1 ≤ k') (hk : k < K) (hk' : k' < K) :
    s068g p n k k' ≤ 1 / n * ((K : ℝ) ^ 2 *
      (1 / ((1 - (1 - p) ^ k1) * (((n : ℝ) - 2 * K - 1) / n))) ^ (2 * K)) := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set ε := q ^ k1 with hεdef
  have hε1 : ε < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hε0 : 0 ≤ ε := by positivity
  set β := ((n : ℝ) - 2 * K - 1) / n with hβ
  have hβ0 : 0 < β := by
    rw [hβ]
    have : (2 * K + 2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos _ hn0; linarith
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one hn0]; have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith
  set θ := (1 - ε) * β with hθ
  have hθ0 : 0 < θ := mul_pos (by linarith) hβ0
  have hθ1 : θ ≤ 1 := by
    rw [hθ]; calc (1 - ε) * β ≤ 1 * 1 := by gcongr <;> linarith
      _ = 1 := by ring
  set U := (n : ℝ) * q ^ k
  set U' := (n : ℝ) * q ^ k'
  have hU0 : 0 ≤ U := by positivity
  have hU0' : 0 ≤ U' := by positivity
  have hqk : q ^ k' ≤ ε := pow_le_pow_of_le_one hq0.le hq1.le hk1'
  have hqk2 : q ^ k ≤ ε := pow_le_pow_of_le_one hq0.le hq1.le hk1
  have hz : (1 - ε) * (q ^ k + q ^ k') ≤ s068z p k k' := by
    unfold s068z; rw [← hq]
    have : 0 ≤ q ^ k := by positivity
    have : 0 ≤ q ^ k' := by positivity
    nlinarith
  have ha := s068_cast_a (n := n) hk hk' (by omega)
  have hexp : θ * U + θ * U' ≤ s068z p k k' * ((n - k - k' - 1 : ℕ) : ℝ) := by
    have h1 : θ * U + θ * U' = (1 - ε) * (q ^ k + q ^ k') * (β * n) := by
      simp only [θ, U, U']; ring
    have h2 : β * n = (n : ℝ) - 2 * K - 1 := by rw [hβ]; field_simp
    rw [h1, h2]
    have hz0 : 0 ≤ (1 - ε) * (q ^ k + q ^ k') := by
      have : 0 ≤ q ^ k := by positivity
      have : 0 ≤ q ^ k' := by positivity
      have : 0 ≤ 1 - ε := by linarith
      positivity
    have hb0 : 0 ≤ (n : ℝ) - 2 * K - 1 := by
      have : (2 * K + 2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_le_mul hz ha hb0 (hz0.trans hz)
  have hP := s068_pois1 hU0 hθ0 k
  have hP' := s068_pois1 hU0' hθ0 k'
  have hX : 0 ≤ U ^ (k + 1) / (k ! : ℝ) := by positivity
  have hX' : 0 ≤ U' ^ (k' + 1) / (k' ! : ℝ) := by positivity
  have hiθ : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
  unfold s068g
  rw [← hq]
  calc 1 / n * (U ^ (k + 1) / (k ! : ℝ)) * (U' ^ (k' + 1) / (k' ! : ℝ)) *
        Real.exp (-(s068z p k k' * ((n - k - k' - 1 : ℕ) : ℝ)))
      ≤ 1 / n * (U ^ (k + 1) / (k ! : ℝ)) * (U' ^ (k' + 1) / (k' ! : ℝ)) *
        Real.exp (-(θ * U + θ * U')) := by
        gcongr
    _ = 1 / n * ((U ^ (k + 1) / (k ! : ℝ) * Real.exp (-(θ * U))) *
        (U' ^ (k' + 1) / (k' ! : ℝ) * Real.exp (-(θ * U')))) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ 1 / n * (((k : ℝ) + 1) * (1 / θ) ^ (k + 1) * (((k' : ℝ) + 1) * (1 / θ) ^ (k' + 1))) := by
        gcongr
    _ = 1 / n * ((((k : ℝ) + 1) * ((k' : ℝ) + 1)) * (1 / θ) ^ (k + 1 + (k' + 1))) := by
        rw [pow_add]; ring
    _ ≤ 1 / n * ((K : ℝ) ^ 2 * (1 / θ) ^ (2 * K)) := by
        have h1 : ((k : ℝ) + 1) * ((k' : ℝ) + 1) ≤ (K : ℝ) ^ 2 := by
          have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
          have : (k' : ℝ) + 1 ≤ K := by exact_mod_cast hk'
          rw [sq]; gcongr
        have h2 : (1 / θ) ^ (k + 1 + (k' + 1)) ≤ (1 / θ) ^ (2 * K) :=
          pow_le_pow_right₀ hiθ (by omega)
        gcongr

/-- **Region (ii)**: `k < k₁`. -/
lemma s068_region2 (hp0 : 0 < p) (hp1 : p < 1) {n k k' K k1 : ℕ} (hn : 2 * K + 2 ≤ n)
    (hk1 : k < k1) (hk1' : 1 ≤ k') (hk : k < K) (hk' : k' < K) (hk0 : 1 ≤ k) :
    s068g p n k k' ≤ 1 / n * ((n : ℝ) ^ k1 *
      Real.exp (-((1 - p) ^ k1 * p * (((n : ℝ) - 2 * K - 1) / n) * n / 2)) *
        (K * (2 / (p * (((n : ℝ) - 2 * K - 1) / n))) ^ K)) := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  set β := ((n : ℝ) - 2 * K - 1) / n with hβ
  have hβ0 : 0 < β := by
    rw [hβ]
    have : (2 * K + 2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos _ hn0; linarith
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one hn0]; have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith
  set A := q ^ k1 * p with hA
  have hA0 : 0 ≤ A := by positivity
  set U := (n : ℝ) * q ^ k
  set U' := (n : ℝ) * q ^ k'
  have hU0 : 0 ≤ U := by positivity
  have hU0' : 0 ≤ U' := by positivity
  have hUn : U ≤ n := by
    have : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    simp only [U]; nlinarith
  have hp1q : ∀ j : ℕ, 1 ≤ j → p ≤ 1 - q ^ j := fun j hj => by
    have : q ^ j ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
    simp only [q] at this ⊢; linarith
  have hz : (A + p * q ^ k') / 2 ≤ s068z p k k' := by
    unfold s068z; rw [← hq]
    have h1 : A ≤ q ^ k * (1 - q ^ k') := by
      rw [hA]
      have : q ^ k1 ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le hk1.le
      have := hp1q k' hk1'
      have : 0 ≤ q ^ k1 := by positivity
      nlinarith
    have h2 : p * q ^ k' ≤ q ^ k' * (1 - q ^ k) := by
      have := hp1q k hk0
      have : 0 ≤ q ^ k' := by positivity
      nlinarith
    have : 0 ≤ q ^ k * (1 - q ^ k') := by
      have := hp1q k' hk1'
      have : 0 ≤ q ^ k := by positivity
      nlinarith
    have : 0 ≤ q ^ k' * (1 - q ^ k) := by
      have := hp1q k hk0
      have : 0 ≤ q ^ k' := by positivity
      nlinarith
    linarith
  have ha := s068_cast_a (n := n) hk hk' (by omega)
  have hexp : A * β * n / 2 + p * β / 2 * U' ≤
      s068z p k k' * ((n - k - k' - 1 : ℕ) : ℝ) := by
    have h2 : β * n = (n : ℝ) - 2 * K - 1 := by rw [hβ]; field_simp
    have h1 : A * β * n / 2 + p * β / 2 * U' = (A + p * q ^ k') / 2 * (β * n) := by
      simp only [U']; ring
    rw [h1, h2]
    have hz0 : 0 ≤ (A + p * q ^ k') / 2 := by positivity
    have hb0 : 0 ≤ (n : ℝ) - 2 * K - 1 := by
      have : (2 * K + 2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_le_mul hz ha hb0 (hz0.trans hz)
  have hpb : 0 < p * β / 2 := by positivity
  have hP' := s068_pois1 hU0' hpb k'
  have hX : U ^ (k + 1) / (k ! : ℝ) ≤ (n : ℝ) ^ k1 := by
    have hf : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_pos k
    calc U ^ (k + 1) / (k ! : ℝ) ≤ U ^ (k + 1) := div_le_self (by positivity) hf
      _ ≤ (n : ℝ) ^ (k + 1) := pow_le_pow_left₀ hU0 hUn _
      _ ≤ (n : ℝ) ^ k1 := pow_le_pow_right₀ hn1 (by omega)
  have hX' : 0 ≤ U' ^ (k' + 1) / (k' ! : ℝ) := by positivity
  have hi : 1 ≤ 1 / (p * β / 2) := by
    rw [le_div_iff₀ hpb]; nlinarith
  unfold s068g
  rw [← hq]
  calc 1 / n * (U ^ (k + 1) / (k ! : ℝ)) * (U' ^ (k' + 1) / (k' ! : ℝ)) *
        Real.exp (-(s068z p k k' * ((n - k - k' - 1 : ℕ) : ℝ)))
      ≤ 1 / n * (U ^ (k + 1) / (k ! : ℝ)) * (U' ^ (k' + 1) / (k' ! : ℝ)) *
        Real.exp (-(A * β * n / 2 + p * β / 2 * U')) := by
        gcongr
    _ = 1 / n * (U ^ (k + 1) / (k ! : ℝ) * Real.exp (-(A * β * n / 2)) *
        (U' ^ (k' + 1) / (k' ! : ℝ) * Real.exp (-(p * β / 2 * U')))) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ 1 / n * ((n : ℝ) ^ k1 * Real.exp (-(A * β * n / 2)) *
        (((k' : ℝ) + 1) * (1 / (p * β / 2)) ^ (k' + 1))) := by
        gcongr
    _ ≤ 1 / n * ((n : ℝ) ^ k1 * Real.exp (-(A * β * n / 2)) *
        (K * (2 / (p * β)) ^ K)) := by
        have h1 : (k' : ℝ) + 1 ≤ K := by exact_mod_cast hk'
        have e : 1 / (p * β / 2) = 2 / (p * β) := by field_simp
        rw [e] at hi ⊢
        have h2 : (2 / (p * β)) ^ (k' + 1) ≤ (2 / (p * β)) ^ K :=
          pow_le_pow_right₀ hi (by omega)
        gcongr

/-- **The main sum**, for `2K + 2 ≤ n` and `k₁ ≥ 1`. -/
theorem s068_main_le (hp0 : 0 < p) (hp1 : p < 1) {n K k1 : ℕ} (hn : 2 * K + 2 ≤ n)
    (hk1 : 1 ≤ k1) :
    ∑ k ∈ Icc 1 n, ∑ k' ∈ Icc 1 (n - k),
      ((n.choose k : ℝ) * ((n - k).choose k' : ℝ)) * s068F p n K k k' ≤
      (K : ℝ) ^ 2 * (1 / n * ((K : ℝ) ^ 2 *
        (1 / ((1 - (1 - p) ^ k1) * (((n : ℝ) - 2 * K - 1) / n))) ^ (2 * K)) +
      2 * (1 / n * ((n : ℝ) ^ k1 *
        Real.exp (-((1 - p) ^ k1 * p * (((n : ℝ) - 2 * K - 1) / n) * n / 2)) *
          (K * (2 / (p * (((n : ℝ) - 2 * K - 1) / n))) ^ K)))) := by
  set R1 := 1 / (n : ℝ) * ((K : ℝ) ^ 2 *
    (1 / ((1 - (1 - p) ^ k1) * (((n : ℝ) - 2 * K - 1) / n))) ^ (2 * K)) with hR1
  set R2 := 1 / (n : ℝ) * ((n : ℝ) ^ k1 *
    Real.exp (-((1 - p) ^ k1 * p * (((n : ℝ) - 2 * K - 1) / n) * n / 2)) *
      (K * (2 / (p * (((n : ℝ) - 2 * K - 1) / n))) ^ K)) with hR2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : (0 : ℝ) ≤ ((n : ℝ) - 2 * K - 1) / n := by
    have : (2 * K + 2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_nonneg _ hn0.le; linarith
  have hR10 : 0 ≤ R1 := by
    rw [hR1]
    have : 0 ≤ 1 - (1 - p) ^ k1 := by
      have : (1 - p) ^ k1 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    positivity
  have hR20 : 0 ≤ R2 := by rw [hR2]; positivity
  have hterm : ∀ k ∈ Icc 1 n, ∀ k' ∈ Icc 1 (n - k),
      ((n.choose k : ℝ) * ((n - k).choose k' : ℝ)) * s068F p n K k k' ≤
        if k < K ∧ k' < K then R1 + 2 * R2 else 0 := by
    intro k hk k' hk'
    simp only [mem_Icc] at hk hk'
    unfold s068F
    split_ifs with hK
    · have h1 := s068_term_le (n := n) (k := k) (k' := k') hp0 hp1 (by omega) (by omega)
      unfold s068F' at h1
      refine h1.trans ?_
      by_cases hc1 : k1 ≤ k ∧ k1 ≤ k'
      · have := s068_region1 hp0 hp1 hn hk1 hc1.1 hc1.2 hK.1 hK.2
        linarith
      · by_cases hc2 : k < k1
        · have := s068_region2 hp0 hp1 hn hc2 hk'.1 hK.1 hK.2 hk.1
          linarith
        · have hc3 : k' < k1 := by omega
          have := s068_region2 hp0 hp1 hn hc3 hk.1 hK.2 hK.1 hk'.1
          rw [← s068_g_symm] at this
          linarith
    · simp
  refine (sum_le_sum fun k hk => sum_le_sum fun k' hk' => hterm k hk k' hk').trans ?_
  have hc0 : 0 ≤ R1 + 2 * R2 := by positivity
  have hinner : ∀ k ∈ Icc 1 n, ∑ k' ∈ Icc 1 (n - k),
      (if k < K ∧ k' < K then R1 + 2 * R2 else 0) ≤
      if k < K then K * (R1 + 2 * R2) else 0 := by
    intro k _
    split_ifs with hk
    · simp only [hk, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hc0
      have : ((Icc 1 (n - k)).filter fun k' => k' < K) ⊆ range K := by
        intro k' h; simp only [mem_filter, mem_range] at h ⊢; exact h.2
      exact_mod_cast (card_le_card this).trans (card_range K).le
    · simp [hk]
  refine (sum_le_sum hinner).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : ((Icc 1 n).filter fun k => k < K) ⊆ range K := by
    intro k h; simp only [mem_filter, mem_range] at h ⊢; exact h.2
  have hcard : (((Icc 1 n).filter fun k => k < K).card : ℝ) ≤ K := by
    exact_mod_cast (card_le_card this).trans (card_range K).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc (((Icc 1 n).filter fun k => k < K).card : ℝ) * (K * (R1 + 2 * R2))
      ≤ K * (K * (R1 + 2 * R2)) := by gcongr
    _ = (K : ℝ) ^ 2 * (R1 + 2 * R2) := by ring

end Regions

end Modal.Random
