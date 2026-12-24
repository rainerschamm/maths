import Maths.Random.S107SMDefs
import Maths.Random.S107SMExp

/-!
# S107 with the pattern engine, part 5: the first moment from below

Theorem 107 (monograph Theorem A.37), at `p = 1/2`. The lower bound `E_low` of the pattern
engine (`|Cfg| 2^{-α} ι e₀^{n-t}`), split into factors whose logarithms are estimated in
`S107SMAsym` (`s107sm_Elow_ge`: `E_low ≥ e^{L/10}`).

* `s107sm_Elow_split`: `E_low ≥ (1 - t²/n) ι · n 2^{-t} · E W''_{64} · (1 - 2^{-c})^n · Q` with
  `E W''_{64} = s200EW (1/2) n k c` (the seed and the class, as in Theorem 64) and
  `Q = C(n,e) 2^{-ke} 2^{-δe} (1 - 2^{-e})^n (1 - 2^{-(k+1+δ)})^n` (the pool);
* `s107sm_Q_ge`: `Q ≥ exp(e (1 + log(D/e)) - 1 - log √e - 2 - n 2^{-(k+1+δ)} - 2)` with
  `D = (n + 1 - e) 2^{-k} 2^{-δ}` (`C(n,e) ≥ (n+1-e)^e/e!` and Stirling). The book uses the
  Poisson factor `(dU)^e e^{-dU}/e!` here; this is the same up to factors `e^{O(1)}`.
-/

namespace Modal.Random

open Finset Real Modal.PatSM

variable {n : ℕ}

/-- **The factors of `E_low`.** -/
lemma s107sm_Elow_split (b₁ b₂ ℓ η : Bool) {k c e : ℕ} (hn : 1 ≤ n)
    (hι : 0 ≤ s107smι k c e) (ht : 0 ≤ 1 - ((k + c + e + 1 : ℕ) : ℝ) ^ 2 / n) :
    (1 - ((k + c + e + 1 : ℕ) : ℝ) ^ 2 / n) * s107smι k c e *
        ((n : ℝ) * (1 / 2 : ℝ) ^ (k + c + e + 1)) * s200EW (1 / 2) n k c *
        (1 - (1 / 2 : ℝ) ^ c) ^ n *
        ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (s107smδ η * e) *
          (1 - (1 / 2 : ℝ) ^ e) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1 + s107smδ η)) ^ n) ≤
      psmElow (1 / 2) (s107smD n b₁ b₂ ℓ η k c e) (s107smα η k c e) (s107smι k c e) := by
  unfold psmElow
  have hs : (s107smD n b₁ b₂ ℓ η k c e).s = s107smS k c e := rfl
  have he0 : (s107smD n b₁ b₂ ℓ η k c e).e0 = s107smE0 η k c e := rfl
  rw [hs, he0, s107sm_sum_s]
  have hcard := s062_card_cfg_ge (s107smS k c e) hn
  have hprod : (∏ a, (n.choose (s107smS k c e a) : ℝ)) =
      n.choose k * n.choose c * n.choose e * n := by
    simp [s107smS, Fin.prod_univ_four]
  have hsum : (∑ a, (s107smS k c e a : ℝ)) = ((k + c + e + 1 : ℕ) : ℝ) := by
    simp [s107smS, Fin.sum_univ_four]
  rw [hprod, hsum] at hcard
  set t := k + c + e + 1 with htdef
  set a1 := 1 - (1 / 2 : ℝ) ^ k with ha1
  set a2 := 1 - (1 / 2 : ℝ) ^ c with ha2
  set a3 := 1 - (1 / 2 : ℝ) ^ e with ha3
  set a4 := 1 - (1 / 2 : ℝ) ^ (k + 1 + s107smδ η) with ha4
  have hb : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := fun j => by
    have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j
    constructor <;> linarith
  obtain ⟨a10, a11⟩ := hb k
  obtain ⟨a20, a21⟩ := hb c
  obtain ⟨a30, a31⟩ := hb e
  obtain ⟨a40, a41⟩ := hb (k + 1 + s107smδ η)
  have hE0 : s107smE0 η k c e = a1 * a2 * a3 * a4 := rfl
  have he : a1 ^ (n - k - c) * a2 ^ n * a3 ^ n * a4 ^ n ≤ s107smE0 η k c e ^ (n - t) := by
    rw [hE0, mul_pow, mul_pow, mul_pow]
    have h1 : a1 ^ (n - k - c) ≤ a1 ^ (n - t) := pow_le_pow_of_le_one a10 a11 (by omega)
    have h2 : a2 ^ n ≤ a2 ^ (n - t) := pow_le_pow_of_le_one a20 a21 (by omega)
    have h3 : a3 ^ n ≤ a3 ^ (n - t) := pow_le_pow_of_le_one a30 a31 (by omega)
    have h4 : a4 ^ n ≤ a4 ^ (n - t) := pow_le_pow_of_le_one a40 a41 (by omega)
    gcongr
  have hα : (1 - 1 / 2 : ℝ) ^ s107smα η k c e = (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c *
      (1 / 2 : ℝ) ^ t * (((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (s107smδ η * e)) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add]
    congr 1
    unfold s107smα
    ring
  have hEW : s200EW (1 / 2) n k c = n.choose k * ((n - k).choose c *
      ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c))) := by
    rw [s200_EW_eq]; unfold s200P1; norm_num; left; left; rfl
  have hch : ((n - k).choose c : ℝ) ≤ n.choose c := by
    exact_mod_cast Nat.choose_le_choose c (Nat.sub_le n k)
  have hpos : 0 ≤ (1 - 1 / 2 : ℝ) ^ s107smα η k c e * s107smι k c e := by positivity
  calc _ = (1 - (t : ℝ) ^ 2 / n) * s107smι k c e * ((n : ℝ) * (1 / 2 : ℝ) ^ t) *
          ((n.choose k : ℝ) * ((n - k).choose c *
            ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) * a2 ^ n *
          ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (s107smδ η * e) *
            a3 ^ n * a4 ^ n) := by rw [hEW]
    _ ≤ (n.choose k * n.choose c * n.choose e * n : ℝ) * (1 - (t : ℝ) ^ 2 / n) *
          ((1 - 1 / 2 : ℝ) ^ s107smα η k c e * s107smι k c e *
            (a1 ^ (n - k - c) * a2 ^ n * a3 ^ n * a4 ^ n)) := by
        rw [hα]
        have : 0 ≤ (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c) := by
          positivity
        calc _ ≤ (1 - (t : ℝ) ^ 2 / n) * s107smι k c e * ((n : ℝ) * (1 / 2 : ℝ) ^ t) *
              ((n.choose k : ℝ) * (n.choose c *
                ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) * a2 ^ n *
              ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (s107smδ η * e) *
                a3 ^ n * a4 ^ n) := by gcongr
          _ = _ := by ring
    _ ≤ ((s062Cfg n (s107smS k c e)).card : ℝ) *
          ((1 - 1 / 2 : ℝ) ^ s107smα η k c e * s107smι k c e *
            (a1 ^ (n - k - c) * a2 ^ n * a3 ^ n * a4 ^ n)) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        positivity
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left he hpos

/-- `(1 - x)^n ≥ exp(-n x - 2 n x²)` for `0 ≤ x ≤ 1/2`. -/
lemma s107_one_sub_pow_ge {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (m : ℕ) :
    Real.exp (-(m * x) - 2 * (m * x ^ 2)) ≤ (1 - x) ^ m := by
  have h1x : 0 < 1 - x := by linarith
  rw [← Real.exp_log (pow_pos h1x m), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have hlog := Modal.S045.log_one_sub_ge hx
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- **The pool factor from below.** -/
lemma s107sm_Q_ge {k e δ : ℕ} (he1 : 1 ≤ e) (hen : e ≤ n) (hδ : 1 ≤ k + 1 + δ)
    (hne : (n : ℝ) * (1 / 2 : ℝ) ^ e ≤ 1)
    (hx2 : (n : ℝ) * ((1 / 2 : ℝ) ^ (k + 1 + δ)) ^ 2 ≤ 1) :
    Real.exp (e * (1 + Real.log (((n + 1 - e : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ δ / e)) -
        1 - Real.log (Real.sqrt e) - 2 - n * (1 / 2 : ℝ) ^ (k + 1 + δ) - 2) ≤
      (n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (δ * e) *
        (1 - (1 / 2 : ℝ) ^ e) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1 + δ)) ^ n := by
  set M : ℝ := ((n + 1 - e : ℕ) : ℝ) with hM
  set y : ℝ := (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ δ with hy
  have hy0 : 0 < y := by positivity
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast (by omega : 0 < n + 1 - e)
  have he0 : (0 : ℝ) < e := by exact_mod_cast he1
  set D := M * y with hD
  have hD0 : 0 < D := mul_pos hM0 hy0
  have eD : M * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ δ = D := by rw [hD, hy]; ring
  rw [eD]
  -- the binomial factor
  have hchoose := s200_choose_ge n e
  have hfac := s055_factorial_le e he1
  have hpow : ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (δ * e) = y ^ e := by
    rw [hy, mul_pow, pow_mul]
  have hB : (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) ≤
      (n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (δ * e) := by
    rw [mul_assoc, hpow]
    have e1 : (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) =
        M ^ e / (Real.exp 1 * Real.sqrt e * ((e : ℝ) / Real.exp 1) ^ e) * y ^ e := by
      rw [hD, div_pow, mul_pow, mul_pow, div_pow]
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy0.le e)
    refine le_trans ?_ hchoose
    exact div_le_div_of_nonneg_left (pow_nonneg hM0.le e) (by positivity) hfac
  have hexpB : Real.exp (e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e)) =
      (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (Real.sqrt_pos.2 he0), Real.exp_natCast_mul,
      Real.exp_add, Real.exp_log (div_pos hD0 he0)]
    rw [hD]; ring
  -- the two outside factors
  have hq1 : (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he1
      _ = 1 / 2 := by norm_num
  have hq2 : (1 / 2 : ℝ) ^ (k + 1 + δ) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1 + δ) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ
      _ = 1 / 2 := by norm_num
  have h3 := s107_one_sub_pow_ge (by positivity) hq1 n
  have h4 := s107_one_sub_pow_ge (by positivity) hq2 n
  have h3' : Real.exp (-2) ≤ (1 - (1 / 2 : ℝ) ^ e) ^ n := by
    refine le_trans (Real.exp_le_exp.2 ?_) h3
    have : (n : ℝ) * ((1 / 2 : ℝ) ^ e) ^ 2 ≤ n * (1 / 2 : ℝ) ^ e / 2 := by
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ e := by positivity
      have : ((1 / 2 : ℝ) ^ e) ^ 2 ≤ (1 / 2 : ℝ) ^ e / 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
      linarith
    linarith
  have h4' : Real.exp (-(n * (1 / 2 : ℝ) ^ (k + 1 + δ)) - 2) ≤
      (1 - (1 / 2 : ℝ) ^ (k + 1 + δ)) ^ n := by
    refine le_trans (Real.exp_le_exp.2 ?_) h4
    linarith
  have e2 : Real.exp (e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e) - 2 -
      n * (1 / 2 : ℝ) ^ (k + 1 + δ) - 2) =
      Real.exp (e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e)) * Real.exp (-2) *
        Real.exp (-(n * (1 / 2 : ℝ) ^ (k + 1 + δ)) - 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e2, hexpB]
  have hB0 : 0 ≤ (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) := by positivity
  have hc3 : 0 ≤ (1 - (1 / 2 : ℝ) ^ e) ^ n := pow_nonneg (by linarith) n
  have hc4 : 0 ≤ (1 - (1 / 2 : ℝ) ^ (k + 1 + δ)) ^ n := pow_nonneg (by linarith) n
  calc _ ≤ ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (δ * e)) *
        (1 - (1 / 2 : ℝ) ^ e) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1 + δ)) ^ n := by
        refine mul_le_mul (mul_le_mul hB h3' (Real.exp_pos _).le (hB0.trans hB)) h4'
          (Real.exp_pos _).le (mul_nonneg (hB0.trans hB) hc3)
    _ = _ := by ring

end Modal.Random
