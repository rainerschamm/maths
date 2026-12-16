import Maths.Random.S093Part
import Maths.Random.S073EY
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# S93, part 13: crude local limit bounds

* `s093_fact_le`: `k! ≤ e √k (k/e)^k` (Stirling's sequence is decreasing).
* `s093_poisson_ge`: `μ^k/k! ≥ e^{μ} exp(-(k-μ)²/μ - 1)/√k` (the book's "local limit theorem in
  its crudest form").
* `s093_one_sub_pow_ge`: `(1 - x)^n ≥ exp(-n x - 2 n x²)` for `0 ≤ x ≤ 1/2`.
-/

namespace Modal.Random

open Real

lemma s093_fact_le {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hpos : 0 < √(2 * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) / exp 1) ^ (j + 1) := by
    have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    positivity
  rw [div_le_iff₀ hpos] at h
  have e2 : √(2 * ((j + 1 : ℕ) : ℝ)) = √2 * √((j + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [e2] at h
  have hs2 : 0 < √(2 : ℝ) := by positivity
  calc ((j + 1).factorial : ℝ) ≤ exp 1 / √2 * (√2 * √((j + 1 : ℕ) : ℝ) *
        (((j + 1 : ℕ) : ℝ) / exp 1) ^ (j + 1)) := h
    _ = _ := by field_simp

/-- **A Poisson probability from below.** -/
lemma s093_poisson_ge {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) :
    exp μ * exp (-((k - μ) ^ 2 / μ) - 1) / √(k : ℝ) ≤ μ ^ k / (k.factorial : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hf := s093_fact_le hk
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ hsq hfpos]
  have hP := s073_poisson hk0 hμ
  -- `μ^k = exp(k log μ)`, `(k/e)^k = exp(k log k - k)`
  have e1 : μ ^ k = exp (k * log μ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hμ, mul_comm]
  have e2 : ((k : ℝ) / exp 1) ^ k = exp (k * log k - k) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.log_div hk0.ne'
      (exp_pos 1).ne', Real.log_exp]
    congr 1; ring
  have hlog : log (μ / k) = log μ - log k := Real.log_div hμ.ne' hk0.ne'
  calc exp μ * exp (-((k - μ) ^ 2 / μ) - 1) * (k.factorial : ℝ)
      ≤ exp μ * exp (-((k - μ) ^ 2 / μ) - 1) * (exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = exp (μ - (k - μ) ^ 2 / μ - 1 + 1 + (k * log k - k)) * √(k : ℝ) := by
        rw [e2, show exp μ * exp (-((k - μ) ^ 2 / μ) - 1) * (exp 1 * √(k : ℝ) *
          exp (k * log k - k)) = (exp μ * exp (-((k - μ) ^ 2 / μ) - 1) * exp 1 *
            exp (k * log k - k)) * √(k : ℝ) by ring, ← exp_add, ← exp_add, ← exp_add]
        congr 2; ring
    _ ≤ exp (k * log μ) * √(k : ℝ) := by
        refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hsq.le
        have : (k : ℝ) * (1 + log (μ / k)) = k + k * log μ - k * log k := by rw [hlog]; ring
        linarith
    _ = _ := by rw [e1]

/-- `(1 - x)^n ≥ exp(-n x - 2 n x²)` for `0 ≤ x ≤ 1/2`. -/
lemma s093_one_sub_pow_ge {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    exp (-(n * x) - 2 * n * x ^ 2) ≤ (1 - x) ^ n := by
  have h1 : 0 < 1 - x := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have hb : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
    have e : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp; ring
    rw [e, le_div_iff₀ h1]
    nlinarith [mul_nonneg (sq_nonneg x) (show (0 : ℝ) ≤ 1 - 2 * x by linarith)]
  calc exp (-(n * x) - 2 * n * x ^ 2) = exp (-x - 2 * x ^ 2) ^ n := by
        rw [← exp_natCast_mul]; ring_nf
    _ ≤ exp (log (1 - x)) ^ n :=
        pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 (hb.trans hl)) n
    _ = _ := by rw [exp_log h1]

end Modal.Random

namespace Modal.Random

open Real Finset

/-- `C(n, k) ≥ n^k (1 - k S/n) / k!` for `k ≤ S < n`. -/
lemma s093_choose_ge {n k S : ℕ} (hkS : k ≤ S) (hSn : S < n) :
    (n : ℝ) ^ k * (1 - k * S / n) / k.factorial ≤ (n.choose k : ℝ) := by
  have hc := s062_choose_ge n k
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (n : ℝ) - S ≤ ((n + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (k : ℝ) ≤ S := by exact_mod_cast hkS
    linarith
  have h0 : (0 : ℝ) ≤ (n : ℝ) - S := by
    have : (S : ℝ) < n := by exact_mod_cast hSn
    linarith
  have hb : (n : ℝ) ^ k * (1 - k * S / n) ≤ ((n : ℝ) - S) ^ k := by
    have hB := one_add_mul_le_pow (a := -((S : ℝ) / n)) (by
      have : (S : ℝ) / n ≤ 1 := by
        rw [div_le_one hn0]; exact_mod_cast hSn.le
      linarith) k
    have e : ((n : ℝ) - S) ^ k = (n : ℝ) ^ k * (1 + -((S : ℝ) / n)) ^ k := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc 1 - (k : ℝ) * S / n = 1 + k * -((S : ℝ) / n) := by ring
      _ ≤ _ := hB
  calc (n : ℝ) ^ k * (1 - k * S / n) / k.factorial ≤ ((n : ℝ) - S) ^ k / k.factorial :=
        div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ ((n + 1 - k : ℕ) : ℝ) ^ k / k.factorial :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) (by positivity)
    _ ≤ _ := hc

set_option maxHeartbeats 2000000 in
/-- **One size of `T`, from below.** With `μ = n 2^{-(q+1)}`, `ν = n 2^{-t}`,
`S = 2q + 2 + t`: `|Cfg_t| π_t ≥ (1 - S²/n)^4 μ exp(-∑_k (k-μ)²/μ - 3 - ν - err) / √((q+1) q t)`. -/
theorem s093_term_ge {n q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hSn : (2 * q + 2 + t) ^ 2 < n) (hqt : q + 1 ≤ t) :
    (1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n) ^ 4 * ((n : ℝ) * (1 / 2) ^ (q + 1)) *
        exp (-(((q + 1 : ℕ) - (n : ℝ) * (1 / 2) ^ (q + 1)) ^ 2 / ((n : ℝ) * (1 / 2) ^ (q + 1)))
          - (((q : ℕ) - (n : ℝ) * (1 / 2) ^ (q + 1)) ^ 2 / ((n : ℝ) * (1 / 2) ^ (q + 1)))
          - (((t : ℕ) - (n : ℝ) * (1 / 2) ^ (q + 1)) ^ 2 / ((n : ℝ) * (1 / 2) ^ (q + 1))) - 3
          - (n : ℝ) * (1 / 2) ^ t - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 - 2 * n * ((1 / 2) ^ q) ^ 2
          - 2 * n * ((1 / 2) ^ t) ^ 2) /
        √(((q + 1 : ℕ) : ℝ) * q * t) ≤
      ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
  set S := 2 * q + 2 + t with hS
  set μ := (n : ℝ) * (1 / 2) ^ (q + 1) with hμ
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hSn
    exact_mod_cast this
  have hn1 : 1 ≤ n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hSn
    omega
  have hμ0 : 0 < μ := by positivity
  have hSn' : S < n := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) S) hSn
  have hSr : (S : ℝ) ^ 2 < n := by exact_mod_cast hSn
  have hε : 0 ≤ 1 - (S : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one hn0]; exact hSr.le
  -- the number of configurations
  have hcfg := s062_card_cfg_ge (s093sz q t) hn1
  rw [Fin.prod_univ_four, Fin.sum_univ_four] at hcfg
  simp only [s093sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Nat.choose_one_right] at hcfg
  have hsum : ((1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + (q : ℝ) + (t : ℝ) = (S : ℝ) := by
    rw [hS]; push_cast; ring
  push_cast at hcfg hsum
  rw [show (1 : ℝ) + (q + 1) + q + t = (S : ℝ) by rw [hS]; push_cast; ring] at hcfg
  -- the binomial coefficients
  have c1 := s093_choose_ge (n := n) (k := q + 1) (S := S) (by omega) hSn'
  have c2 := s093_choose_ge (n := n) (k := q) (S := S) (by omega) hSn'
  have c3 := s093_choose_ge (n := n) (k := t) (S := S) (by omega) hSn'
  have hkS : ∀ k : ℕ, k ≤ S → 1 - (S : ℝ) ^ 2 / n ≤ 1 - (k : ℝ) * S / n := fun k hk => by
    have : (k : ℝ) * S ≤ (S : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    have := div_le_div_of_nonneg_right this hn0.le
    linarith
  -- the probability
  have hpi : (1 / 2 : ℝ) ^ ((q + 1) * S) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
      (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) ≤ s093pi n q t := by
    unfold s093pi
    have e : 2 * (q + 1) * q + t * q + (q + 1) + q + t + 1 = (q + 1) * S := by rw [hS]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h : ∀ k : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ k ∧ 1 - (1 / 2 : ℝ) ^ k ≤ 1 := fun k => by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      constructor <;> linarith
    refine mul_le_mul (mul_le_mul ?_ ?_ (pow_nonneg (h _).1 _) (pow_nonneg (h _).1 _)) le_rfl
      (pow_nonneg (h _).1 _) (mul_nonneg (pow_nonneg (h _).1 _) (pow_nonneg (h _).1 _))
    · exact pow_le_pow_of_le_one (h _).1 (h _).2 (Nat.sub_le _ _)
    · exact pow_le_pow_of_le_one (h _).1 (h _).2 (by omega)
  -- the three `(1 - x)^n`
  have hx : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℝ) ^ k ≤ 1 / 2 := fun k hk => by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have p1 := s093_one_sub_pow_ge (by positivity) (hx (q + 1) (by omega)) n
  have p2 := s093_one_sub_pow_ge (by positivity) (hx q hq) n
  have p3 := s093_one_sub_pow_ge (by positivity) (hx t ht) n
  -- the Poisson factors
  have q1 := s093_poisson_ge (k := q + 1) (by omega) hμ0
  have q2 := s093_poisson_ge (k := q) hq hμ0
  have q3 := s093_poisson_ge (k := t) ht hμ0
  -- `n^k 2^{-(q+1) k} = μ^k`
  have hμk : ∀ k : ℕ, (n : ℝ) ^ k * ((1 / 2 : ℝ) ^ (q + 1)) ^ k = μ ^ k := fun k => by
    rw [hμ, mul_pow]
  have hnq : (n : ℝ) * (1 / 2) ^ q = 2 * μ := by
    rw [hμ, pow_succ]; ring
  rw [hnq] at p2
  -- assemble
  set a := 1 - (S : ℝ) ^ 2 / n
  have ha1 : a ≤ 1 := by
    have : 0 ≤ (S : ℝ) ^ 2 / n := by positivity
    simp only [a]; linarith
  set P1 := μ ^ (q + 1) / ((q + 1).factorial : ℝ)
  set P2 := μ ^ q / (q.factorial : ℝ)
  set P3 := μ ^ t / (t.factorial : ℝ)
  have hlow : a ^ 4 * μ * (P1 * P2 * P3) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
      (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) ≤
      ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
    have hP : a ^ 4 * μ * (P1 * P2 * P3) ≤ (n * ((n.choose (q + 1) : ℝ) * (n.choose q) *
        (n.choose t)) * a) * (1 / 2 : ℝ) ^ ((q + 1) * S) := by
      have e1 : (1 / 2 : ℝ) ^ ((q + 1) * S) = (1 / 2) ^ (q + 1) *
          (((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1) * ((1 / 2 : ℝ) ^ (q + 1)) ^ q *
            ((1 / 2 : ℝ) ^ (q + 1)) ^ t) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, hS]; ring_nf
      have g1 : a * P1 ≤ (n.choose (q + 1) : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1) := by
        have := mul_le_mul_of_nonneg_right c1 (show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1)
          by positivity)
        refine le_trans ?_ this
        have hk := hkS (q + 1) (by omega)
        simp only [P1, ← hμk]
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (n : ℝ) ^ (q + 1) * ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk this]
      have g2 : a * P2 ≤ (n.choose q : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ q := by
        have := mul_le_mul_of_nonneg_right c2 (show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ q
          by positivity)
        refine le_trans ?_ this
        have hk := hkS q (by omega)
        simp only [P2, ← hμk]
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (n : ℝ) ^ q * ((1 / 2 : ℝ) ^ (q + 1)) ^ q := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk this]
      have g3 : a * P3 ≤ (n.choose t : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ t := by
        have := mul_le_mul_of_nonneg_right c3 (show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ t
          by positivity)
        refine le_trans ?_ this
        have hk := hkS t (by omega)
        simp only [P3, ← hμk]
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (n : ℝ) ^ t * ((1 / 2 : ℝ) ^ (q + 1)) ^ t := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk this]
      have hP1 : 0 ≤ P1 := by positivity
      have hP2 : 0 ≤ P2 := by positivity
      have hP3 : 0 ≤ P3 := by positivity
      have hg := mul_le_mul (mul_le_mul g1 g2 (by positivity) (by positivity)) g3
        (by positivity) (by positivity)
      rw [e1]
      calc a ^ 4 * μ * (P1 * P2 * P3) = a * μ * ((a * P1) * (a * P2) * (a * P3)) := by ring
        _ ≤ a * μ * (((n.choose (q + 1) : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1)) *
            ((n.choose q : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ q) *
            ((n.choose t : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ t)) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg hε hμ0.le)
        _ = _ := by rw [hμ]; ring
    have hX : 0 ≤ (1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n * (1 - (1 / 2 : ℝ) ^ q) ^ n *
        (1 - (1 / 2 : ℝ) ^ t) ^ n := by
      have h : ∀ k : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ k := fun k => by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      exact mul_nonneg (mul_nonneg (pow_nonneg (h _) _) (pow_nonneg (h _) _)) (pow_nonneg (h _) _)
    have hA : 0 ≤ (n : ℝ) * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a :=
      mul_nonneg (by positivity) hε
    calc a ^ 4 * μ * (P1 * P2 * P3) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
          (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n)
        ≤ ((n * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a) *
          (1 / 2 : ℝ) ^ ((q + 1) * S)) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
            (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) :=
          mul_le_mul_of_nonneg_right hP hX
      _ = (n * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a) *
          ((1 / 2 : ℝ) ^ ((q + 1) * S) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
            (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n)) := by ring
      _ ≤ _ := by
          refine mul_le_mul ?_ hpi (mul_nonneg (by positivity) hX) (by positivity)
          rw [show (n : ℝ) * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a =
            n * (n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t) * a by ring]
          exact hcfg
  refine le_trans ?_ hlow
  -- the exponential form
  have hsqrt : √(((q + 1 : ℕ) : ℝ) * q * t) = √((q + 1 : ℕ) : ℝ) * √(q : ℝ) * √(t : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [hsqrt]
  have hs1 : 0 < √((q + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
  have hs3 : 0 < √(t : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ht)
  have hexp : exp (-(((q + 1 : ℕ) - μ) ^ 2 / μ) - ((q - μ) ^ 2 / μ) - ((t - μ) ^ 2 / μ) - 3
        - (n : ℝ) * (1 / 2) ^ t - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 - 2 * n * ((1 / 2) ^ q) ^ 2
        - 2 * n * ((1 / 2) ^ t) ^ 2) =
      (exp μ * exp (-(((q + 1 : ℕ) - μ) ^ 2 / μ) - 1)) * (exp μ * exp (-((q - μ) ^ 2 / μ) - 1)) *
        (exp μ * exp (-((t - μ) ^ 2 / μ) - 1)) *
        (exp (-(n * (1 / 2 : ℝ) ^ (q + 1)) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2) *
          exp (-(2 * μ) - 2 * n * ((1 / 2) ^ q) ^ 2) *
          exp (-(n * (1 / 2 : ℝ) ^ t) - 2 * n * ((1 / 2) ^ t) ^ 2)) := by
    simp only [← exp_add]; congr 1; rw [hμ]; ring
  rw [hexp]
  calc a ^ 4 * μ * ((exp μ * exp (-(((q + 1 : ℕ) - μ) ^ 2 / μ) - 1)) *
        (exp μ * exp (-((q - μ) ^ 2 / μ) - 1)) * (exp μ * exp (-((t - μ) ^ 2 / μ) - 1)) *
        (exp (-(n * (1 / 2 : ℝ) ^ (q + 1)) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2) *
          exp (-(2 * μ) - 2 * n * ((1 / 2) ^ q) ^ 2) *
          exp (-(n * (1 / 2 : ℝ) ^ t) - 2 * n * ((1 / 2) ^ t) ^ 2))) /
        (√((q + 1 : ℕ) : ℝ) * √(q : ℝ) * √(t : ℝ))
      = a ^ 4 * μ * ((exp μ * exp (-(((q + 1 : ℕ) - μ) ^ 2 / μ) - 1) / √((q + 1 : ℕ) : ℝ)) *
          (exp μ * exp (-((q - μ) ^ 2 / μ) - 1) / √(q : ℝ)) *
          (exp μ * exp (-((t - μ) ^ 2 / μ) - 1) / √(t : ℝ))) *
        (exp (-(n * (1 / 2 : ℝ) ^ (q + 1)) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2) *
          exp (-(2 * μ) - 2 * n * ((1 / 2) ^ q) ^ 2) *
          exp (-(n * (1 / 2 : ℝ) ^ t) - 2 * n * ((1 / 2) ^ t) ^ 2)) := by
        field_simp
    _ ≤ a ^ 4 * μ * (P1 * P2 * P3) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
          (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) := by
        have hq1' : exp μ * exp (-(((q + 1 : ℕ) - μ) ^ 2 / μ) - 1) / √((q + 1 : ℕ) : ℝ) ≤ P1 :=
          q1
        have h : ∀ k : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ n := fun k => by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact pow_nonneg (by linarith) _
        have hP1 : 0 ≤ P1 := div_nonneg (pow_nonneg hμ0.le _) (by positivity)
        have hP2 : 0 ≤ P2 := div_nonneg (pow_nonneg hμ0.le _) (by positivity)
        have hP3 : 0 ≤ P3 := div_nonneg (pow_nonneg hμ0.le _) (by positivity)
        have ha4 : 0 ≤ a ^ 4 * μ := mul_nonneg (by positivity) hμ0.le
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hq1' q2
          (by positivity) hP1) q3 (by positivity) (mul_nonneg hP1 hP2)) ha4)
          (mul_le_mul (mul_le_mul p1 p2 (by positivity) (h _)) p3 (by positivity)
            (mul_nonneg (h _) (h _))) (by positivity)
          (mul_nonneg ha4 (mul_nonneg (mul_nonneg hP1 hP2) hP3))

end Modal.Random
