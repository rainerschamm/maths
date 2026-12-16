import Maths.Random.S071Bin

/-!
# S071, part 3: the term `T₁` (`|P_y| = 1`)

With `U = n 2^{-k}` (the expected class size `U_k`) and `x = U/(2k)`:

* `s071_T1_le`: `T₁(n,k) ≤ e^{1/2} U · (U/2)^k e^{-U/2}/k!` (a Poisson probability with mean `U/2`);
* `s071_T1_le_exp`: `T₁(n,k) ≤ e^{1/2} U exp(k ψ(U/k))` with `ψ(γ) = 1 + ln γ - γ/2 - ln 2` (the
  book's exponent, with `k` in place of `L`), and `ψ(γ) ≤ -(√(γ/2) - 1)²` (`s071_psi_le`);
* `s071_T1_large`: if `U ≥ 8k`, `T₁ ≤ 3072 e^{1/2} / U²`;
* `s071_T1_good`: if `U < 8k` and `(x - 1)² ≥ 27 ln k / k`, then `T₁ ≤ 8 e^{1/2} / k²`.
-/

namespace Modal.Random

open Finset Real

/-! ## Elementary bounds -/

/-- `λ^m e^{-λ} ≤ m!`. -/
lemma s071_poisson {l : ℝ} (hl : 0 ≤ l) (m : ℕ) : l ^ m * exp (-l) ≤ m.factorial := by
  have h := pow_div_factorial_le_exp _ hl m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ hf] at h
  calc l ^ m * exp (-l) ≤ exp l * m.factorial * exp (-l) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = m.factorial := by rw [mul_comm (exp l), mul_assoc, ← exp_add]; simp

/-- `U^m e^{-cU} ≤ m!/c^m`. -/
lemma s071_pow_exp {U c : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (m : ℕ) :
    U ^ m * exp (-(c * U)) ≤ m.factorial / c ^ m := by
  have h := s071_poisson (mul_nonneg hc.le hU) m
  rw [le_div_iff₀ (pow_pos hc m)]
  calc U ^ m * exp (-(c * U)) * c ^ m = (c * U) ^ m * exp (-(c * U)) := by ring
    _ ≤ _ := h

/-- `(1 - y)^m ≤ e^{-m y}` for `0 ≤ y ≤ 1`. -/
lemma s071_one_sub_pow_le {y : ℝ} (h1 : y ≤ 1) (m : ℕ) :
    (1 - y) ^ m ≤ exp (-(m * y)) := by
  calc (1 - y) ^ m ≤ exp (-y) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-y)]) m
    _ = exp (-(m * y)) := by rw [← exp_natCast_mul]; ring_nf

/-- `C(n,k) 2^{-k²} ≤ U^k/k!` with `U = n 2^{-k}`. -/
lemma s071_choose_le (n k : ℕ) :
    (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) ≤ ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ k / k.factorial := by
  have h := Nat.choose_le_pow_div (α := ℝ) k n
  have e : ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ k / k.factorial =
      (n : ℝ) ^ k / k.factorial * (1 / 2 : ℝ) ^ (k ^ 2) := by
    rw [mul_pow, ← pow_mul, sq]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- `C(N,j) t^j ≤ (n t)^j / j!` for `N ≤ n`. -/
lemma s071_choose_le' {N n : ℕ} (hN : N ≤ n) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (N.choose j : ℝ) * t ^ j ≤ ((n : ℝ) * t) ^ j / j.factorial := by
  have h := Nat.choose_le_pow_div (α := ℝ) j N
  have hN' : (N : ℝ) ^ j ≤ (n : ℝ) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hN) j
  calc (N.choose j : ℝ) * t ^ j ≤ (N : ℝ) ^ j / j.factorial * t ^ j :=
        mul_le_mul_of_nonneg_right h (pow_nonneg ht j)
    _ ≤ (n : ℝ) ^ j / j.factorial * t ^ j := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- `ln x + 1 - x ≤ -(√x - 1)²`. -/
lemma s071_log_sqrt {x : ℝ} (hx : 0 < x) : log x + 1 - x ≤ -(√x - 1) ^ 2 := by
  have hs : 0 < √x := sqrt_pos.2 hx
  have h1 := log_le_sub_one_of_pos hs
  rw [log_sqrt hx.le] at h1
  have h2 : (√x) ^ 2 = x := sq_sqrt hx.le
  nlinarith

/-- `(U/2)^k e^{-U/2}/k! ≤ exp(-k (√(U/(2k)) - 1)²)` for `k ≥ 1`, `U > 0`. -/
lemma s071_poi_le {k : ℕ} (hk : 1 ≤ k) {l : ℝ} (hl : 0 < l) :
    l ^ k * exp (-l) / k.factorial ≤ exp (-(k * (√(l / k) - 1) ^ 2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  -- `k^k / k! ≤ e^k`
  have hst := pow_div_factorial_le_exp _ hk0.le k
  rw [div_le_iff₀ hf] at hst
  have hx : 0 < l / k := div_pos hl hk0
  have hlog := s071_log_sqrt hx
  rw [div_le_iff₀ hf]
  -- `l^k e^{-l} = (l/k)^k k^k e^{-l} ≤ exp(k (ln(l/k) + 1 - l/k)) k!`
  have e1 : l ^ k = (l / k) ^ k * (k : ℝ) ^ k := by
    rw [div_pow, div_mul_cancel₀]; exact pow_ne_zero _ hk0.ne'
  have e2 : (l / k) ^ k = exp (k * log (l / k)) := by
    rw [← log_pow, exp_log (pow_pos hx k)]
  calc l ^ k * exp (-l) = (l / k) ^ k * (k : ℝ) ^ k * exp (-l) := by rw [e1]
    _ ≤ (l / k) ^ k * (exp k * k.factorial) * exp (-l) := by gcongr
    _ = exp (k * (log (l / k) + 1 - l / k)) * k.factorial := by
        rw [e2]
        have : (k : ℝ) * (log (l / k) + 1 - l / k) = k * log (l / k) + k + -l := by
          field_simp; ring
        rw [this, exp_add, exp_add]; ring
    _ ≤ exp (-(k * (√(l / k) - 1) ^ 2)) * k.factorial := by
        gcongr
        nlinarith

/-! ## The bound for `T₁` -/

/-- `T₁(n,k) ≤ e^{1/2} U (U/2)^k e^{-U/2} / k!`, `U = n 2^{-k}`. -/
theorem s071_T1_le (n k : ℕ) (_hk : 1 ≤ k) :
    s071T1 n k ≤ exp (1 / 2) * ((n : ℝ) * (1 / 2 : ℝ) ^ k) *
      (((n : ℝ) * (1 / 2 : ℝ) ^ k / 2) ^ k * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ k / 2)) /
        k.factorial) := by
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set U : ℝ := (n : ℝ) * t with hUdef
  have ht0 : 0 < t := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  by_cases hkn : n ≤ k
  · have : n - k = 0 := by omega
    unfold s071T1
    rw [this]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  push Not at hkn
  -- `(k+1) t ≤ 1`
  have hk1 : ((k : ℝ) + 1) * t ≤ 1 := by
    have h2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h2' : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast h2
    rw [htdef, one_div, inv_pow]
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hN : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have ht1 : t ≤ 1 := s071_half_pow_le_one k
  have hexp : (1 - t / 2) ^ (n - k - 1) ≤ exp (1 / 2) * exp (-(U / 2)) := by
    refine (s071_one_sub_pow_le (by linarith) _).trans ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    rw [hN, hUdef]
    nlinarith
  have hch := s071_choose_le n k
  rw [← htdef, ← hUdef] at hch
  have hNn : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  unfold s071T1
  rw [← htdef]
  calc (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * t * ((n - k : ℕ) : ℝ) * t *
        (1 - t / 2) ^ (n - k - 1)
      = ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) * (t * ((n - k : ℕ) : ℝ) * t) *
          (1 - t / 2) ^ (n - k - 1) := by ring
    _ ≤ (U ^ k / k.factorial) * (t * n * t) * (exp (1 / 2) * exp (-(U / 2))) := by
        have h12 : (0 : ℝ) ≤ 1 - t / 2 := by
          have : t ≤ 1 := s071_half_pow_le_one k
          linarith
        gcongr
    _ = exp (1 / 2) * U * ((U / 2) ^ k * exp (-(U / 2)) / k.factorial) := by
        rw [show (U / 2) ^ k = U ^ k * t by rw [div_pow, htdef, one_div, inv_pow]; ring]
        rw [hUdef]
        ring

/-- The book's exponent `ψ(γ) = 1 + ln γ - γ/2 - ln 2`. -/
noncomputable def s071psi (γ : ℝ) : ℝ := 1 + log γ - γ / 2 - log 2

/-- `ψ(γ) ≤ -(√(γ/2) - 1)² ≤ 0`; `ψ(2) = 0`. -/
lemma s071_psi_le {γ : ℝ} (hγ : 0 < γ) : s071psi γ ≤ -(√(γ / 2) - 1) ^ 2 := by
  have h := s071_log_sqrt (by positivity : 0 < γ / 2)
  rw [log_div hγ.ne' (by norm_num)] at h
  unfold s071psi
  linarith

lemma s071_psi_two : s071psi 2 = 0 := by unfold s071psi; ring

/-- **The term of Theorem 71 in the book's form**: `T₁ ≤ e^{1/2} U exp(k ψ(U/k))`. -/
theorem s071_T1_le_exp (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    s071T1 n k ≤ exp (1 / 2) * ((n : ℝ) * (1 / 2 : ℝ) ^ k) *
      exp (k * s071psi ((n : ℝ) * (1 / 2 : ℝ) ^ k / k)) := by
  refine (s071_T1_le n k hk).trans ?_
  set U : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ k with hUdef
  have hU : 0 < U := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  gcongr
  -- `(U/2)^k e^{-U/2}/k! ≤ exp(k ψ(U/k))`
  have hst := pow_div_factorial_le_exp _ hk0.le k
  rw [div_le_iff₀ hf] at hst
  rw [div_le_iff₀ hf]
  have hx : 0 < U / 2 / k := by positivity
  have e1 : (U / 2) ^ k = (U / 2 / k) ^ k * (k : ℝ) ^ k := by
    rw [div_pow (U / 2), div_mul_cancel₀]; exact pow_ne_zero _ hk0.ne'
  have e2 : (U / 2 / k) ^ k = exp (k * log (U / 2 / k)) := by
    rw [← log_pow, exp_log (pow_pos hx k)]
  calc (U / 2) ^ k * exp (-(U / 2)) = (U / 2 / k) ^ k * (k : ℝ) ^ k * exp (-(U / 2)) := by
        rw [e1]
    _ ≤ (U / 2 / k) ^ k * (exp k * k.factorial) * exp (-(U / 2)) := by gcongr
    _ = exp (k * s071psi (U / k)) * k.factorial := by
        rw [e2]
        have hlog : log (U / 2 / k) = log (U / k) - log 2 := by
          rw [div_div, mul_comm, ← div_div, log_div (by positivity) (by norm_num)]
        have : (k : ℝ) * s071psi (U / k) = k * log (U / 2 / k) + k + -(U / 2) := by
          unfold s071psi; rw [hlog]; field_simp; ring
        rw [this, exp_add, exp_add]; ring

/-- If `U ≥ 8k`: `T₁ ≤ 3072 e^{1/2} / U²`. -/
theorem s071_T1_large (n k : ℕ) (hk : 1 ≤ k)
    (hU : 8 * (k : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k) :
    s071T1 n k ≤ 3072 * exp (1 / 2) / ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 := by
  refine (s071_T1_le n k hk).trans ?_
  set U : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ k with hUdef
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hU0 : 0 < U := by linarith
  have hp := s071_poi_le hk (by positivity : 0 < U / 2)
  -- `x = U/(2k) ≥ 4`, so `(√x - 1)² ≥ x/4`
  have hx : 4 ≤ U / 2 / k := by rw [le_div_iff₀ hk0]; linarith
  have hsq : U / 2 / k / 4 ≤ (√(U / 2 / k) - 1) ^ 2 := by
    have h2 : (√(U / 2 / k)) ^ 2 = U / 2 / k := sq_sqrt (by positivity)
    have hs : 2 ≤ √(U / 2 / k) := by nlinarith [sqrt_nonneg (U / 2 / k)]
    nlinarith
  have hkx : U / 8 ≤ k * (√(U / 2 / k) - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hk0.le
    have e : (k : ℝ) * (U / 2 / k / 4) = U / 8 := by field_simp; ring
    linarith
  have hexp : exp (-(k * (√(U / 2 / k) - 1) ^ 2)) ≤ exp (-(1 / 8 * U)) :=
    exp_le_exp.2 (by linarith)
  have h3 := s071_pow_exp hU0.le (by norm_num : (0 : ℝ) < 1 / 8) 3
  rw [le_div_iff₀ (by positivity)]
  have he : 0 < exp (1 / 2) := exp_pos _
  calc exp (1 / 2) * U * ((U / 2) ^ k * exp (-(U / 2)) / k.factorial) * U ^ 2
      ≤ exp (1 / 2) * U * exp (-(1 / 8 * U)) * U ^ 2 := by gcongr; exact hp.trans hexp
    _ = exp (1 / 2) * (U ^ 3 * exp (-(1 / 8 * U))) := by ring
    _ ≤ exp (1 / 2) * ((Nat.factorial 3 : ℝ) / (1 / 8) ^ 3) := by gcongr
    _ = 3072 * exp (1 / 2) := by norm_num [Nat.factorial]; ring

/-- If `U < 8k` and `(x - 1)² ≥ 27 ln k / k` (`x = U/(2k)`): `T₁ ≤ 8 e^{1/2} / k²`. -/
theorem s071_T1_good (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k < 8 * (k : ℝ))
    (hgood : 27 * log k / k ≤ ((n : ℝ) * (1 / 2 : ℝ) ^ k / 2 / k - 1) ^ 2) :
    s071T1 n k ≤ 8 * exp (1 / 2) / (k : ℝ) ^ 2 := by
  refine (s071_T1_le n k hk).trans ?_
  set U : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ k with hUdef
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hU0 : 0 < U := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hp := s071_poi_le hk (by positivity : 0 < U / 2)
  set x : ℝ := U / 2 / k with hxdef
  have hx0 : 0 < x := by positivity
  have hx4 : x < 4 := by rw [hxdef, div_lt_iff₀ hk0]; linarith
  -- `(x-1)² ≤ 9 (√x - 1)²`
  have hs := sqrt_nonneg x
  have h2 : (√x) ^ 2 = x := sq_sqrt hx0.le
  have hs2 : √x < 2 := by nlinarith
  have h9 : (x - 1) ^ 2 ≤ 9 * (√x - 1) ^ 2 := by
    have e : x - 1 = (√x - 1) * (√x + 1) := by nlinarith
    rw [e, mul_pow]
    have : (√x + 1) ^ 2 ≤ 9 := by nlinarith
    nlinarith [sq_nonneg (√x - 1)]
  have hlogk : 3 * log k ≤ k * (√x - 1) ^ 2 := by
    have h1 : 27 * log k / k ≤ 9 * (√x - 1) ^ 2 := hgood.trans h9
    rw [div_le_iff₀ hk0] at h1
    nlinarith
  have hexp : exp (-(k * (√x - 1) ^ 2)) ≤ 1 / (k : ℝ) ^ 3 := by
    calc exp (-(k * (√x - 1) ^ 2)) ≤ exp (-(3 * log k)) := exp_le_exp.2 (by linarith)
      _ = 1 / (k : ℝ) ^ 3 := by
          rw [show -(3 * log (k : ℝ)) = log (((k : ℝ) ^ 3)⁻¹) by
            rw [log_inv, log_pow]; push_cast; ring, exp_log (by positivity)]
          ring
  have hU8 : U ≤ 8 * k := hU.le
  have he : 0 < exp (1 / 2) := exp_pos _
  calc exp (1 / 2) * U * ((U / 2) ^ k * exp (-(U / 2)) / k.factorial)
      ≤ exp (1 / 2) * (8 * k) * (1 / (k : ℝ) ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hU8 he.le) (hp.trans hexp) (by positivity)
          (by positivity)
    _ = 8 * exp (1 / 2) / (k : ℝ) ^ 2 := by field_simp

end Modal.Random
