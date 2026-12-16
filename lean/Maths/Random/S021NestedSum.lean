import Maths.Random.S021InnerSum

/-!
# Theorem S23 (monograph Theorem `thm:nested-kernels`), the analytic half

Fix `0 < q < 1`, `λ = -log q`, `L = log n / λ` (so `n q^L = 1`). The expected number of nested
kernels is (see `Maths/Statements/S021.lean`)

  `E N_n = ∑_{k=1}^{n} ∑_{w=1}^{n-k} X(k,w)`,
  `X(k,w) = C(n,k) C(n-k,w) q^{k²+w²+wk} (1-q^w)^k (1-q^k)^{n-k-w}`   (`s023X`, `s023Sum`).

**Theorem** (`s023_sum_le`): for every `ε > 0`, for all large `n`,

  `E N_n ≤ (1 + ε) · 2√e (2C₁+1) / √(π L)`,

which is the book's `E N_n ≤ 2√e(2C₁+1)/√(πL) · (1 + o(1))`; hence `E N_n = O(1/√log n)` and
`E N_n → 0` (`s023_sum_isBigO`, `s023_sum_tendsto_zero`).

## Proof (the book's four ranges)

With `f(j) = n^j q^{j²} = e^{jℓ - λj²}` (`ℓ = log n`), `f(j) ≤ e^{ℓ²/(4λ)}`, and `f(j) ≤ e^{-2ℓ²/λ}`
for `j > 2L`. Pointwise (`s023_X_le`), for `n` large (`s023Good`: `8L ≤ √n`, `k_* ≤ L/2`):

* ranges A and B (`k > 2L` or `w > 2L`): `X ≤ f(k) f(w) ≤ e^{-7ℓ²/(4λ)}`;
* range C (`k ≤ L/2`, `w ≤ 2L`): `X ≤ e^{ℓ²/(2λ)} e^{-√n/2}`;
* range D (`L/2 < k ≤ 2L`, `w ≤ 2L`): `X ≤ √e π(k;U_k) a_w(k,U_k)`, `U_k = n q^k`.

The first two are summed crudely over at most `n²` pairs (the book counts more finely; the
result is the same, it tends to `0` faster than any power of `1/√L`). In range D the sum over `w`
is at most `√e D(k,U_k)`, and Lemma 24 (`S024`) with `ρ_{k+1} ≤ q ρ_k` (`s024_middle_sum`)
gives at most two `k` with `D ≤ (2C₁+1)/√(2πk) ≤ (2C₁+1)/√(πL)` and `D ≤ (C₁+1)e^{-δk/2}` for
the others. The geometric tail is bounded by `e^{-δL/8}/(e^{δ/4}-1)` (the book:
`e^{-δL/4}/(1-e^{-δ/2})`; any `o(1/√L)` serves).
-/

namespace Modal.Random

open Finset Filter Real Topology Asymptotics
open scoped Nat

/-- The term `X(k,w)`. -/
noncomputable def s023X (q : ℝ) (n k w : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((n - k).choose w : ℝ) * q ^ (k ^ 2 + w ^ 2 + w * k) *
    (1 - q ^ w) ^ k * (1 - q ^ k) ^ (n - k - w)

/-- `∑_{k=1}^{n} ∑_{w=1}^{n-k} X(k,w)`. -/
noncomputable def s023Sum (q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, ∑ w ∈ Icc 1 (n - k), s023X q n k w

/-- `L = log n / log(1/q)`. -/
noncomputable def s023L (q : ℝ) (n : ℕ) : ℝ := Real.log n / (-Real.log q)

section Q

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma s023_lam_pos : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]

lemma s023_X_nonneg (n k w : ℕ) : 0 ≤ s023X q n k w := by
  have h1 : ∀ j : ℕ, 0 ≤ 1 - q ^ j := fun j => by
    linarith [pow_le_one₀ (n := j) hq0.le hq1.le]
  unfold s023X
  have := h1 w; have := h1 k
  positivity

omit hq1 in
/-- `q^x = e^{-λ x}`. -/
lemma s023_q_pow (j : ℕ) : q ^ j = Real.exp (-(-Real.log q) * j) := by
  rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hq0]

/-- `f(j) = n^j q^{j²} = e^{jℓ - λj²}`. -/
lemma s023_f_eq {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n : ℝ) ^ j * q ^ (j ^ 2) =
      Real.exp (j * Real.log n - (-Real.log q) * (j : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hn0,
    s023_q_pow hq0 (j ^ 2)]
  congr 2; push_cast; ring

lemma s023_f_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n : ℝ) ^ j * q ^ (j ^ 2) ≤ Real.exp (Real.log n ^ 2 / (4 * (-Real.log q))) := by
  have hl := s023_lam_pos hq0 hq1
  rw [s023_f_eq hq0 hq1 hn]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * (-Real.log q) * j - Real.log n)]

lemma s023_f_le_big {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : 2 * s023L q n < j) :
    (n : ℝ) ^ j * q ^ (j ^ 2) ≤ Real.exp (-(2 * Real.log n ^ 2 / (-Real.log q))) := by
  have hl := s023_lam_pos hq0 hq1
  have hℓ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [s023_f_eq hq0 hq1 hn]
  refine Real.exp_le_exp.2 ?_
  unfold s023L at hj
  rw [mul_div_assoc', div_lt_iff₀ hl] at hj
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have e : -(2 * Real.log n ^ 2 / (-Real.log q)) = (-(2 * Real.log n ^ 2)) / (-Real.log q) := by
    ring
  rw [e, le_div_iff₀ hl]
  have h1 : 0 ≤ j * (-Real.log q) - 2 * Real.log n := by linarith
  have h2 : 0 ≤ j * (-Real.log q) + Real.log n := by positivity
  nlinarith [mul_nonneg h1 h2]

/-- Ranges A and B. -/
lemma s023_X_le_AB {n k w : ℕ} (hn : 1 ≤ n)
    (h : 2 * s023L q n < k ∨ 2 * s023L q n < w) :
    s023X q n k w ≤ Real.exp (-(7 * Real.log n ^ 2 / (4 * (-Real.log q)))) := by
  have hl := s023_lam_pos hq0 hq1
  have hq' : ∀ j : ℕ, 0 ≤ 1 - q ^ j ∧ 1 - q ^ j ≤ 1 := fun j =>
    ⟨by linarith [pow_le_one₀ (n := j) hq0.le hq1.le], by linarith [pow_nonneg hq0.le j]⟩
  have hck : (n.choose k : ℝ) ≤ (n : ℝ) ^ k :=
    (Nat.choose_le_pow_div k n).trans (div_le_self (by positivity) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)))
  have hcw : ((n - k).choose w : ℝ) ≤ (n : ℝ) ^ w := by
    refine (Nat.choose_le_pow_div w (n - k)).trans ?_
    refine (div_le_self (by positivity) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero w))).trans ?_
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le n k) w
  have hX : s023X q n k w ≤ ((n : ℝ) ^ k * q ^ (k ^ 2)) * ((n : ℝ) ^ w * q ^ (w ^ 2)) := by
    unfold s023X
    have h1 : (1 - q ^ w) ^ k ≤ 1 := pow_le_one₀ (hq' w).1 (hq' w).2
    have h2 : (1 - q ^ k) ^ (n - k - w) ≤ 1 := pow_le_one₀ (hq' k).1 (hq' k).2
    have h3 : q ^ (w * k) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    rw [pow_add, pow_add]
    have e0 : 0 ≤ (1 - q ^ w) ^ k := pow_nonneg (hq' w).1 _
    have e1 : 0 ≤ (1 - q ^ k) ^ (n - k - w) := pow_nonneg (hq' k).1 _
    calc (n.choose k : ℝ) * ((n - k).choose w : ℝ) * (q ^ (k ^ 2) * q ^ (w ^ 2) * q ^ (w * k)) *
          (1 - q ^ w) ^ k * (1 - q ^ k) ^ (n - k - w)
        ≤ (n : ℝ) ^ k * (n : ℝ) ^ w * (q ^ (k ^ 2) * q ^ (w ^ 2) * 1) * 1 * 1 := by
          gcongr
      _ = _ := by ring
  refine hX.trans ?_
  have hA := s023_f_le hq0 hq1 hn k
  have hB := s023_f_le hq0 hq1 hn w
  have e : -(7 * Real.log n ^ 2 / (4 * (-Real.log q))) =
      Real.log n ^ 2 / (4 * (-Real.log q)) + -(2 * Real.log n ^ 2 / (-Real.log q)) := by
    field_simp; ring
  rw [e, Real.exp_add]
  rcases h with h | h
  · have hk := s023_f_le_big hq0 hq1 hn h
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul hk hB (by positivity) (Real.exp_pos _).le
  · have hw := s023_f_le_big hq0 hq1 hn h
    exact mul_le_mul hA hw (by positivity) (Real.exp_pos _).le

omit hq0 hq1 in
lemma s023_sqrt_n {n : ℕ} (hn : 1 ≤ n) : √(n : ℝ) = Real.exp (Real.log n / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_half, Real.exp_log hn0]

/-- `X ≤ f(k) f(w) (1 - q^k)^{n-k-w}`. -/
lemma s023_X_le_ff {n k w : ℕ} :
    s023X q n k w ≤ ((n : ℝ) ^ k * q ^ (k ^ 2)) * ((n : ℝ) ^ w * q ^ (w ^ 2)) *
      (1 - q ^ k) ^ (n - k - w) := by
  have hq' : ∀ j : ℕ, 0 ≤ 1 - q ^ j ∧ 1 - q ^ j ≤ 1 := fun j =>
    ⟨by linarith [pow_le_one₀ (n := j) hq0.le hq1.le], by linarith [pow_nonneg hq0.le j]⟩
  have hck : (n.choose k : ℝ) ≤ (n : ℝ) ^ k :=
    (Nat.choose_le_pow_div k n).trans (div_le_self (by positivity) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)))
  have hcw : ((n - k).choose w : ℝ) ≤ (n : ℝ) ^ w := by
    refine (Nat.choose_le_pow_div w (n - k)).trans ?_
    refine (div_le_self (by positivity) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero w))).trans ?_
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le n k) w
  unfold s023X
  have h1 : (1 - q ^ w) ^ k ≤ 1 := pow_le_one₀ (hq' w).1 (hq' w).2
  have h3 : q ^ (w * k) ≤ 1 := pow_le_one₀ hq0.le hq1.le
  rw [pow_add, pow_add]
  have e1 : 0 ≤ (1 - q ^ k) ^ (n - k - w) := pow_nonneg (hq' k).1 _
  calc (n.choose k : ℝ) * ((n - k).choose w : ℝ) * (q ^ (k ^ 2) * q ^ (w ^ 2) * q ^ (w * k)) *
        (1 - q ^ w) ^ k * (1 - q ^ k) ^ (n - k - w)
      ≤ (n : ℝ) ^ k * (n : ℝ) ^ w * (q ^ (k ^ 2) * q ^ (w ^ 2) * 1) * 1 *
          (1 - q ^ k) ^ (n - k - w) := by
        gcongr
        exact pow_nonneg (hq' w).1 _
    _ = _ := by ring

/-- `(1 - q^k)^{n-k-w} ≤ e^{-(n-k-w) q^k}`. -/
lemma s023_pow_le_exp {n k w : ℕ} (hkw : k + w ≤ n) :
    (1 - q ^ k) ^ (n - k - w) ≤ Real.exp (-(((n : ℝ) - k - w) * q ^ k)) := by
  have hc : ((n - k - w : ℕ) : ℝ) = (n : ℝ) - k - w := by
    rw [Nat.sub_sub, Nat.cast_sub hkw]; push_cast; ring
  calc (1 - q ^ k) ^ (n - k - w) ≤ Real.exp (-q ^ k) ^ (n - k - w) :=
        pow_le_pow_left₀ (by linarith [pow_le_one₀ (n := k) hq0.le hq1.le])
          (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (-(((n : ℝ) - k - w) * q ^ k)) := by
        rw [← Real.exp_natCast_mul, hc]; ring_nf

/-- Range C. -/
lemma s023_X_le_C {n k w : ℕ} (hn : 1 ≤ n) (hkw : k + w ≤ n) (h6 : 6 * s023L q n ≤ n)
    (hk : (k : ℝ) ≤ s023L q n / 2) (hw : (w : ℝ) ≤ 2 * s023L q n) :
    s023X q n k w ≤
      Real.exp (Real.log n ^ 2 / (2 * (-Real.log q)) - √(n : ℝ) / 2) := by
  have hl := s023_lam_pos hq0 hq1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (s023_X_le_ff hq0 hq1).trans ?_
  have hA := s023_f_le hq0 hq1 hn k
  have hB := s023_f_le hq0 hq1 hn w
  have hP := s023_pow_le_exp hq0 hq1 hkw
  -- q^k ≥ 1/√n
  have hqk : Real.exp (-(Real.log n / 2)) ≤ q ^ k := by
    rw [s023_q_pow hq0]
    refine Real.exp_le_exp.2 ?_
    unfold s023L at hk
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hl] at hk
    nlinarith
  have hsq : √(n : ℝ) = Real.exp (Real.log n / 2) := s023_sqrt_n hn
  have hm : (n : ℝ) / 2 ≤ (n : ℝ) - k - w := by
    have : (0 : ℝ) ≤ s023L q n := by
      unfold s023L; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hl.le
    linarith
  have hexp : -(((n : ℝ) - k - w) * q ^ k) ≤ -(√(n : ℝ) / 2) := by
    have h1 : (n : ℝ) / 2 * Real.exp (-(Real.log n / 2)) = √(n : ℝ) / 2 := by
      have hE : Real.exp (Real.log n / 2) * Real.exp (Real.log n / 2) = n := by
        rw [← Real.exp_add, add_halves, Real.exp_log hn0]
      rw [hsq, Real.exp_neg]
      nth_rewrite 1 [← hE]
      field_simp
    have h2 : (n : ℝ) / 2 * Real.exp (-(Real.log n / 2)) ≤ ((n : ℝ) - k - w) * q ^ k :=
      mul_le_mul hm hqk (Real.exp_pos _).le (by linarith)
    linarith
  have e : Real.exp (Real.log n ^ 2 / (2 * (-Real.log q)) - √(n : ℝ) / 2) =
      Real.exp (Real.log n ^ 2 / (4 * (-Real.log q))) *
        Real.exp (Real.log n ^ 2 / (4 * (-Real.log q))) * Real.exp (-(√(n : ℝ) / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [e]
  have h0 : 0 ≤ (n : ℝ) ^ k * q ^ (k ^ 2) := by positivity
  have h0' : 0 ≤ (n : ℝ) ^ w * q ^ (w ^ 2) := by positivity
  exact mul_le_mul (mul_le_mul hA hB h0' (Real.exp_pos _).le)
    (hP.trans (Real.exp_le_exp.2 hexp)) (pow_nonneg (by
      linarith [pow_le_one₀ (n := k) hq0.le hq1.le]) _) (by positivity)

/-- Range D. -/
lemma s023_X_le_D {n k w : ℕ} (hn : 1 ≤ n) (hkw : k + w ≤ n) (h8 : 8 * s023L q n ≤ √(n : ℝ))
    (hk1 : s023L q n / 2 < k) (hk2 : (k : ℝ) ≤ 2 * s023L q n) (hw : (w : ℝ) ≤ 2 * s023L q n) :
    s023X q n k w ≤ Real.exp (1 / 2) * poissonWeight k (n * q ^ k) *
      s024A q k (n * q ^ k) w := by
  have hl := s023_lam_pos hq0 hq1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : √(n : ℝ) = Real.exp (Real.log n / 2) := s023_sqrt_n hn
  have hsq0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hq' : ∀ j : ℕ, 0 ≤ 1 - q ^ j := fun j => by
    linarith [pow_le_one₀ (n := j) hq0.le hq1.le]
  -- q^k ≤ 1/√n, so (k + w) q^k ≤ 1/2
  have hqk : q ^ k ≤ 1 / √(n : ℝ) := by
    rw [s023_q_pow hq0, hsq, one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    unfold s023L at hk1
    rw [div_div, div_lt_iff₀ (by positivity)] at hk1
    nlinarith
  have hsmall : ((k : ℝ) + w) * q ^ k ≤ 1 / 2 := by
    have h4 : (k : ℝ) + w ≤ 4 * s023L q n := by linarith
    have h0 : (0 : ℝ) ≤ k + w := by positivity
    calc ((k : ℝ) + w) * q ^ k ≤ (4 * s023L q n) * (1 / √(n : ℝ)) :=
          mul_le_mul h4 hqk (by positivity) (by linarith)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ hsq0]; linarith
  have hP : (1 - q ^ k) ^ (n - k - w) ≤ Real.exp (-(n * q ^ k)) * Real.exp (1 / 2) := by
    refine (s023_pow_le_exp hq0 hq1 hkw).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
  have hW : (1 - q ^ w) ^ k ≤ Real.exp (-((k : ℝ) * q ^ w)) := by
    calc (1 - q ^ w) ^ k ≤ Real.exp (-q ^ w) ^ k :=
          pow_le_pow_left₀ (hq' w) (Real.one_sub_le_exp_neg _) _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hck : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := Nat.choose_le_pow_div k n
  have hcw : ((n - k).choose w : ℝ) ≤ (n : ℝ) ^ w / w ! := by
    refine (Nat.choose_le_pow_div w (n - k)).trans ?_
    gcongr
    exact_mod_cast Nat.sub_le n k
  unfold s023X
  calc (n.choose k : ℝ) * ((n - k).choose w : ℝ) * q ^ (k ^ 2 + w ^ 2 + w * k) *
        (1 - q ^ w) ^ k * (1 - q ^ k) ^ (n - k - w)
      ≤ ((n : ℝ) ^ k / k !) * ((n : ℝ) ^ w / w !) * q ^ (k ^ 2 + w ^ 2 + w * k) *
          Real.exp (-((k : ℝ) * q ^ w)) * (Real.exp (-(n * q ^ k)) * Real.exp (1 / 2)) := by
        gcongr
        all_goals first | positivity | exact pow_nonneg (hq' _) _
    _ = Real.exp (1 / 2) * poissonWeight k (n * q ^ k) * s024A q k (n * q ^ k) w := by
        unfold poissonWeight s024A
        field_simp
        ring

end Q

/-! ## Summation -/

/-- The conditions on `n`. -/
def s023Good (q : ℝ) (kstar n : ℕ) : Prop :=
  2 ≤ n ∧ 8 * s023L q n ≤ √(n : ℝ) ∧ (kstar : ℝ) ≤ s023L q n / 2

/-- The remainder (ranges A, B, C and the tail of range D). -/
noncomputable def s023R (q : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (Real.exp (-(7 * Real.log n ^ 2 / (4 * (-Real.log q)))) +
      Real.exp (Real.log n ^ 2 / (2 * (-Real.log q)) - √(n : ℝ) / 2)) +
    Real.exp (1 / 2) * (s024C1 q + 1) * Real.exp (-(s024Delta q * s023L q n / 8)) /
      (Real.exp (s024Delta q / 4) - 1)

section Sum

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma s023_Icc_sum_le_tsum (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    ∑ w ∈ Icc 1 m, s024A q k u w ≤ ∑' w : ℕ, s024A q k u (w + 1) := by
  have h : ∑ w ∈ Icc 1 m, s024A q k u w = ∑ i ∈ range m, s024A q k u (i + 1) := by
    rw [show Icc 1 m = Ico 1 (m + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun i _ => by rw [add_comm]
  rw [h]
  exact (s024_summable hq0 hq1 k hu).sum_le_tsum _ (fun i _ => s024_A_nonneg hq0 hq1 k hu _)

/-- The main inequality: `E N_n ≤ 2√e(2C₁+1)/√(πL) + R(n)` for good `n`. -/
lemma s023_sum_le_main {kstar : ℕ}
    (hks : ∀ k : ℕ, kstar ≤ k → ∀ u : ℝ, 0 < u →
      (u / k ≤ q → s024D q k u ≤ s024C1 q * Real.exp (-(s024Delta q * k))) ∧
      (q < u / k → u / k < 1 / q → s024D q k u ≤ (2 * s024C1 q + 1) / √(2 * π * k)) ∧
      (1 / q ≤ u / k → s024D q k u ≤ Real.exp (-(s024Delta q * k / 2))))
    {n : ℕ} (hg : s023Good q kstar n) :
    s023Sum q n ≤ 2 * (Real.exp (1 / 2) * (2 * s024C1 q + 1) / √(π * s023L q n)) +
      s023R q n := by
  obtain ⟨hn2, h8, hks2⟩ := hg
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := s023_lam_pos hq0 hq1
  set L := s023L q n with hL
  have hL0 : 0 < L := by
    rw [hL]; unfold s023L
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) hl
  have hsqn : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h6 : 6 * L ≤ n := by linarith
  have hδ := s024_delta_pos hq0 hq1
  have hC := s024_C1_pos hq0 hq1
  set A := Real.exp (-(7 * Real.log n ^ 2 / (4 * (-Real.log q))))
  set C := Real.exp (Real.log n ^ 2 / (2 * (-Real.log q)) - √(n : ℝ) / 2)
  set e2 := Real.exp (1 / 2)
  -- the D-terms
  set G : ℕ → ℝ := fun k =>
    if L / 2 < k ∧ (k : ℝ) ≤ 2 * L then e2 * s024D q k (n * q ^ k) else 0 with hG
  have hpt : ∀ k ∈ Icc 1 n, ∀ w ∈ Icc 1 (n - k), s023X q n k w ≤ A + C +
      (if L / 2 < k ∧ (k : ℝ) ≤ 2 * L then
        e2 * poissonWeight k (n * q ^ k) * s024A q k (n * q ^ k) w else 0) := by
    intro k hk w hw
    rw [mem_Icc] at hk hw
    have hkw : k + w ≤ n := by omega
    have hA0 : 0 ≤ A := (Real.exp_pos _).le
    have hC0 : 0 ≤ C := (Real.exp_pos _).le
    have hD0 : 0 ≤ (if L / 2 < k ∧ (k : ℝ) ≤ 2 * L then
        e2 * poissonWeight k (n * q ^ k) * s024A q k (n * q ^ k) w else 0) := by
      split_ifs
      · have := poissonWeight_nonneg k (show 0 ≤ (n : ℝ) * q ^ k by positivity)
        have := s024_A_nonneg hq0 hq1 k (show 0 ≤ (n : ℝ) * q ^ k by positivity) w
        positivity
      · exact le_rfl
    by_cases hAB : 2 * L < k ∨ 2 * L < w
    · have := s023_X_le_AB hq0 hq1 hn hAB
      linarith
    push Not at hAB
    by_cases hkC : (k : ℝ) ≤ L / 2
    · have := s023_X_le_C hq0 hq1 hn hkw h6 hkC hAB.2
      linarith
    push Not at hkC
    simp only [hkC, hAB.1, and_self, ite_true]
    have := s023_X_le_D hq0 hq1 hn hkw h8 hkC hAB.1 hAB.2
    linarith
  -- sum over w
  have hw_sum : ∀ k ∈ Icc 1 n, ∑ w ∈ Icc 1 (n - k), s023X q n k w ≤ n * (A + C) + G k := by
    intro k hk
    have hU : 0 ≤ (n : ℝ) * q ^ k := by positivity
    have hAC : 0 ≤ A + C := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have h1 : ∑ _w ∈ Icc 1 (n - k), (A + C) ≤ n * (A + C) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      refine mul_le_mul_of_nonneg_right ?_ hAC
      exact_mod_cast (show n - k + 1 - 1 ≤ n by omega)
    have h2 : ∑ w ∈ Icc 1 (n - k), (if L / 2 < k ∧ (k : ℝ) ≤ 2 * L then
        e2 * poissonWeight k (n * q ^ k) * s024A q k (n * q ^ k) w else 0) ≤ G k := by
      by_cases hc : L / 2 < k ∧ (k : ℝ) ≤ 2 * L
      · simp only [hc, and_self, ite_true, hG]
        rw [← mul_sum]
        unfold s024D
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (s023_Icc_sum_le_tsum hq0 hq1 k hU _)
          (poissonWeight_nonneg _ hU)
      · simp [hc, hG]
    calc ∑ w ∈ Icc 1 (n - k), s023X q n k w
        ≤ ∑ w ∈ Icc 1 (n - k), (A + C + (if L / 2 < k ∧ (k : ℝ) ≤ 2 * L then
            e2 * poissonWeight k (n * q ^ k) * s024A q k (n * q ^ k) w else 0)) :=
          sum_le_sum fun w hw => hpt k hk w hw
      _ = ∑ _w ∈ Icc 1 (n - k), (A + C) + ∑ w ∈ Icc 1 (n - k),
            (if L / 2 < k ∧ (k : ℝ) ≤ 2 * L then
              e2 * poissonWeight k (n * q ^ k) * s024A q k (n * q ^ k) w else 0) :=
          sum_add_distrib
      _ ≤ n * (A + C) + G k := add_le_add h1 h2
  -- sum over k of G
  set B := e2 * (2 * s024C1 q + 1) / √(π * L)
  set g : ℕ → ℝ := fun i => e2 * (s024C1 q + 1) * Real.exp (-(s024Delta q * L / 8)) *
    Real.exp (-(s024Delta q / 4 * (i + 1)))
  have hGsum : ∑ k ∈ Icc 1 n, G k ≤ 2 * B + ∑ i ∈ range n, g i := by
    have hre : ∑ k ∈ Icc 1 n, G k = ∑ i ∈ range n, G (i + 1) := by
      rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range]
      refine sum_congr (by simp) fun i _ => by rw [add_comm]
    rw [hre]
    have hr0 : ∀ i : ℕ, 0 < (n : ℝ) * q ^ (i + 1) / ((i + 1 : ℕ) : ℝ) := fun i => by positivity
    refine s024_middle_sum hq0 hq1 (by positivity) (range n) (fun i => G (i + 1)) g
      (fun i => (n : ℝ) * q ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) hr0 ?_ ?_ ?_ ?_
    · intro i
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have : q * ((n : ℝ) * q ^ (i + 1) / (i + 1)) * (i + 1 + 1) =
          (n : ℝ) * q ^ (i + 1 + 1) * ((i + 1 + 1) / (i + 1)) := by
        field_simp; ring
      rw [this]
      have h1 : (1 : ℝ) ≤ (i + 1 + 1) / (i + 1) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have : 0 ≤ (n : ℝ) * q ^ (i + 1 + 1) := by positivity
      nlinarith
    · intro i _ hm1 hm2
      simp only [hG]
      split_ifs with hc
      · have hk : kstar ≤ i + 1 := by
          have : (kstar : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast at hc ⊢; linarith [hc.1]
          exact_mod_cast this.le
        have hb := (hks (i + 1) hk ((n : ℝ) * q ^ (i + 1)) (by positivity)).2.1 hm1 hm2
        simp only [B]
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) (Real.exp_pos _).le
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        refine Real.sqrt_le_sqrt ?_
        push_cast at hc ⊢
        nlinarith [Real.pi_pos, hc.1]
      · positivity
    · intro i _ ho
      simp only [hG, g]
      split_ifs with hc
      · have hk : kstar ≤ i + 1 := by
          have : (kstar : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast at hc ⊢; linarith [hc.1]
          exact_mod_cast this.le
        have hb := hks (i + 1) hk ((n : ℝ) * q ^ (i + 1)) (by positivity)
        have hD : s024D q (i + 1) (n * q ^ (i + 1)) ≤
            (s024C1 q + 1) * Real.exp (-(s024Delta q * ((i + 1 : ℕ) : ℝ) / 2)) := by
          rcases ho with ho | ho
          · refine (hb.1 ho).trans ?_
            have : Real.exp (-(s024Delta q * ((i + 1 : ℕ) : ℝ))) ≤
                Real.exp (-(s024Delta q * ((i + 1 : ℕ) : ℝ) / 2)) := by
              refine Real.exp_le_exp.2 ?_
              have : 0 ≤ s024Delta q * ((i + 1 : ℕ) : ℝ) := by positivity
              linarith
            nlinarith [Real.exp_pos (-(s024Delta q * ((i + 1 : ℕ) : ℝ) / 2))]
          · refine (hb.2.2 ho).trans ?_
            nlinarith [Real.exp_pos (-(s024Delta q * ((i + 1 : ℕ) : ℝ) / 2))]
        have hsplit : Real.exp (-(s024Delta q * ((i + 1 : ℕ) : ℝ) / 2)) ≤
            Real.exp (-(s024Delta q * L / 8)) * Real.exp (-(s024Delta q / 4 * (i + 1))) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          push_cast at hc ⊢
          nlinarith [hc.1]
        calc e2 * s024D q (i + 1) (n * q ^ (i + 1))
            ≤ e2 * ((s024C1 q + 1) * Real.exp (-(s024Delta q * ((i + 1 : ℕ) : ℝ) / 2))) := by
              gcongr
          _ ≤ e2 * ((s024C1 q + 1) * (Real.exp (-(s024Delta q * L / 8)) *
                Real.exp (-(s024Delta q / 4 * (i + 1))))) := by gcongr
          _ = _ := by ring
      · positivity
    · intro i _; positivity
  have hgsum : ∑ i ∈ range n, g i ≤ e2 * (s024C1 q + 1) * Real.exp (-(s024Delta q * L / 8)) /
      (Real.exp (s024Delta q / 4) - 1) := by
    have hs := s024_geom_le (show 0 < s024Delta q / 4 by positivity) (range n)
    calc ∑ i ∈ range n, g i = e2 * (s024C1 q + 1) * Real.exp (-(s024Delta q * L / 8)) *
          ∑ i ∈ range n, Real.exp (-(s024Delta q / 4 * (i + 1))) := by rw [mul_sum]
      _ ≤ e2 * (s024C1 q + 1) * Real.exp (-(s024Delta q * L / 8)) *
          (1 / (Real.exp (s024Delta q / 4) - 1)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [mul_one_div]
  -- total
  unfold s023Sum
  calc ∑ k ∈ Icc 1 n, ∑ w ∈ Icc 1 (n - k), s023X q n k w
      ≤ ∑ k ∈ Icc 1 n, ((n : ℝ) * (A + C) + G k) := sum_le_sum hw_sum
    _ = n * (n * (A + C)) + ∑ k ∈ Icc 1 n, G k := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ n * (n * (A + C)) + (2 * B + e2 * (s024C1 q + 1) * Real.exp (-(s024Delta q * L / 8)) /
          (Real.exp (s024Delta q / 4) - 1)) := by linarith
    _ = 2 * B + s023R q n := by simp only [s023R, B, A, C, e2]; rw [← hL]; ring

end Sum

/-! ## The limit -/

/-- The remainder as a function of `x = log n`. -/
noncomputable def s023Rx (q x : ℝ) : ℝ :=
  Real.exp (2 * x) * (Real.exp (-(7 * x ^ 2 / (4 * (-Real.log q)))) +
      Real.exp (x ^ 2 / (2 * (-Real.log q)) - Real.exp (x / 2) / 2)) +
    Real.exp (1 / 2) * (s024C1 q + 1) * Real.exp (-(s024Delta q * (x / (-Real.log q)) / 8)) /
      (Real.exp (s024Delta q / 4) - 1)

lemma s023_R_eq (q : ℝ) {n : ℕ} (hn : 1 ≤ n) : s023R q n = s023Rx q (Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
    rw [show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_natCast_mul, Real.exp_log hn0]
  unfold s023R s023Rx
  rw [h2, s023_sqrt_n hn]
  rfl

lemma s023_sqrt_le_exp {y : ℝ} (hy : 0 ≤ y) : √y ≤ Real.exp y := by
  have h1 : √y ≤ y + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith [Real.add_one_le_exp y]

/-- A function bounded by `-x` tends to `-∞`. -/
lemma s023_tendsto_exp_of_le {f : ℝ → ℝ} {x₀ : ℝ} (h : ∀ x, x₀ ≤ x → f x ≤ -x) :
    Tendsto (fun x => Real.exp (f x)) atTop (𝓝 0) := by
  have : Tendsto f atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
    filter_upwards [eventually_ge_atTop x₀] with x hx using h x hx
  exact Real.tendsto_exp_atBot.comp this

section Lim

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma s023_tendsto_Rx :
    Tendsto (fun x : ℝ => √(x / (-Real.log q)) * s023Rx q x) atTop (𝓝 0) := by
  have hl := s023_lam_pos hq0 hq1
  set l := -Real.log q with hl'
  have hδ := s024_delta_pos hq0 hq1
  set K := Real.exp (1 / 2) * (s024C1 q + 1) / (Real.exp (s024Delta q / 4) - 1)
  -- the three pieces
  set f1 : ℝ → ℝ := fun x => x / l + 2 * x + -(7 * x ^ 2 / (4 * l))
  set f2 : ℝ → ℝ := fun x => x / l + 2 * x + (x ^ 2 / (2 * l) - Real.exp (x / 2) / 2)
  have h1 : Tendsto (fun x => Real.exp (f1 x)) atTop (𝓝 0) := by
    refine s023_tendsto_exp_of_le (x₀ := 1 + 2 * l) fun x hx => ?_
    simp only [f1]
    have hx0 : 0 < x := by linarith
    have : x / l + 3 * x ≤ 7 * x ^ 2 / (4 * l) := by
      rw [div_add' _ _ _ hl.ne', div_le_div_iff₀ hl (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hx0.le hl.le) (show 0 ≤ 7 * x - 4 - 12 * l by linarith)]
    linarith
  have h2 : Tendsto (fun x => Real.exp (f2 x)) atTop (𝓝 0) := by
    set K2 := 1 / l + 3 + 1 / (2 * l)
    refine s023_tendsto_exp_of_le (x₀ := 1 + 96 * K2) fun x hx => ?_
    simp only [f2]
    have hK2 : 0 < K2 := by positivity
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have he : x ^ 3 / 48 ≤ Real.exp (x / 2) := by
      have := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 3
      norm_num [Nat.factorial] at this
      calc x ^ 3 / 48 = (x / 2) ^ 3 / 6 := by ring
        _ ≤ _ := this
    have hpoly : x / l + 3 * x + x ^ 2 / (2 * l) ≤ K2 * x ^ 2 := by
      have e : K2 * x ^ 2 = x ^ 2 / l + 3 * x ^ 2 + x ^ 2 / (2 * l) := by simp only [K2]; ring
      rw [e]
      have : x / l ≤ x ^ 2 / l := by gcongr; nlinarith
      nlinarith
    have hcube : K2 * x ^ 2 ≤ x ^ 3 / 96 := by
      have : 96 * K2 ≤ x := by linarith
      nlinarith [sq_nonneg x]
    linarith
  have h3 : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ) * Real.exp (-(s024Delta q / (8 * l)) * x))
      atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by positivity)
  have hsum : Tendsto (fun x => Real.exp (f1 x) + Real.exp (f2 x) +
      K / √l * (x ^ (1 / 2 : ℝ) * Real.exp (-(s024Delta q / (8 * l)) * x))) atTop (𝓝 0) := by
    simpa using (h1.add h2).add (h3.const_mul (K / √l))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have : 0 ≤ s023Rx q x := by
      unfold s023Rx
      have : 0 < Real.exp (s024Delta q / 4) - 1 := by
        linarith [Real.add_one_lt_exp (show s024Delta q / 4 ≠ 0 by positivity)]
      have := s024_C1_pos hq0 hq1
      positivity
    positivity
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have hs : √(x / l) ≤ Real.exp (x / l) := s023_sqrt_le_exp (by positivity)
    have hs0 : 0 ≤ √(x / l) := Real.sqrt_nonneg _
    have hsx : √(x / l) = x ^ (1 / 2 : ℝ) / √l := by
      rw [Real.sqrt_div' _ hl.le, Real.sqrt_eq_rpow]
    unfold s023Rx
    rw [← hl']
    have e1 : √(x / l) * (Real.exp (2 * x) * Real.exp (-(7 * x ^ 2 / (4 * l)))) ≤
        Real.exp (f1 x) := by
      calc _ ≤ Real.exp (x / l) * (Real.exp (2 * x) * Real.exp (-(7 * x ^ 2 / (4 * l)))) := by
            gcongr
        _ = _ := by simp only [f1]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : √(x / l) * (Real.exp (2 * x) * Real.exp (x ^ 2 / (2 * l) -
        Real.exp (x / 2) / 2)) ≤ Real.exp (f2 x) := by
      calc _ ≤ Real.exp (x / l) * (Real.exp (2 * x) *
            Real.exp (x ^ 2 / (2 * l) - Real.exp (x / 2) / 2)) := by gcongr
        _ = _ := by simp only [f2]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e3 : √(x / l) * (Real.exp (1 / 2) * (s024C1 q + 1) *
        Real.exp (-(s024Delta q * (x / l) / 8)) / (Real.exp (s024Delta q / 4) - 1)) =
        K / √l * (x ^ (1 / 2 : ℝ) * Real.exp (-(s024Delta q / (8 * l)) * x)) := by
      rw [hsx]; simp only [K]
      have : -(s024Delta q * (x / l) / 8) = -(s024Delta q / (8 * l)) * x := by ring
      rw [this]; ring
    calc √(x / l) * (Real.exp (2 * x) * (Real.exp (-(7 * x ^ 2 / (4 * l))) +
          Real.exp (x ^ 2 / (2 * l) - Real.exp (x / 2) / 2)) +
          Real.exp (1 / 2) * (s024C1 q + 1) * Real.exp (-(s024Delta q * (x / l) / 8)) /
            (Real.exp (s024Delta q / 4) - 1))
        = √(x / l) * (Real.exp (2 * x) * Real.exp (-(7 * x ^ 2 / (4 * l)))) +
          √(x / l) * (Real.exp (2 * x) * Real.exp (x ^ 2 / (2 * l) - Real.exp (x / 2) / 2)) +
          √(x / l) * (Real.exp (1 / 2) * (s024C1 q + 1) *
            Real.exp (-(s024Delta q * (x / l) / 8)) / (Real.exp (s024Delta q / 4) - 1)) := by
          ring
      _ ≤ _ := by rw [e3]; linarith

/-- The conditions on `n` hold for all large `n`. -/
lemma s023_good_ev (kstar : ℕ) : ∀ᶠ n : ℕ in atTop, s023Good q kstar n := by
  have hl := s023_lam_pos hq0 hq1
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (64 / (-Real.log q)),
    hlog.eventually_ge_atTop (2 * (-Real.log q) * kstar)] with n hn2 hA hB
  have hn : 1 ≤ n := by omega
  refine ⟨hn2, ?_, ?_⟩
  · rw [s023_sqrt_n hn]
    unfold s023L
    set x := Real.log n
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hA
    have he : x ^ 2 / 8 ≤ Real.exp (x / 2) := by
      have := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 2
      norm_num [Nat.factorial] at this
      calc x ^ 2 / 8 = (x / 2) ^ 2 / 2 := by ring
        _ ≤ _ := this
    have : 8 * (x / (-Real.log q)) ≤ x ^ 2 / 8 := by
      rw [div_le_iff₀ hl] at hA
      rw [mul_div_assoc', div_le_div_iff₀ hl (by norm_num)]
      nlinarith
    linarith
  · unfold s023L
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith

end Lim

/-- **Theorem S23, analytic half.** For every `ε > 0` and all large `n`,
`∑_{k,w} X(k,w) ≤ (1 + ε) · 2√e (2C₁+1)/√(π L)`. -/
theorem s023_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, s023Sum q n ≤
      (1 + ε) * (2 * √(Real.exp 1) * (2 * s024C1 q + 1) / √(π * s023L q n)) := by
  obtain ⟨kstar, -, hks⟩ := S024 hq0 hq1
  have hl := s023_lam_pos hq0 hq1
  have hC := s024_C1_pos hq0 hq1
  set M := 2 * √(Real.exp 1) * (2 * s024C1 q + 1) / √π with hM
  have hM0 : 0 < M := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR := (tendsto_order.1 ((s023_tendsto_Rx hq0 hq1).comp hlog)).2 (ε * M) (by positivity)
  filter_upwards [s023_good_ev hq0 hq1 kstar, hR] with n hg hRn
  have hn : 1 ≤ n := by have := hg.1; omega
  have hmain := s023_sum_le_main hq0 hq1 hks hg
  have hL0 : 0 < s023L q n := by
    unfold s023L
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by have := hg.1; omega))) hl
  simp only [Function.comp] at hRn
  rw [← s023_R_eq q hn] at hRn
  have hsL : 0 < √(s023L q n) := Real.sqrt_pos.2 hL0
  have hsplit : √(π * s023L q n) = √π * √(s023L q n) := Real.sqrt_mul Real.pi_pos.le _
  have he : Real.exp (1 / 2) = √(Real.exp 1) := by rw [← Real.exp_half]
  have hR' : s023R q n ≤ ε * (M / √(s023L q n)) := by
    have h : √(s023L q n) * s023R q n < ε * M := hRn
    rw [mul_div_assoc', le_div_iff₀ hsL]
    linarith [mul_comm (√(s023L q n)) (s023R q n)]
  have hQ : 2 * (Real.exp (1 / 2) * (2 * s024C1 q + 1) / √(π * s023L q n)) =
      M / √(s023L q n) := by
    rw [hM, he, hsplit]; field_simp
  have hQ' : 2 * √(Real.exp 1) * (2 * s024C1 q + 1) / √(π * s023L q n) = M / √(s023L q n) := by
    rw [← hQ, he]; ring
  rw [hQ']
  rw [hQ] at hmain
  linarith

/-- `E N_n = O(1/√log n)`. -/
theorem s023_sum_isBigO {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, s023Sum q n ≤ c / √(Real.log n) := by
  have hl := s023_lam_pos hq0 hq1
  refine ⟨2 * (2 * √(Real.exp 1) * (2 * s024C1 q + 1) / √(π / (-Real.log q))), ?_⟩
  filter_upwards [s023_sum_le hq0 hq1 one_pos] with n hn
  refine hn.trans (le_of_eq ?_)
  unfold s023L
  rw [show π * (Real.log n / -Real.log q) = π / (-Real.log q) * Real.log n by ring,
    Real.sqrt_mul (by positivity)]
  ring

/-- `E N_n → 0`. -/
theorem s023_sum_tendsto_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (s023Sum q) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := s023_sum_isBigO hq0 hq1
  have hlog : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ => c / √(Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hnn : ∀ n, 0 ≤ s023Sum q n := fun n =>
    sum_nonneg fun k _ => sum_nonneg fun w _ => s023_X_nonneg hq0 hq1 n k w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall hnn) hc


end Modal.Random
