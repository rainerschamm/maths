import Maths.Random.TraceSum
import Maths.Random.KernelSum

/-!
# S75 (monograph chapter 4, `thm:independent-exception`), part 1: the expected number

Source: `thesis/statements/075-isolated-pair-independent-exception.md` and the monograph,
chapter 4, Theorem `thm:independent-exception`.

For clusters `R, Q, T` of sizes `k₁, k₂, j` the requirements (i)–(iv) of the book have
probability `s075F q n k₁ k₂ j` (rows), and the number of triples of disjoint sets with these
sizes is `C(n,k₂) C(n-k₂,k₁) C(n-k₂-k₁,j)`; their product is `s075T`. This file proves that
the sum `s075E q n J` of `s075T` over `k₁, k₂ ≥ 1` and `1 ≤ j < J`, with `J = ⌈2L⌉`, tends to `0`
for every `0 < q < 1` (`s075E_tendsto`). Limit only; the book's rate `O(L^{-1-η})` is not
verified.

## Route (not the book's cases A–D)

Write `m = k₁ + j`. Then `s075T = A · Π'(k₂, m) · W` (`s075_T_eq`) with
`A = C(n,k₂) q^{k₁k₂}(1-q^{k₁})^{n-k₁-k₂-j}`, `Π'(k₂,m) = Pr(Bin(n-k₂, q^{k₂}) = m)` and the book's
weight `W = C(m,j) q^{j²}(1-q^j)^{k₁+k₂}` (`s075W`). The weight satisfies `W ≤ e^{q/(1-q)}`,
`W ≤ ((k₁+j)/(k₁+k₂))^j` (the book's `W ≤ ρ^j`) and `W ≤ (m q^j)^j`. Split by `k₁`:

* `n² q^{k₁} ≤ 1` (`s075_big`): `A ≤ (n q^{k₁})^{k₂} ≤ n^{-k₂}`, total `O(L/n)`;
* `n q^{k₁} > √n` (`s075Inn_small`): `A ≤ (1-q)^{-(k₁+J)} Π(k₁,k₂)` and a Chernoff-type tail for
  `k₂`, total `n^{O(1)} e^{-c√n}`;
* otherwise (`s075Inn_le_row`): `A ≤ 2 Π(k₁,k₂)` with `Π = PiMat` of S173, and the row sums are
  bounded as in the trace argument of S173 (`Maths/Random/TraceSum.lean`), with the fixed point
  `τ` of `t ↦ n q^t` and `θ = √(8 log τ)`: below the fixed point the next step lands above
  `(1+δ)τ` (`s075_rowA`), above it the step after lands far above `k₁ + J` (`s075_rowB`), and at
  the at most two rows with `|k₁ - τ| < 1` the Poisson peak `Π'(k₂, m) ≤ e/√(τ-1)` together with
  `∑_j W ≤ 1/(1-ρ₀) + 2` gives `O(1/√τ)` (`s075_rowC`).

The bound for one `n` is `s075E_le`; the conditions hold for large `τ` (`s075_conds`), and
`s075E_tendsto` collects the limits.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-- The weight of the exceptional set: `W = C(k₁+j, j) q^{j²} (1-q^j)^{k₁+k₂}`. -/
noncomputable def s075W (q : ℝ) (k1 k2 j : ℕ) : ℝ :=
  ((k1 + j).choose j : ℝ) * q ^ (j * j) * (1 - q ^ j) ^ (k1 + k2)

lemma s075W_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k1 k2 j : ℕ) : 0 ≤ s075W q k1 k2 j := by
  have : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
  have : 0 ≤ 1 - q ^ j := by linarith
  unfold s075W; positivity

/-- The basic bound `W ≤ ((k₁+j) q^j)^j / j! · e^{-(k₁+k₂) q^j}`. -/
lemma s075W_le_basic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k1 k2 j : ℕ) :
    s075W q k1 k2 j ≤ (((k1 + j : ℕ) : ℝ) * q ^ j) ^ j / j ! *
      exp (-(((k1 + k2 : ℕ) : ℝ) * q ^ j)) := by
  have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
  have h1 : (1 - q ^ j) ^ (k1 + k2) ≤ exp (-(((k1 + k2 : ℕ) : ℝ) * q ^ j)) := by
    calc (1 - q ^ j) ^ (k1 + k2) ≤ exp (-q ^ j) ^ (k1 + k2) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : ((k1 + j).choose j : ℝ) ≤ ((k1 + j : ℕ) : ℝ) ^ j / j ! := Nat.choose_le_pow_div j _
  have hsq : q ^ (j * j) = (q ^ j) ^ j := by rw [← pow_mul]
  unfold s075W
  rw [hsq]
  calc ((k1 + j).choose j : ℝ) * (q ^ j) ^ j * (1 - q ^ j) ^ (k1 + k2)
      ≤ (((k1 + j : ℕ) : ℝ) ^ j / j !) * (q ^ j) ^ j *
          exp (-(((k1 + k2 : ℕ) : ℝ) * q ^ j)) := by
        have h0 : 0 ≤ 1 - q ^ j := by linarith
        gcongr
    _ = _ := by rw [mul_pow]; ring

/-- `W ≤ e^{q/(1-q)}`. -/
lemma s075W_le_c0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k1 k2 j : ℕ) :
    s075W q k1 k2 j ≤ exp (q / (1 - q)) := by
  refine (s075W_le_basic hq0.le hq1.le k1 k2 j).trans ?_
  set x := q ^ j with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : (((k1 + j : ℕ) : ℝ) * x) ^ j / j ! ≤ exp (((k1 + j : ℕ) : ℝ) * x) :=
    Real.pow_div_factorial_le_exp _ (by positivity) j
  have h2 : (j : ℝ) * x ≤ q / (1 - q) := mul_pow_le hq0 hq1 j
  have h3 : exp (((k1 + j : ℕ) : ℝ) * x) * exp (-(((k1 + k2 : ℕ) : ℝ) * x)) ≤
      exp (q / (1 - q)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  calc _ ≤ exp (((k1 + j : ℕ) : ℝ) * x) * exp (-(((k1 + k2 : ℕ) : ℝ) * x)) := by gcongr
    _ ≤ _ := h3

/-- `W ≤ ρ^j` with `ρ = (k₁+j)/(k₁+k₂)`. -/
lemma s075W_le_rho {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k1 k2 j : ℕ) (hk : 1 ≤ k1 + k2) :
    s075W q k1 k2 j ≤ ((((k1 + j : ℕ) : ℝ)) / ((k1 + k2 : ℕ) : ℝ)) ^ j := by
  refine (s075W_le_basic hq0 hq1 k1 k2 j).trans ?_
  set y := ((k1 + k2 : ℕ) : ℝ) * q ^ j with hy
  have hK : (0 : ℝ) < ((k1 + k2 : ℕ) : ℝ) := by exact_mod_cast hk
  have hy0 : 0 ≤ y := by positivity
  set ρ := (((k1 + j : ℕ) : ℝ)) / ((k1 + k2 : ℕ) : ℝ) with hρ
  have e : ((k1 + j : ℕ) : ℝ) * q ^ j = ρ * y := by
    rw [hρ, hy]; field_simp
  rw [e, mul_pow, mul_div_assoc, mul_assoc]
  have h1 : y ^ j / j ! * exp (-y) ≤ 1 := by
    have := Real.pow_div_factorial_le_exp _ hy0 j
    calc y ^ j / j ! * exp (-y) ≤ exp y * exp (-y) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have hρ0 : 0 ≤ ρ := by positivity
  calc ρ ^ j * (y ^ j / j ! * exp (-y)) ≤ ρ ^ j * 1 := by gcongr
    _ = ρ ^ j := mul_one _

/-- `W ≤ ((k₁+j) q^j)^j`. -/
lemma s075W_le_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k1 k2 j : ℕ) :
    s075W q k1 k2 j ≤ (((k1 + j : ℕ) : ℝ) * q ^ j) ^ j := by
  refine (s075W_le_basic hq0 hq1 k1 k2 j).trans ?_
  have hf : (1 : ℝ) ≤ j ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
  have he : exp (-(((k1 + k2 : ℕ) : ℝ) * q ^ j)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 ≤ q ^ j := pow_nonneg hq0 j; push_cast; nlinarith)
  have h0 : 0 ≤ (((k1 + j : ℕ) : ℝ) * q ^ j) ^ j := by positivity
  calc (((k1 + j : ℕ) : ℝ) * q ^ j) ^ j / j ! * exp (-(((k1 + k2 : ℕ) : ℝ) * q ^ j))
      ≤ (((k1 + j : ℕ) : ℝ) * q ^ j) ^ j / 1 * 1 := by gcongr
    _ = _ := by ring

/-- A shifted sum of a row of `Π` over `j ≥ 1` is at most the sum over `Icc 1 N`. -/
lemma s075_shift_sum_le (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (N s J : ℕ) (hz : ∀ m, N < m → f m = 0) :
    ∑ j ∈ range J, (if 1 ≤ j then f (s + j) else 0) ≤ ∑ m ∈ Icc 1 N, f m := by
  classical
  set g : ℕ → ℝ := fun m => if m ∈ Icc 1 N then f m else 0 with hg
  have hfg : ∀ m, 1 ≤ m → f m = g m := by
    intro m hm
    simp only [hg, mem_Icc]
    split_ifs with h
    · rfl
    · exact hz m (by omega)
  have hg0 : ∀ m, 0 ≤ g m := fun m => by simp only [hg]; split_ifs <;> simp [hf]
  calc ∑ j ∈ range J, (if 1 ≤ j then f (s + j) else 0)
      = ∑ j ∈ (range J).filter (fun j => 1 ≤ j), f (s + j) := by rw [sum_filter]
    _ = ∑ j ∈ (range J).filter (fun j => 1 ≤ j), g (s + j) :=
        sum_congr rfl fun j hj => hfg _ (by simp at hj; omega)
    _ = ∑ m ∈ ((range J).filter (fun j => 1 ≤ j)).image (fun j => s + j), g m := by
        rw [sum_image fun a _ b _ h => by simpa using h]
    _ ≤ ∑ m ∈ ((range J).filter (fun j => 1 ≤ j)).image (fun j => s + j) ∪ Icc 1 N, g m :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun m _ _ => hg0 m
    _ = ∑ m ∈ Icc 1 N, g m := by
        refine (sum_subset subset_union_right fun m _ hm => ?_).symm
        simp only [hg, hm, ↓reduceIte]
    _ = ∑ m ∈ Icc 1 N, f m := sum_congr rfl fun m hm => by simp only [hg, hm, ↓reduceIte]

lemma s075_piMat_zero {q : ℝ} {N t s : ℕ} (h : N < s) : PiMat q N t s = 0 := by
  unfold PiMat; rw [Nat.choose_eq_zero_of_lt h]; simp


/-- Splitting a row of `Π` into normal and other steps. -/
lemma s075_split {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n a : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (f : ℕ → ℝ) (hf0 : ∀ s, 0 ≤ f s) {Mb Mg : ℝ} (hMg : 0 ≤ Mg) (hb : ∀ s, f s ≤ Mb)
    (hg : ∀ s : ℕ, |(s : ℝ) - n * q ^ a| ≤ θ * (√(n * q ^ a) + θ) → f s ≤ Mg) :
    ∑ s ∈ range (n + 1), PiMat q n a s * f s ≤ Mb * (2 * exp (-(θ ^ 2 / 4))) + Mg := by
  set x := q ^ a with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ hq0 hq1
  have hMb : 0 ≤ Mb := (hf0 0).trans (hb 0)
  have hP := piMat_nonneg hq0 hq1 n a
  have hterm : ∀ s ∈ range (n + 1), PiMat q n a s * f s ≤
      Mb * (if θ * (√(n * x) + θ) < |(s : ℝ) - n * x| then
        x ^ s * (1 - x) ^ (n - s) * n.choose s else 0) + Mg * PiMat q n a s := by
    intro s _
    have hPs := hP s
    split_ifs with h
    · rw [← piMat_eq]
      have := mul_le_mul_of_nonneg_left (hb s) hPs
      nlinarith
    · have := mul_le_mul_of_nonneg_left (hg s (not_lt.1 h)) hPs
      nlinarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_piMat, mul_one]
  gcongr
  exact binom_tail_le hx0 hx1 n hθ

lemma s075_B_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N t s J : ℕ) :
    ∑ j ∈ range J, (if 1 ≤ j then PiMat q N t (s + j) else 0) ≤ 1 :=
  (s075_shift_sum_le _ (piMat_nonneg hq0 hq1 N t) N s J fun _ h => s075_piMat_zero h).trans
    (row_sum_le_one hq0 hq1 N t)

lemma s075_B_le_mean {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N t s J : ℕ) :
    ∑ j ∈ range J, (if 1 ≤ j then PiMat q N t (s + j) else 0) ≤ N * q ^ t :=
  (s075_shift_sum_le _ (piMat_nonneg hq0 hq1 N t) N s J fun _ h => s075_piMat_zero h).trans
    (row_sum_le_mean hq0 hq1 N t)

/-- If every `m < M` is far below the mean, the shifted row sum is a binomial tail. -/
lemma s075_B_le_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N t s J : ℕ) {θ M : ℝ}
    (hθ : 0 < θ) (hsJ : ((s + J : ℕ) : ℝ) ≤ M)
    (hM : M ≤ N * q ^ t - θ * (√(N * q ^ t) + θ)) :
    ∑ j ∈ range J, (if 1 ≤ j then PiMat q N t (s + j) else 0) ≤ 2 * exp (-(θ ^ 2 / 4)) := by
  set x := q ^ t with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ hq0 hq1
  set f : ℕ → ℝ := fun m => if (m : ℝ) < M then PiMat q N t m else 0 with hf
  have hP := piMat_nonneg hq0 hq1 N t
  have hf0 : ∀ m, 0 ≤ f m := fun m => by simp only [hf]; split_ifs <;> simp [hP]
  have hfz : ∀ m, N < m → f m = 0 := fun m h => by
    simp only [hf]; split_ifs <;> simp [s075_piMat_zero h]
  have e : ∀ j ∈ range J, (if 1 ≤ j then PiMat q N t (s + j) else 0) =
      (if 1 ≤ j then f (s + j) else 0) := by
    intro j hj
    have hlt : ((s + j : ℕ) : ℝ) < M := by
      have : s + j < s + J := by simp at hj; omega
      exact lt_of_lt_of_le (by exact_mod_cast this) hsJ
    simp only [hf, hlt, ↓reduceIte]
  rw [sum_congr rfl e]
  refine (s075_shift_sum_le f hf0 N s J hfz).trans ?_
  refine le_trans ?_ (binom_tail_le hx0 hx1 N hθ)
  rw [range_succ_eq_insert, sum_insert (by simp)]
  refine le_add_of_nonneg_of_le (by split_ifs <;> positivity) (sum_le_sum fun m _ => ?_)
  simp only [hf]
  split_ifs with h1 h2 h2
  · rw [piMat_eq]
  · exfalso; apply h2
    have hpos : 0 < θ * (√((N : ℝ) * x) + θ) := by positivity
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · positivity
  · exact le_rfl


/-- A normal step from a mean at least `u₀` ends at least at `(1-ε)u₀ - θ²(1 + 1/(4ε))`. -/
lemma s075_good_lower {μ u0 θ ε : ℝ} (hμ : 0 ≤ μ) (hu : u0 ≤ μ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℝ} (hs : |s - μ| ≤ θ * (√μ + θ)) :
    (1 - ε) * u0 - θ ^ 2 * (1 + 1 / (4 * ε)) ≤ s := by
  have h1 := sqrt_mul_le_eps (θ := θ) hμ hε
  have h2 := (abs_le.1 hs).1
  have h4 : θ ^ 2 / (4 * ε) = θ ^ 2 * (1 / (4 * ε)) := by ring
  have h3 : (1 - ε) * u0 ≤ (1 - ε) * μ := mul_le_mul_of_nonneg_left hu (by linarith)
  nlinarith

/-- A normal step from a mean at most `u₀` ends at most at `u₀ + θ√u₀ + θ²`. -/
lemma s075_good_upper {μ u0 θ : ℝ} (hu : μ ≤ u0) (hθ : 0 ≤ θ)
    {s : ℝ} (hs : |s - μ| ≤ θ * (√μ + θ)) : s ≤ u0 + θ * √u0 + θ ^ 2 := by
  have h1 : θ * √μ ≤ θ * √u0 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) hθ
  have h2 := (abs_le.1 hs).2
  nlinarith

/-- The row of `k₁`: `∑_{k₂} Π(k₁,k₂) ∑_{1 ≤ j < J} Π'(k₂, k₁+j) W(k₁,k₂,j)`, with `Π'` the
binomial matrix with `n - k₂` trials. -/
noncomputable def s075Inner (q : ℝ) (n J k1 k2 : ℕ) : ℝ :=
  ∑ j ∈ range J, (if 1 ≤ j then PiMat q (n - k2) k2 (k1 + j) * s075W q k1 k2 j else 0)

noncomputable def s075Row (q : ℝ) (n J k1 : ℕ) : ℝ :=
  ∑ k2 ∈ range (n + 1), PiMat q n k1 k2 * s075Inner q n J k1 k2

lemma s075Inner_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n J k1 k2 : ℕ) :
    0 ≤ s075Inner q n J k1 k2 :=
  sum_nonneg fun j _ => by
    split_ifs
    · exact mul_nonneg (piMat_nonneg hq0 hq1 _ _ _) (s075W_nonneg hq0 hq1 _ _ _)
    · exact le_rfl

lemma s075Inner_le_c0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n J k1 k2 : ℕ) :
    s075Inner q n J k1 k2 ≤ exp (q / (1 - q)) *
      ∑ j ∈ range J, (if 1 ≤ j then PiMat q (n - k2) k2 (k1 + j) else 0) := by
  unfold s075Inner
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  · rw [mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (s075W_le_c0 hq0 hq1 _ _ _)
      (piMat_nonneg hq0.le hq1.le _ _ _)
  · simp

lemma s075Inner_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n J k1 k2 : ℕ) :
    s075Inner q n J k1 k2 ≤ exp (q / (1 - q)) :=
  (s075Inner_le_c0 hq0 hq1 n J k1 k2).trans (by
    have := s075_B_le_one hq0.le hq1.le (n - k2) k2 k1 J
    have h0 : 0 ≤ exp (q / (1 - q)) := (Real.exp_pos _).le
    nlinarith)

/-- **Rows below the fixed point.** -/
lemma s075_rowA {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n J k1 : ℕ} {τ θ δ : ℝ}
    (hτ : (n : ℝ) * q ^ τ = τ) (hτ0 : 0 < τ) (hθ : 0 < θ) (hk1 : (k1 : ℝ) ≤ τ - 1)
    (hA : (1 + δ) * τ ≤ (1 - (1 - q) / 2) * (τ / q) - θ ^ 2 * (1 + 1 / (4 * ((1 - q) / 2)))) :
    s075Row q n J k1 ≤ exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))) +
      exp (q / (1 - q)) * (τ * q ^ (δ * τ)) := by
  set c0 := exp (q / (1 - q)) with hc0
  have hc00 : 0 ≤ c0 := (Real.exp_pos _).le
  refine s075_split hq0.le hq1.le n k1 hθ _ (s075Inner_nonneg hq0.le hq1.le n J k1)
    (by positivity) (s075Inner_le_one hq0 hq1 n J k1) fun s hs => ?_
  -- the end of a normal step is at least `(1 + δ) τ`
  have hqx : q ^ τ / q ≤ q ^ (k1 : ℝ) := by
    rw [← Real.rpow_sub_one hq0.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
  have hmx : τ / q ≤ n * q ^ k1 := by
    rw [← Real.rpow_natCast]
    calc τ / q = n * (q ^ τ / q) := by rw [mul_div_assoc', hτ]
      _ ≤ n * q ^ (k1 : ℝ) := mul_le_mul_of_nonneg_left hqx (Nat.cast_nonneg n)
  have hs1 := s075_good_lower (by positivity) hmx (show 0 < (1 - q) / 2 by linarith)
    (by linarith) hs
  have hsδ : (1 + δ) * τ ≤ s := by linarith
  have hqs : q ^ s ≤ q ^ ((1 + δ) * τ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hsδ
  have hnq : ((n - s : ℕ) : ℝ) * q ^ s ≤ τ * q ^ (δ * τ) := by
    have h1 : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
    have h2 : (n : ℝ) * q ^ ((1 + δ) * τ) = τ * q ^ (δ * τ) := by
      rw [show (1 + δ) * τ = τ + δ * τ by ring, Real.rpow_add hq0, ← mul_assoc, hτ]
    calc ((n - s : ℕ) : ℝ) * q ^ s ≤ n * q ^ ((1 + δ) * τ) := by
          gcongr
      _ = _ := h2
  calc s075Inner q n J k1 s ≤ c0 * ∑ j ∈ range J,
        (if 1 ≤ j then PiMat q (n - s) s (k1 + j) else 0) := s075Inner_le_c0 hq0 hq1 n J k1 s
    _ ≤ c0 * (((n - s : ℕ) : ℝ) * q ^ s) := by
        gcongr; exact s075_B_le_mean hq0.le hq1.le (n - s) s k1 J
    _ ≤ c0 * (τ * q ^ (δ * τ)) := by gcongr

/-- **Rows above the fixed point.** -/
lemma s075_rowB {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n J k1 : ℕ} {τ θ M : ℝ}
    (hτ : (n : ℝ) * q ^ τ = τ) (hτ0 : 0 < τ) (hθ : 0 < θ) (hk1 : τ + 1 ≤ (k1 : ℝ))
    (hJ : ((k1 + J : ℕ) : ℝ) ≤ M) (hσ : q * τ + θ * √τ + θ ^ 2 ≤ τ)
    (hB : M ≤ 3 * (τ * (1 + (-Real.log q) * (τ - (q * τ + θ * √τ + θ ^ 2))) -
      (q * τ + θ * √τ + θ ^ 2)) / 4 - 2 * θ ^ 2) :
    s075Row q n J k1 ≤ exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))) +
      exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))) := by
  set c0 := exp (q / (1 - q)) with hc0
  have hc00 : 0 ≤ c0 := (Real.exp_pos _).le
  refine s075_split hq0.le hq1.le n k1 hθ _ (s075Inner_nonneg hq0.le hq1.le n J k1)
    (by positivity) (s075Inner_le_one hq0 hq1 n J k1) fun s hs => ?_
  set σ := q * τ + θ * √τ + θ ^ 2 with hσdef
  -- the end of a normal step is at most `σ`
  have hqx : q ^ (k1 : ℝ) ≤ q ^ τ * q := by
    rw [← Real.rpow_add_one hq0.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
  have hmx : (n : ℝ) * q ^ k1 ≤ τ * q := by
    rw [← Real.rpow_natCast]
    calc (n : ℝ) * q ^ (k1 : ℝ) ≤ n * (q ^ τ * q) := mul_le_mul_of_nonneg_left hqx (by positivity)
      _ = τ * q := by rw [← mul_assoc, hτ]
  have hs1 := s075_good_upper hmx hθ.le hs
  have hsq : √(τ * q) ≤ √τ := Real.sqrt_le_sqrt (by nlinarith)
  have hsσ : (s : ℝ) ≤ σ := by
    have : θ * √(τ * q) ≤ θ * √τ := mul_le_mul_of_nonneg_left hsq hθ.le
    rw [hσdef]; nlinarith
  -- `τ ≤ n`
  have hτn : τ ≤ n := by
    have : q ^ τ ≤ 1 := Real.rpow_le_one hq0.le hq1.le hτ0.le
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsn : s ≤ n := by exact_mod_cast (show (s : ℝ) ≤ n by linarith)
  -- the mean of the next step is large
  have hqs : q ^ σ ≤ q ^ s := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hsσ
  have hexp : 1 + Real.log q * (σ - τ) ≤ q ^ (σ - τ) := by
    rw [Real.rpow_def_of_pos hq0]; linarith [Real.add_one_le_exp (Real.log q * (σ - τ))]
  have hsplit : q ^ σ = q ^ τ * q ^ (σ - τ) := by
    rw [← Real.rpow_add hq0]; ring_nf
  have hlow : τ * (1 + (-Real.log q) * (τ - σ)) ≤ n * q ^ σ := by
    calc τ * (1 + (-Real.log q) * (τ - σ)) = τ * (1 + Real.log q * (σ - τ)) := by ring
      _ ≤ τ * q ^ (σ - τ) := mul_le_mul_of_nonneg_left hexp hτ0.le
      _ = n * q ^ σ := by rw [hsplit, ← mul_assoc, hτ]
  set μ := ((n - s : ℕ) : ℝ) * q ^ s with hμ
  have hqs1 : q ^ s ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hμ0 : 0 ≤ μ := by positivity
  have hμlow : (n : ℝ) * q ^ σ - σ ≤ μ := by
    rw [hμ, Nat.cast_sub hsn]
    have h1 : (n : ℝ) * q ^ σ ≤ n * q ^ s := mul_le_mul_of_nonneg_left hqs (by positivity)
    have h2 : (s : ℝ) * q ^ s ≤ σ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    nlinarith
  have hMμ : M ≤ μ - θ * (√μ + θ) := by
    have := sqrt_mul_le_quarter (θ := θ) hμ0
    nlinarith
  calc s075Inner q n J k1 s ≤ c0 * ∑ j ∈ range J,
        (if 1 ≤ j then PiMat q (n - s) s (k1 + j) else 0) := s075Inner_le_c0 hq0 hq1 n J k1 s
    _ ≤ c0 * (2 * exp (-(θ ^ 2 / 4))) := by
        gcongr; exact s075_B_le_tail hq0.le hq1.le (n - s) s k1 J hθ hJ hMμ

lemma s075_geom_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (J : ℕ) :
    ∑ j ∈ range J, x ^ j ≤ 1 / (1 - x) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) h0 h1
  simpa [Nat.Ico_zero_eq_range] using this

/-- **Rows at the fixed point.** -/
lemma s075_rowC {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n J k1 : ℕ} {τ θ M ρ0 : ℝ}
    (hτ : (n : ℝ) * q ^ τ = τ) (hτ1 : 1 < τ) (hθ : 0 < θ) (hk1 : |(k1 : ℝ) - τ| < 1)
    (hJ : ((k1 + J : ℕ) : ℝ) ≤ M) (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 < 1)
    (hqM : q ^ (3 / 4 * (q * τ) - 2 * θ ^ 2) * M ≤ 1)
    (hρ : τ + 1 + q * τ / 8 ≤ ρ0 * (τ - 1 + (3 / 4 * (q * τ) - 2 * θ ^ 2)))
    (hhalf : M * q ^ (q * τ / 8) ≤ 1 / 2) :
    s075Row q n J k1 ≤ exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))) +
      exp 1 / √(τ - 1) * (1 / (1 - ρ0) + 2) := by
  set c0 := exp (q / (1 - q)) with hc0
  have hτ0 : 0 < τ := by linarith
  set c := exp 1 / √(τ - 1) with hc
  have hc0' : 0 ≤ c := by positivity
  refine s075_split hq0.le hq1.le n k1 hθ _ (s075Inner_nonneg hq0.le hq1.le n J k1)
    (by positivity) (s075Inner_le_one hq0 hq1 n J k1) fun s hs => ?_
  set κ := 3 / 4 * (q * τ) - 2 * θ ^ 2 with hκ
  rw [abs_lt] at hk1
  -- the end of a normal step is at least `κ`
  have hqx : q ^ τ * q ≤ q ^ (k1 : ℝ) := by
    rw [← Real.rpow_add_one hq0.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
  have hmx : q * τ ≤ n * q ^ k1 := by
    rw [← Real.rpow_natCast]
    calc q * τ = n * (q ^ τ * q) := by rw [← mul_assoc, hτ]; ring
      _ ≤ n * q ^ (k1 : ℝ) := mul_le_mul_of_nonneg_left hqx (Nat.cast_nonneg n)
  have hs1 := s075_good_lower (by positivity) hmx (show (0 : ℝ) < 1 / 4 by norm_num)
    (by norm_num) hs
  have hsκ : κ ≤ s := by rw [hκ]; norm_num at hs1 ⊢; linarith
  have hqs : q ^ s ≤ q ^ κ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hsκ
  have hpos : 0 < τ - 1 + κ := by
    by_contra h; push Not at h
    have : ρ0 * (τ - 1 + κ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0 h
    have : 0 ≤ q * τ := by positivity
    linarith
  have hks : 0 < (k1 : ℝ) + s := by linarith
  -- each term
  have hterm : ∀ j ∈ range J, (if 1 ≤ j then PiMat q (n - s) s (k1 + j) * s075W q k1 s j
      else 0) ≤ c * (ρ0 ^ j + (1 / 2) ^ j) := by
    intro j hj
    have hjJ : j < J := by simpa using hj
    have hkjM : ((k1 + j : ℕ) : ℝ) ≤ M := le_trans (by exact_mod_cast (by omega)) hJ
    split_ifs with h1j
    · -- the binomial factor
      have hB : PiMat q (n - s) s (k1 + j) ≤ c := by
        by_cases hm : k1 + j ≤ n - s
        · refine (piMat_le_inv_sqrt hq0 hq1 (by omega) hm).trans ?_
          have hqm : q ^ s * ((k1 + j : ℕ) : ℝ) ≤ 1 := by
            calc q ^ s * ((k1 + j : ℕ) : ℝ) ≤ q ^ κ * M := by
                  gcongr
              _ ≤ 1 := hqM
          have hsq : √(τ - 1) ≤ √((k1 + j : ℕ) : ℝ) := by
            refine Real.sqrt_le_sqrt ?_
            push_cast; have : (1 : ℝ) ≤ j := by exact_mod_cast h1j
            linarith
          have hsq0 : 0 < √(τ - 1) := Real.sqrt_pos.2 (by linarith)
          rw [hc]
          gcongr
        · rw [s075_piMat_zero (by omega)]; exact hc0'
      -- the weight
      have hW : s075W q k1 s j ≤ ρ0 ^ j + (1 / 2) ^ j := by
        by_cases hjs : (j : ℝ) ≤ q * τ / 8
        · have h1 := s075W_le_rho hq0.le hq1.le k1 s j
            (by exact_mod_cast (show (0 : ℝ) < ((k1 + s : ℕ) : ℝ) by push_cast; linarith))
          have hρle : ((k1 + j : ℕ) : ℝ) / ((k1 + s : ℕ) : ℝ) ≤ ρ0 := by
            rw [div_le_iff₀ (by push_cast; linarith)]
            push_cast
            have : ρ0 * (τ - 1 + κ) ≤ ρ0 * (k1 + s) :=
              mul_le_mul_of_nonneg_left (by linarith) hρ0
            linarith
          have h2 : (((k1 + j : ℕ) : ℝ) / ((k1 + s : ℕ) : ℝ)) ^ j ≤ ρ0 ^ j :=
            pow_le_pow_left₀ (by positivity) hρle j
          have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
          linarith
        · push Not at hjs
          have h1 := s075W_le_pow hq0.le hq1.le k1 s j
          have hqj : q ^ j ≤ q ^ (q * τ / 8) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hjs.le
          have h2 : ((k1 + j : ℕ) : ℝ) * q ^ j ≤ 1 / 2 := by
            have hM0 : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) hkjM
            calc ((k1 + j : ℕ) : ℝ) * q ^ j ≤ M * q ^ (q * τ / 8) := by
                  gcongr
              _ ≤ 1 / 2 := hhalf
          have h3 : (((k1 + j : ℕ) : ℝ) * q ^ j) ^ j ≤ (1 / 2) ^ j :=
            pow_le_pow_left₀ (by positivity) h2 j
          have : (0 : ℝ) ≤ ρ0 ^ j := by positivity
          linarith
      exact mul_le_mul hB hW (s075W_nonneg hq0.le hq1.le _ _ _) hc0'
    · positivity
  calc s075Inner q n J k1 s ≤ ∑ j ∈ range J, c * (ρ0 ^ j + (1 / 2) ^ j) := sum_le_sum hterm
    _ = c * (∑ j ∈ range J, ρ0 ^ j + ∑ j ∈ range J, (1 / 2 : ℝ) ^ j) := by
        rw [← mul_sum, sum_add_distrib]
    _ ≤ c * (1 / (1 - ρ0) + 2) := by
        gcongr
        · exact s075_geom_le hρ0 hρ1 J
        · have := s075_geom_le (x := 1 / 2) (by norm_num) (by norm_num) J
          norm_num at this ⊢; linarith

/-! ### The expected number of triples -/

/-- The probability of the requirements (i)–(iv) for given disjoint `R, Q, T` of sizes
`k₁, k₂, j`, row by row. -/
noncomputable def s075F (q : ℝ) (n k1 k2 j : ℕ) : ℝ :=
  (q ^ k2 * (1 - q ^ j)) ^ k1 * (q ^ k1 * (1 - q ^ j)) ^ k2 * (q ^ (j + k2)) ^ j *
    ((1 - q ^ k1) * (1 - q ^ k2)) ^ (n - k1 - k2 - j)

/-- The term for the sizes `k₁, k₂, j`: number of triples times probability. -/
noncomputable def s075T (q : ℝ) (n k1 k2 j : ℕ) : ℝ :=
  (n.choose k2 : ℝ) * ((n - k2).choose k1 : ℝ) * ((n - k2 - k1).choose j : ℝ) * s075F q n k1 k2 j

/-- The cluster factor of `R`. -/
noncomputable def s075A (q : ℝ) (n k1 k2 j : ℕ) : ℝ :=
  (n.choose k2 : ℝ) * (q ^ k1) ^ k2 * (1 - q ^ k1) ^ (n - k1 - k2 - j)

lemma s075_choose (N k1 j : ℕ) :
    (N.choose k1 : ℝ) * ((N - k1).choose j : ℝ) =
      (N.choose (k1 + j) : ℝ) * ((k1 + j).choose j : ℝ) := by
  by_cases h : k1 + j ≤ N
  · have := Nat.choose_mul (n := N) (k := k1 + j) (s := k1) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at this
    exact_mod_cast this.symm
  · rw [Nat.choose_eq_zero_of_lt (show N < k1 + j by omega)]
    by_cases h1 : k1 ≤ N
    · rw [Nat.choose_eq_zero_of_lt (show N - k1 < j by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show N < k1 by omega)]; simp

lemma s075_T_eq (q : ℝ) (n k1 k2 j : ℕ) :
    s075T q n k1 k2 j =
      s075A q n k1 k2 j * PiMat q (n - k2) k2 (k1 + j) * s075W q k1 k2 j := by
  unfold s075T s075A s075F s075W PiMat
  have hc := s075_choose (n - k2) k1 j
  have ha : n - k1 - k2 - j = n - k2 - (k1 + j) := by omega
  rw [ha, mul_assoc (n.choose k2 : ℝ), hc]
  simp only [mul_pow]
  ring

lemma s075A_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n k1 k2 j : ℕ) :
    0 ≤ s075A q n k1 k2 j := by
  have : q ^ k1 ≤ 1 := pow_le_one₀ hq0 hq1
  have : 0 ≤ 1 - q ^ k1 := by linarith
  unfold s075A; positivity

lemma s075A_le_big {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n k1 k2 j : ℕ) :
    s075A q n k1 k2 j ≤ ((n : ℝ) * q ^ k1) ^ k2 := by
  have h1 : q ^ k1 ≤ 1 := pow_le_one₀ hq0 hq1
  have h1' : 0 ≤ q ^ k1 := pow_nonneg hq0 k1
  have h2 : (1 - q ^ k1) ^ (n - k1 - k2 - j) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h3 : (n.choose k2 : ℝ) ≤ (n : ℝ) ^ k2 := by exact_mod_cast Nat.choose_le_pow n k2
  unfold s075A
  rw [mul_pow]
  calc (n.choose k2 : ℝ) * (q ^ k1) ^ k2 * (1 - q ^ k1) ^ (n - k1 - k2 - j)
      ≤ (n : ℝ) ^ k2 * (q ^ k1) ^ k2 * 1 := by gcongr
    _ = _ := by ring

lemma s075A_mul_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n k1 k2 j : ℕ) :
    s075A q n k1 k2 j * (1 - q ^ k1) ^ (k1 + j) ≤ PiMat q n k1 k2 := by
  have h1 : q ^ k1 ≤ 1 := pow_le_one₀ hq0 hq1
  have h0 : 0 ≤ 1 - q ^ k1 := by linarith
  have h1' : 0 ≤ q ^ k1 := pow_nonneg hq0 k1
  have h2 : (1 - q ^ k1) ^ (n - k1 - k2 - j + (k1 + j)) ≤ (1 - q ^ k1) ^ (n - k2) :=
    pow_le_pow_of_le_one h0 (by linarith) (by omega)
  unfold s075A PiMat
  rw [pow_mul]
  calc (n.choose k2 : ℝ) * (q ^ k1) ^ k2 * (1 - q ^ k1) ^ (n - k1 - k2 - j) *
        (1 - q ^ k1) ^ (k1 + j)
      = (n.choose k2 : ℝ) * (q ^ k1) ^ k2 * (1 - q ^ k1) ^ (n - k1 - k2 - j + (k1 + j)) := by
        rw [pow_add]; ring
    _ ≤ (n.choose k2 : ℝ) * (q ^ k1) ^ k2 * (1 - q ^ k1) ^ (n - k2) := by gcongr

/-- The sum over `k₂` and `j` for one `k₁`. -/
noncomputable def s075Inn (q : ℝ) (n J k1 : ℕ) : ℝ :=
  ∑ k2 ∈ range (n + 1), ∑ j ∈ range J,
    (if 1 ≤ k1 ∧ 1 ≤ k2 ∧ 1 ≤ j then s075T q n k1 k2 j else 0)

/-- The expected number of triples with `1 ≤ j < J`. -/
noncomputable def s075E (q : ℝ) (n J : ℕ) : ℝ := ∑ k1 ∈ range (n + 1), s075Inn q n J k1

lemma s075T_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n k1 k2 j : ℕ) :
    0 ≤ s075T q n k1 k2 j := by
  rw [s075_T_eq]
  exact mul_nonneg (mul_nonneg (s075A_nonneg hq0 hq1 _ _ _ _) (piMat_nonneg hq0 hq1 _ _ _))
    (s075W_nonneg hq0 hq1 _ _ _)

lemma s075Inn_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n J k1 : ℕ) :
    0 ≤ s075Inn q n J k1 :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact s075T_nonneg hq0 hq1 _ _ _ _
    · exact le_rfl

/-- **Main rows**: if `(k₁ + J) q^{k₁} ≤ 1/2`, the sum is at most `2 Row(k₁)`. -/
lemma s075Inn_le_row {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n J k1 : ℕ)
    (h : ((k1 + J : ℕ) : ℝ) * q ^ k1 ≤ 1 / 2) :
    s075Inn q n J k1 ≤ 2 * s075Row q n J k1 := by
  unfold s075Inn s075Row s075Inner
  rw [mul_sum]
  refine sum_le_sum fun k2 _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hjJ : j < J := by simpa using hj
  have hx0 : 0 ≤ q ^ k1 := pow_nonneg hq0 k1
  have hx1 : q ^ k1 ≤ 1 := pow_le_one₀ hq0 hq1
  split_ifs with h1 h2
  · obtain ⟨-, -, hj1⟩ := h1
    rw [s075_T_eq]
    -- `1 ≤ 2 (1 - q^{k₁})^{k₁ + j}` by Bernoulli
    have hb : (1 : ℝ) / 2 ≤ (1 - q ^ k1) ^ (k1 + j) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q ^ k1 by linarith) (k1 + j)
      have hm : ((k1 + j : ℕ) : ℝ) * q ^ k1 ≤ 1 / 2 :=
        le_trans (by gcongr) h
      rw [← sub_eq_add_neg] at this
      push_cast at this hm
      nlinarith
    have hA := s075A_mul_le hq0 hq1 n k1 k2 j
    have hA0 := s075A_nonneg hq0 hq1 n k1 k2 j
    have hAle : s075A q n k1 k2 j ≤ 2 * PiMat q n k1 k2 := by nlinarith
    have hB := piMat_nonneg hq0 hq1 (n - k2) k2 (k1 + j)
    have hW := s075W_nonneg hq0 hq1 k1 k2 j
    calc s075A q n k1 k2 j * PiMat q (n - k2) k2 (k1 + j) * s075W q k1 k2 j
        ≤ (2 * PiMat q n k1 k2) * PiMat q (n - k2) k2 (k1 + j) * s075W q k1 k2 j := by
          gcongr
      _ = 2 * (PiMat q n k1 k2 * (PiMat q (n - k2) k2 (k1 + j) * s075W q k1 k2 j)) := by ring
  · exact absurd h1.2.2 h2
  · have := piMat_nonneg hq0 hq1 n k1 k2
    have := piMat_nonneg hq0 hq1 (n - k2) k2 (k1 + j)
    have := s075W_nonneg hq0 hq1 k1 k2 j
    positivity
  · have := piMat_nonneg hq0 hq1 n k1 k2
    simp

/-- **Small `k₁`**: the mean `n q^{k₁}` exceeds `√n`. -/
lemma s075Inn_small {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n J k1 : ℕ)
    (hu : √(n : ℝ) < n * q ^ k1) :
    s075Inn q n J k1 ≤ (1 / (1 - q)) ^ (k1 + J) * exp (q / (1 - q)) *
      (2 * exp (-(√(n : ℝ) / 64)) + n * q ^ (√(n : ℝ) / 2)) := by
  set c0 := exp (q / (1 - q)) with hc0
  set P := (1 / (1 - q)) ^ (k1 + J) with hP
  have hp : 0 < 1 - q := by linarith
  have hP0 : 0 ≤ P := by positivity
  have hc00 : 0 ≤ c0 := (Real.exp_pos _).le
  set f : ℕ → ℝ := fun k2 => ∑ j ∈ range J, (if 1 ≤ j then PiMat q (n - k2) k2 (k1 + j) else 0)
    with hf
  have hf0 : ∀ k2, 0 ≤ f k2 := fun k2 => sum_nonneg fun j _ => by
    split_ifs
    · exact piMat_nonneg hq0.le hq1.le _ _ _
    · exact le_rfl
  -- termwise
  have hterm : s075Inn q n J k1 ≤ P * c0 * ∑ k2 ∈ range (n + 1), PiMat q n k1 k2 * f k2 := by
    unfold s075Inn
    rw [mul_sum]
    refine sum_le_sum fun k2 _ => ?_
    rw [hf, mul_sum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjJ : j < J := by simpa using hj
    have hx0 : 0 ≤ q ^ k1 := pow_nonneg hq0.le k1
    split_ifs with h1 h2
    · rw [s075_T_eq]
      have hk1 : 1 ≤ k1 := h1.1
      have hxq : q ^ k1 ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
      have hpow : (1 - q) ^ (k1 + J) ≤ (1 - q ^ k1) ^ (k1 + j) := by
        calc (1 - q) ^ (k1 + J) ≤ (1 - q) ^ (k1 + j) :=
              pow_le_pow_of_le_one hp.le (by linarith) (by omega)
          _ ≤ (1 - q ^ k1) ^ (k1 + j) := pow_le_pow_left₀ hp.le (by linarith) _
      have hA := s075A_mul_le hq0.le hq1.le n k1 k2 j
      have hA0 := s075A_nonneg hq0.le hq1.le n k1 k2 j
      have hPm : P * (1 - q) ^ (k1 + J) = 1 := by
        rw [hP, ← mul_pow, one_div, inv_mul_cancel₀ hp.ne', one_pow]
      have hAle : s075A q n k1 k2 j ≤ P * PiMat q n k1 k2 := by
        have h3 : s075A q n k1 k2 j * (1 - q) ^ (k1 + J) ≤ PiMat q n k1 k2 :=
          le_trans (mul_le_mul_of_nonneg_left hpow hA0) hA
        calc s075A q n k1 k2 j = s075A q n k1 k2 j * (P * (1 - q) ^ (k1 + J)) := by
              rw [hPm, mul_one]
          _ = P * (s075A q n k1 k2 j * (1 - q) ^ (k1 + J)) := by ring
          _ ≤ P * PiMat q n k1 k2 := mul_le_mul_of_nonneg_left h3 hP0
      have hB := piMat_nonneg hq0.le hq1.le (n - k2) k2 (k1 + j)
      have hW := s075W_le_c0 hq0 hq1 k1 k2 j
      have hW0 := s075W_nonneg hq0.le hq1.le k1 k2 j
      have hPi := piMat_nonneg hq0.le hq1.le n k1 k2
      calc s075A q n k1 k2 j * PiMat q (n - k2) k2 (k1 + j) * s075W q k1 k2 j
          ≤ (P * PiMat q n k1 k2) * PiMat q (n - k2) k2 (k1 + j) * c0 := by
            gcongr
        _ = P * c0 * (PiMat q n k1 k2 * PiMat q (n - k2) k2 (k1 + j)) := by ring
    · exact absurd h1.2.2 h2
    · have := piMat_nonneg hq0.le hq1.le n k1 k2
      have := piMat_nonneg hq0.le hq1.le (n - k2) k2 (k1 + j)
      positivity
    · simp
  refine hterm.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP0 hc00)
  -- the split with `θ = √u / 4`
  set u := (n : ℝ) * q ^ k1 with hu'
  have hsn0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hu0 : 0 < u := lt_of_le_of_lt hsn0 hu
  set θ := √u / 4 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ^ 2 = u / 16 := by rw [hθ, div_pow, Real.sq_sqrt hu0.le]; norm_num
  have hsp := s075_split hq0.le hq1.le n k1 hθ0 f hf0 (Mb := 1)
    (Mg := n * q ^ (√(n : ℝ) / 2)) (by positivity)
    (fun k2 => s075_B_le_one hq0.le hq1.le (n - k2) k2 k1 J) (fun s hs => ?_)
  · refine hsp.trans ?_
    have : exp (-(θ ^ 2 / 4)) ≤ exp (-(√(n : ℝ) / 64)) := by
      rw [hθ2]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  · have hs1 := s075_good_lower hu0.le le_rfl (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) hs
    rw [hθ2] at hs1
    have hs2 : √(n : ℝ) / 2 ≤ s := by nlinarith
    have hqs : q ^ s ≤ q ^ (√(n : ℝ) / 2) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hs2
    calc f s ≤ ((n - s : ℕ) : ℝ) * q ^ s := s075_B_le_mean hq0.le hq1.le (n - s) s k1 J
      _ ≤ n * q ^ (√(n : ℝ) / 2) := by
          gcongr
          exact_mod_cast Nat.sub_le n s

/-- **Large `k₁`**: `n² q^{k₁} ≤ 1`. -/
lemma s075_big {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n J : ℕ) (hn : 2 ≤ n) :
    ∑ k1 ∈ (range (n + 1)).filter (fun k1 => (n : ℝ) ^ 2 * q ^ k1 ≤ 1), s075Inn q n J k1 ≤
      exp (q / (1 - q)) * J * (2 / n) := by
  set c0 := exp (q / (1 - q)) with hc0
  have hc00 : 0 ≤ c0 := (Real.exp_pos _).le
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := 1 / n with hx
  have hx0 : 0 ≤ x := by positivity
  set g : ℕ → ℕ → ℕ → ℝ := fun k1 k2 j =>
    if 1 ≤ k1 ∧ 1 ≤ k2 ∧ 1 ≤ j then c0 * x ^ k2 * PiMat q (n - k2) k2 (j + k1) else 0 with hg
  have hg0 : ∀ k1 k2 j, 0 ≤ g k1 k2 j := fun k1 k2 j => by
    simp only [hg]; split_ifs
    · have := piMat_nonneg hq0.le hq1.le (n - k2) k2 (j + k1); positivity
    · exact le_rfl
  have hrow : ∀ k1 ∈ (range (n + 1)).filter (fun k1 => (n : ℝ) ^ 2 * q ^ k1 ≤ 1),
      s075Inn q n J k1 ≤ ∑ k2 ∈ range (n + 1), ∑ j ∈ range J, g k1 k2 j := by
    intro k1 hk1
    have hbig : (n : ℝ) ^ 2 * q ^ k1 ≤ 1 := (mem_filter.1 hk1).2
    have hnx : (n : ℝ) * q ^ k1 ≤ x := by
      rw [hx, le_div_iff₀ (by positivity)]; nlinarith
    unfold s075Inn
    refine sum_le_sum fun k2 _ => sum_le_sum fun j _ => ?_
    simp only [hg]
    split_ifs with h
    · rw [s075_T_eq, add_comm j k1]
      have hA := s075A_le_big hq0.le hq1.le n k1 k2 j
      have hA' : s075A q n k1 k2 j ≤ x ^ k2 :=
        hA.trans (pow_le_pow_left₀ (by positivity) hnx k2)
      have hB := piMat_nonneg hq0.le hq1.le (n - k2) k2 (k1 + j)
      have hW := s075W_le_c0 hq0 hq1 k1 k2 j
      have hA0 := s075A_nonneg hq0.le hq1.le n k1 k2 j
      have hW0 := s075W_nonneg hq0.le hq1.le k1 k2 j
      calc s075A q n k1 k2 j * PiMat q (n - k2) k2 (k1 + j) * s075W q k1 k2 j
          ≤ x ^ k2 * PiMat q (n - k2) k2 (k1 + j) * c0 := by gcongr
        _ = c0 * x ^ k2 * PiMat q (n - k2) k2 (k1 + j) := by ring
    · exact le_rfl
  refine (sum_le_sum hrow).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k1 _ _ =>
    sum_nonneg fun k2 _ => sum_nonneg fun j _ => hg0 k1 k2 j).trans ?_
  rw [sum_comm]
  -- for fixed `k₂`
  have hk2 : ∀ k2 ∈ range (n + 1), ∑ k1 ∈ range (n + 1), ∑ j ∈ range J, g k1 k2 j ≤
      (if 1 ≤ k2 then c0 * x ^ k2 * J else 0) := by
    intro k2 _
    rw [sum_comm]
    split_ifs with h2
    · have : ∀ j ∈ range J, ∑ k1 ∈ range (n + 1), g k1 k2 j ≤ c0 * x ^ k2 := by
        intro j _
        by_cases hj : 1 ≤ j
        · have e : ∑ k1 ∈ range (n + 1), g k1 k2 j = c0 * x ^ k2 *
              ∑ k1 ∈ range (n + 1), (if 1 ≤ k1 then PiMat q (n - k2) k2 (j + k1) else 0) := by
            rw [mul_sum]
            refine sum_congr rfl fun k1 _ => ?_
            simp only [hg, h2, hj, and_true]
            split_ifs <;> simp
          rw [e]
          have h1 := s075_B_le_one hq0.le hq1.le (n - k2) k2 j (n + 1)
          have : 0 ≤ c0 * x ^ k2 := by positivity
          nlinarith
        · have : ∑ k1 ∈ range (n + 1), g k1 k2 j = 0 :=
            sum_eq_zero fun k1 _ => by simp [hg, hj]
          rw [this]; positivity
      calc _ ≤ ∑ j ∈ range J, c0 * x ^ k2 := sum_le_sum this
        _ = c0 * x ^ k2 * J := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    · have : ∀ j ∈ range J, ∑ k1 ∈ range (n + 1), g k1 k2 j = 0 := fun j _ =>
        sum_eq_zero fun k1 _ => by simp [hg, h2]
      rw [sum_congr rfl this, sum_const_zero]
  refine (sum_le_sum hk2).trans ?_
  have e : ∑ k2 ∈ range (n + 1), (if 1 ≤ k2 then c0 * x ^ k2 * J else 0) =
      c0 * J * ∑ k2 ∈ Ico 1 (n + 1), x ^ k2 := by
    rw [mul_sum, ← sum_filter]
    have : (range (n + 1)).filter (fun k2 => 1 ≤ k2) = Ico 1 (n + 1) := by
      ext k; simp; omega
    rw [this]
    exact sum_congr rfl fun k _ => by ring
  rw [e]
  have hx1 : x ≤ 1 / 2 := by
    rw [hx]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn0
  have hgeo := geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) hx0 (by linarith)
  have h2x : x ^ 1 / (1 - x) ≤ 2 / n := by
    rw [pow_one, div_le_iff₀ (by linarith)]
    rw [hx]; field_simp; nlinarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  calc c0 * J * ∑ k2 ∈ Ico 1 (n + 1), x ^ k2 ≤ c0 * J * (x ^ 1 / (1 - x)) := by gcongr
    _ ≤ c0 * J * (2 / n) := by gcongr

lemma s075Row_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n J k1 : ℕ) : 0 ≤ s075Row q n J k1 :=
  sum_nonneg fun _ _ => mul_nonneg (piMat_nonneg hq0 hq1 _ _ _)
    (s075Inner_nonneg hq0 hq1 _ _ _ _)

/-- **The bound for one `n`.** -/
theorem s075E_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n J : ℕ) (hn : 2 ≤ n)
    {τ θ δ M ρ0 : ℝ} (hτ : (n : ℝ) * q ^ τ = τ) (hτ1 : 1 < τ) (hθ : 0 < θ)
    (hJM : ∀ k1 : ℕ, 1 < (n : ℝ) ^ 2 * q ^ k1 → ((k1 + J : ℕ) : ℝ) ≤ M)
    (hM2 : 2 * M ≤ √(n : ℝ))
    (hA : (1 + δ) * τ ≤ (1 - (1 - q) / 2) * (τ / q) - θ ^ 2 * (1 + 1 / (4 * ((1 - q) / 2))))
    (hσ : q * τ + θ * √τ + θ ^ 2 ≤ τ)
    (hB : M ≤ 3 * (τ * (1 + (-Real.log q) * (τ - (q * τ + θ * √τ + θ ^ 2))) -
      (q * τ + θ * √τ + θ ^ 2)) / 4 - 2 * θ ^ 2)
    (hρ0 : 0 ≤ ρ0) (hρ1 : ρ0 < 1)
    (hqM : q ^ (3 / 4 * (q * τ) - 2 * θ ^ 2) * M ≤ 1)
    (hρ : τ + 1 + q * τ / 8 ≤ ρ0 * (τ - 1 + (3 / 4 * (q * τ) - 2 * θ ^ 2)))
    (hhalf : M * q ^ (q * τ / 8) ≤ 1 / 2) :
    s075E q n J ≤ exp (q / (1 - q)) * J * (2 / n) +
      (n + 1) * ((1 / (1 - q)) ^ M * exp (q / (1 - q)) *
        (2 * exp (-(√(n : ℝ) / 64)) + n * q ^ (√(n : ℝ) / 2))) +
      2 * ((M + 1) * (exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))) +
          exp (q / (1 - q)) * (τ * q ^ (δ * τ)) +
          (exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))) +
            exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))))) +
        2 * (exp (q / (1 - q)) * (2 * exp (-(θ ^ 2 / 4))) +
          exp 1 / √(τ - 1) * (1 / (1 - ρ0) + 2))) := by
  classical
  set c0 := exp (q / (1 - q)) with hc0
  have hc00 : 0 ≤ c0 := (Real.exp_pos _).le
  have hτ0 : 0 < τ := by linarith
  set RA := c0 * (2 * exp (-(θ ^ 2 / 4))) + c0 * (τ * q ^ (δ * τ)) with hRA
  set RB := c0 * (2 * exp (-(θ ^ 2 / 4))) + c0 * (2 * exp (-(θ ^ 2 / 4))) with hRB
  set RC := c0 * (2 * exp (-(θ ^ 2 / 4))) + exp 1 / √(τ - 1) * (1 / (1 - ρ0) + 2) with hRC
  have hRA0 : 0 ≤ RA := by positivity
  have hRB0 : 0 ≤ RB := by positivity
  have hRC0 : 0 ≤ RC := by
    have : 0 < 1 - ρ0 := by linarith
    positivity
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set big : ℕ → Prop := fun k1 => (n : ℝ) ^ 2 * q ^ k1 ≤ 1 with hbig
  set small : ℕ → Prop := fun k1 => √(n : ℝ) < n * q ^ k1 with hsmall
  unfold s075E
  rw [← sum_filter_add_sum_filter_not (range (n + 1)) big,
    ← sum_filter_add_sum_filter_not ((range (n + 1)).filter fun k => ¬ big k) small]
  have hInn0 := s075Inn_nonneg hq0.le hq1.le n J
  -- the large `k₁`
  have h1 := s075_big hq0 hq1 n J hn
  -- the small `k₁`
  have h2 : ∑ k1 ∈ ((range (n + 1)).filter fun k => ¬ big k).filter small, s075Inn q n J k1 ≤
      (n + 1) * ((1 / (1 - q)) ^ M * c0 *
        (2 * exp (-(√(n : ℝ) / 64)) + n * q ^ (√(n : ℝ) / 2))) := by
    have hrow : ∀ k1 ∈ ((range (n + 1)).filter fun k => ¬ big k).filter small,
        s075Inn q n J k1 ≤ (1 / (1 - q)) ^ M * c0 *
          (2 * exp (-(√(n : ℝ) / 64)) + n * q ^ (√(n : ℝ) / 2)) := by
      intro k1 hk1
      simp only [mem_filter, hbig, hsmall, not_le] at hk1
      refine (s075Inn_small hq0 hq1 n J k1 hk1.2).trans ?_
      have hb : (1 : ℝ) ≤ 1 / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
      have : (1 / (1 - q)) ^ (k1 + J) ≤ (1 / (1 - q)) ^ M := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hb (hJM k1 hk1.1.2)
      gcongr
    refine (sum_le_sum hrow).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : ((((range (n + 1)).filter fun k => ¬ big k).filter small).card : ℝ) ≤ n + 1 := by
      have := card_le_card (((range (n + 1)).filter fun k => ¬ big k).filter_subset small |>.trans
        ((range (n + 1)).filter_subset fun k => ¬ big k))
      rw [card_range] at this
      exact_mod_cast this
    gcongr
  -- the main rows
  have h3 : ∑ k1 ∈ ((range (n + 1)).filter fun k => ¬ big k).filter (fun k => ¬ small k),
      s075Inn q n J k1 ≤ 2 * ((M + 1) * (RA + RB) + 2 * RC) := by
    set S := ((range (n + 1)).filter fun k => ¬ big k).filter (fun k => ¬ small k) with hS
    have hmem : ∀ k1 ∈ S, 1 < (n : ℝ) ^ 2 * q ^ k1 ∧ (n : ℝ) * q ^ k1 ≤ √(n : ℝ) := by
      intro k1 hk1
      simp only [hS, mem_filter, hbig, hsmall, not_le, not_lt] at hk1
      exact ⟨hk1.1.2, hk1.2⟩
    have hrow : ∀ k1 ∈ S, s075Inn q n J k1 ≤ 2 * s075Row q n J k1 := by
      intro k1 hk1
      obtain ⟨hb, hs⟩ := hmem k1 hk1
      refine s075Inn_le_row hq0.le hq1.le n J k1 ?_
      have hk := hJM k1 hb
      have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
      have hq : q ^ k1 ≤ 1 / √(n : ℝ) := by
        rw [le_div_iff₀ hsn]
        have : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt (by linarith)).symm
        nlinarith
      have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hk
      calc ((k1 + J : ℕ) : ℝ) * q ^ k1 ≤ M * (1 / √(n : ℝ)) := by
            gcongr
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hsn]; linarith
    refine (sum_le_sum hrow).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← sum_filter_add_sum_filter_not S (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1)]
    have hnear : ∀ k1 ∈ S.filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1), s075Row q n J k1 ≤ RC := by
      intro k1 hk1
      rw [mem_filter] at hk1
      exact s075_rowC hq0 hq1 hτ hτ1 hθ hk1.2 (hJM k1 (hmem k1 hk1.1).1) hρ0 hρ1 hqM hρ hhalf
    have hfar : ∀ k1 ∈ S.filter (fun k1 : ℕ => ¬ |(k1 : ℝ) - τ| < 1),
        s075Row q n J k1 ≤ RA + RB := by
      intro k1 hk1
      rw [mem_filter, not_lt] at hk1
      rcases le_abs'.1 hk1.2 with h | h
      · have := s075_rowA hq0 hq1 (J := J) hτ hτ0 hθ (show (k1 : ℝ) ≤ τ - 1 by linarith) hA
        linarith
      · have := s075_rowB hq0 hq1 hτ hτ0 hθ (show τ + 1 ≤ (k1 : ℝ) by linarith)
          (hJM k1 (hmem k1 hk1.1).1) hσ hB
        linarith
    have hc1 : ((S.filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1)).card : ℝ) ≤ 2 := by
      have hsub : S.filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1) ⊆
          (Icc 1 (n + 1)).filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1) ∪ {0} := by
        intro k hk
        by_cases h0 : k = 0
        · simp [h0]
        · simp only [mem_filter, hS, mem_range] at hk
          simp only [mem_union, mem_filter, mem_Icc]
          left; exact ⟨⟨by omega, by omega⟩, hk.2⟩
      have h0 : (0 : ℕ) ∉ S.filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1) := by
        intro h
        rw [mem_filter] at h
        have := h.2; push_cast at this
        rw [abs_lt] at this; linarith
      have hsub' : S.filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1) ⊆
          (Icc 1 (n + 1)).filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1) := by
        intro k hk
        have := hsub hk
        rw [mem_union, mem_singleton] at this
        rcases this with h | h
        · exact h
        · exact absurd (h ▸ hk) h0
      exact_mod_cast (card_le_card hsub').trans (card_near_le_two (n + 1) hτ0.le)
    have hc2 : ((S.filter (fun k1 : ℕ => ¬ |(k1 : ℝ) - τ| < 1)).card : ℝ) ≤ M + 1 := by
      have hsub : S.filter (fun k1 : ℕ => ¬ |(k1 : ℝ) - τ| < 1) ⊆ range (⌊M⌋₊ + 1) := by
        intro k hk
        rw [mem_filter] at hk
        have := hJM k (hmem k hk.1).1
        have hkM : (k : ℝ) ≤ M := le_trans (by exact_mod_cast Nat.le_add_right k J) this
        rw [mem_range]
        have := Nat.le_floor hkM
        omega
      have hM0 : 0 ≤ M := by
        have := hJM 0 (by simp; nlinarith)
        exact le_trans (Nat.cast_nonneg _) this
      calc ((S.filter (fun k1 : ℕ => ¬ |(k1 : ℝ) - τ| < 1)).card : ℝ)
          ≤ ((range (⌊M⌋₊ + 1)).card : ℝ) := by exact_mod_cast card_le_card hsub
        _ = ⌊M⌋₊ + 1 := by simp
        _ ≤ M + 1 := by linarith [Nat.floor_le hM0]
    calc ∑ k1 ∈ S.filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1), s075Row q n J k1 +
          ∑ k1 ∈ S.filter (fun k1 : ℕ => ¬ |(k1 : ℝ) - τ| < 1), s075Row q n J k1
        ≤ ∑ k1 ∈ S.filter (fun k1 : ℕ => |(k1 : ℝ) - τ| < 1), RC +
          ∑ k1 ∈ S.filter (fun k1 : ℕ => ¬ |(k1 : ℝ) - τ| < 1), (RA + RB) :=
          add_le_add (sum_le_sum hnear) (sum_le_sum hfar)
      _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ 2 * RC + (M + 1) * (RA + RB) := by gcongr
      _ = (M + 1) * (RA + RB) + 2 * RC := by ring
  calc _ ≤ c0 * J * (2 / n) + ((n + 1) * ((1 / (1 - q)) ^ M * c0 *
        (2 * exp (-(√(n : ℝ) / 64)) + n * q ^ (√(n : ℝ) / 2))) +
        2 * ((M + 1) * (RA + RB) + 2 * RC)) := add_le_add h1 (add_le_add h2 h3)
    _ = _ := by rw [hRA, hRB, hRC]; ring

/-! ### The conditions for large `τ` -/

lemma s075_lin_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ τ : ℝ in atTop, b * τ * exp (-(a * τ)) ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)
  have h2 := (tendsto_order.1 h).2 (a / b) (by positivity)
  filter_upwards [h2] with τ hτ
  simp only [Function.comp, id, pow_one] at hτ
  rw [lt_div_iff₀ hb] at hτ
  nlinarith

lemma s075_eA (q τ : ℝ) (hq : q ≠ 0) :
    (1 - (1 - q) / 2) * (τ / q) = (1 + (1 - q) / (4 * q)) * τ + (1 - q) / (4 * q) * τ := by
  field_simp; ring

lemma s075_eρ (q τ : ℝ) (hq : 0 < q) :
    (1 + q / 4) / (1 + 5 * q / 8) * (τ - 1 + 3 / 4 * (q * τ) - q * τ / 8) =
      (1 + q / 4) * τ - (1 + q / 4) / (1 + 5 * q / 8) := by
  have : (1 + 5 * q / 8) ≠ 0 := by positivity
  field_simp; ring

lemma s075_cA {q τ T c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hT : T ≤ 8 * c * τ) (hτ : 0 ≤ τ)
    (hcK : 8 * c * (1 + 1 / (4 * ((1 - q) / 2))) ≤ (1 - q) / (4 * q)) :
    (1 + (1 - q) / (4 * q)) * τ ≤
      (1 - (1 - q) / 2) * (τ / q) - T * (1 + 1 / (4 * ((1 - q) / 2))) := by
  rw [s075_eA q τ hq0.ne']
  have hK : 0 ≤ 1 + 1 / (4 * ((1 - q) / 2)) := by
    have : 0 < 1 - q := by linarith
    positivity
  have h1 := mul_le_mul_of_nonneg_right hT hK
  have h2 := mul_le_mul_of_nonneg_right hcK hτ
  have e : 8 * c * τ * (1 + 1 / (4 * ((1 - q) / 2))) =
      8 * c * (1 + 1 / (4 * ((1 - q) / 2))) * τ := by ring
  linarith

lemma s075_cσ {q τ S T : ℝ} (_hq1 : q < 1) (hτ : 0 ≤ τ) (hS : S ≤ 3 * (1 - q) / 16 * τ)
    (hT : T ≤ (1 - q) / 128 * τ) : q * τ + S + T ≤ q * τ + (1 - q) / 2 * τ := by
  have e1 : (1 - q) / 2 * τ =
      3 * (1 - q) / 16 * τ + (1 - q) / 128 * τ + 39 * ((1 - q) * τ) / 128 := by ring
  have : 0 ≤ (1 - q) * τ := mul_nonneg (by linarith) hτ
  linarith

lemma s075_cB {q τ σ T β CM Mv : ℝ} (_hq1 : q < 1) (hβ : 0 < β) (hτ : 0 ≤ τ) (hCM : 0 ≤ CM)
    (hσ : σ ≤ q * τ + (1 - q) / 2 * τ) (hqτ : q * τ ≤ τ) (hM : Mv ≤ CM * τ)
    (hT : 2 * T ≤ 16 * τ) (hτβ : 8 * CM + 64 ≤ τ * (β * (1 - q))) :
    Mv ≤ 3 * (τ * (1 + β * (τ - σ)) - σ) / 4 - 2 * T := by
  have hgap : (1 - q) / 2 * τ ≤ τ - σ := by
    have : (1 - q) / 2 * τ = τ / 2 - q * τ / 2 := by ring
    linarith
  have hτσ : σ ≤ τ := by
    have : (1 - q) / 2 * τ = τ / 2 - q * τ / 2 := by ring
    linarith
  have hX : β * τ * ((1 - q) / 2 * τ) ≤ β * τ * (τ - σ) :=
    mul_le_mul_of_nonneg_left hgap (mul_nonneg hβ.le hτ)
  have e1 : τ * (1 + β * (τ - σ)) = τ + β * τ * (τ - σ) := by ring
  have e2 : β * τ * ((1 - q) / 2 * τ) = 1 / 2 * (τ * (τ * (β * (1 - q)))) := by ring
  have h3 : τ * (8 * CM + 64) ≤ τ * (τ * (β * (1 - q))) := mul_le_mul_of_nonneg_left hτβ hτ
  have e3 : τ * (8 * CM + 64) = 8 * (CM * τ) + 64 * τ := by ring
  have : 0 ≤ CM * τ := mul_nonneg hCM hτ
  rw [e1]
  linarith

lemma s075_cρ {q τ T : ℝ} (hq0 : 0 < q) (hT : 2 * T ≤ q * τ / 8)
    (hqτ : 16 ≤ q * τ) :
    τ + 1 + q * τ / 8 ≤ (1 + q / 4) / (1 + 5 * q / 8) * (τ - 1 + (3 / 4 * (q * τ) - 2 * T)) := by
  have hρ0 : 0 < 1 + 5 * q / 8 := by positivity
  have e := s075_eρ q τ hq0
  have hle1 : (1 + q / 4) / (1 + 5 * q / 8) ≤ 1 := by rw [div_le_one hρ0]; linarith
  have hr0 : 0 ≤ (1 + q / 4) / (1 + 5 * q / 8) := by positivity
  have hmono : (1 + q / 4) / (1 + 5 * q / 8) * (τ - 1 + 3 / 4 * (q * τ) - q * τ / 8) ≤
      (1 + q / 4) / (1 + 5 * q / 8) * (τ - 1 + (3 / 4 * (q * τ) - 2 * T)) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0
  have e2 : (1 + q / 4) * τ = τ + q * τ / 4 := by ring
  linarith

lemma s075_cqM {q τ T β Mv CM : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : β = -Real.log q)
    (hT : 2 * T ≤ q * τ / 4) (hM : Mv ≤ CM * τ) (hM0 : 0 ≤ Mv)
    (hexp : CM * τ * exp (-(β * q / 2 * τ)) ≤ 1) :
    q ^ (3 / 4 * (q * τ) - 2 * T) * Mv ≤ 1 := by
  have hexpo : q * τ / 2 ≤ 3 / 4 * (q * τ) - 2 * T := by linarith
  have hqe : q ^ (3 / 4 * (q * τ) - 2 * T) ≤ exp (-(β * q / 2 * τ)) := by
    calc q ^ (3 / 4 * (q * τ) - 2 * T) ≤ q ^ (q * τ / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexpo
      _ = exp (-(β * q / 2 * τ)) := by rw [Real.rpow_def_of_pos hq0, hβ]; ring_nf
  have h0 : 0 ≤ q ^ (3 / 4 * (q * τ) - 2 * T) := (Real.rpow_pos_of_pos hq0 _).le
  calc q ^ (3 / 4 * (q * τ) - 2 * T) * Mv ≤ exp (-(β * q / 2 * τ)) * (CM * τ) :=
        mul_le_mul hqe hM hM0 (Real.exp_pos _).le
    _ = CM * τ * exp (-(β * q / 2 * τ)) := by ring
    _ ≤ 1 := hexp

lemma s075_chalf {q τ β Mv CM : ℝ} (hq0 : 0 < q) (hβ : β = -Real.log q)
    (hM : Mv ≤ CM * τ) (hexp : 2 * CM * τ * exp (-(β * q / 8 * τ)) ≤ 1) :
    Mv * q ^ (q * τ / 8) ≤ 1 / 2 := by
  have hqe : q ^ (q * τ / 8) = exp (-(β * q / 8 * τ)) := by
    rw [Real.rpow_def_of_pos hq0, hβ]; ring_nf
  rw [hqe]
  have := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-(β * q / 8 * τ))).le
  linarith

/-- The conditions of `s075E_le` hold for large `τ` (with `θ² = 8 log τ`,
`δ = (1-q)/(4q)`, `M = 4τ + 4 log τ/β + 1`, `ρ₀ = (1 + q/4)/(1 + 5q/8)`). -/
lemma s075_conds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᶠ τ : ℝ in atTop, 1 < τ ∧
      (1 + (1 - q) / (4 * q)) * τ ≤ (1 - (1 - q) / 2) * (τ / q) -
        √(8 * Real.log τ) ^ 2 * (1 + 1 / (4 * ((1 - q) / 2))) ∧
      q * τ + √(8 * Real.log τ) * √τ + √(8 * Real.log τ) ^ 2 ≤ τ ∧
      4 * τ + 4 * Real.log τ / (-Real.log q) + 1 ≤
        3 * (τ * (1 + (-Real.log q) * (τ - (q * τ + √(8 * Real.log τ) * √τ +
          √(8 * Real.log τ) ^ 2))) - (q * τ + √(8 * Real.log τ) * √τ +
          √(8 * Real.log τ) ^ 2)) / 4 - 2 * √(8 * Real.log τ) ^ 2 ∧
      q ^ (3 / 4 * (q * τ) - 2 * √(8 * Real.log τ) ^ 2) *
        (4 * τ + 4 * Real.log τ / (-Real.log q) + 1) ≤ 1 ∧
      τ + 1 + q * τ / 8 ≤ (1 + q / 4) / (1 + 5 * q / 8) *
        (τ - 1 + (3 / 4 * (q * τ) - 2 * √(8 * Real.log τ) ^ 2)) ∧
      (4 * τ + 4 * Real.log τ / (-Real.log q) + 1) * q ^ (q * τ / 8) ≤ 1 / 2 ∧
      4 * τ + 4 * Real.log τ / (-Real.log q) + 1 ≤ (5 + 4 / (-Real.log q)) * τ := by
  have hβ0 : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨c, hc0, hcq, hc1q, hcK⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ q / 1024 ∧ c ≤ (1 - q) ^ 2 / 1024 ∧
      8 * c * (1 + 1 / (4 * ((1 - q) / 2))) ≤ (1 - q) / (4 * q) := by
    set K1 := 1 + 1 / (4 * ((1 - q) / 2)) with hK1
    have hK10 : 1 ≤ K1 := by
      have : 0 ≤ 1 / (4 * ((1 - q) / 2)) := by positivity
      linarith
    refine ⟨q * (1 - q) ^ 2 / (1024 * K1), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 - q) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : q ≤ K1 := by linarith
      nlinarith [sq_nonneg (1 - q)]
    · have e : 8 * (q * (1 - q) ^ 2 / (1024 * K1)) * K1 = q * (1 - q) ^ 2 / 128 := by
        field_simp; ring
      rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (1 - q) ^ 2 ≤ 1 - q := by nlinarith
      nlinarith
  have hlog := Real.isLittleO_log_id_atTop.bound hc0
  obtain ⟨CM, hCMdef⟩ : ∃ CM, CM = 5 + 4 / (-Real.log q) := ⟨_, rfl⟩
  have hCM0 : 0 < CM := by rw [hCMdef]; positivity
  filter_upwards [hlog, eventually_ge_atTop (max (max 2 (16 / q))
      ((8 * CM + 64) / (-Real.log q * (1 - q)))),
    s075_lin_exp (show 0 < -Real.log q * q / 2 by positivity) hCM0,
    s075_lin_exp (show 0 < -Real.log q * q / 8 by positivity) (show 0 < 2 * CM by positivity)]
    with τ hl hτ hexp1 hexp2
  rw [max_le_iff, max_le_iff] at hτ
  obtain ⟨⟨hτ2, hτq⟩, hτβ⟩ := hτ
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hℓ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hℓc : Real.log τ ≤ c * τ := by
    simp only [Real.norm_eq_abs, id] at hl
    rwa [abs_of_nonneg hℓ0, abs_of_pos hτ0] at hl
  have hℓτ : Real.log τ ≤ τ := by linarith [Real.log_le_sub_one_of_pos hτ0]
  have hθ2 : √(8 * Real.log τ) ^ 2 = 8 * Real.log τ := Real.sq_sqrt (by positivity)
  have hT8 : √(8 * Real.log τ) ^ 2 ≤ 8 * c * τ := by rw [hθ2]; linarith
  have hθs := sqrt_mul_le_eps (θ := √(8 * Real.log τ)) hτ0.le (show 0 < (1 - q) / 8 by linarith)
  have hθs2 : √(8 * Real.log τ) ^ 2 / (4 * ((1 - q) / 8)) ≤ (1 - q) / 16 * τ := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 * c * τ ≤ (1 - q) / 16 * τ * (4 * ((1 - q) / 8)) := by
      have e : (1 - q) / 16 * τ * (4 * ((1 - q) / 8)) = (1 - q) ^ 2 / 32 * τ := by ring
      rw [e]
      have : 8 * c ≤ (1 - q) ^ 2 / 32 := by linarith
      exact mul_le_mul_of_nonneg_right this hτ0.le
    linarith
  have hS : √(8 * Real.log τ) * √τ ≤ 3 * (1 - q) / 16 * τ := by
    have e : 3 * (1 - q) / 16 * τ = (1 - q) / 8 * τ + (1 - q) / 16 * τ := by ring
    linarith
  have hT128 : √(8 * Real.log τ) ^ 2 ≤ (1 - q) / 128 * τ := by
    have : 8 * c ≤ (1 - q) / 128 := by
      have : (1 - q) ^ 2 ≤ 1 - q := by nlinarith
      linarith
    have := mul_le_mul_of_nonneg_right this hτ0.le
    linarith
  have hσ := s075_cσ hq1 hτ0.le hS hT128
  have hqτ : q * τ ≤ τ := mul_le_of_le_one_left hτ0.le hq1.le
  have hM : 4 * τ + 4 * Real.log τ / (-Real.log q) + 1 ≤ CM * τ := by
    have h1 : Real.log τ / (-Real.log q) ≤ τ / (-Real.log q) :=
      div_le_div_of_nonneg_right hℓτ hβ0.le
    have e : CM * τ = 4 * τ + 4 * (τ / (-Real.log q)) + τ := by rw [hCMdef]; ring
    have e2 : 4 * Real.log τ / (-Real.log q) = 4 * (Real.log τ / (-Real.log q)) := by ring
    linarith
  have hM0 : 0 ≤ 4 * τ + 4 * Real.log τ / (-Real.log q) + 1 := by positivity
  have hcτ : c * τ ≤ q / 1024 * τ := mul_le_mul_of_nonneg_right hcq hτ0.le
  have h2T : 2 * √(8 * Real.log τ) ^ 2 ≤ q * τ / 8 := by
    have e : 8 * c * τ = 8 * (c * τ) := by ring
    linarith
  refine ⟨by linarith, s075_cA hq0 hq1 hT8 hτ0.le hcK, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · refine s075_cB hq1 hβ0 hτ0.le hCM0.le hσ hqτ hM ?_ ?_
    · have : c * τ ≤ τ := by
        have : q / 1024 * τ ≤ τ := by
          have : q / 1024 ≤ 1 := by linarith
          exact mul_le_of_le_one_left hτ0.le this
        linarith
      have e : 8 * c * τ = 8 * (c * τ) := by ring
      linarith
    · rw [div_le_iff₀ (by positivity)] at hτβ; linarith
  · exact s075_cqM hq0 hq1 rfl (by linarith) hM hM0 hexp1
  · exact s075_cρ hq0 h2T (by rw [div_le_iff₀ hq0] at hτq; linarith)
  · exact s075_chalf hq0 rfl hM hexp2
  · rw [hCMdef] at hM; exact hM

/-! ### The limit -/

/-- The part at the fixed point, as a function of `τ`. -/
lemma s075_G_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (C c0 K δ : ℝ) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hc0 : 0 ≤ c0) (hK : 0 ≤ K) :
    Tendsto (fun τ : ℝ => 2 * ((C * τ + 1) * (c0 * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4))) +
      c0 * (τ * q ^ (δ * τ)) + (c0 * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4))) +
        c0 * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4))))) +
      2 * (c0 * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4))) + exp 1 / √(τ - 1) * K)))
      atTop (𝓝 0) := by
  set a := -Real.log q * δ with ha
  have ha0 : 0 < a := by rw [ha]; have := Real.log_neg hq0 hq1; nlinarith
  -- the bound
  set H : ℝ → ℝ := fun τ => (12 * c0 * (C + 1) + 8 * c0) * τ⁻¹ +
    2 * c0 * (C + 1) * (τ ^ (2 : ℝ) * exp (-a * τ)) + 4 * exp 1 * K * (√(τ - 1))⁻¹ with hH
  have hHt : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => τ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha0
    have h3 : Tendsto (fun τ : ℝ => (√(τ - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    have := ((h1.const_mul (12 * c0 * (C + 1) + 8 * c0)).add
      (h2.const_mul (2 * c0 * (C + 1)))).add (h3.const_mul (4 * exp 1 * K))
    simpa [hH] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHt ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with τ hτ
    have : 0 ≤ q ^ (δ * τ) := (Real.rpow_pos_of_pos hq0 _).le
    have : 0 ≤ C * τ + 1 := by nlinarith
    positivity
  · filter_upwards [eventually_ge_atTop 2] with τ hτ
    have hτ0 : 0 < τ := by linarith
    have he : exp (-(√(8 * Real.log τ) ^ 2 / 4)) = τ⁻¹ * τ⁻¹ := by
      rw [Real.sq_sqrt (by have := Real.log_nonneg (show (1 : ℝ) ≤ τ by linarith); positivity)]
      rw [show -(8 * Real.log τ / 4) = -(Real.log τ + Real.log τ) by ring, Real.exp_neg,
        Real.exp_add, Real.exp_log hτ0, mul_inv]
    have hq : q ^ (δ * τ) = exp (-a * τ) := by
      rw [Real.rpow_def_of_pos hq0, ha]; ring_nf
    have hr2 : τ ^ (2 : ℝ) = τ * τ := by rw [Real.rpow_two, sq]
    rw [he, hq]
    simp only [hH, hr2]
    have hi : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hi0 : 0 ≤ τ⁻¹ := by positivity
    have hττ : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
    have hE : 0 ≤ exp (-a * τ) := (Real.exp_pos _).le
    have hs : 0 ≤ (√(τ - 1))⁻¹ := by positivity
    -- `(Cτ+1)(6 c0/τ²) ≤ 6 c0 (C+1)/τ` and `(Cτ+1) c0 τ e ≤ c0 (C+1) τ² e`
    have k1 : (C * τ + 1) * (τ⁻¹ * τ⁻¹) ≤ (C + 1) * τ⁻¹ := by
      have : (C * τ + 1) * (τ⁻¹ * τ⁻¹) = C * τ⁻¹ + τ⁻¹ * τ⁻¹ := by
        rw [show (C * τ + 1) * (τ⁻¹ * τ⁻¹) = C * (τ * τ⁻¹) * τ⁻¹ + τ⁻¹ * τ⁻¹ by ring, hττ]; ring
      rw [this]; nlinarith
    have k2 : (C * τ + 1) * τ ≤ (C + 1) * (τ * τ) := by nlinarith
    have k3 : τ⁻¹ * τ⁻¹ ≤ τ⁻¹ := by nlinarith
    have k4 : c0 * ((C * τ + 1) * τ * exp (-a * τ)) ≤ c0 * ((C + 1) * (τ * τ) * exp (-a * τ)) := by
      gcongr
    have k5 : c0 * ((C * τ + 1) * (τ⁻¹ * τ⁻¹)) ≤ c0 * ((C + 1) * τ⁻¹) := by gcongr
    have k6 : c0 * (τ⁻¹ * τ⁻¹) ≤ c0 * τ⁻¹ := by gcongr
    have hx : 0 ≤ exp 1 * K * (√(τ - 1))⁻¹ := by positivity
    have hl : 2 * ((C * τ + 1) * (c0 * (2 * (τ⁻¹ * τ⁻¹)) + c0 * (τ * exp (-a * τ)) +
        (c0 * (2 * (τ⁻¹ * τ⁻¹)) + c0 * (2 * (τ⁻¹ * τ⁻¹)))) +
        2 * (c0 * (2 * (τ⁻¹ * τ⁻¹)) + exp 1 / √(τ - 1) * K)) =
        12 * (c0 * ((C * τ + 1) * (τ⁻¹ * τ⁻¹))) + 2 * (c0 * ((C * τ + 1) * τ * exp (-a * τ))) +
        8 * (c0 * (τ⁻¹ * τ⁻¹)) + 4 * (exp 1 * K * (√(τ - 1))⁻¹) := by ring
    have hr : (12 * c0 * (C + 1) + 8 * c0) * τ⁻¹ + 2 * c0 * (C + 1) * (τ * τ * exp (-a * τ)) +
        4 * exp 1 * K * (√(τ - 1))⁻¹ =
        12 * (c0 * ((C + 1) * τ⁻¹)) + 8 * (c0 * τ⁻¹) +
        2 * (c0 * ((C + 1) * (τ * τ) * exp (-a * τ))) + 4 * (exp 1 * K * (√(τ - 1))⁻¹) := by ring
    rw [hl, hr]
    have : 0 ≤ c0 * τ⁻¹ := by positivity
    linarith

/-- `L = log n / log(1/q)`. -/
noncomputable def s075L (q : ℝ) (n : ℕ) : ℝ := Real.log n / (-Real.log q)

/-- The cut for the exceptional set: `J = ⌈2L⌉`. -/
noncomputable def s075J (q : ℝ) (n : ℕ) : ℕ := ⌈2 * s075L q n⌉₊

lemma s075L_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 ≤ s075L q n := by
  have : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  unfold s075L
  exact div_nonneg (Real.log_natCast_nonneg n) this.le

lemma s075J_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (s075J q n : ℝ) < 2 * s075L q n + 1 :=
  Nat.ceil_lt_add_one (by have := s075L_nonneg hq0 hq1 n; linarith)

lemma s075_JM {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k1 : ℕ)
    (h : 1 < (n : ℝ) ^ 2 * q ^ k1) : ((k1 + s075J q n : ℕ) : ℝ) ≤ 4 * s075L q n + 1 := by
  have hβ : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; norm_num at h
    · exact_mod_cast h0
  have hlog : 0 < Real.log ((n : ℝ) ^ 2 * q ^ k1) := Real.log_pos h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hk : (k1 : ℝ) < 2 * s075L q n := by
    unfold s075L
    rw [mul_div_assoc', lt_div_iff₀ hβ]
    push_cast at hlog
    linarith
  have := s075J_le hq0 hq1 n
  push_cast
  linarith

lemma s075_M_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : (n : ℝ) * q ^ τ = τ) :
    4 * s075L q n + 1 = 4 * τ + 4 * Real.log τ / (-Real.log q) + 1 := by
  have hβ : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hn : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
    rw [this, zero_mul] at hτ; linarith
  have hl : Real.log τ = Real.log n + τ * Real.log q := by
    have := congrArg Real.log hτ
    rw [Real.log_mul hn.ne' (Real.rpow_pos_of_pos hq0 τ).ne', Real.log_rpow hq0] at this
    linarith
  have hlq : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  unfold s075L
  rw [hl]
  field_simp
  ring

lemma s075_T1_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c0 : ℝ) (hc0 : 0 ≤ c0) :
    Tendsto (fun n : ℕ => c0 * (s075J q n : ℝ) * (2 / n)) atTop (𝓝 0) := by
  have hβ : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  set H : ℕ → ℝ := fun n => c0 * (8 / (-Real.log q) * (√(n : ℝ))⁻¹ + 2 * (n : ℝ)⁻¹) with hH
  have hHt : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := ((h1.const_mul (8 / (-Real.log q))).add (h2.const_mul 2)).const_mul c0
    simpa [hH] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHt
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by linarith)
  have hlog : Real.log n ≤ 2 * √(n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hs0
    have e : Real.log n = 2 * Real.log √(n : ℝ) := by
      rw [Real.log_sqrt (by linarith)]; ring
    linarith
  have hJ := s075J_le hq0 hq1 n
  have hJ' : (s075J q n : ℝ) ≤ 4 / (-Real.log q) * √(n : ℝ) + 1 := by
    have : 2 * s075L q n ≤ 4 / (-Real.log q) * √(n : ℝ) := by
      unfold s075L
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ]
      linarith
    linarith
  simp only [hH]
  have e1 : (4 / (-Real.log q) * √(n : ℝ) + 1) * (2 / n) =
      8 / (-Real.log q) * (√(n : ℝ))⁻¹ + 2 * (n : ℝ)⁻¹ := by
    have hsinv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      have : (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by rw [← mul_inv, hss]
      rw [this, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
    calc (4 / (-Real.log q) * √(n : ℝ) + 1) * (2 / n) =
        8 / (-Real.log q) * (√(n : ℝ) * (n : ℝ)⁻¹) + 2 * (n : ℝ)⁻¹ := by ring
      _ = _ := by rw [hsinv]
  calc c0 * (s075J q n : ℝ) * (2 / n) ≤ c0 * (4 / (-Real.log q) * √(n : ℝ) + 1) * (2 / n) := by
        gcongr
    _ = _ := by rw [mul_assoc, e1]

lemma s075_T2_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c0 : ℝ) (hc0 : 0 ≤ c0) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((1 / (1 - q)) ^ (4 * s075L q n + 1) * c0 *
      (2 * exp (-(√(n : ℝ) / 64)) + n * q ^ (√(n : ℝ) / 2)))) atTop (𝓝 0) := by
  set β := -Real.log q with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith [Real.log_neg hq0 hq1]
  have h1q : 0 < 1 - q := by linarith
  set lam := Real.log (1 / (1 - q)) with hlam
  set s := 8 * lam / β with hs
  set g : ℝ → ℝ := fun x => 2 * exp lam * c0 * (2 * (x ^ (s + 2) * exp (-(1 / 64) * x)) +
    x ^ (s + 4) * exp (-(β / 2) * x)) with hg
  have hgt : Tendsto g atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + 2) (1 / 64) (by norm_num)
    have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + 4) (β / 2) (by positivity)
    have := ((h1.const_mul 2).add h2).const_mul (2 * exp lam * c0)
    simpa [hg] using this
  have hgn := hgt.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgn
    (Eventually.of_forall fun n => by
      have : 0 ≤ q ^ (√(n : ℝ) / 2) := (Real.rpow_pos_of_pos hq0 _).le
      have : 0 ≤ (1 / (1 - q)) ^ (4 * s075L q n + 1) := (Real.rpow_pos_of_pos (by positivity) _).le
      positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x := √(n : ℝ) with hx
  have hx0 : 0 < x := Real.sqrt_pos.2 (by linarith)
  have hxx : x * x = n := Real.mul_self_sqrt (by linarith)
  simp only [Function.comp, hg]
  -- the three rewrites
  have hP : (1 / (1 - q)) ^ (4 * s075L q n + 1) = exp lam * x ^ s := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hx0, ← Real.exp_add]
    congr 1
    have hl : Real.log n = 2 * Real.log x := by
      rw [hx, Real.log_sqrt (by linarith)]; ring
    unfold s075L
    rw [hl, hs, ← hβ, ← hlam]
    field_simp
    ring
  have hQ : q ^ (x / 2) = exp (-(β / 2) * x) := by
    rw [Real.rpow_def_of_pos hq0, hβ]; ring_nf
  have hX2 : x ^ (s + 2) = x ^ s * (x * x) := by
    rw [Real.rpow_add hx0, Real.rpow_two, sq]
  have hX4 : x ^ (s + 4) = x ^ s * (x * x * (x * x)) := by
    rw [Real.rpow_add hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [hP, hQ, hX2, hX4, ← hxx, Real.sqrt_mul_self hx0.le]
  have hxs : 0 ≤ x ^ s := (Real.rpow_pos_of_pos hx0 _).le
  have hE1 : 0 ≤ exp (-(x / 64)) := (Real.exp_pos _).le
  have hE2 : 0 ≤ exp (-(β / 2) * x) := (Real.exp_pos _).le
  have hn1 : x * x + 1 ≤ 2 * (x * x) := by nlinarith
  have e : exp (-(1 / 64) * x) = exp (-(x / 64)) := by ring_nf
  rw [e]
  have hA : 0 ≤ exp lam * x ^ s * c0 * (2 * exp (-(x / 64)) + x * x * exp (-(β / 2) * x)) := by
    positivity
  calc (x * x + 1) * (exp lam * x ^ s * c0 * (2 * exp (-(x / 64)) + x * x * exp (-(β / 2) * x)))
      ≤ (2 * (x * x)) * (exp lam * x ^ s * c0 *
          (2 * exp (-(x / 64)) + x * x * exp (-(β / 2) * x))) := by gcongr
    _ = _ := by ring

lemma s075_M2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᶠ n : ℕ in atTop, 2 * (4 * s075L q n + 1) ≤ √(n : ℝ) := by
  have hβ : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have h := tendsto_natCast_atTop_atTop.eventually
    (log_le_mul_sqrt (show 0 < -Real.log q / 16 by positivity))
  filter_upwards [h, eventually_ge_atTop 16] with n hn hn16
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hs : 4 ≤ √(n : ℝ) := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h16
  have : s075L q n ≤ √(n : ℝ) / 16 := by
    unfold s075L
    rw [div_le_iff₀ hβ]
    have e : √(n : ℝ) / 16 * -Real.log q = -Real.log q / 16 * √(n : ℝ) := by ring
    linarith
  linarith

/-- **The expected number tends to `0`.** -/
theorem s075E_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => s075E q n (s075J q n)) atTop (𝓝 0) := by
  have hβ : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  choose τf hτf0 hτf using exists_fixed hq0 hq1
  have hτt : Tendsto τf atTop atTop := by
    refine tendsto_atTop.2 fun T => ?_
    filter_upwards [eventually_gt_atTop ⌈T / q ^ T⌉₊] with n hn
    exact fixed_ge hq0 hq1 (hτf0 n) (hτf n) (lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast hn))
  set c0 := exp (q / (1 - q)) with hc0
  have hc00 : 0 ≤ c0 := (Real.exp_pos _).le
  set ρ0 := (1 + q / 4) / (1 + 5 * q / 8) with hρ0
  have hρ00 : 0 ≤ ρ0 := by positivity
  have hρ01 : ρ0 < 1 := by rw [hρ0, div_lt_one (by positivity)]; linarith
  set δ := (1 - q) / (4 * q) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; have : 0 < 1 - q := by linarith
                         positivity
  set CM := 5 + 4 / (-Real.log q) with hCM
  have hCM0 : 0 ≤ CM := by positivity
  have hG := (s075_G_tendsto hq0 hq1 CM c0 (1 / (1 - ρ0) + 2) δ hδ0 hCM0 hc00
    (by have : 0 < 1 - ρ0 := by linarith
        positivity)).comp hτt
  have hsum := ((s075_T1_tendsto hq0 hq1 c0 hc00).add (s075_T2_tendsto hq0 hq1 c0 hc00)).add hG
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards with n
    exact sum_nonneg fun k1 _ => s075Inn_nonneg hq0.le hq1.le n _ k1
  filter_upwards [hτt.eventually (s075_conds hq0 hq1), eventually_ge_atTop 2, s075_M2 hq0 hq1]
    with n hc hn hM2
  obtain ⟨hτ1, hA, hσ, hB, hqM, hρ, hhalf, hMC⟩ := hc
  set τ := τf n with hτdef
  have hMeq := s075_M_eq hq0 hq1 (by linarith : 0 < τ) (hτf n)
  rw [← hMeq] at hB hqM hhalf hMC
  have hE := s075E_le hq0 hq1 n (s075J q n) hn (τ := τ) (θ := √(8 * Real.log τ)) (δ := δ)
    (M := 4 * s075L q n + 1) (ρ0 := ρ0) (hτf n) hτ1
    (Real.sqrt_pos.2 (by have := Real.log_pos hτ1; positivity))
    (fun k1 hk1 => s075_JM hq0 hq1 n k1 hk1) hM2 hA hσ hB hρ00 hρ01 hqM hρ hhalf
  refine hE.trans ?_
  simp only [Function.comp]
  have hP : 0 ≤ c0 * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4))) +
      c0 * (τ * q ^ (δ * τ)) + (c0 * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4))) +
        c0 * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4)))) := by
    have : 0 ≤ q ^ (δ * τ) := (Real.rpow_pos_of_pos hq0 _).le
    have : 0 ≤ τ := by linarith
    positivity
  have hM1 : 4 * s075L q n + 1 + 1 ≤ CM * τ + 1 := by rw [hCM]; linarith
  have := mul_le_mul_of_nonneg_right hM1 hP
  linarith

end Modal.Random
