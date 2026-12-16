import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The first-moment bound for the type `τ*` (S215(b)) tends to zero

Notation as in S215(b), with `X = 1/2`: for `|D| = s ≥ 1`, `|P| = m ≥ 1`, the `N = n-s-1-m` other
points, `ρ = X^{s+m+1}` (a point receives no arrow from `D ∪ P ∪ {r}`) and

  `c(w) = X(1 - X^{s+m}) + X(1 - X^s)(1 - X^{1+m+w})`

(a point outside the set `W₀` with `|W₀| = w` receives an arrow from `D ∪ P ∪ {r}`, and if `r` sees
it, it sees `D` and `{r} ∪ P ∪ W₀`). The union bound of `Maths/Statements/S215/Bound.lean` is

  `∑_{s,m ≥ 1} C(n,s) (n-s) C(n-s-1,m) X^I S(n,s,m)`,  `S = ∑_w C(N,w) ρ^w c(w)^{N-w}`,

with `I = s² + 2s + 1 + sm + 2m + m²` (`s215Tot`). We prove that it tends to `0`
(`s215_tot_tendsto_zero`). This replaces the conditioning on `j` and `w` of the book by an exact
sum over the set `W` itself; the estimate is ours (see below), and only the limit is proved, not
the rate `n^{-0.16}`.

## The estimate

Write `u = n X^s` and `β = 1 - X^{s+1}`. Then `c(w) ≤ β - ρ`, so `S ≤ β^N` (A), and for `x ≥ 1`,
`t ≥ 1`, splitting at `w < x` (Chernoff's trick):

  `S ≤ t^{-x} (β + (t-1)ρ)^N + (β - h)^N`,   `h = X(1 - X^s) X^{m+x}`   (B).

The prefactor is at most `(u^s/s!) u X^{s+1} (u^m/m!) X^{2m+m²}`, and `∑_m (τu)^m X^{m²}/m! ≤
2^{81} e^{u/64}` for `τ ≤ 8`. Three regimes for each `s`, uniformly in `n`:
* `u ≤ s/2` or `u ≥ 4s`: (A) alone gives at most `2^{83} (s+1) (15/16)^s`;
* `s/2 ≤ u ≤ 4s`: for `m + 6 ≤ s`, (B) with `x = s - m - 5` and `t = 4s/u` gives
  `u^{2s+1} e^{-(47/64)u} e^s / (s! (4s)^s 2^s)`-terms, at most `2^{98} s (2048/2209)^s`;
  for `m ≥ s - 5` the factor `u^m X^{m²} ≤ X^m` is tiny.
So `F_s(n) ≤ 2^{100} (s+1) (15/16)^s` for `s ≥ 12` and all `n`, and for each fixed `s`,
`F_s(n) → 0`; a dominated sum.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

noncomputable section

/-- `c(w)`. -/
def s215c (s m w : ℕ) : ℝ :=
  1 / 2 * (1 - (1 / 2 : ℝ) ^ (s + m)) +
    1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 - (1 / 2 : ℝ) ^ (1 + m + w))

/-- `S(n, s, m) = ∑_w C(N,w) ρ^w c(w)^{N-w}`, `N = n - s - 1 - m`. -/
def s215S (n s m : ℕ) : ℝ :=
  ∑ w ∈ range (n - s - 1 - m + 1), ((n - s - 1 - m).choose w : ℝ) *
    ((1 / 2 : ℝ) ^ (s + m + 1)) ^ w * s215c s m w ^ (n - s - 1 - m - w)

/-- The term for `(s, m)`. -/
def s215T (n s m : ℕ) : ℝ :=
  if s = 0 ∨ m = 0 then 0 else
    (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1).choose m : ℝ) *
      (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) * s215S n s m

/-- `F_s(n) = ∑_m T(n, s, m)`. -/
def s215F (n s : ℕ) : ℝ := ∑ m ∈ range (n + 1), s215T n s m

/-- The whole first-moment sum. -/
def s215Tot (n : ℕ) : ℝ := ∑ s ∈ range (n + 1), s215F n s

/-! ## `c(w)` and the sum over `w` -/

lemma s215c_nonneg (s m w : ℕ) : 0 ≤ s215c s m w := by
  unfold s215c
  have h1 : (1 / 2 : ℝ) ^ (s + m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (1 / 2 : ℝ) ^ (1 + m + w) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 0 ≤ (1 - (1 / 2 : ℝ) ^ s) * (1 - (1 / 2 : ℝ) ^ (1 + m + w)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- `c(w) = β - ρ - (a/2) X^{1+m+w}`. -/
lemma s215c_eq (s m w : ℕ) : s215c s m w = (1 - (1 / 2 : ℝ) ^ (s + 1)) - (1 / 2 : ℝ) ^ (s + m + 1)
    - 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (1 + m + w) := by
  unfold s215c
  rw [pow_succ, pow_succ]
  ring

lemma s215c_le (s m w : ℕ) :
    s215c s m w ≤ (1 - (1 / 2 : ℝ) ^ (s + 1)) - (1 / 2 : ℝ) ^ (s + m + 1) := by
  rw [s215c_eq]
  have : 0 ≤ 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (1 + m + w) := by
    have h2 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 - (1 / 2 : ℝ) ^ s := by linarith
    positivity
  linarith

lemma s215c_le_x (s m w x : ℕ) (hw : w + 1 ≤ x) :
    s215c s m w ≤ (1 - (1 / 2 : ℝ) ^ (s + 1)) - (1 / 2 : ℝ) ^ (s + m + 1)
      - 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (m + x) := by
  rw [s215c_eq]
  have h2 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha : 0 ≤ 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) := by linarith
  have : (1 / 2 : ℝ) ^ (m + x) ≤ (1 / 2 : ℝ) ^ (1 + m + w) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  nlinarith

/-- (A): `S ≤ β^N`. -/
lemma s215S_le (n s m : ℕ) :
    s215S n s m ≤ (1 - (1 / 2 : ℝ) ^ (s + 1)) ^ (n - s - 1 - m) := by
  set N := n - s - 1 - m
  set ρ : ℝ := (1 / 2 : ℝ) ^ (s + m + 1)
  set β : ℝ := 1 - (1 / 2 : ℝ) ^ (s + 1)
  have hρ : 0 ≤ ρ := by positivity
  have hc0 : 0 ≤ β - ρ := (s215c_nonneg s m 0).trans (s215c_le s m 0)
  calc s215S n s m ≤ ∑ w ∈ range (N + 1), ρ ^ w * (β - ρ) ^ (N - w) * (N.choose w : ℝ) := by
        unfold s215S
        refine sum_le_sum fun w _ => ?_
        have := pow_le_pow_left₀ (s215c_nonneg s m w) (s215c_le s m w) (N - w)
        have hC : (0 : ℝ) ≤ N.choose w := by positivity
        calc (N.choose w : ℝ) * ρ ^ w * s215c s m w ^ (N - w)
            ≤ (N.choose w : ℝ) * ρ ^ w * (β - ρ) ^ (N - w) := by gcongr
          _ = _ := by ring
    _ = (ρ + (β - ρ)) ^ N := (add_pow _ _ _).symm
    _ = β ^ N := by ring_nf

/-- (B): for `x ≥ 1` and `t ≥ 1`, `S ≤ t^{-x} (β + (t-1)ρ)^N + (β - h)^N`. -/
lemma s215S_le_split (n s m x : ℕ) (hx : 1 ≤ x) {t : ℝ} (ht : 1 ≤ t) :
    s215S n s m ≤ (1 / t) ^ x * ((1 - (1 / 2 : ℝ) ^ (s + 1)) + (t - 1) * (1 / 2 : ℝ) ^ (s + m + 1))
        ^ (n - s - 1 - m) +
      ((1 - (1 / 2 : ℝ) ^ (s + 1)) - 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (m + x))
        ^ (n - s - 1 - m) := by
  set N := n - s - 1 - m
  set ρ : ℝ := (1 / 2 : ℝ) ^ (s + m + 1)
  set β : ℝ := 1 - (1 / 2 : ℝ) ^ (s + 1)
  set h : ℝ := 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (m + x)
  have hρ : 0 ≤ ρ := by positivity
  have ht0 : 0 < t := by linarith
  have hc0 : 0 ≤ β - ρ := (s215c_nonneg s m 0).trans (s215c_le s m 0)
  -- `β - ρ - h = c(x - 1) ≥ 0`
  have hch : 0 ≤ β - ρ - h := by
    have := s215c_nonneg s m (x - 1)
    rw [s215c_eq, show 1 + m + (x - 1) = m + x by omega] at this
    exact this
  unfold s215S
  rw [← sum_filter_add_sum_filter_not (range (N + 1)) (fun w => x ≤ w)]
  have hterm : ∀ w, 0 ≤ (N.choose w : ℝ) * ρ ^ w * s215c s m w ^ (N - w) := fun w => by
    have := s215c_nonneg s m w; positivity
  refine add_le_add ?_ ?_
  · calc ∑ w ∈ (range (N + 1)).filter (fun w => x ≤ w),
          (N.choose w : ℝ) * ρ ^ w * s215c s m w ^ (N - w)
        ≤ ∑ w ∈ (range (N + 1)).filter (fun w => x ≤ w),
          (1 / t) ^ x * ((t * ρ) ^ w * (β - ρ) ^ (N - w) * (N.choose w : ℝ)) := by
          refine sum_le_sum fun w hw => ?_
          have hxw : x ≤ w := (mem_filter.1 hw).2
          have h1 := pow_le_pow_left₀ (s215c_nonneg s m w) (s215c_le s m w) (N - w)
          have h2 : (1 : ℝ) ≤ (1 / t) ^ x * t ^ w := by
            rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
            exact pow_le_pow_right₀ ht hxw
          have hC : (0 : ℝ) ≤ N.choose w := by positivity
          have h3 : 0 ≤ (N.choose w : ℝ) * ρ ^ w * (β - ρ) ^ (N - w) := by positivity
          calc (N.choose w : ℝ) * ρ ^ w * s215c s m w ^ (N - w)
              ≤ (N.choose w : ℝ) * ρ ^ w * (β - ρ) ^ (N - w) := by gcongr
            _ ≤ ((1 / t) ^ x * t ^ w) * ((N.choose w : ℝ) * ρ ^ w * (β - ρ) ^ (N - w)) :=
                le_mul_of_one_le_left h3 h2
            _ = _ := by rw [mul_pow]; ring
      _ ≤ ∑ w ∈ range (N + 1),
          (1 / t) ^ x * ((t * ρ) ^ w * (β - ρ) ^ (N - w) * (N.choose w : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => by positivity
      _ = (1 / t) ^ x * (β + (t - 1) * ρ) ^ N := by
          rw [← mul_sum, ← add_pow]; congr 2; ring
  · calc ∑ w ∈ (range (N + 1)).filter (fun w => ¬ x ≤ w),
          (N.choose w : ℝ) * ρ ^ w * s215c s m w ^ (N - w)
        ≤ ∑ w ∈ (range (N + 1)).filter (fun w => ¬ x ≤ w),
          ρ ^ w * (β - ρ - h) ^ (N - w) * (N.choose w : ℝ) := by
          refine sum_le_sum fun w hw => ?_
          have hxw : w + 1 ≤ x := by have := (mem_filter.1 hw).2; omega
          have h1 := pow_le_pow_left₀ (s215c_nonneg s m w) (s215c_le_x s m w x hxw) (N - w)
          have hC : (0 : ℝ) ≤ N.choose w := by positivity
          calc (N.choose w : ℝ) * ρ ^ w * s215c s m w ^ (N - w)
              ≤ (N.choose w : ℝ) * ρ ^ w * (β - ρ - h) ^ (N - w) := by gcongr
            _ = _ := by ring
      _ ≤ ∑ w ∈ range (N + 1), ρ ^ w * (β - ρ - h) ^ (N - w) * (N.choose w : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => by positivity
      _ = (β - h) ^ N := by rw [← add_pow]; ring_nf

/-! ## Elementary inequalities -/

/-- `y^k e^{-by} ≤ (k/b)^k e^{-k}`. -/
lemma s215_pow_exp {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) (k : ℕ) :
    y ^ k * exp (-(b * y)) ≤ ((k : ℝ) / b) ^ k * exp (-(k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul, CharP.cast_eq_zero, neg_zero, exp_zero]
    rw [exp_le_one_iff]; nlinarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hz : b * y / k ≤ exp (b * y / k - 1) := by
    have := add_one_le_exp (b * y / k - 1); linarith
  have hpow := pow_le_pow_left₀ (by positivity) hz k
  rw [← exp_natCast_mul, show (k : ℝ) * (b * y / k - 1) = b * y - k by field_simp] at hpow
  have hyk : y ^ k = ((k : ℝ) / b) ^ k * (b * y / k) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  rw [hyk]
  calc ((k : ℝ) / b) ^ k * (b * y / k) ^ k * exp (-(b * y))
      ≤ ((k : ℝ) / b) ^ k * exp (b * y - k) * exp (-(b * y)) := by gcongr
    _ = ((k : ℝ) / b) ^ k * exp (-(k : ℝ)) := by
        rw [mul_assoc, ← exp_add]; ring_nf

/-- `s^s/s! ≤ e^s`. -/
lemma s215_fact (s : ℕ) : (s : ℝ) ^ s / s ! ≤ exp 1 ^ s := by
  rw [← exp_natCast_mul, mul_one]
  exact pow_div_factorial_le_exp (s : ℝ) (by positivity) s

/-- `2k ≤ 2^k` for `k ≥ 1`. -/
lemma s215_two_mul_le (k : ℕ) (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- `k X^k ≤ 1/2` for `k ≥ 1`. -/
lemma s215_mul_half_pow (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
  have h := s215_two_mul_le k hk
  have h' : 2 * (k : ℝ) ≤ 2 ^ k := by exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ h2]
  linarith

/-- `256 k ≤ 2^k` for `k ≥ 12`. -/
lemma s215_256_le (k : ℕ) (hk : 12 ≤ k) : 256 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- The sum over `m`: `∑_m y^m X^{m²}/m! ≤ 2^{81} e^{u/64}` for `0 ≤ y ≤ 8u`. -/
lemma s215_msum (I : Finset ℕ) (N : ℕ) (hI : I ⊆ range N) {y u : ℝ} (hy : 0 ≤ y)
    (hyu : y ≤ 8 * u) :
    ∑ m ∈ I, y ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) ≤ 2 ^ 81 * exp (u / 64) := by
  have hu : 0 ≤ u := by linarith
  have hterm : ∀ m : ℕ, y ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) ≤ 2 ^ 81 * ((u / 64) ^ m / m !) := by
    intro m
    have h512 : (512 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m ^ 2) ≤ 2 ^ 81 := by
      have hnat : 9 * m ≤ 81 + m ^ 2 := by nlinarith
      have : (2 : ℝ) ^ (9 * m) ≤ 2 ^ (81 + m ^ 2) := pow_le_pow_right₀ (by norm_num) hnat
      rw [pow_add] at this
      rw [show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_mul, one_div_pow, ← div_eq_mul_one_div,
        div_le_iff₀ (by positivity)]
      exact this
    have hym : y ^ m ≤ (8 * u) ^ m := pow_le_pow_left₀ hy hyu m
    have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    have : (8 * u) ^ m = (u / 64) ^ m * 512 ^ m := by rw [← mul_pow]; ring_nf
    calc y ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) ≤ (8 * u) ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) := by
          gcongr
      _ = ((u / 64) ^ m / m !) * ((512 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m ^ 2)) := by rw [this]; ring
      _ ≤ ((u / 64) ^ m / m !) * 2 ^ 81 := by gcongr
      _ = _ := by ring
  calc ∑ m ∈ I, y ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2)
      ≤ ∑ m ∈ range N, y ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => by positivity
    _ ≤ ∑ m ∈ range N, 2 ^ 81 * ((u / 64) ^ m / m !) := sum_le_sum fun m _ => hterm m
    _ = 2 ^ 81 * ∑ m ∈ range N, (u / 64) ^ m / m ! := by rw [mul_sum]
    _ ≤ 2 ^ 81 * exp (u / 64) := by gcongr; exact sum_le_exp_of_nonneg (by positivity) N

/-- `(1 + z)^N ≤ e^{Nz}` for `1 + z ≥ 0`. -/
lemma s215_pow_le_exp {z : ℝ} (hz : 0 ≤ 1 + z) (N : ℕ) : (1 + z) ^ N ≤ exp (N * z) := by
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ hz (by linarith [add_one_le_exp z]) N

/-! ## Bounds for the terms -/

/-- The prefactor: `C(n,s)(n-s)C(n-s-1,m) X^I ≤ (u^s/s!) u X^{s+1} (u^m/m!) X^{2m+m²}`. -/
lemma s215_pre (n s m : ℕ) :
    (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1).choose m : ℝ) *
      (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) ≤
    ((n * (1 / 2 : ℝ) ^ s) ^ s / s !) * (n * (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (s + 1) *
      ((n * (1 / 2 : ℝ) ^ s) ^ m / m !) * (1 / 2 : ℝ) ^ (2 * m + m ^ 2) := by
  have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s ! := Nat.choose_le_pow_div s n
  have h2 : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
  have h3 : ((n - s - 1).choose m : ℝ) ≤ (n : ℝ) ^ m / m ! := by
    refine (Nat.choose_le_pow_div m (n - s - 1)).trans ?_
    gcongr
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le n s)
  calc (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1).choose m : ℝ) *
        (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2)
      ≤ (n : ℝ) ^ s / s ! * n * ((n : ℝ) ^ m / m !) *
        (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) := by gcongr
    _ = _ := by
        rw [show s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2 =
          s * s + s + (s + 1) + s * m + (2 * m + m ^ 2) by ring]
        simp only [pow_add, pow_mul, mul_pow]
        ring

/-- `(N : ℝ) ≥ n - s - 1 - m`. -/
lemma s215_cast_N (n s m : ℕ) : (n : ℝ) - s - 1 - m ≤ ((n - s - 1 - m : ℕ) : ℝ) := by
  have : n ≤ (n - s - 1 - m) + s + 1 + m := by omega
  have : (n : ℝ) ≤ ((n - s - 1 - m : ℕ) : ℝ) + s + 1 + m := by exact_mod_cast this
  linarith

lemma s215T_eq (n s m : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    s215T n s m = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1).choose m : ℝ) *
      (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) * s215S n s m := by
  simp [s215T, show s ≠ 0 by omega, show m ≠ 0 by omega]

lemma s215S_nonneg (n s m : ℕ) : 0 ≤ s215S n s m := by
  unfold s215S
  exact sum_nonneg fun w _ => by have := s215c_nonneg s m w; positivity

lemma s215T_nonneg (n s m : ℕ) : 0 ≤ s215T n s m := by
  unfold s215T
  split_ifs
  · exact le_rfl
  · have := s215S_nonneg n s m; positivity

lemma s215_exp_quarter : exp (1 / 4) ≤ 4 := by
  have h1 : exp (1 / 4) ≤ exp 1 := exp_le_exp.2 (by norm_num)
  have h2 := exp_one_lt_three
  linarith

/-- (TA): every term, from (A). -/
lemma s215T_le_A (n s m : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) {u : ℝ} (hu : u = n * (1 / 2 : ℝ) ^ s) :
    s215T n s m ≤ exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
      (u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2)) := by
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  set N := n - s - 1 - m with hNdef
  have hS := s215S_le n s m
  have hβ : (1 - (1 / 2 : ℝ) ^ (s + 1)) ^ N ≤ exp (N * (-(1 / 2 : ℝ) ^ (s + 1))) := by
    rw [sub_eq_add_neg]
    exact s215_pow_le_exp (by
      have : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) N
  have hN := s215_cast_N n s m
  have e1 : (n : ℝ) * (1 / 2 : ℝ) ^ (s + 1) = u / 2 := by rw [hu, pow_succ]; ring
  have e2 : ((s : ℝ) + 1) * (1 / 2 : ℝ) ^ (s + 1) ≤ 1 / 2 := by
    have := s215_mul_half_pow (s + 1) (by omega); push_cast at this; linarith
  have e3 : (m : ℝ) * (1 / 2 : ℝ) ^ (s + 1) ≤ m * (1 / 4) := by
    have : (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
    have hm0 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have hexp : exp (N * (-(1 / 2 : ℝ) ^ (s + 1))) ≤
      exp (1 / 2) * exp (-(u / 2)) * exp (m * (1 / 4)) := by
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1) := by positivity
    have := mul_le_mul_of_nonneg_right hN hx0
    nlinarith
  have hX : (1 / 2 : ℝ) ^ (2 * m + m ^ 2) * exp (m * (1 / 4)) ≤ (1 / 2 : ℝ) ^ (m ^ 2) := by
    rw [pow_add, exp_natCast_mul, mul_comm ((1 / 2 : ℝ) ^ (2 * m)), mul_assoc]
    have h4 : (1 / 2 : ℝ) ^ (2 * m) * exp (1 / 4) ^ m ≤ 1 := by
      rw [pow_mul, ← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := s215_exp_quarter
      nlinarith
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m ^ 2) := by positivity
    nlinarith
  have hpre := s215_pre n s m
  rw [← hu] at hpre
  have hS' : s215S n s m ≤ exp (1 / 2) * exp (-(u / 2)) * exp (m * (1 / 4)) :=
    hS.trans (hβ.trans hexp)
  rw [s215T_eq n s m hs hm]
  have hA : 0 ≤ (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * (u ^ m / m !) := by positivity
  calc (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1).choose m : ℝ) *
        (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) * s215S n s m
      ≤ ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * (u ^ m / m !) *
          (1 / 2 : ℝ) ^ (2 * m + m ^ 2)) * (exp (1 / 2) * exp (-(u / 2)) * exp (m * (1 / 4))) := by
        gcongr
        · exact s215S_nonneg n s m
    _ = exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
          (u ^ m / m !) * ((1 / 2 : ℝ) ^ (2 * m + m ^ 2) * exp (m * (1 / 4))) := by ring
    _ ≤ exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
          (u ^ m / m !) * (1 / 2 : ℝ) ^ (m ^ 2) := by gcongr
    _ = _ := by ring

/-- `X^s ≤ 1/8` for `s ≥ 3`. -/
lemma s215_half_pow_le (s : ℕ) (hs : 3 ≤ s) : (1 / 2 : ℝ) ^ s ≤ 1 / 8 := by
  calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    _ = 1 / 8 := by norm_num

/-- `n ≥ 4s` in the window. -/
lemma s215_n_ge (n s : ℕ) (hs : 3 ≤ s) {u : ℝ} (hu : u = n * (1 / 2 : ℝ) ^ s)
    (hu1 : (s : ℝ) / 2 ≤ u) : 4 * (s : ℝ) ≤ n := by
  have h8 := s215_half_pow_le s hs
  have : (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ n * (1 / 8) := by gcongr
  linarith

/-- Part 1 of (B): `(β + (t-1)ρ)^N ≤ e^{1 + s - 3u/4}` when `tu = 4s`, `t ≥ 1`. -/
lemma s215_part1 (n s m : ℕ) (hs : 7 ≤ s) (hm : 1 ≤ m) (hms : m + 6 ≤ s) {u t : ℝ}
    (hu : u = n * (1 / 2 : ℝ) ^ s) (ht1 : 1 ≤ t) (htu : t * u = 4 * s) :
    ((1 - (1 / 2 : ℝ) ^ (s + 1)) + (t - 1) * (1 / 2 : ℝ) ^ (s + m + 1)) ^ (n - s - 1 - m) ≤
      exp (1 + s - 3 * u / 4) := by
  have hρ0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + m + 1) := by positivity
  have hX1 : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht0 : 0 ≤ t - 1 := by linarith
  have hbase : (1 - (1 / 2 : ℝ) ^ (s + 1)) + (t - 1) * (1 / 2 : ℝ) ^ (s + m + 1) =
      1 + ((t - 1) * (1 / 2 : ℝ) ^ (s + m + 1) - (1 / 2 : ℝ) ^ (s + 1)) := by ring
  rw [hbase]
  have hpos : 0 ≤ 1 + ((t - 1) * (1 / 2 : ℝ) ^ (s + m + 1) - (1 / 2 : ℝ) ^ (s + 1)) := by
    have := mul_nonneg ht0 hρ0
    linarith
  refine (s215_pow_le_exp hpos _).trans (exp_le_exp.2 ?_)
  have hN := s215_cast_N n s m
  have hNn : ((n - s - 1 - m : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - s - 1 - m ≤ n by omega)
  have hnρ : (n : ℝ) * (1 / 2 : ℝ) ^ (s + m + 1) ≤ u / 4 := by
    have e : (n : ℝ) * (1 / 2 : ℝ) ^ (s + m + 1) = u * (1 / 2 : ℝ) ^ (m + 1) := by
      rw [hu, show s + m + 1 = s + (m + 1) by ring, pow_add]; ring
    have : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    rw [e]
    nlinarith
  have h1 : ((n - s - 1 - m : ℕ) : ℝ) * ((t - 1) * (1 / 2 : ℝ) ^ (s + m + 1)) ≤ s - u / 4 := by
    calc ((n - s - 1 - m : ℕ) : ℝ) * ((t - 1) * (1 / 2 : ℝ) ^ (s + m + 1))
        ≤ n * ((t - 1) * (1 / 2 : ℝ) ^ (s + m + 1)) := by
          gcongr
      _ = (t - 1) * (n * (1 / 2 : ℝ) ^ (s + m + 1)) := by ring
      _ ≤ (t - 1) * (u / 4) := by gcongr
      _ = s - u / 4 := by linear_combination htu / 4
  have h2 : -(((n - s - 1 - m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 1)) ≤ -(u / 2) + 1 / 2 := by
    have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hN hx0
    have e1 : (n : ℝ) * (1 / 2 : ℝ) ^ (s + 1) = u / 2 := by rw [hu, pow_succ]; ring
    have hsX : (s : ℝ) * (1 / 2 : ℝ) ^ s ≤ 1 / 2 := s215_mul_half_pow s (by omega)
    have hm' : (m : ℝ) + 1 ≤ s := by exact_mod_cast (show m + 1 ≤ s by omega)
    have e2 : ((s : ℝ) + 1 + m) * (1 / 2 : ℝ) ^ (s + 1) ≤ 1 / 2 := by
      have : ((s : ℝ) + 1 + m) * (1 / 2 : ℝ) ^ (s + 1) ≤ (2 * s) * (1 / 2 : ℝ) ^ (s + 1) := by
        gcongr; linarith
      rw [pow_succ] at this ⊢
      nlinarith
    nlinarith
  linarith

/-- Part 2 of (B), with `x = s - m - 5`: `(β - h)^N ≤ e^{-4u}` in the window. -/
lemma s215_part2 (n s m : ℕ) (hs : 7 ≤ s) (hms : m + 6 ≤ s) {u : ℝ}
    (hu : u = n * (1 / 2 : ℝ) ^ s) (hu1 : (s : ℝ) / 2 ≤ u) :
    ((1 - (1 / 2 : ℝ) ^ (s + 1)) - 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (m + (s - m - 5)))
      ^ (n - s - 1 - m) ≤ exp (-(4 * u)) := by
  rw [show m + (s - m - 5) = s - 5 by omega]
  have hXs := s215_half_pow_le s (by omega)
  have h5 : (1 / 2 : ℝ) ^ (s - 5) ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h50 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s - 5) := by positivity
  have hXs0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
  have hX1 : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 / 16 := by rw [pow_succ]; linarith
  have hX10 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1) := by positivity
  set h : ℝ := 1 / 2 * (1 - (1 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ (s - 5) with hh
  have hh0 : (1 / 2 : ℝ) ^ (s - 5) * (1 / 4) ≤ h := by
    have : (1 : ℝ) / 2 ≤ 1 - (1 / 2 : ℝ) ^ s := by linarith
    rw [hh]; nlinarith
  have hh1 : h ≤ 1 / 8 := by rw [hh]; nlinarith
  have hbase : 1 - (1 / 2 : ℝ) ^ (s + 1) - h = 1 + (-((1 / 2 : ℝ) ^ (s + 1)) - h) := by ring
  rw [hbase]
  refine (s215_pow_le_exp (by linarith) _).trans (exp_le_exp.2 ?_)
  have hN := s215_cast_N n s m
  have hn4 := s215_n_ge n s (by omega) hu hu1
  have hm' : (m : ℝ) + 1 ≤ s := by exact_mod_cast (show m + 1 ≤ s by omega)
  have hNhalf : (n : ℝ) / 2 ≤ ((n - s - 1 - m : ℕ) : ℝ) := by linarith
  have hXs5 : (n : ℝ) * (1 / 2 : ℝ) ^ (s - 5) * (1 / 4) = 8 * u := by
    rw [hu]
    have : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ (s - 5) * (1 / 2) ^ 5 := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have h4 : 4 * u ≤ ((n - s - 1 - m : ℕ) : ℝ) * h := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have := mul_le_mul hNhalf hh0 (by positivity) (by positivity)
    linarith
  have : 0 ≤ ((n - s - 1 - m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 1) := by positivity
  nlinarith

/-- `(1/t)^{s-m-5} = (u/(4s))^s (4s/u)^{m+5}` for `t = 4s/u`. -/
lemma s215_powx (s m : ℕ) (hms : m + 6 ≤ s) {u : ℝ} (hu0 : 0 < u) (hs0 : (0 : ℝ) < s) :
    (1 / (4 * s / u)) ^ (s - m - 5) = (u / (4 * s)) ^ s * (4 * s / u) ^ (m + 5) := by
  have e : 1 / (4 * (s : ℝ) / u) = u / (4 * s) := by field_simp
  have key : (u / (4 * s)) ^ s = (u / (4 * s)) ^ (s - m - 5) * (u / (4 * s)) ^ (m + 5) := by
    rw [← pow_add]; congr 1; omega
  rw [e, key, mul_assoc, ← mul_pow, show u / (4 * s) * (4 * s / u) = 1 by field_simp, one_pow,
    mul_one]

/-- (TB): the terms with `m + 6 ≤ s` in the window `s/2 ≤ u ≤ 4s`, from (B) with `x = s - m - 5`
and `t = 4s/u`. -/
lemma s215T_le_B (n s m : ℕ) (hs : 7 ≤ s) (hm : 1 ≤ m) (hms : m + 6 ≤ s) {u : ℝ}
    (hu : u = n * (1 / 2 : ℝ) ^ s) (hu1 : (s : ℝ) / 2 ≤ u) (hu2 : u ≤ 4 * s) :
    s215T n s m ≤
      ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * 8 ^ 5 * (u / (4 * s)) ^ s *
          exp (1 + s - 3 * u / 4)) * ((4 * s) ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2)) +
      ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(4 * u))) *
          (u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hu0 : 0 < u := by linarith
  have ht1 : 1 ≤ 4 * (s : ℝ) / u := by rw [le_div_iff₀ hu0]; linarith
  have ht8 : 4 * (s : ℝ) / u ≤ 8 := by rw [div_le_iff₀ hu0]; linarith
  have htu : 4 * (s : ℝ) / u * u = 4 * s := by field_simp
  have hS := s215S_le_split n s m (s - m - 5) (by omega) ht1
  have hP1 := s215_part1 n s m hs hm hms hu ht1 htu
  have hP2 := s215_part2 n s m hs hms hu hu1
  rw [s215_powx s m hms hu0 hs0] at hS
  have hpre := s215_pre n s m
  rw [← hu] at hpre
  rw [s215T_eq n s m (by omega) hm]
  have h2m : (1 / 2 : ℝ) ^ (2 * m + m ^ 2) ≤ (1 / 2 : ℝ) ^ (m ^ 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5 : (4 * s / u) ^ 5 ≤ (8 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) ht8 5
  have hS' : s215S n s m ≤ (u / (4 * s)) ^ s * (4 * s / u) ^ m * 8 ^ 5 * exp (1 + s - 3 * u / 4)
      + exp (-(4 * u)) := by
    refine hS.trans (add_le_add ?_ hP2)
    rw [pow_add]
    have : 0 ≤ (u / (4 * s)) ^ s * (4 * s / u) ^ m := by positivity
    have hb0 : 0 ≤ ((1 - (1 / 2 : ℝ) ^ (s + 1)) + (4 * s / u - 1) * (1 / 2 : ℝ) ^ (s + m + 1))
        ^ (n - s - 1 - m) := by
      have hX1 : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : 0 ≤ (4 * s / u - 1) * (1 / 2 : ℝ) ^ (s + m + 1) :=
        mul_nonneg (by linarith) (by positivity)
      exact pow_nonneg (by linarith) _
    calc (u / (4 * s)) ^ s * ((4 * s / u) ^ m * (4 * s / u) ^ 5) *
          ((1 - (1 / 2 : ℝ) ^ (s + 1)) + (4 * s / u - 1) * (1 / 2 : ℝ) ^ (s + m + 1))
            ^ (n - s - 1 - m)
        = ((u / (4 * s)) ^ s * (4 * s / u) ^ m) * (4 * s / u) ^ 5 *
          ((1 - (1 / 2 : ℝ) ^ (s + 1)) + (4 * s / u - 1) * (1 / 2 : ℝ) ^ (s + m + 1))
            ^ (n - s - 1 - m) := by ring
      _ ≤ ((u / (4 * s)) ^ s * (4 * s / u) ^ m) * 8 ^ 5 * exp (1 + s - 3 * u / 4) := by
          gcongr
  have hum : u ^ m * (4 * s / u) ^ m = (4 * s) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  calc (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1).choose m : ℝ) *
        (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1 + s * m + 2 * m + m ^ 2) * s215S n s m
      ≤ ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * (u ^ m / m !) *
          (1 / 2 : ℝ) ^ (2 * m + m ^ 2)) *
          ((u / (4 * s)) ^ s * (4 * s / u) ^ m * 8 ^ 5 * exp (1 + s - 3 * u / 4) +
            exp (-(4 * u))) := by
        gcongr
        exact s215S_nonneg n s m
    _ ≤ ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * (u ^ m / m !) * (1 / 2 : ℝ) ^ (m ^ 2)) *
          ((u / (4 * s)) ^ s * (4 * s / u) ^ m * 8 ^ 5 * exp (1 + s - 3 * u / 4) +
            exp (-(4 * u))) := by gcongr
    _ = ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * (1 / m !) * (1 / 2 : ℝ) ^ (m ^ 2)) *
          ((u ^ m * (4 * s / u) ^ m) * (u / (4 * s)) ^ s * 8 ^ 5 * exp (1 + s - 3 * u / 4) +
            u ^ m * exp (-(4 * u))) := by ring
    _ = _ := by rw [hum]; ring

/-- (TC): the terms with `m ≥ s - 5` in the window: `u^m X^{m²} ≤ X^m`. -/
lemma s215T_le_C (n s m : ℕ) (hs : 12 ≤ s) (hm : 1 ≤ m) (hms : s ≤ m + 5) {u : ℝ}
    (hu : u = n * (1 / 2 : ℝ) ^ s) (hu2 : u ≤ 4 * s) :
    s215T n s m ≤ exp (1 / 2) * (2 * s) * (1 / 2 : ℝ) ^ m := by
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  refine (s215T_le_A n s m (by omega) hm hu).trans ?_
  -- the `s`-part is at most `2s`
  have hA : (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2)) ≤ 2 * s := by
    have h1 := s215_pow_exp hu0 (show (0 : ℝ) < 1 / 2 by norm_num) s
    have h2 := s215_fact s
    have hf : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
    have e1 : ((s : ℝ) / (1 / 2)) ^ s * exp (-(s : ℝ)) / s ! = 2 ^ s * ((s : ℝ) ^ s / s !) *
        exp (-(s : ℝ)) := by
      rw [show (s : ℝ) / (1 / 2) = 2 * s by ring, mul_pow]; ring
    have e2 : exp 1 ^ s * exp (-(s : ℝ)) = 1 := by
      rw [← exp_natCast_mul, mul_one, ← exp_add]; simp
    have hus : u ^ s * exp (-(u / 2)) / s ! ≤ 2 ^ s := by
      calc u ^ s * exp (-(u / 2)) / s ! ≤ ((s : ℝ) / (1 / 2)) ^ s * exp (-(s : ℝ)) / s ! := by
            rw [show u / 2 = 1 / 2 * u by ring]
            exact div_le_div_of_nonneg_right h1 hf.le
        _ = 2 ^ s * ((s : ℝ) ^ s / s !) * exp (-(s : ℝ)) := e1
        _ ≤ 2 ^ s * exp 1 ^ s * exp (-(s : ℝ)) := by gcongr
        _ = 2 ^ s := by rw [mul_assoc, e2, mul_one]
    calc (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))
        = (u ^ s * exp (-(u / 2)) / s !) * u * (1 / 2 : ℝ) ^ (s + 1) := by ring
      _ ≤ 2 ^ s * (4 * s) * (1 / 2 : ℝ) ^ (s + 1) := by gcongr
      _ = 2 * s := by rw [pow_succ, one_div_pow]; field_simp; ring
  -- the `m`-part is at most `X^m`
  have hB : u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) ≤ (1 / 2 : ℝ) ^ m := by
    have hf : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
    have h256 : 256 * (s : ℝ) ≤ 2 ^ s := by exact_mod_cast s215_256_le s hs
    have hq : 4 * (s : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
      have : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ (s - 5) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have e : (1 / 2 : ℝ) ^ (s - 5) = 32 / 2 ^ s := by
        rw [one_div_pow, eq_div_iff (by positivity), show s = (s - 5) + 5 by omega, pow_add]
        field_simp; norm_num
      rw [e] at this
      have : 4 * (s : ℝ) * (32 / 2 ^ s) ≤ 1 / 2 := by
        rw [show 4 * (s : ℝ) * (32 / 2 ^ s) = 128 * s / 2 ^ s by ring, div_le_iff₀ (by positivity)]
        linarith
      calc 4 * (s : ℝ) * (1 / 2 : ℝ) ^ m ≤ 4 * s * (32 / 2 ^ s) := by gcongr
        _ ≤ 1 / 2 := this
    calc u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) ≤ u ^ m * (1 / 2 : ℝ) ^ (m ^ 2) := by
          gcongr; exact div_le_self (by positivity) hf
      _ ≤ (4 * s) ^ m * (1 / 2 : ℝ) ^ (m ^ 2) := by gcongr
      _ = (4 * s * (1 / 2 : ℝ) ^ m) ^ m := by
          conv_rhs => rw [mul_pow, ← pow_mul]
          rw [sq]
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hq m
  have hA0 : 0 ≤ (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2)) := by positivity
  calc exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
        (u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2))
      ≤ exp (1 / 2) * (2 * s) * (1 / 2 : ℝ) ^ m := by gcongr

/-! ## The sums over `m`, regime by regime -/

lemma s215_exp_half : exp (1 / 2) ≤ 2 := by
  have h : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  have h3 := exp_one_lt_three
  have h0 := exp_pos (1 / 2)
  nlinarith

/-- (FA): `F_s(n) ≤ e^{1/2} (u^s/s!) u X^{s+1} e^{-u/2} 2^{81} e^{u/64}` for every `n`. -/
lemma s215F_le_A (n s : ℕ) (hs : 1 ≤ s) {u : ℝ} (hu : u = n * (1 / 2 : ℝ) ^ s) :
    s215F n s ≤ exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
      (2 ^ 81 * exp (u / 64)) := by
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  set A := exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) with hA
  have hA0 : 0 ≤ A := by positivity
  unfold s215F
  calc ∑ m ∈ range (n + 1), s215T n s m
      ≤ ∑ m ∈ range (n + 1), A * (u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2)) := by
        refine sum_le_sum fun m _ => ?_
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [s215T, or_true, ↓reduceIte]; positivity
        · exact s215T_le_A n s m hs hm hu
    _ = A * ∑ m ∈ range (n + 1), u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) := by rw [mul_sum]
    _ ≤ A * (2 ^ 81 * exp (u / 64)) := by
        gcongr
        exact s215_msum _ (n + 1) subset_rfl hu0 (by linarith)

/-- (U1): `u ≤ s/2`. -/
lemma s215F_le_U1 (n s : ℕ) (hs : 1 ≤ s) {u : ℝ} (hu : u = n * (1 / 2 : ℝ) ^ s)
    (hu1 : u ≤ s / 2) : s215F n s ≤ 2 ^ 82 * s * (3 / 4 : ℝ) ^ s := by
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  refine (s215F_le_A n s hs hu).trans ?_
  have hf := s215_fact s
  have hfs : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
  have he : exp 1 ≤ 3 := exp_one_lt_three.le
  have hexp : exp (-(u / 2)) * exp (u / 64) ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]; linarith
  have h1 : (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) ≤ s * (3 / 4 : ℝ) ^ s / 4 := by
    calc (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1)
        ≤ (((s : ℝ) / 2) ^ s / s !) * (s / 2) * (1 / 2 : ℝ) ^ (s + 1) := by gcongr
      _ = ((s : ℝ) ^ s / s !) * (s / 4) * ((1 / 4 : ℝ) ^ s) := by
          rw [show ((s : ℝ) / 2) ^ s = s ^ s * (1 / 2) ^ s by rw [div_eq_mul_one_div, mul_pow],
            show (1 / 4 : ℝ) ^ s = (1 / 2) ^ s * (1 / 2) ^ s by rw [← mul_pow]; norm_num, pow_succ]
          ring
      _ ≤ exp 1 ^ s * (s / 4) * ((1 / 4 : ℝ) ^ s) := by gcongr
      _ ≤ 3 ^ s * (s / 4) * ((1 / 4 : ℝ) ^ s) := by gcongr
      _ = s * (3 / 4 : ℝ) ^ s / 4 := by
          rw [show (3 / 4 : ℝ) ^ s = 3 ^ s * (1 / 4) ^ s by rw [← mul_pow]; norm_num]; ring
  have h2 := s215_exp_half
  have hq : (0 : ℝ) ≤ s * (3 / 4 : ℝ) ^ s / 4 := by positivity
  calc exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
        (2 ^ 81 * exp (u / 64))
      = exp (1 / 2) * 2 ^ 81 * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1)) *
          (exp (-(u / 2)) * exp (u / 64)) := by ring
    _ ≤ 2 * 2 ^ 81 * (s * (3 / 4 : ℝ) ^ s / 4) * 1 := by gcongr
    _ ≤ 2 ^ 82 * s * (3 / 4 : ℝ) ^ s := by nlinarith

/-- `2 e^{-15/16} ≤ 15/16`. -/
lemma s215_exp_1516 : 2 * exp (-(15 / 16 : ℝ)) ≤ 15 / 16 := by
  have h := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 15 / 16 by norm_num) 3
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hpos := exp_pos (15 / 16 : ℝ)
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

/-- (U2): `u ≥ 4s`. -/
lemma s215F_le_U2 (n s : ℕ) (hs : 1 ≤ s) {u : ℝ} (hu : u = n * (1 / 2 : ℝ) ^ s)
    (hu2 : 4 * s ≤ u) : s215F n s ≤ 2 ^ 83 * (s + 1) * (15 / 16 : ℝ) ^ s := by
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  refine (s215F_le_A n s hs hu).trans ?_
  have hfs : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
  -- `u^{s+1} e^{-u/4} ≤ 4^{s+1} (s+1)!`
  have hp := pow_div_factorial_le_exp (u / 4) (by positivity) (s + 1)
  have hfs1 : (0 : ℝ) < (s + 1)! := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hfs1, div_pow] at hp
  have hp' : u ^ (s + 1) * exp (-(u / 4)) ≤ 4 ^ (s + 1) * (s + 1)! := by
    have h4 : (0 : ℝ) < 4 ^ (s + 1) := by positivity
    rw [div_le_iff₀ h4] at hp
    have hk : exp (u / 4) * exp (-(u / 4)) = 1 := by rw [← exp_add]; simp
    calc u ^ (s + 1) * exp (-(u / 4)) ≤ exp (u / 4) * (s + 1)! * 4 ^ (s + 1) * exp (-(u / 4)) := by
          gcongr
      _ = 4 ^ (s + 1) * (s + 1)! * (exp (u / 4) * exp (-(u / 4))) := by ring
      _ = 4 ^ (s + 1) * (s + 1)! := by rw [hk, mul_one]
  have hexp : exp (-(u / 2)) * exp (u / 64) ≤ exp (-(u / 4)) * exp (-(15 / 16 : ℝ)) ^ s := by
    rw [← exp_natCast_mul, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    linarith
  have hfact : ((s + 1)! : ℝ) = (s + 1) * s ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2 := s215_exp_half
  have hq := s215_exp_1516
  have hq0 : 0 ≤ exp (-(15 / 16 : ℝ)) := (exp_pos _).le
  calc exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
        (2 ^ 81 * exp (u / 64))
      = exp (1 / 2) * 2 ^ 81 * (1 / 2 : ℝ) ^ (s + 1) / s ! * u ^ (s + 1) *
          (exp (-(u / 2)) * exp (u / 64)) := by rw [pow_succ u]; ring
    _ ≤ exp (1 / 2) * 2 ^ 81 * (1 / 2 : ℝ) ^ (s + 1) / s ! * u ^ (s + 1) *
          (exp (-(u / 4)) * exp (-(15 / 16 : ℝ)) ^ s) := by gcongr
    _ = exp (1 / 2) * 2 ^ 81 * (1 / 2 : ℝ) ^ (s + 1) / s ! * (u ^ (s + 1) * exp (-(u / 4))) *
          exp (-(15 / 16 : ℝ)) ^ s := by ring
    _ ≤ exp (1 / 2) * 2 ^ 81 * (1 / 2 : ℝ) ^ (s + 1) / s ! * (4 ^ (s + 1) * (s + 1)!) *
          exp (-(15 / 16 : ℝ)) ^ s := by gcongr
    _ = exp (1 / 2) * 2 ^ 81 * ((1 / 2 : ℝ) ^ (s + 1) * 4 ^ (s + 1)) * (s + 1) *
          ((s ! : ℝ) / s !) * exp (-(15 / 16 : ℝ)) ^ s := by rw [hfact]; ring
    _ = exp (1 / 2) * 2 ^ 82 * (s + 1) * (2 * exp (-(15 / 16 : ℝ))) ^ s := by
        rw [show (1 / 2 : ℝ) ^ (s + 1) * 4 ^ (s + 1) = 2 ^ (s + 1) by rw [← mul_pow]; norm_num,
          div_self hfs.ne', mul_pow, pow_succ]
        ring
    _ ≤ 2 * 2 ^ 82 * (s + 1) * (15 / 16 : ℝ) ^ s := by gcongr
    _ = 2 ^ 83 * (s + 1) * (15 / 16 : ℝ) ^ s := by ring

/-- The first part in the window. -/
lemma s215_Q1 (s : ℕ) (hs : 1 ≤ s) {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 4 * s) :
    ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * 8 ^ 5 * (u / (4 * s)) ^ s *
      exp (1 + s - 3 * u / 4)) * exp (u / 64) ≤
      8 ^ 5 * exp 1 * (2 * s) * (2048 / 2209 : ℝ) ^ s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hfs : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
  set E := exp 1 with hE
  set θ := u / s with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have huθ : u = s * θ := by rw [hθ]; field_simp
  set Z := θ ^ 2 / 8 * E * exp (-(47 / 64 * θ)) with hZ
  -- the exponentials
  have hex : exp (1 + s - 3 * u / 4) * exp (u / 64) = E * E ^ s * exp (-(47 / 64 * θ)) ^ s := by
    rw [hE, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add, huθ]
    congr 1; ring
  -- the `s`-th power
  have key : u ^ s * (u / (4 * s)) ^ s * (1 / 2 : ℝ) ^ s * E ^ s * exp (-(47 / 64 * θ)) ^ s =
      (Z * s) ^ s := by
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    rw [hZ, huθ]; field_simp; ring
  -- the base
  have hZE : Z * E ≤ 2048 / 2209 := by
    have h2 := s215_pow_exp hθ0 (show (0 : ℝ) < 47 / 64 by norm_num) 2
    have hE2 : E * E * exp (-((2 : ℕ) : ℝ)) = 1 := by
      rw [hE, ← exp_add, ← exp_add]; norm_num
    calc Z * E = θ ^ 2 * exp (-(47 / 64 * θ)) * (E * E) / 8 := by rw [hZ]; ring
      _ ≤ ((2 : ℕ) / (47 / 64 : ℝ)) ^ 2 * exp (-((2 : ℕ) : ℝ)) * (E * E) / 8 := by gcongr
      _ = 2048 / 2209 := by
          rw [mul_assoc, mul_comm (exp _), hE2]; norm_num
  have hfact := s215_fact s
  have hZ0 : 0 ≤ Z := by positivity
  calc ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * 8 ^ 5 * (u / (4 * s)) ^ s *
        exp (1 + s - 3 * u / 4)) * exp (u / 64)
      = 8 ^ 5 * E * u * (1 / 2) *
          ((u ^ s * (u / (4 * s)) ^ s * (1 / 2 : ℝ) ^ s * E ^ s * exp (-(47 / 64 * θ)) ^ s) /
            s !) := by
        rw [mul_assoc _ (exp (1 + s - 3 * u / 4)), hex, pow_succ]; ring
    _ = 8 ^ 5 * E * u * (1 / 2) * (Z ^ s * ((s : ℝ) ^ s / s !)) := by
        rw [key, mul_pow]; ring
    _ ≤ 8 ^ 5 * E * (4 * s) * (1 / 2) * (Z ^ s * E ^ s) := by gcongr
    _ = 8 ^ 5 * E * (2 * s) * (Z * E) ^ s := by rw [mul_pow]; ring
    _ ≤ 8 ^ 5 * E * (2 * s) * (2048 / 2209 : ℝ) ^ s := by
        gcongr

/-- The second part in the window. -/
lemma s215_Q2 (s : ℕ) {u : ℝ} (hu0 : 0 ≤ u) :
    ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(4 * u))) * exp (u / 64) ≤
      (s + 1) * (1 / 2 : ℝ) ^ (s + 1) := by
  have hfs : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
  have hp := pow_div_factorial_le_exp u hu0 (s + 1)
  have hfs1 : (0 : ℝ) < (s + 1)! := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hfs1] at hp
  have hfact : ((s + 1)! : ℝ) = (s + 1) * s ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hexp : exp (-(4 * u)) * exp (u / 64) ≤ exp (-u) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have hx : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1) := by positivity
  calc ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(4 * u))) * exp (u / 64)
      = u ^ (s + 1) * (1 / 2 : ℝ) ^ (s + 1) / s ! * (exp (-(4 * u)) * exp (u / 64)) := by
        rw [pow_succ]; ring
    _ ≤ u ^ (s + 1) * (1 / 2 : ℝ) ^ (s + 1) / s ! * exp (-u) := by gcongr
    _ = u ^ (s + 1) * exp (-u) * (1 / 2 : ℝ) ^ (s + 1) / s ! := by ring
    _ ≤ (exp u * (s + 1)!) * exp (-u) * (1 / 2 : ℝ) ^ (s + 1) / s ! := by gcongr
    _ = (s + 1) * (1 / 2 : ℝ) ^ (s + 1) * (exp u * exp (-u)) * ((s ! : ℝ) / s !) := by
        rw [hfact]; ring
    _ = (s + 1) * (1 / 2 : ℝ) ^ (s + 1) := by
        rw [← exp_add, add_neg_cancel, exp_zero, div_self hfs.ne']; ring

/-- (U3): the window `s/2 ≤ u ≤ 4s`. -/
lemma s215F_le_U3 (n s : ℕ) (hs : 12 ≤ s) {u : ℝ} (hu : u = n * (1 / 2 : ℝ) ^ s)
    (hu1 : (s : ℝ) / 2 ≤ u) (hu2 : u ≤ 4 * s) :
    s215F n s ≤ 2 ^ 100 * (s + 1) * (15 / 16 : ℝ) ^ s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hu0 : 0 < u := by linarith
  set Q1 := (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * 8 ^ 5 * (u / (4 * s)) ^ s *
    exp (1 + s - 3 * u / 4) with hQ1
  set Q2 := (u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(4 * u)) with hQ2
  have hQ10 : 0 ≤ Q1 := by positivity
  have hQ20 : 0 ≤ Q2 := by positivity
  unfold s215F
  rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun m => m + 6 ≤ s)]
  have ha : ∑ m ∈ (range (n + 1)).filter (fun m => m + 6 ≤ s), s215T n s m ≤
      Q1 * (2 ^ 81 * exp (u / 64)) + Q2 * (2 ^ 81 * exp (u / 64)) := by
    calc ∑ m ∈ (range (n + 1)).filter (fun m => m + 6 ≤ s), s215T n s m
        ≤ ∑ m ∈ (range (n + 1)).filter (fun m => m + 6 ≤ s),
            (Q1 * ((4 * s) ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2)) +
              Q2 * (u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2))) := by
          refine sum_le_sum fun m hm => ?_
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simp only [s215T, or_true, ↓reduceIte]; positivity
          · exact s215T_le_B n s m (by omega) hm0 (mem_filter.1 hm).2 hu hu1 hu2
      _ = Q1 * ∑ m ∈ (range (n + 1)).filter (fun m => m + 6 ≤ s),
              (4 * s) ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) +
            Q2 * ∑ m ∈ (range (n + 1)).filter (fun m => m + 6 ≤ s),
              u ^ m / m ! * (1 / 2 : ℝ) ^ (m ^ 2) := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
          gcongr
          · exact s215_msum _ (n + 1) (filter_subset _ _) (by positivity) (by linarith)
          · exact s215_msum _ (n + 1) (filter_subset _ _) hu0.le (by linarith)
  have hb : ∑ m ∈ (range (n + 1)).filter (fun m => ¬ m + 6 ≤ s), s215T n s m ≤
      exp (1 / 2) * (2 * s) * ((1 / 2 : ℝ) ^ (s - 5) / (1 - 1 / 2)) := by
    calc ∑ m ∈ (range (n + 1)).filter (fun m => ¬ m + 6 ≤ s), s215T n s m
        ≤ ∑ m ∈ (range (n + 1)).filter (fun m => ¬ m + 6 ≤ s),
            exp (1 / 2) * (2 * s) * (1 / 2 : ℝ) ^ m := by
          refine sum_le_sum fun m hm => ?_
          have := (mem_filter.1 hm).2
          exact s215T_le_C n s m hs (by omega) (by omega) hu hu2
      _ ≤ ∑ m ∈ Ico (s - 5) (n + 1), exp (1 / 2) * (2 * s) * (1 / 2 : ℝ) ^ m := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro m hm
          simp only [mem_filter, mem_range] at hm
          simp only [mem_Ico]; omega
      _ = exp (1 / 2) * (2 * s) * ∑ m ∈ Ico (s - 5) (n + 1), (1 / 2 : ℝ) ^ m := by rw [mul_sum]
      _ ≤ _ := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  have hq1 := s215_Q1 s (by omega) hu0 hu2
  have hq2 := s215_Q2 s hu0.le
  set P := (15 / 16 : ℝ) ^ s with hP
  have hP0 : 0 ≤ P := by positivity
  have hP1 : (2048 / 2209 : ℝ) ^ s ≤ P := pow_le_pow_left₀ (by norm_num) (by norm_num) s
  have hP2 : (1 / 2 : ℝ) ^ (s + 1) ≤ P := by
    calc (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2) ^ s := pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega)
      _ ≤ P := pow_le_pow_left₀ (by norm_num) (by norm_num) s
  have hP3 : (1 / 2 : ℝ) ^ (s - 5) ≤ 32 * P := by
    have e : (1 / 2 : ℝ) ^ s = (1 / 2) ^ (s - 5) * (1 / 2) ^ 5 := by
      rw [← pow_add]; congr 1; omega
    have : (1 / 2 : ℝ) ^ s ≤ P := pow_le_pow_left₀ (by norm_num) (by norm_num) s
    rw [e] at this; norm_num at this; linarith
  have he := exp_one_lt_three.le
  have he2 := s215_exp_half
  have h1 : Q1 * (2 ^ 81 * exp (u / 64)) ≤ 2 ^ 81 * (8 ^ 5 * 3 * (2 * s) * P) := by
    calc Q1 * (2 ^ 81 * exp (u / 64)) = 2 ^ 81 * (Q1 * exp (u / 64)) := by ring
      _ ≤ 2 ^ 81 * (8 ^ 5 * exp 1 * (2 * s) * (2048 / 2209 : ℝ) ^ s) := by gcongr
      _ ≤ 2 ^ 81 * (8 ^ 5 * 3 * (2 * s) * P) := by gcongr
  have h2 : Q2 * (2 ^ 81 * exp (u / 64)) ≤ 2 ^ 81 * ((s + 1) * P) := by
    calc Q2 * (2 ^ 81 * exp (u / 64)) = 2 ^ 81 * (Q2 * exp (u / 64)) := by ring
      _ ≤ 2 ^ 81 * ((s + 1) * (1 / 2 : ℝ) ^ (s + 1)) := by gcongr
      _ ≤ 2 ^ 81 * ((s + 1) * P) := by gcongr
  have h3 : exp (1 / 2) * (2 * s) * ((1 / 2 : ℝ) ^ (s - 5) / (1 - 1 / 2)) ≤
      2 * (2 * s) * (64 * P) := by
    have : (1 / 2 : ℝ) ^ (s - 5) / (1 - 1 / 2) ≤ 64 * P := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_le_iff₀ (by norm_num)]; linarith
    gcongr
  have hsP : 0 ≤ (s : ℝ) * P := by positivity
  linarith

/-- The uniform bound: `F_s(n) ≤ 2^{100} (s+1) (15/16)^s` for `s ≥ 12` and every `n`. -/
lemma s215F_le_unif (n s : ℕ) (hs : 12 ≤ s) :
    s215F n s ≤ 2 ^ 100 * (s + 1) * (15 / 16 : ℝ) ^ s := by
  set u : ℝ := n * (1 / 2 : ℝ) ^ s with hu
  have hP : (0 : ℝ) ≤ (15 / 16 : ℝ) ^ s := by positivity
  rcases le_or_gt u (s / 2) with h1 | h1
  · refine (s215F_le_U1 n s (by omega) hu h1).trans ?_
    have : (3 / 4 : ℝ) ^ s ≤ (15 / 16) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have hs0 : (0 : ℝ) ≤ s := by positivity
    calc 2 ^ 82 * (s : ℝ) * (3 / 4 : ℝ) ^ s ≤ 2 ^ 82 * s * (15 / 16) ^ s := by gcongr
      _ ≤ 2 ^ 100 * (s + 1) * (15 / 16 : ℝ) ^ s := by nlinarith
  rcases le_or_gt u (4 * s) with h2 | h2
  · exact s215F_le_U3 n s hs hu h1.le h2
  · refine (s215F_le_U2 n s (by omega) hu h2.le).trans ?_
    have hs0 : (0 : ℝ) ≤ s := by positivity
    nlinarith

lemma s215F_nonneg (n s : ℕ) : 0 ≤ s215F n s :=
  sum_nonneg fun m _ => s215T_nonneg n s m

/-- For each fixed `s`, `F_s(n) → 0`. -/
lemma s215F_tendsto (s : ℕ) : Tendsto (fun n => s215F n s) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : ∀ n, s215F n 0 = 0 := fun n => by simp [s215F, s215T]
    simp only [this]; exact tendsto_const_nhds
  set c : ℝ := 31 / 64
  set C : ℝ := exp (1 / 2) * 2 ^ 81 * (1 / 2 : ℝ) ^ (s + 1) / s ! * (64 / 31) ^ (s + 1)
  have hX : (0 : ℝ) < (1 / 2 : ℝ) ^ s := by positivity
  have hu : Tendsto (fun n : ℕ => c * ((n : ℝ) * (1 / 2 : ℝ) ^ s)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hX).const_mul_atTop (by norm_num))
  have hg := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (s + 1)).comp hu
  have hup : Tendsto (fun n : ℕ => C * ((c * ((n : ℝ) * (1 / 2 : ℝ) ^ s)) ^ (s + 1) *
      exp (-(c * ((n : ℝ) * (1 / 2 : ℝ) ^ s))))) atTop (𝓝 0) := by
    simpa using hg.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => s215F_nonneg n s) fun n => ?_
  refine (s215F_le_A n s hs rfl).trans (le_of_eq ?_)
  set u : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ s
  have hexp : exp (-(u / 2)) * exp (u / 64) = exp (-(c * u)) := by
    rw [← exp_add]; congr 1; ring
  have hfs : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
  have h64 : (c * u) ^ (s + 1) * (64 / 31 : ℝ) ^ (s + 1) = u ^ (s + 1) := by
    rw [← mul_pow]; congr 1; ring
  calc exp (1 / 2) * ((u ^ s / s !) * u * (1 / 2 : ℝ) ^ (s + 1) * exp (-(u / 2))) *
        (2 ^ 81 * exp (u / 64))
      = exp (1 / 2) * 2 ^ 81 * (1 / 2 : ℝ) ^ (s + 1) / s ! * u ^ (s + 1) *
          (exp (-(u / 2)) * exp (u / 64)) := by rw [pow_succ u]; ring
    _ = C * ((c * u) ^ (s + 1) * exp (-(c * u))) := by
        rw [hexp, ← h64]; ring

/-- For large `s`, `C (s+1) (15/16)^s ≤ (31/32)^s`. -/
lemma s215_bound_le_geom (C : ℝ) : ∃ K0 : ℕ, ∀ s ≥ K0,
    C * ((s : ℝ) + 1) * (15 / 16 : ℝ) ^ s ≤ (31 / 32) ^ s := by
  set r : ℝ := 30 / 31
  have hr : |r| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
  have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr
  have ht : Tendsto (fun s : ℕ => C * ((s : ℝ) ^ 1 * r ^ s + (s : ℝ) ^ 0 * r ^ s))
      atTop (𝓝 0) := by
    simpa using (h1.add h0).const_mul C
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 1 (by norm_num))
  refine ⟨K0, fun s hs => ?_⟩
  have h := (hK0 s hs).le
  have heq : (15 / 16 : ℝ) ^ s = r ^ s * (31 / 32) ^ s := by rw [← mul_pow]; norm_num [r]
  have h9 : (0 : ℝ) ≤ (31 / 32) ^ s := by positivity
  rw [heq]
  calc C * ((s : ℝ) + 1) * (r ^ s * (31 / 32) ^ s)
      = (C * ((s : ℝ) ^ 1 * r ^ s + (s : ℝ) ^ 0 * r ^ s)) * (31 / 32) ^ s := by ring
    _ ≤ 1 * (31 / 32) ^ s := by gcongr
    _ = (31 / 32) ^ s := one_mul _

/-- The tail `s ≥ K` of the sum is small uniformly in `n`. -/
lemma s215_tail_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, ∑ s ∈ (range (n + 1)).filter (K ≤ ·), s215F n s ≤ δ := by
  obtain ⟨K0, hK0⟩ := s215_bound_le_geom (2 ^ 100)
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 <|
    (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 31 / 32 by norm_num) (by norm_num))).2 (δ / 32) (by positivity)
  refine ⟨max (max K0 K1) 12, fun n => ?_⟩
  set K := max (max K0 K1) 12
  have hsub : (range (n + 1)).filter (K ≤ ·) ⊆ Ico K (n + 1) := by
    intro k hk
    simp only [mem_filter, mem_range] at hk
    simp only [mem_Ico]; omega
  have hK1' := hK1 K (by omega)
  calc ∑ s ∈ (range (n + 1)).filter (K ≤ ·), s215F n s
      ≤ ∑ s ∈ (range (n + 1)).filter (K ≤ ·), (31 / 32 : ℝ) ^ s := by
        refine sum_le_sum fun s hs => ?_
        simp only [mem_filter] at hs
        exact (s215F_le_unif n s (by omega)).trans (hK0 s (by omega))
    _ ≤ ∑ s ∈ Ico K (n + 1), (31 / 32 : ℝ) ^ s :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (31 / 32 : ℝ) ^ K / (1 - 31 / 32) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ ≤ δ := by rw [div_le_iff₀ (by norm_num)]; linarith

/-- **The first-moment sum of S215(b) tends to `0`.** -/
theorem s215_tot_tendsto_zero : Tendsto s215Tot atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (sum_nonneg fun s _ => s215F_nonneg n s), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := s215_tail_le (show 0 < ε / 2 by positivity)
  have hhead : Tendsto (fun n : ℕ => ∑ s ∈ range K, s215F n s) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range K) fun s _ => s215F_tendsto s
  filter_upwards [(tendsto_order.1 hhead).2 (ε / 2) (by positivity)] with n hn
  have hsplit : s215Tot n ≤ ∑ s ∈ range K, s215F n s +
      ∑ s ∈ (range (n + 1)).filter (K ≤ ·), s215F n s := by
    unfold s215Tot
    rw [← sum_filter_not_add_sum_filter (range (n + 1)) (K ≤ ·)]
    refine add_le_add_left (sum_le_sum_of_subset_of_nonneg ?_
      fun s _ _ => s215F_nonneg n s) _
    intro s hs
    simp only [mem_filter, mem_range, not_le] at hs
    exact mem_range.2 hs.2
  linarith [hK n]

end

end Modal.Random
