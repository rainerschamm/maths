import Maths.Random.S091Leaves

/-!
# S106, S145: the sums

The analysis for the event of three clusters (`s106Phi`). For sizes `a = (a₀, a₁, a₂)` with
`x_i = 2^{-a_i}`, `u_i = n x_i`, `m = n - ∑ a_i`, `Y = (1 - x₂)² (1 - x₀)(1 - x₁)` and
`λ = m x₂ / Y` (`≈ u₂`, the mean of `|R|`):

* the sum over `r = |R|` is at most `4 e^{-u₀-u₁} Θ`, `Θ = e^{-u₂} ∑_r π(λ, r) min(1, N₂)`
  (the binomial weights are at most Poisson weights);
* `Θ ≤ 1`; `Θ ≤ T(K) = 40·2^{-(2K-1)}/√(2π(2K-1)) + 2e^{-1.9K} + 8K(3/2)^{2K} e^{-4L}`
  (the book's `T_b`, the case `λ > 1.9K`, and `T_a`: two leaves with `x₁ + x₂ ≤ 2K-2` have
  `u_{x₁} + u_{x₂} ≥ 4u_K ≥ 4L`); and `Θ ≤ 2 (eλ/(2K₁))^{2K₁}` when `eλ ≤ K₁` (no room for the
  leaves).
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section poisson2

/-- `π(λ, r+1) = π(λ, r) λ/(r+1)`. -/
lemma s106_pi_succ (x : ℝ) (r : ℕ) : s091pi x (r + 1) = s091pi x r * (x / (r + 1)) := by
  unfold s091pi
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **A Poisson tail**: if `20 λ ≤ 19 (M + 1)`, then `∑_{r ∈ S, r ≥ M} π(λ, r) ≤ 20 π(λ, M)`. -/
lemma s106_tail {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : 20 * x ≤ 19 * ((M : ℝ) + 1)) (S : Finset ℕ)
    (hS : ∀ r ∈ S, M ≤ r) : ∑ r ∈ S, s091pi x r ≤ 20 * s091pi x M := by
  have hstep : ∀ i : ℕ, s091pi x (M + i) ≤ s091pi x M * (19 / 20 : ℝ) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc, s106_pi_succ, pow_succ]
      have h1 : x / ((M + i : ℕ) + 1 : ℝ) ≤ 19 / 20 := by
        rw [div_le_iff₀ (by positivity)]; push_cast
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith
      have h0 : 0 ≤ s091pi x (M + i) := s091pi_nonneg hx _
      calc s091pi x (M + i) * (x / ((M + i : ℕ) + 1 : ℝ)) ≤ s091pi x (M + i) * (19 / 20) :=
            mul_le_mul_of_nonneg_left h1 h0
        _ ≤ s091pi x M * (19 / 20 : ℝ) ^ i * (19 / 20) := by
            exact mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = _ := by ring
  have hpi0 := s091pi_nonneg hx M
  calc ∑ r ∈ S, s091pi x r ≤ ∑ r ∈ S, s091pi x M * (20 / 19 : ℝ) ^ M * (19 / 20 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (hS r hr)
        refine (hstep i).trans (le_of_eq ?_)
        rw [pow_add]
        have : (20 / 19 : ℝ) ^ M * (19 / 20 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
        calc s091pi x M * (19 / 20 : ℝ) ^ i
            = s091pi x M * ((20 / 19 : ℝ) ^ M * (19 / 20 : ℝ) ^ M) * (19 / 20 : ℝ) ^ i := by
              rw [this, mul_one]
          _ = _ := by ring
    _ = s091pi x M * (20 / 19 : ℝ) ^ M * ∑ r ∈ S, (19 / 20 : ℝ) ^ r := by rw [Finset.mul_sum]
    _ ≤ s091pi x M * (20 / 19 : ℝ) ^ M * ((19 / 20 : ℝ) ^ M / (1 - 19 / 20)) :=
        mul_le_mul_of_nonneg_left (s091_geom_le S M hS (by norm_num) (by norm_num))
          (by positivity)
    _ = 20 * s091pi x M := by
        have : (20 / 19 : ℝ) ^ M * (19 / 20 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
        calc s091pi x M * (20 / 19 : ℝ) ^ M * ((19 / 20 : ℝ) ^ M / (1 - 19 / 20))
            = s091pi x M * ((20 / 19 : ℝ) ^ M * (19 / 20 : ℝ) ^ M) * 20 := by ring
          _ = _ := by rw [this]; ring

/-- `e^{-λ} π(λ, M) ≤ 2^{-M}/√(2πM)`. -/
lemma s106_pi_two {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : 1 ≤ M) :
    Real.exp (-x) * s091pi x M ≤ (1 / 2 : ℝ) ^ M * (1 / √(2 * Real.pi * M)) := by
  have h := s091pi_le_stirling (x := 2 * x) (by positivity) hM
  have heq : Real.exp (-x) * s091pi x M = (1 / 2 : ℝ) ^ M * s091pi (2 * x) M := by
    unfold s091pi
    rw [mul_pow, show Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) by
      rw [← Real.exp_add]; ring_nf]
    have : (1 / 2 : ℝ) ^ M * 2 ^ M = 1 := by rw [← mul_pow]; norm_num
    field_simp
    rw [mul_assoc, this, mul_one]
  rw [heq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `e^{-λ} π(λ, r) 3^r ≤ (3/2)^r`. -/
lemma s106_pi_three {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    Real.exp (-x) * s091pi x r * 3 ^ r ≤ (3 / 2 : ℝ) ^ r := by
  have h := s091pi_le_one (x := 2 * x) (by positivity) r
  have heq : Real.exp (-x) * s091pi x r * 3 ^ r = (3 / 2 : ℝ) ^ r * s091pi (2 * x) r := by
    unfold s091pi
    rw [mul_pow, show Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) by
      rw [← Real.exp_add]; ring_nf, div_pow]
    field_simp
  rw [heq]
  calc (3 / 2 : ℝ) ^ r * s091pi (2 * x) r ≤ (3 / 2 : ℝ) ^ r * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_one _

end poisson2

section N2

lemma s106N2_zero {K1 r : ℕ} (hr : r < 2 * K1) (N : ℕ) : s106N2 K1 r N = 0 := by
  unfold s106N2
  refine Finset.sum_eq_zero fun x1 hx1 => ?_
  rw [Finset.sum_eq_zero fun x2 hx2 => ?_, mul_zero]
  have h1 := Finset.mem_range.1 hx1
  have h2 := Finset.mem_range.1 hx2
  rw [if_neg (by omega), mul_zero]

lemma s106N2_le {K1 r N : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x1 x2, K1 ≤ x1 → K1 ≤ x2 → x1 + x2 ≤ r →
      ((1 - (1 / 2 : ℝ) ^ x1) * (1 - (1 / 2 : ℝ) ^ x2)) ^ N ≤ B) :
    s106N2 K1 r N ≤ 3 ^ r * B := by
  unfold s106N2
  calc _ ≤ ∑ x1 ∈ range (r + 1), (r.choose x1 : ℝ) * ∑ x2 ∈ range (r - x1 + 1),
        ((r - x1).choose x2 : ℝ) * B := by
        refine Finset.sum_le_sum fun x1 hx1 => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x2 hx2 => mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        have h1 := Finset.mem_range.1 hx1
        have h2 := Finset.mem_range.1 hx2
        split_ifs with h
        · exact hB x1 x2 h.1 h.2 (by omega)
        · exact hB0
    _ = 3 ^ r * B := by
        have h2 : ∀ x1 ∈ range (r + 1), ∑ x2 ∈ range (r - x1 + 1), ((r - x1).choose x2 : ℝ) * B =
            2 ^ (r - x1) * B := by
          intro x1 _
          rw [← Finset.sum_mul]
          congr 1
          have := (add_pow (1 : ℝ) 1 (r - x1)).symm
          simp only [one_pow, one_mul, mul_one] at this
          rw [this]; norm_num
        rw [Finset.sum_congr rfl fun x1 hx1 => by rw [h2 x1 hx1]]
        have := (add_pow (1 : ℝ) 2 r)
        simp only [one_pow, one_mul] at this
        rw [show (3 : ℝ) = 1 + 2 by norm_num, this, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x1 _ => by ring

/-- Two leaves with `x₁ + x₂ ≤ 2K - 2`: `((1-2^{-x₁})(1-2^{-x₂}))^N ≤ 2 e^{-4L}`. -/
lemma s106_two_leaves {n K K1 N x1 x2 : ℕ} {L τ : ℝ} (hn : 1 ≤ n)
    (huK : L ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K) (hL : 0 ≤ L)
    (hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ) (hN : ((n : ℝ) - N) * (2 * τ / n) ≤ Real.log 2)
    (h1 : K1 ≤ x1) (h2 : K1 ≤ x2) (h12 : x1 + x2 + 2 ≤ 2 * K) :
    ((1 - (1 / 2 : ℝ) ^ x1) * (1 - (1 / 2 : ℝ) ^ x2)) ^ N ≤ 2 * Real.exp (-(4 * L)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set a := (1 / 2 : ℝ) ^ x1
  set c := (1 / 2 : ℝ) ^ x2
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  have ha : a ≤ τ / n := by
    rw [le_div_iff₀ hnpos]
    have : a ≤ (1 / 2 : ℝ) ^ K1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    nlinarith
  have hc : c ≤ τ / n := by
    rw [le_div_iff₀ hnpos]
    have : c ≤ (1 / 2 : ℝ) ^ K1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    nlinarith
  -- `n (a + c) ≥ 4L`
  have hac : 4 * L ≤ n * (a + c) := by
    have hprod : 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ K) ^ 2 ≤ (n * a) * (n * c) := by
      have : (1 / 2 : ℝ) ^ (2 * K) * 4 ≤ a * c := by
        rw [show a * c = (1 / 2 : ℝ) ^ (x1 + x2) by rw [pow_add]]
        have : (1 / 2 : ℝ) ^ (2 * K) * 4 = (1 / 2 : ℝ) ^ (2 * K - 2) := by
          obtain ⟨j, hj⟩ : ∃ j, 2 * K = j + 2 := ⟨2 * K - 2, by omega⟩
          rw [hj, Nat.add_sub_cancel, pow_add]; ring
        rw [this]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hK2 : ((n : ℝ) * (1 / 2 : ℝ) ^ K) ^ 2 = n ^ 2 * (1 / 2 : ℝ) ^ (2 * K) := by
        rw [mul_pow, ← pow_mul, mul_comm K 2]
      rw [hK2]; nlinarith
    have hL2 : 4 * L ^ 2 ≤ 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ K) ^ 2 := by
      have := pow_le_pow_left₀ hL huK 2; linarith
    have hs : 16 * L ^ 2 ≤ ((n : ℝ) * (a + c)) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) * a - n * c)]
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ (n : ℝ) * (a + c) := by positivity
    nlinarith
  have hexp : ((1 - a) * (1 - c)) ^ N ≤ Real.exp (-((a + c) * N)) := by
    have h1a : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    have h1c : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc1 : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ((1 - a) * (1 - c)) ^ N ≤ (Real.exp (-a) * Real.exp (-c)) ^ N :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
            (mul_le_mul h1a h1c (by linarith) (Real.exp_pos _).le) N
      _ = Real.exp (-((a + c) * N)) := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]; ring_nf
  refine hexp.trans ?_
  have hsmall : ((n : ℝ) - N) * (a + c) ≤ Real.log 2 := by
    rcases le_total (N : ℝ) n with h | h
    · refine le_trans ?_ hN
      have hac2 : a + c ≤ 2 * τ / n := by rw [mul_div_assoc]; linarith
      exact mul_le_mul_of_nonneg_left hac2 (by linarith)
    · have : ((n : ℝ) - N) * (a + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  calc Real.exp (-((a + c) * N)) ≤ Real.exp (Real.log 2 + -(4 * L)) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = 2 * Real.exp (-(4 * L)) := by rw [Real.exp_add, Real.exp_log two_pos]

end N2

section theta

/-- `Θ = e^{-u₂} ∑_r π(λ, r) min(1, N₂(r, m - r))`. -/
noncomputable def s106Θ (K1 m : ℕ) (u2 lam : ℝ) : ℝ :=
  Real.exp (-u2) * ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r))

/-- `T(K)`. -/
noncomputable def s106TK (K : ℕ) (L : ℝ) : ℝ :=
  40 * ((1 / 2 : ℝ) ^ (2 * K - 1) * (1 / √(2 * Real.pi * (2 * K - 1 : ℕ)))) +
    2 * Real.exp (-(19 / 10 * K)) + 8 * K * ((3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L)))

lemma s106Θ_le_one {K1 m : ℕ} {u2 lam : ℝ} (hu : 0 ≤ u2) (hl : 0 ≤ lam) :
    s106Θ K1 m u2 lam ≤ 1 := by
  unfold s106Θ
  have h1 : Real.exp (-u2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) ≤ 1 :=
    (Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (s091pi_nonneg hl r)
      (min_le_left _ _)).trans (s091pi_sum_le hl _)
  have h3 : 0 ≤ ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (s091pi_nonneg hl r)
      (le_min zero_le_one (s106N2_nonneg _ _ _))
  nlinarith [Real.exp_pos (-u2)]

lemma s106Θ_nonneg {K1 m : ℕ} {u2 lam : ℝ} (hl : 0 ≤ lam) : 0 ≤ s106Θ K1 m u2 lam := by
  unfold s106Θ
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun r _ => mul_nonneg
    (s091pi_nonneg hl r) (le_min zero_le_one (s106N2_nonneg _ _ _)))

/-- **`Θ ≤ T(K)`.** -/
lemma s106Θ_le_T {K K1 m : ℕ} {u2 lam L : ℝ} (hK : 1 ≤ K) (hl : 0 ≤ lam)
    (hul : Real.exp (-u2) ≤ 2 * Real.exp (-lam))
    (hN2 : ∀ r, r ≤ m → r + 2 ≤ 2 * K →
      s106N2 K1 r (m - r) ≤ 3 ^ r * (2 * Real.exp (-(4 * L)))) :
    s106Θ K1 m u2 lam ≤ s106TK K L := by
  unfold s106Θ s106TK
  set f : ℕ → ℝ := fun r => s091pi lam r * min 1 (s106N2 K1 r (m - r))
  have hf0 : ∀ r, 0 ≤ f r := fun r => mul_nonneg (s091pi_nonneg hl r)
    (le_min zero_le_one (s106N2_nonneg _ _ _))
  have hE0 : 0 ≤ Real.exp (-u2) := (Real.exp_pos _).le
  rw [← Finset.sum_filter_add_sum_filter_not (range (m + 1)) (fun r => r + 2 ≤ 2 * K), mul_add]
  have hA : Real.exp (-u2) * ∑ r ∈ (range (m + 1)).filter (fun r => r + 2 ≤ 2 * K), f r ≤
      8 * K * ((3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L))) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _r ∈ range (2 * K), 4 * ((3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L))) := by
          refine (Finset.sum_le_sum fun r hr => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr => Finset.mem_range.2 (by have := (Finset.mem_filter.1 hr).2; omega))
            (fun _ _ _ => by positivity))
          have hr2 := (Finset.mem_filter.1 hr).2
          have h1 : f r ≤ s091pi lam r * (3 ^ r * (2 * Real.exp (-(4 * L)))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hN2 r (Nat.lt_succ_iff.1
              (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)) hr2)) (s091pi_nonneg hl r)
          have h3 := s106_pi_three hl r
          have h4 : (3 / 2 : ℝ) ^ r ≤ (3 / 2 : ℝ) ^ (2 * K) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc Real.exp (-u2) * f r ≤ 2 * Real.exp (-lam) *
                (s091pi lam r * (3 ^ r * (2 * Real.exp (-(4 * L))))) :=
                mul_le_mul hul h1 (hf0 r) (by positivity)
            _ = 4 * (Real.exp (-lam) * s091pi lam r * 3 ^ r) * Real.exp (-(4 * L)) := by ring
            _ ≤ 4 * (3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L)) := by gcongr; exact h3.trans h4
            _ = _ := by ring
      _ = _ := by simp; ring
  have hB : Real.exp (-u2) * ∑ r ∈ (range (m + 1)).filter (fun r => ¬ r + 2 ≤ 2 * K), f r ≤
      40 * ((1 / 2 : ℝ) ^ (2 * K - 1) * (1 / √(2 * Real.pi * (2 * K - 1 : ℕ)))) +
        2 * Real.exp (-(19 / 10 * K)) := by
    have hsum : ∑ r ∈ (range (m + 1)).filter (fun r => ¬ r + 2 ≤ 2 * K), f r ≤
        ∑ r ∈ (range (m + 1)).filter (fun r => ¬ r + 2 ≤ 2 * K), s091pi lam r :=
      Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (s091pi_nonneg hl r) (min_le_left _ _)
    rcases le_or_gt (20 * lam) (19 * ((2 * K - 1 : ℕ) + 1 : ℝ)) with hlam | hlam
    · have ht := s106_tail hl hlam ((range (m + 1)).filter (fun r => ¬ r + 2 ≤ 2 * K))
        (fun r hr => by have := (Finset.mem_filter.1 hr).2; omega)
      have h2 := s106_pi_two hl (M := 2 * K - 1) (by omega)
      have h0 : 0 ≤ 2 * Real.exp (-(19 / 10 * (K : ℝ))) := by positivity
      calc _ ≤ 2 * Real.exp (-lam) * (20 * s091pi lam (2 * K - 1)) :=
            mul_le_mul hul (hsum.trans ht) (Finset.sum_nonneg fun r _ => hf0 r) (by positivity)
        _ = 40 * (Real.exp (-lam) * s091pi lam (2 * K - 1)) := by ring
        _ ≤ _ := by nlinarith
    · have hlam' : 19 / 10 * (K : ℝ) ≤ lam := by
        have : ((2 * K - 1 : ℕ) : ℝ) + 1 = 2 * K := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this] at hlam; linarith
      have hs1 : ∑ r ∈ (range (m + 1)).filter (fun r => ¬ r + 2 ≤ 2 * K), f r ≤ 1 :=
        hsum.trans (s091pi_sum_le hl _)
      have h0 : 0 ≤ 40 * ((1 / 2 : ℝ) ^ (2 * K - 1) * (1 / √(2 * Real.pi * (2 * K - 1 : ℕ)))) := by
        positivity
      calc _ ≤ 2 * Real.exp (-lam) * 1 :=
            mul_le_mul hul hs1 (Finset.sum_nonneg fun r _ => hf0 r) (by positivity)
        _ ≤ 2 * Real.exp (-(19 / 10 * (K : ℝ))) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
              (by norm_num)
        _ ≤ _ := by linarith
  linarith

/-- **No room for the leaves**: if `e λ ≤ K₁`, then `Θ ≤ 2 (eλ/(2K₁))^{2K₁}`. -/
lemma s106Θ_small {K1 m : ℕ} {u2 lam : ℝ} (hK1 : 1 ≤ K1) (hu : 0 ≤ u2) (hl : 0 ≤ lam)
    (hsm : Real.exp 1 * lam ≤ K1) :
    s106Θ K1 m u2 lam ≤ 2 * (Real.exp 1 * lam / (2 * K1)) ^ (2 * K1) := by
  unfold s106Θ
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast hK1
  set ρ := Real.exp 1 * lam / (2 * K1)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : Real.exp (-u2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hterm : ∀ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) ≤
      if 2 * K1 ≤ r then ρ ^ r else 0 := by
    intro r _
    split_ifs with hr
    · have hr1 : 1 ≤ r := by omega
      have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
      refine (mul_le_of_le_one_right (s091pi_nonneg hl r) (min_le_left _ _)).trans
        ((s091pi_le_pow hl hr1).trans (pow_le_pow_left₀ (by positivity) ?_ r))
      rw [div_le_div_iff₀ hrpos (by positivity)]
      have : (2 * K1 : ℝ) ≤ r := by exact_mod_cast hr
      have : 0 ≤ Real.exp 1 * lam := by positivity
      nlinarith
    · push Not at hr
      rw [s106N2_zero hr, min_eq_right zero_le_one, mul_zero]
  have hsum : ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) ≤
      2 * ρ ^ (2 * K1) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter]
    refine (s091_geom_le _ (2 * K1) (fun r hr => (Finset.mem_filter.1 hr).2) hρ0
      (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ ρ ^ (2 * K1) := by positivity
    nlinarith
  have h3 : 0 ≤ ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (s091pi_nonneg hl r)
      (le_min zero_le_one (s106N2_nonneg _ _ _))
  calc _ ≤ 1 * (2 * ρ ^ (2 * K1)) := mul_le_mul h1 hsum h3 zero_le_one
    _ = _ := one_mul _

end theta

section phi

/-- `λ = m x₂ / Y`. -/
noncomputable def s106lam (n : ℕ) (a : Fin 3 → ℕ) : ℝ :=
  ((n - ∑ i, a i : ℕ) : ℝ) * (1 / 2 : ℝ) ^ a 2 / s106Ya a

lemma s106Ya_eq (a : Fin 3 → ℕ) : s106Ya a = (1 - (1 / 2 : ℝ) ^ a 2) ^ 2 *
    ((1 - (1 / 2 : ℝ) ^ a 0) * (1 - (1 / 2 : ℝ) ^ a 1)) := by
  unfold s106Ya; rw [Fin.prod_univ_three]; ring

/-- **The sum over `r`**: `Φ(a) ≤ 2^{-D} · 4 e^{-u₀-u₁} Θ`, with the facts about `λ`. -/
lemma s106_Phi_le {n K1 : ℕ} {τ : ℝ} (hn : 1 ≤ n) (Dh : Finset (Fin 3 × Fin 3))
    (a : Fin 3 → ℕ) (ha : ∀ i, K1 ≤ a i) (hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ)
    (ht : ∑ i, a i ≤ n) (hsm : 9 * (∑ i, a i : ℕ) * τ / n + 8 * τ ^ 2 / n ≤ Real.log 2)
    (hτn : 8 * τ ≤ n) :
    0 ≤ s106lam n a ∧ s106lam n a ≤ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ a 2) ∧
      Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 2)) ≤ 2 * Real.exp (-s106lam n a) ∧
      s106Phi n K1 Dh a ≤ (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) *
        (4 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1)) *
          s106Θ K1 (n - ∑ i, a i) ((n : ℝ) * (1 / 2 : ℝ) ^ a 2) (s106lam n a)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set m := n - ∑ i, a i with hm
  set x : Fin 3 → ℝ := fun i => (1 / 2 : ℝ) ^ a i with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; positivity
  have hxτ : ∀ i, x i ≤ τ / n := fun i => by
    rw [le_div_iff₀ hnpos]
    have : x i ≤ (1 / 2 : ℝ) ^ K1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (ha i)
    nlinarith
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ
  have hxs : ∀ i, x i ≤ 1 / 8 := fun i => by
    refine (hxτ i).trans ?_
    rw [div_le_iff₀ hnpos]; linarith
  set Y := s106Ya a with hY
  have hYeq : Y = (1 - x 2) ^ 2 * ((1 - x 0) * (1 - x 1)) := s106Ya_eq a
  have h1Y : 1 - Y ≤ 2 * x 2 + x 0 + x 1 := by
    rw [hYeq]; have := hxs 0; have := hxs 1; have := hxs 2
    have := hx0 0; have := hx0 1; have := hx0 2
    nlinarith [mul_nonneg (hx0 0) (hx0 1), mul_nonneg (hx0 2) (hx0 2),
      mul_nonneg (mul_nonneg (hx0 2) (hx0 2)) (hx0 0)]
  have hYhalf : 1 / 2 ≤ Y := by
    have := hxs 0; have := hxs 1; have := hxs 2; linarith
  have hYle : Y ≤ 1 := by
    rw [hYeq]
    have h01 : ∀ i, 0 ≤ 1 - x i ∧ 1 - x i ≤ 1 := fun i => ⟨by linarith [hxs i], by
      linarith [hx0 i]⟩
    have := mul_le_one₀ (h01 0).2 (h01 1).1 (h01 1).2
    have := pow_le_one₀ (h01 2).1 (h01 2).2 (n := 2)
    exact mul_le_one₀ this (mul_nonneg (h01 0).1 (h01 1).1) (by assumption)
  have hYpos : 0 < Y := by linarith
  set lam := s106lam n a with hlam
  have hlamdef : lam = (m : ℝ) * x 2 / Y := rfl
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmn' : (n : ℝ) - m = (∑ i, a i : ℕ) := by
    rw [hm, Nat.cast_sub ht]; ring
  have hlam0 : 0 ≤ lam := by rw [hlamdef]; exact div_nonneg (mul_nonneg hm0 (hx0 2)) hYpos.le
  -- `m x₂ (1/Y - 1) ≤ 8τ²/n`
  have hcorr : (m : ℝ) * x 2 / Y - m * x 2 ≤ 8 * τ ^ 2 / n := by
    have e1 : (m : ℝ) * x 2 / Y - m * x 2 = (m * x 2) * ((1 - Y) / Y) := by field_simp
    rw [e1]
    have hmx : (m : ℝ) * x 2 ≤ τ := by
      calc (m : ℝ) * x 2 ≤ n * (τ / n) := mul_le_mul hmn (hxτ 2) (hx0 2) hnpos.le
        _ = τ := by field_simp
    have hq : (1 - Y) / Y ≤ 8 * τ / n := by
      rw [div_le_iff₀ hYpos]
      have : 2 * x 2 + x 0 + x 1 ≤ 4 * (τ / n) := by linarith [hxτ 0, hxτ 1, hxτ 2]
      have hτn' : 0 ≤ 8 * τ / n := by positivity
      have h5 := mul_le_mul_of_nonneg_left hYhalf hτn'
      have h6 : 8 * τ / n * (1 / 2) = 4 * (τ / n) := by ring
      linarith
    calc (m : ℝ) * x 2 * ((1 - Y) / Y) ≤ τ * (8 * τ / n) :=
          mul_le_mul hmx hq (div_nonneg (by linarith) hYpos.le) hτ0
      _ = 8 * τ ^ 2 / n := by ring
  have hτ2 : 0 ≤ 8 * τ ^ 2 / n := by positivity
  have h9 : 0 ≤ 9 * (∑ i, a i : ℕ) * τ / n := by positivity
  refine ⟨hlam0, ?_, ?_, ?_⟩
  · rw [hlamdef, div_le_iff₀ hYpos]
    have : (m : ℝ) * x 2 ≤ n * x 2 := mul_le_mul_of_nonneg_right hmn (hx0 2)
    have hx2 : x 2 = (1 / 2 : ℝ) ^ a 2 := rfl
    rw [← hx2]
    have hnx : 0 ≤ (n : ℝ) * x 2 := mul_nonneg hnpos.le (hx0 2)
    nlinarith [mul_le_mul_of_nonneg_left hYhalf hnx]
  · -- `λ - u₂ ≤ log 2`
    have hlu : lam - n * x 2 ≤ Real.log 2 := by
      have : (m : ℝ) * x 2 ≤ n * x 2 := mul_le_mul_of_nonneg_right hmn (hx0 2)
      rw [hlamdef]; linarith
    calc Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 2)) ≤ Real.exp (Real.log 2 + -lam) :=
          Real.exp_le_exp.2 (by simp only [hx] at hlu; linarith)
      _ = 2 * Real.exp (-lam) := by rw [Real.exp_add, Real.exp_log two_pos]
  · -- the sum over `r`
    unfold s106Phi s106Θ
    rw [← hm]
    have hterm : ∀ r ∈ range (m + 1), ((m.choose r : ℕ) : ℝ) *
        ((1 / 2 : ℝ) ^ (a 2 * r + ∑ e ∈ Dh, a e.1 * a e.2) * Y ^ (m - r) *
          min 1 (s106N2 K1 r (m - r))) ≤
        (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) * (Y ^ m * Real.exp lam) *
          (s091pi lam r * min 1 (s106N2 K1 r (m - r))) := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have hmin0 : 0 ≤ min 1 (s106N2 K1 r (m - r)) := le_min zero_le_one (s106N2_nonneg _ _ _)
      have hc : ((m.choose r : ℕ) : ℝ) ≤ (m : ℝ) ^ r / r ! := s091_choose_le m r
      have hYr : Y ^ (m - r) = Y ^ m / Y ^ r := by
        rw [eq_div_iff (pow_pos hYpos r).ne', ← pow_add, Nat.sub_add_cancel hrm]
      have hpi : (m : ℝ) ^ r / r ! * x 2 ^ r * (Y ^ m / Y ^ r) = Y ^ m * Real.exp lam *
          s091pi lam r := by
        have he : Real.exp lam * Real.exp (-lam) = 1 := by rw [← Real.exp_add]; simp
        have h1 : Y ^ m * Real.exp lam * s091pi lam r = Y ^ m * (lam ^ r / r !) *
            (Real.exp lam * Real.exp (-lam)) := by unfold s091pi; ring
        rw [h1, he, mul_one, hlamdef, div_pow, mul_pow]
        field_simp
      calc ((m.choose r : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (a 2 * r + ∑ e ∈ Dh, a e.1 * a e.2) *
            Y ^ (m - r) * min 1 (s106N2 K1 r (m - r)))
          = (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) * ((((m.choose r : ℕ) : ℝ) * x 2 ^ r *
            Y ^ (m - r)) * min 1 (s106N2 K1 r (m - r))) := by
            rw [pow_add, show (1 / 2 : ℝ) ^ (a 2 * r) = x 2 ^ r by simp only [hx]; rw [pow_mul]]
            ring
        _ ≤ (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) * (((m : ℝ) ^ r / r ! * x 2 ^ r *
            Y ^ (m - r)) * min 1 (s106N2 K1 r (m - r))) := by
            gcongr
        _ = _ := by rw [hYr, hpi]; ring
    have hYm : Y ^ m * Real.exp lam ≤ 4 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 +
        (n : ℝ) * (1 / 2 : ℝ) ^ a 1)) * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 2)) := by
      have hY1 : Y ≤ Real.exp (-(2 * x 2 + x 0 + x 1)) := by
        have e : ∀ i, 1 - x i ≤ Real.exp (-x i) := fun i => by
          linarith [Real.add_one_le_exp (-x i)]
        have p : ∀ i, 0 ≤ 1 - x i := fun i => by linarith [hxs i]
        rw [hYeq, show -(2 * x 2 + x 0 + x 1) = -x 2 + -x 2 + (-x 0 + -x 1) by ring,
          Real.exp_add, Real.exp_add, Real.exp_add, sq]
        exact mul_le_mul (mul_le_mul (e 2) (e 2) (p 2) (Real.exp_pos _).le)
          (mul_le_mul (e 0) (e 1) (p 1) (Real.exp_pos _).le) (mul_nonneg (p 0) (p 1))
          (by positivity)
      have hYm' : Y ^ m ≤ Real.exp (-(2 * x 2 + x 0 + x 1) * m) := by
        rw [mul_comm, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ hYpos.le hY1 m
      have hexp : -(2 * x 2 + x 0 + x 1) * m + lam ≤ Real.log 4 +
          (-((n : ℝ) * x 0 + n * x 1) + -(n * x 2)) := by
        have hsum3 : ((n : ℝ) - m) * (x 0 + x 1 + x 2) ≤ 9 * (∑ i, a i : ℕ) * τ / n := by
          rw [hmn']
          have : x 0 + x 1 + x 2 ≤ 3 * (τ / n) := by linarith [hxτ 0, hxτ 1, hxτ 2]
          calc ((∑ i, a i : ℕ) : ℝ) * (x 0 + x 1 + x 2) ≤ (∑ i, a i : ℕ) * (3 * (τ / n)) :=
                mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
            _ ≤ 9 * (∑ i, a i : ℕ) * τ / n := by
                rw [mul_div_assoc]; have := Nat.cast_nonneg (α := ℝ) (∑ i, a i)
                nlinarith [div_nonneg hτ0 hnpos.le]
        have hl4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        rw [hl4]
        have := hcorr
        rw [← hlamdef] at this
        nlinarith
      calc Y ^ m * Real.exp lam ≤ Real.exp (-(2 * x 2 + x 0 + x 1) * m) * Real.exp lam :=
            mul_le_mul_of_nonneg_right hYm' (Real.exp_pos _).le
        _ = Real.exp (-(2 * x 2 + x 0 + x 1) * m + lam) := by rw [← Real.exp_add]
        _ ≤ Real.exp (Real.log 4 + (-((n : ℝ) * x 0 + n * x 1) + -(n * x 2))) :=
            Real.exp_le_exp.2 hexp
        _ = _ := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
            simp only [hx]; ring
    have hS0 : 0 ≤ ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) :=
      Finset.sum_nonneg fun r _ => mul_nonneg (s091pi_nonneg hlam0 r)
        (le_min zero_le_one (s106N2_nonneg _ _ _))
    calc _ ≤ ∑ r ∈ range (m + 1), (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) *
          (Y ^ m * Real.exp lam) * (s091pi lam r * min 1 (s106N2 K1 r (m - r))) :=
          Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) * (Y ^ m * Real.exp lam) *
          ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) * (4 * Real.exp (-((n : ℝ) *
          (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1)) *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 2))) *
          ∑ r ∈ range (m + 1), s091pi lam r * min 1 (s106N2 K1 r (m - r)) := by
          gcongr
      _ = _ := by ring

end phi

section helpers

/-- `2^a π(u/2, a) ≤ (e u/a)^a`. -/
lemma s106_two_pi_le {u : ℝ} (hu : 0 ≤ u) {a : ℕ} (ha : 1 ≤ a) :
    2 ^ a * s091pi (u / 2) a ≤ (Real.exp 1 * u / a) ^ a := by
  have h := s091pi_le_pow (x := u / 2) (by positivity) ha
  calc 2 ^ a * s091pi (u / 2) a ≤ 2 ^ a * (Real.exp 1 * (u / 2) / a) ^ a :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- `(e u/a)^a ≤ (e u/K₁)^{K₁}` for `a ≥ K₁ ≥ 1`, `e u ≤ K₁`. -/
lemma s106_pow_mono {u : ℝ} (hu : 0 ≤ u) {a K1 : ℕ} (hK1 : 1 ≤ K1) (ha : K1 ≤ a)
    (heu : Real.exp 1 * u ≤ K1) :
    (Real.exp 1 * u / a) ^ a ≤ (Real.exp 1 * u / K1) ^ K1 := by
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast hK1
  have hapos : (0 : ℝ) < a := by have : (K1 : ℝ) ≤ a := by exact_mod_cast ha
                                 linarith
  have h1 : Real.exp 1 * u / a ≤ Real.exp 1 * u / K1 :=
    div_le_div_of_nonneg_left (by positivity) hK1pos (by exact_mod_cast ha)
  have h2 : Real.exp 1 * u / K1 ≤ 1 := by rw [div_le_one hK1pos]; exact heu
  calc (Real.exp 1 * u / a) ^ a ≤ (Real.exp 1 * u / K1) ^ a :=
        pow_le_pow_left₀ (by positivity) h1 a
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) h2 ha

/-- `2^d (4e 2^{-d})^{K₁} ≤ 2^5 (7/20)^{K₁}` for `d ≥ 5`, `K₁ ≥ 1`. -/
lemma s106_decay {d K1 : ℕ} (hd : 5 ≤ d) (hK1 : 1 ≤ K1) :
    (2 : ℝ) ^ d * (4 * Real.exp 1 * (1 / 2 : ℝ) ^ d) ^ K1 ≤ 2 ^ 5 * (7 / 20 : ℝ) ^ K1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : 4 * Real.exp 1 * (1 / 2 : ℝ) ^ 5 ≤ 7 / 20 := by norm_num; linarith
  have hj : (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ K1 ≤ 1 := by
    rw [← pow_mul]
    calc (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * K1) ≤ 2 ^ j * (1 / 2 : ℝ) ^ (j * 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.mul_le_mul_left j hK1)) (by positivity)
      _ = 1 := by rw [mul_one, ← mul_pow]; norm_num
  calc (2 : ℝ) ^ (5 + j) * (4 * Real.exp 1 * (1 / 2 : ℝ) ^ (5 + j)) ^ K1
      = 2 ^ 5 * (4 * Real.exp 1 * (1 / 2 : ℝ) ^ 5) ^ K1 *
          ((2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ K1) := by
        rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ 5 * (7 / 20 : ℝ) ^ K1 * 1 := by
        gcongr
    _ = _ := mul_one _

/-- The bound for `4^K T(K)`. -/
lemma s106_TK_le {K : ℕ} {L : ℝ} (hK : 1 ≤ K) (hKL : (K : ℝ) ≤ L) :
    4 ^ K * s106TK K L ≤ 170 := by
  unfold s106TK
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (4 : ℝ) ^ K * (1 / 2 : ℝ) ^ (2 * K - 1) = 2 := by
    obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    subst hj
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, pow_succ, pow_succ, pow_mul]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [show ((1 / 2 : ℝ) ^ 2) ^ j = ((1 / 2 : ℝ) ^ (2 * j)) by rw [← pow_mul]]
    have : (2 : ℝ) ^ (2 * j) * (1 / 2 : ℝ) ^ (2 * j) = 1 := by rw [← mul_pow]; norm_num
    nlinarith [this]
  have hs : 1 / √(2 * Real.pi * (2 * K - 1 : ℕ)) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (by
      have : (1 : ℝ) ≤ (2 * K - 1 : ℕ) := by exact_mod_cast (show 1 ≤ 2 * K - 1 by omega)
      nlinarith [Real.pi_pos]))]
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ (2 * K - 1 : ℕ) := by exact_mod_cast (show 1 ≤ 2 * K - 1 by omega)
    nlinarith [Real.two_le_pi]
  have hl2 := Real.log_two_lt_d9
  have hl3 : Real.log 3 < 1.11 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    have he := Real.exp_one_gt_d9
    have : 3 / Real.exp 1 - 1 < 0.1037 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  have h4 : (4 : ℝ) ^ K = Real.exp (2 * Real.log 2 * K) := by
    rw [show 2 * Real.log 2 * (K : ℝ) = K * Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have h2 : (4 : ℝ) ^ K * Real.exp (-(19 / 10 * K)) ≤ 1 := by
    rw [h4, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have h3 : 8 * K * ((4 : ℝ) ^ K * ((3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L)))) ≤ 8 := by
    have h9 : (4 : ℝ) ^ K * (3 / 2 : ℝ) ^ (2 * K) = Real.exp (2 * Real.log 3 * K) := by
      rw [pow_mul, ← mul_pow, show (4 : ℝ) * (3 / 2) ^ 2 = 3 ^ 2 by norm_num, ← pow_mul,
        show 2 * Real.log 3 * (K : ℝ) = (2 * K : ℕ) * Real.log 3 by push_cast; ring,
        Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have hKe : (K : ℝ) * Real.exp (-(17 / 10 * K)) ≤ 1 := by
      have := Real.add_one_le_exp (17 / 10 * K)
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    calc 8 * K * ((4 : ℝ) ^ K * ((3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L))))
        = 8 * (K * (Real.exp (2 * Real.log 3 * K) * Real.exp (-(4 * L)))) := by
          rw [← h9]; ring
      _ ≤ 8 * (K * Real.exp (-(17 / 10 * K))) := by
          gcongr
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 8 * 1 := by gcongr
      _ = 8 := mul_one _
  have h0 : 0 ≤ 1 / √(2 * Real.pi * (2 * K - 1 : ℕ)) := by positivity
  calc (4 : ℝ) ^ K * (40 * ((1 / 2 : ℝ) ^ (2 * K - 1) * (1 / √(2 * Real.pi * (2 * K - 1 : ℕ)))) +
        2 * Real.exp (-(19 / 10 * K)) + 8 * K * ((3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L))))
      = 40 * ((4 : ℝ) ^ K * (1 / 2 : ℝ) ^ (2 * K - 1)) * (1 / √(2 * Real.pi * (2 * K - 1 : ℕ))) +
        2 * ((4 : ℝ) ^ K * Real.exp (-(19 / 10 * K))) +
        8 * K * ((4 : ℝ) ^ K * ((3 / 2 : ℝ) ^ (2 * K) * Real.exp (-(4 * L)))) := by ring
    _ ≤ 40 * 2 * 1 + 2 * 1 + 8 := by
        rw [h1]
        gcongr
    _ ≤ 170 := by norm_num

end helpers

section sum106

/-- The facts used for the sums of Theorems 106 and 145. -/
structure S106Facts (n K K1 bb : ℕ) (L τ : ℝ) : Prop where
  hn : 1 ≤ n
  hK1 : 1 ≤ K1
  hK : 1 ≤ K
  hL : 1 ≤ L
  hK1L : L / 2 ≤ K1
  huK1 : L ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K
  huK2 : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ 2 * L
  hKL : (K : ℝ) + 4 ≤ L
  hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ
  hτ1 : 1 ≤ τ
  hτn : 8 * τ ≤ n
  hbb : 3 * bb ≤ n
  hsm : 9 * (3 * bb : ℕ) * τ / n + 8 * τ ^ 2 / n ≤ Real.log 2
  hN : ((3 * bb + 2 * K : ℕ) : ℝ) * (2 * τ / n) ≤ Real.log 2

/-- `q = 7/20`. -/
noncomputable def s106q : ℝ := 7 / 20

/-- The window term. -/
noncomputable def s106W (K K1 : ℕ) (L : ℝ) : ℝ :=
  4 * 2 ^ (2 * K + 8) * (1 / √(2 * Real.pi * K1)) ^ 3 * s106TK K L

/-- The tiny term. -/
noncomputable def s106Atiny (K K1 : ℕ) (L : ℝ) : ℝ :=
  2 ^ 14 * (s106q ^ K1 * (4 ^ K * s106TK K L) + 4 ^ K * s106q ^ (2 * K1))

lemma s106TK_nonneg (K : ℕ) (L : ℝ) : 0 ≤ s106TK K L := by unfold s106TK; positivity

/-- **The facts about `Θ` for sizes in the box.** -/
lemma s106_theta_all {n K K1 bb : ℕ} {L τ : ℝ} (F : S106Facts n K K1 bb L τ)
    (Dh : Finset (Fin 3 × Fin 3)) (a : Fin 3 → ℕ) (ha : ∀ i, a i ∈ Icc K1 bb) :
    let u2 := (n : ℝ) * (1 / 2 : ℝ) ^ a 2
    let Θ := s106Θ K1 (n - ∑ i, a i) u2 (s106lam n a)
    0 ≤ Θ ∧ Θ ≤ 1 ∧ Θ ≤ s106TK K L ∧ (Real.exp 1 * s106lam n a ≤ K1 →
      Θ ≤ 2 * (Real.exp 1 * s106lam n a / (2 * K1)) ^ (2 * K1)) ∧
      s106lam n a ≤ 2 * u2 ∧ 0 ≤ s106lam n a ∧
      s106Phi n K1 Dh a ≤ (1 / 2 : ℝ) ^ (∑ e ∈ Dh, a e.1 * a e.2) *
        (4 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1)) * Θ) := by
  intro u2 Θ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast F.hn
  have hsum : ∑ i, a i ≤ 3 * bb := by
    rw [Fin.sum_univ_three]
    have := (Finset.mem_Icc.1 (ha 0)).2; have := (Finset.mem_Icc.1 (ha 1)).2
    have := (Finset.mem_Icc.1 (ha 2)).2; omega
  have ht : ∑ i, a i ≤ n := le_trans hsum F.hbb
  have hsm' : 9 * (∑ i, a i : ℕ) * τ / n + 8 * τ ^ 2 / n ≤ Real.log 2 := by
    refine le_trans ?_ F.hsm
    have hτ0 : 0 ≤ τ := by linarith [F.hτ1]
    have h3 : ((∑ i, a i : ℕ) : ℝ) ≤ ((3 * bb : ℕ) : ℝ) := by exact_mod_cast hsum
    gcongr
  obtain ⟨hl0, hl2, hel, hPhi⟩ := s106_Phi_le F.hn Dh a (fun i => (Finset.mem_Icc.1 (ha i)).1)
    F.hτ ht hsm' F.hτn
  have hu2 : 0 ≤ u2 := by positivity
  refine ⟨s106Θ_nonneg hl0, s106Θ_le_one hu2 hl0, ?_, fun h => s106Θ_small F.hK1 hu2 hl0 h, hl2,
    hl0, hPhi⟩
  refine s106Θ_le_T F.hK hl0 hel fun r hrm hr2 => ?_
  refine s106N2_le (by positivity) fun x1 x2 h1 h2 h12 => ?_
  refine s106_two_leaves F.hn F.huK1 (by linarith [F.hL]) F.hτ ?_ h1 h2 (by omega)
  refine le_trans ?_ F.hN
  refine mul_le_mul_of_nonneg_right ?_ (by have := F.hτ1; positivity)
  have : ((n - ∑ i, a i - r : ℕ) : ℝ) = n - (∑ i, a i : ℕ) - r := by
    rw [Nat.cast_sub hrm, Nat.cast_sub ht]
  rw [this]
  have h3 : ((∑ i, a i : ℕ) : ℝ) ≤ 3 * bb := by exact_mod_cast hsum
  have h4 : (r : ℝ) ≤ 2 * K := by exact_mod_cast (show r ≤ 2 * K by omega)
  push_cast at h3 ⊢
  linarith

end sum106

section heads

lemma s106_two_pi_eq (u : ℝ) (a : ℕ) :
    2 ^ a * s091pi (u / 2) a = u ^ a * Real.exp (-(u / 2)) / a ! := by
  unfold s091pi; rw [div_pow]; field_simp

/-- **The head of Theorem 106** (`s, c, b` = indices `0, 1, 2`). -/
lemma s106_head (n : ℕ) (a : Fin 3 → ℕ) :
    (∏ i, (n.choose (a i) : ℝ)) * (1 / 2 : ℝ) ^ (a 0 * a 0 + a 1 * a 0 + a 1 * a 2) *
        Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1)) ≤
      (2 ^ a 0 * s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a 0 / 2) (a 0)) *
        (2 ^ a 1 * s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a 0 / 2) (a 1)) *
          s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a 1) (a 2) := by
  rw [Fin.prod_univ_three, s106_two_pi_eq, s106_two_pi_eq]
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ (a 0 * a 0 + a 1 * a 0 + a 1 * a 2) *
      Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1)) := by positivity
  calc (n.choose (a 0) : ℝ) * n.choose (a 1) * n.choose (a 2) *
        (1 / 2 : ℝ) ^ (a 0 * a 0 + a 1 * a 0 + a 1 * a 2) *
        Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1))
      ≤ ((n : ℝ) ^ a 0 / (a 0)!) * ((n : ℝ) ^ a 1 / (a 1)!) * ((n : ℝ) ^ a 2 / (a 2)!) *
        ((1 / 2 : ℝ) ^ (a 0 * a 0 + a 1 * a 0 + a 1 * a 2) *
        Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1))) := by
        rw [mul_assoc _ ((1 / 2 : ℝ) ^ _)]
        gcongr
        · exact s091_choose_le n _
        · exact s091_choose_le n _
        · exact s091_choose_le n _
    _ = _ := by
        unfold s091pi
        rw [show (Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1))) =
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 / 2)) *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 / 2)) *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 1)) by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
        rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        field_simp
        ring

/-- **The head of Theorem 145** (`r, q, b` = indices `0, 1, 2`). -/
lemma s145_head (n : ℕ) (a : Fin 3 → ℕ) :
    (∏ i, (n.choose (a i) : ℝ)) * (1 / 2 : ℝ) ^ (a 0 * a 1 + a 1 * a 0 + a 1 * a 2) *
        Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1)) ≤
      (2 ^ a 0 * s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a 1 / 2) (a 0)) *
        (2 ^ a 2 * s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a 1 / 2) (a 2)) *
          s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a 0) (a 1) := by
  rw [Fin.prod_univ_three, s106_two_pi_eq, s106_two_pi_eq]
  calc (n.choose (a 0) : ℝ) * n.choose (a 1) * n.choose (a 2) *
        (1 / 2 : ℝ) ^ (a 0 * a 1 + a 1 * a 0 + a 1 * a 2) *
        Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1))
      ≤ ((n : ℝ) ^ a 0 / (a 0)!) * ((n : ℝ) ^ a 1 / (a 1)!) * ((n : ℝ) ^ a 2 / (a 2)!) *
        ((1 / 2 : ℝ) ^ (a 0 * a 1 + a 1 * a 0 + a 1 * a 2) *
        Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1))) := by
        rw [mul_assoc _ ((1 / 2 : ℝ) ^ _)]
        gcongr
        · exact s091_choose_le n _
        · exact s091_choose_le n _
        · exact s091_choose_le n _
    _ = _ := by
        unfold s091pi
        rw [show (Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0 + (n : ℝ) * (1 / 2 : ℝ) ^ a 1))) =
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 1 / 2)) *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 1 / 2)) *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ a 0)) by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
        rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        field_simp

end heads

section point106

variable {n K K1 bb : ℕ} {L τ : ℝ}

lemma s106_u_far (F : S106Facts n K K1 bb L τ) {a : ℕ} (ha : K + 5 ≤ a) :
    (n : ℝ) * (1 / 2 : ℝ) ^ a ≤ L / 16 ∧
      Real.exp 1 * ((n : ℝ) * (1 / 2 : ℝ) ^ a) / K1 ≤ 4 * Real.exp 1 * (1 / 2 : ℝ) ^ (a - K) := by
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast F.hK1
  have heq : (n : ℝ) * (1 / 2 : ℝ) ^ a = (n : ℝ) * (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (a - K) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have hd : (1 / 2 : ℝ) ^ (a - K) ≤ (1 / 2) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega)
  have huK := F.huK2
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ (a - K) := by positivity
  have hn0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K := by positivity
  constructor
  · rw [heq]; nlinarith
  · rw [heq, div_le_iff₀ hK1pos]
    have hL := F.hK1L
    have := mul_le_mul_of_nonneg_right huK h0
    have he := Real.exp_pos 1
    nlinarith [mul_le_mul_of_nonneg_left this he.le, mul_nonneg he.le h0]

lemma s106_P_far (F : S106Facts n K K1 bb L τ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ L / 16) {a : ℕ}
    (ha : K1 ≤ a) : 2 ^ a * s091pi (u / 2) a ≤ s106q ^ K1 := by
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast F.hK1
  have ha1 : 1 ≤ a := le_trans F.hK1 ha
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hr : Real.exp 1 * u / a ≤ s106q := by
    rw [div_le_iff₀ hapos, s106q]
    have : (K1 : ℝ) ≤ a := by exact_mod_cast ha
    have he := Real.exp_one_lt_d9
    have hL := F.hK1L
    nlinarith [Real.exp_pos 1]
  calc 2 ^ a * s091pi (u / 2) a ≤ (Real.exp 1 * u / a) ^ a := s106_two_pi_le hu0 ha1
    _ ≤ s106q ^ a := pow_le_pow_left₀ (by positivity) hr a
    _ ≤ s106q ^ K1 := pow_le_pow_of_le_one (by unfold s106q; norm_num)
        (by unfold s106q; norm_num) ha

lemma s106_pi_far (F : S106Facts n K K1 bb L τ) {a b : ℕ} (ha : K + 5 ≤ a) (hb : K1 ≤ b) :
    (2 : ℝ) ^ a * s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a) b ≤ 2 ^ K * (2 ^ 5 * s106q ^ K1) := by
  obtain ⟨h1, h2⟩ := s106_u_far F ha
  have hu0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ a := by positivity
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast F.hK1
  have heu : Real.exp 1 * ((n : ℝ) * (1 / 2 : ℝ) ^ a) ≤ K1 := by
    have he := Real.exp_one_lt_d9
    have hL := F.hK1L
    nlinarith [Real.exp_pos 1]
  have hp := (s091pi_le_pow hu0 (le_trans F.hK1 hb)).trans (s106_pow_mono hu0 F.hK1 hb heu)
  have hp2 : (Real.exp 1 * ((n : ℝ) * (1 / 2 : ℝ) ^ a) / K1) ^ K1 ≤
      (4 * Real.exp 1 * (1 / 2 : ℝ) ^ (a - K)) ^ K1 := pow_le_pow_left₀ (by positivity) h2 K1
  have hdec := s106_decay (d := a - K) (by omega) F.hK1
  have h2a : (2 : ℝ) ^ a = 2 ^ K * 2 ^ (a - K) := by rw [← pow_add]; congr 1; omega
  calc (2 : ℝ) ^ a * s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a) b
      ≤ 2 ^ K * 2 ^ (a - K) * (4 * Real.exp 1 * (1 / 2 : ℝ) ^ (a - K)) ^ K1 := by
        rw [h2a]; gcongr; exact hp.trans hp2
    _ = 2 ^ K * (2 ^ (a - K) * (4 * Real.exp 1 * (1 / 2 : ℝ) ^ (a - K)) ^ K1) := by ring
    _ ≤ _ := by rw [s106q]; exact mul_le_mul_of_nonneg_left hdec (by positivity)

lemma s106_stir (F : S106Facts n K K1 bb L τ) {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : K1 ≤ a) :
    s091pi x a ≤ 1 / √(2 * Real.pi * K1) := by
  refine (s091pi_le_stirling hx (le_trans F.hK1 ha)).trans ?_
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast F.hK1
  have : (K1 : ℝ) ≤ a := by exact_mod_cast ha
  gcongr ?_ / √?_
  · exact le_refl _
  · nlinarith [Real.pi_pos]

/-- **One term of the sum of Theorem 106.** -/
lemma s106_point (F : S106Facts n K K1 bb L τ) (Dh : Finset (Fin 3 × Fin 3))
    (hD : ∀ a : Fin 3 → ℕ, ∑ e ∈ Dh, a e.1 * a e.2 = a 0 * a 0 + a 1 * a 0 + a 1 * a 2)
    (a : Fin 3 → ℕ) (ha : ∀ i, a i ∈ Icc K1 bb) :
    (∏ i, (n.choose (a i) : ℝ)) * s106Phi n K1 Dh a ≤
      (if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) + s106Atiny K K1 L := by
  obtain ⟨hΘ0, hΘ1, hΘT, hΘs, hlam2, hlam0, hPhi⟩ := s106_theta_all F Dh a ha
  rw [hD] at hPhi
  have hlo : ∀ i, K1 ≤ a i := fun i => (Finset.mem_Icc.1 (ha i)).1
  set Θ := s106Θ K1 (n - ∑ i, a i) ((n : ℝ) * (1 / 2 : ℝ) ^ a 2) (s106lam n a)
  set u0 := (n : ℝ) * (1 / 2 : ℝ) ^ a 0
  set u1 := (n : ℝ) * (1 / 2 : ℝ) ^ a 1
  set u2 := (n : ℝ) * (1 / 2 : ℝ) ^ a 2
  have hu0 : 0 ≤ u0 := by positivity
  have hu1 : 0 ≤ u1 := by positivity
  set P0 := 2 ^ a 0 * s091pi (u0 / 2) (a 0)
  set P1 := 2 ^ a 1 * s091pi (u0 / 2) (a 1)
  set P2 := s091pi u1 (a 2)
  have hP0 : 0 ≤ P0 := mul_nonneg (by positivity) (s091pi_nonneg (by positivity) _)
  have hP1 : 0 ≤ P1 := mul_nonneg (by positivity) (s091pi_nonneg (by positivity) _)
  have hP2 : 0 ≤ P2 := s091pi_nonneg hu1 _
  have hmain : (∏ i, (n.choose (a i) : ℝ)) * s106Phi n K1 Dh a ≤ 4 * (P0 * P1 * P2) * Θ := by
    have hC : 0 ≤ ∏ i, (n.choose (a i) : ℝ) := by positivity
    calc _ ≤ (∏ i, (n.choose (a i) : ℝ)) * ((1 / 2 : ℝ) ^ (a 0 * a 0 + a 1 * a 0 + a 1 * a 2) *
          (4 * Real.exp (-(u0 + u1)) * Θ)) := mul_le_mul_of_nonneg_left hPhi hC
      _ = 4 * ((∏ i, (n.choose (a i) : ℝ)) * (1 / 2 : ℝ) ^ (a 0 * a 0 + a 1 * a 0 + a 1 * a 2) *
          Real.exp (-(u0 + u1))) * Θ := by ring
      _ ≤ 4 * (P0 * P1 * P2) * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s106_head n a) (by norm_num)) hΘ0
  have hTK0 := s106TK_nonneg K L
  have hW0 : 0 ≤ s106W K K1 L := by unfold s106W; positivity
  have hA0 : 0 ≤ s106Atiny K K1 L := by unfold s106Atiny s106q; positivity
  have hq0 : (0 : ℝ) ≤ s106q := by unfold s106q; norm_num
  have hpi1 : ∀ x, 0 ≤ x → ∀ k, s091pi x k ≤ 1 := fun x hx k => s091pi_le_one hx k
  have h2pi : ∀ k : ℕ, k ≤ K + 4 → ∀ x, 0 ≤ x → 2 ^ k * s091pi x k ≤ 2 ^ (K + 4) * 1 :=
    fun k hk x hx => mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) (hpi1 x hx k)
      (s091pi_nonneg hx k) (by positivity)
  have hind0 : 0 ≤ (if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) := by split_ifs <;> simp [hW0]
  refine hmain.trans ?_
  by_cases hA0' : K + 5 ≤ a 0
  · -- the first cluster is far
    obtain ⟨hf, -⟩ := s106_u_far F hA0'
    have e0 := s106_P_far F hu0 hf (hlo 0)
    have e1 := s106_P_far F hu0 hf (hlo 1)
    have : 4 * (P0 * P1 * P2) * Θ ≤ 4 * (s106q ^ K1 * s106q ^ K1 * 1) * 1 := by
      gcongr
      exact hpi1 _ hu1 _
    have h4 : (1 : ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
    have : 4 * (s106q ^ K1 * s106q ^ K1 * 1) * 1 ≤ s106Atiny K K1 L := by
      unfold s106Atiny
      have hq2 : s106q ^ (2 * K1) = s106q ^ K1 * s106q ^ K1 := by rw [two_mul, pow_add]
      rw [hq2]
      have : (0 : ℝ) ≤ s106q ^ K1 * (4 ^ K * s106TK K L) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ s106q ^ K1 * s106q ^ K1)]
    linarith
  push Not at hA0'
  by_cases hA1' : K + 5 ≤ a 1
  · -- the second cluster is far
    have e0 : P0 ≤ 2 ^ (K + 4) * 1 := h2pi _ (by omega) _ (by positivity)
    have e12 : P1 * P2 ≤ 2 ^ K * (2 ^ 5 * s106q ^ K1) := by
      calc P1 * P2 ≤ 2 ^ a 1 * 1 * P2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpi1 _ (by positivity) _)
              (by positivity)) hP2
        _ = 2 ^ a 1 * P2 := by ring
        _ ≤ _ := s106_pi_far F hA1' (hlo 2)
    calc 4 * (P0 * P1 * P2) * Θ = 4 * (P0 * (P1 * P2)) * Θ := by ring
      _ ≤ 4 * (2 ^ (K + 4) * 1 * (2 ^ K * (2 ^ 5 * s106q ^ K1))) * s106TK K L := by gcongr
      _ = 2 ^ 11 * (s106q ^ K1 * (2 ^ K * 2 ^ K * s106TK K L)) := by ring
      _ ≤ (if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) + s106Atiny K K1 L := by
          have h4 : (2 : ℝ) ^ K * 2 ^ K = 4 ^ K := by rw [← mul_pow]; norm_num
          rw [h4]
          unfold s106Atiny
          have : (0 : ℝ) ≤ 4 ^ K * s106q ^ (2 * K1) := by positivity
          have : (0 : ℝ) ≤ s106q ^ K1 * (4 ^ K * s106TK K L) := by positivity
          nlinarith
  push Not at hA1'
  by_cases hA2' : K + 5 ≤ a 2
  · -- the third cluster is far: no room for the leaves
    obtain ⟨hf, -⟩ := s106_u_far F hA2'
    have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast F.hK1
    have hlamK : Real.exp 1 * s106lam n a ≤ K1 := by
      have he := Real.exp_one_lt_d9
      have hL := F.hK1L
      nlinarith [Real.exp_pos 1]
    have hΘ' : Θ ≤ 2 * s106q ^ (2 * K1) := by
      refine (hΘs hlamK).trans ?_
      have hb : Real.exp 1 * s106lam n a / (2 * K1) ≤ s106q := by
        rw [div_le_iff₀ (by positivity), s106q]
        have he := Real.exp_one_lt_d9
        have hL := F.hK1L
        nlinarith [Real.exp_pos 1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by norm_num)
    have e01 : P0 * P1 ≤ 2 ^ (K + 4) * 1 * (2 ^ (K + 4) * 1) :=
      mul_le_mul (h2pi _ (by omega) _ (by positivity)) (h2pi _ (by omega) _ (by positivity)) hP1
        (by positivity)
    calc 4 * (P0 * P1 * P2) * Θ ≤ 4 * (2 ^ (K + 4) * 1 * (2 ^ (K + 4) * 1) * 1) *
          (2 * s106q ^ (2 * K1)) := by
          gcongr
          exact hpi1 _ hu1 _
      _ = 2 ^ 11 * ((2 : ℝ) ^ K * 2 ^ K * s106q ^ (2 * K1)) := by ring
      _ ≤ _ := by
          have h4 : (2 : ℝ) ^ K * 2 ^ K = 4 ^ K := by rw [← mul_pow]; norm_num
          rw [h4]
          unfold s106Atiny
          have : (0 : ℝ) ≤ s106q ^ K1 * (4 ^ K * s106TK K L) := by positivity
          have : (0 : ℝ) ≤ 4 ^ K * s106q ^ (2 * K1) := by positivity
          nlinarith
  · -- the window
    push Not at hA2'
    have hall : ∀ i, a i ≤ K + 4 := fun i => by fin_cases i <;> simp <;> omega
    rw [if_pos hall]
    have s0 := s106_stir F (x := u0 / 2) (by positivity) (hlo 0)
    have s1 := s106_stir F (x := u0 / 2) (by positivity) (hlo 1)
    have s2 := s106_stir F hu1 (hlo 2)
    have e0 : P0 ≤ 2 ^ (K + 4) * (1 / √(2 * Real.pi * K1)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) s0 (s091pi_nonneg (by positivity) _)
        (by positivity)
    have e1 : P1 ≤ 2 ^ (K + 4) * (1 / √(2 * Real.pi * K1)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) s1 (s091pi_nonneg (by positivity) _)
        (by positivity)
    calc 4 * (P0 * P1 * P2) * Θ ≤ 4 * (2 ^ (K + 4) * (1 / √(2 * Real.pi * K1)) *
          (2 ^ (K + 4) * (1 / √(2 * Real.pi * K1))) * (1 / √(2 * Real.pi * K1))) *
            s106TK K L := by gcongr
      _ = s106W K K1 L := by unfold s106W; ring
      _ ≤ _ := le_add_of_nonneg_right hA0

end point106

section point145

variable {n K K1 bb : ℕ} {L τ : ℝ}

/-- A far cluster `P_b`: `2^{a₂} Θ ≤ 2^{K+6} q^{2K₁}`. -/
lemma s106_far2 (F : S106Facts n K K1 bb L τ) {a2 : ℕ} (ha2 : K + 5 ≤ a2) {Θ lam : ℝ}
    (hl0 : 0 ≤ lam) (hl2 : lam ≤ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ a2))
    (hΘs : Real.exp 1 * lam ≤ K1 → Θ ≤ 2 * (Real.exp 1 * lam / (2 * K1)) ^ (2 * K1)) :
    (2 : ℝ) ^ a2 * Θ ≤ 2 ^ (K + 6) * s106q ^ (2 * K1) := by
  obtain ⟨hf, hf2⟩ := s106_u_far F ha2
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast F.hK1
  have he := Real.exp_one_lt_d9
  have hL := F.hK1L
  have hlamK : Real.exp 1 * lam ≤ K1 := by nlinarith [Real.exp_pos 1]
  have hb : Real.exp 1 * lam / (2 * K1) ≤ 4 * Real.exp 1 * (1 / 2 : ℝ) ^ (a2 - K) := by
    refine le_trans ?_ hf2
    rw [div_le_div_iff₀ (by positivity) hK1pos]
    have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ Real.exp 1 * K1)
    nlinarith [Real.exp_pos 1]
  have hdec := s106_decay (d := a2 - K) (K1 := 2 * K1) (by omega) (by have := F.hK1; omega)
  have h2a : (2 : ℝ) ^ a2 = 2 ^ K * 2 ^ (a2 - K) := by rw [← pow_add]; congr 1; omega
  calc (2 : ℝ) ^ a2 * Θ ≤ 2 ^ a2 * (2 * (4 * Real.exp 1 * (1 / 2 : ℝ) ^ (a2 - K)) ^ (2 * K1)) :=
        mul_le_mul_of_nonneg_left ((hΘs hlamK).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hb _) (by norm_num))) (by positivity)
    _ = 2 * 2 ^ K * (2 ^ (a2 - K) * (4 * Real.exp 1 * (1 / 2 : ℝ) ^ (a2 - K)) ^ (2 * K1)) := by
        rw [h2a]; ring
    _ ≤ 2 * 2 ^ K * (2 ^ 5 * (7 / 20 : ℝ) ^ (2 * K1)) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = 2 ^ (K + 6) * s106q ^ (2 * K1) := by rw [s106q, pow_add]; ring

/-- **One term of the sum of Theorem 145.** -/
lemma s145_point (F : S106Facts n K K1 bb L τ) (Dh : Finset (Fin 3 × Fin 3))
    (hD : ∀ a : Fin 3 → ℕ, ∑ e ∈ Dh, a e.1 * a e.2 = a 0 * a 1 + a 1 * a 0 + a 1 * a 2)
    (a : Fin 3 → ℕ) (ha : ∀ i, a i ∈ Icc K1 bb) :
    (∏ i, (n.choose (a i) : ℝ)) * s106Phi n K1 Dh a ≤
      (if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) + s106Atiny K K1 L := by
  obtain ⟨hΘ0, hΘ1, hΘT, hΘs, hlam2, hlam0, hPhi⟩ := s106_theta_all F Dh a ha
  rw [hD] at hPhi
  have hlo : ∀ i, K1 ≤ a i := fun i => (Finset.mem_Icc.1 (ha i)).1
  set Θ := s106Θ K1 (n - ∑ i, a i) ((n : ℝ) * (1 / 2 : ℝ) ^ a 2) (s106lam n a)
  set u0 := (n : ℝ) * (1 / 2 : ℝ) ^ a 0
  set u1 := (n : ℝ) * (1 / 2 : ℝ) ^ a 1
  have hu0 : 0 ≤ u0 := by positivity
  have hu1 : 0 ≤ u1 := by positivity
  set P0 := 2 ^ a 0 * s091pi (u1 / 2) (a 0)
  set P2 := 2 ^ a 2 * s091pi (u1 / 2) (a 2)
  set Q1 := s091pi u0 (a 1)
  have hP0 : 0 ≤ P0 := mul_nonneg (by positivity) (s091pi_nonneg (by positivity) _)
  have hP2 : 0 ≤ P2 := mul_nonneg (by positivity) (s091pi_nonneg (by positivity) _)
  have hQ1 : 0 ≤ Q1 := s091pi_nonneg hu0 _
  have hmain : (∏ i, (n.choose (a i) : ℝ)) * s106Phi n K1 Dh a ≤ 4 * (P0 * P2 * Q1) * Θ := by
    have hC : 0 ≤ ∏ i, (n.choose (a i) : ℝ) := by positivity
    calc _ ≤ (∏ i, (n.choose (a i) : ℝ)) * ((1 / 2 : ℝ) ^ (a 0 * a 1 + a 1 * a 0 + a 1 * a 2) *
          (4 * Real.exp (-(u0 + u1)) * Θ)) := mul_le_mul_of_nonneg_left hPhi hC
      _ = 4 * ((∏ i, (n.choose (a i) : ℝ)) * (1 / 2 : ℝ) ^ (a 0 * a 1 + a 1 * a 0 + a 1 * a 2) *
          Real.exp (-(u0 + u1))) * Θ := by ring
      _ ≤ 4 * (P0 * P2 * Q1) * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s145_head n a) (by norm_num)) hΘ0
  have hTK0 := s106TK_nonneg K L
  have hW0 : 0 ≤ s106W K K1 L := by unfold s106W; positivity
  have hA0 : 0 ≤ s106Atiny K K1 L := by unfold s106Atiny s106q; positivity
  have hq0 : (0 : ℝ) ≤ s106q := by unfold s106q; norm_num
  have hpi1 : ∀ x, 0 ≤ x → ∀ k, s091pi x k ≤ 1 := fun x hx k => s091pi_le_one hx k
  have h2pi : ∀ k : ℕ, k ≤ K + 4 → ∀ x, 0 ≤ x → 2 ^ k * s091pi x k ≤ 2 ^ (K + 4) * 1 :=
    fun k hk x hx => mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) (hpi1 x hx k)
      (s091pi_nonneg hx k) (by positivity)
  have h2le : ∀ k : ℕ, ∀ x, 0 ≤ x → 2 ^ k * s091pi x k ≤ 2 ^ k * 1 :=
    fun k x hx => mul_le_mul_of_nonneg_left (hpi1 x hx k) (by positivity)
  have h4K : (2 : ℝ) ^ K * 2 ^ K = 4 ^ K := by rw [← mul_pow]; norm_num
  have hAt1 : ∀ c : ℝ, c ≤ 2 ^ 14 → 0 ≤ c → c * (4 ^ K * s106q ^ (2 * K1)) ≤ s106Atiny K K1 L := by
    intro c hc hc0
    unfold s106Atiny
    have : (0 : ℝ) ≤ s106q ^ K1 * (4 ^ K * s106TK K L) := by positivity
    have : (0 : ℝ) ≤ 4 ^ K * s106q ^ (2 * K1) := by positivity
    nlinarith
  refine hmain.trans ?_
  by_cases hB1 : K + 5 ≤ a 1
  · obtain ⟨hf, -⟩ := s106_u_far F hB1
    have e0 := s106_P_far F hu1 hf (hlo 0)
    have e2 := s106_P_far F hu1 hf (hlo 2)
    have h4 : (1 : ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
    have hq2 : s106q ^ (2 * K1) = s106q ^ K1 * s106q ^ K1 := by rw [two_mul, pow_add]
    calc 4 * (P0 * P2 * Q1) * Θ ≤ 4 * (s106q ^ K1 * s106q ^ K1 * 1) * 1 := by
          gcongr
          exact hpi1 _ hu0 _
      _ ≤ 4 * (4 ^ K * s106q ^ (2 * K1)) := by
          rw [hq2]; nlinarith [mul_le_mul_of_nonneg_left h4
            (by positivity : (0 : ℝ) ≤ s106q ^ K1 * s106q ^ K1)]
      _ ≤ _ := le_add_of_nonneg_left (by split_ifs <;> simp [hW0]) |>.trans' (hAt1 4
          (by norm_num) (by norm_num))
  push Not at hB1
  have hfar2 : K + 5 ≤ a 2 → (2 : ℝ) ^ a 2 * Θ ≤ 2 ^ (K + 6) * s106q ^ (2 * K1) :=
    fun h => s106_far2 F h hlam0 hlam2 hΘs
  by_cases hB0 : K + 5 ≤ a 0
  · have e01 : P0 * Q1 ≤ 2 ^ K * (2 ^ 5 * s106q ^ K1) := by
      calc P0 * Q1 ≤ 2 ^ a 0 * 1 * Q1 := mul_le_mul_of_nonneg_right (h2le _ _ (by positivity)) hQ1
        _ = 2 ^ a 0 * Q1 := by ring
        _ ≤ _ := s106_pi_far F hB0 (hlo 1)
    by_cases hB2 : K + 5 ≤ a 2
    · have e2 : P2 * Θ ≤ 2 ^ (K + 6) * s106q ^ (2 * K1) := by
        calc P2 * Θ ≤ 2 ^ a 2 * 1 * Θ := mul_le_mul_of_nonneg_right (h2le _ _ (by positivity)) hΘ0
          _ = 2 ^ a 2 * Θ := by ring
          _ ≤ _ := hfar2 hB2
      have hq1 : s106q ^ K1 ≤ 1 := pow_le_one₀ hq0 (by unfold s106q; norm_num)
      calc 4 * (P0 * P2 * Q1) * Θ = 4 * ((P0 * Q1) * (P2 * Θ)) := by ring
        _ ≤ 4 * ((2 ^ K * (2 ^ 5 * s106q ^ K1)) * (2 ^ (K + 6) * s106q ^ (2 * K1))) := by gcongr
        _ = 2 ^ 13 * s106q ^ K1 * ((2 : ℝ) ^ K * 2 ^ K * s106q ^ (2 * K1)) := by ring
        _ ≤ 2 ^ 13 * 1 * (4 ^ K * s106q ^ (2 * K1)) := by rw [h4K]; gcongr
        _ ≤ _ := (hAt1 _ (by norm_num) (by norm_num)).trans
            (le_add_of_nonneg_left (by split_ifs <;> simp [hW0]))
    · push Not at hB2
      calc 4 * (P0 * P2 * Q1) * Θ = 4 * ((P0 * Q1) * P2) * Θ := by ring
        _ ≤ 4 * ((2 ^ K * (2 ^ 5 * s106q ^ K1)) * (2 ^ (K + 4) * 1)) * s106TK K L := by
            gcongr
            exact h2pi _ (by omega) _ (by positivity)
        _ = 2 ^ 11 * (s106q ^ K1 * ((2 : ℝ) ^ K * 2 ^ K * s106TK K L)) := by ring
        _ ≤ _ := by
            rw [h4K]; unfold s106Atiny
            have : (0 : ℝ) ≤ 4 ^ K * s106q ^ (2 * K1) := by positivity
            have : (0 : ℝ) ≤ s106q ^ K1 * (4 ^ K * s106TK K L) := by positivity
            have : 0 ≤ (if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) := by
              split_ifs <;> simp [hW0]
            nlinarith
  push Not at hB0
  have e01 : P0 * Q1 ≤ 2 ^ (K + 4) * 1 * 1 :=
    mul_le_mul (h2pi _ (by omega) _ (by positivity)) (hpi1 _ hu0 _) hQ1 (by positivity)
  by_cases hB2 : K + 5 ≤ a 2
  · have e2 : P2 * Θ ≤ 2 ^ (K + 6) * s106q ^ (2 * K1) := by
      calc P2 * Θ ≤ 2 ^ a 2 * 1 * Θ := mul_le_mul_of_nonneg_right (h2le _ _ (by positivity)) hΘ0
        _ = 2 ^ a 2 * Θ := by ring
        _ ≤ _ := hfar2 hB2
    calc 4 * (P0 * P2 * Q1) * Θ = 4 * ((P0 * Q1) * (P2 * Θ)) := by ring
      _ ≤ 4 * ((2 ^ (K + 4) * 1 * 1) * (2 ^ (K + 6) * s106q ^ (2 * K1))) := by gcongr
      _ = 2 ^ 12 * ((2 : ℝ) ^ K * 2 ^ K * s106q ^ (2 * K1)) := by ring
      _ ≤ _ := by
          rw [h4K]
          exact (hAt1 _ (by norm_num) (by norm_num)).trans
            (le_add_of_nonneg_left (by split_ifs <;> simp [hW0]))
  · push Not at hB2
    have hall : ∀ i, a i ≤ K + 4 := fun i => by fin_cases i <;> simp <;> omega
    rw [if_pos hall]
    have s0 := s106_stir F (x := u1 / 2) (by positivity) (hlo 0)
    have s2 := s106_stir F (x := u1 / 2) (by positivity) (hlo 2)
    have s1 := s106_stir F hu0 (hlo 1)
    have e0 : P0 ≤ 2 ^ (K + 4) * (1 / √(2 * Real.pi * K1)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) s0 (s091pi_nonneg (by positivity) _)
        (by positivity)
    have e2 : P2 ≤ 2 ^ (K + 4) * (1 / √(2 * Real.pi * K1)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) s2 (s091pi_nonneg (by positivity) _)
        (by positivity)
    calc 4 * (P0 * P2 * Q1) * Θ ≤ 4 * (2 ^ (K + 4) * (1 / √(2 * Real.pi * K1)) *
          (2 ^ (K + 4) * (1 / √(2 * Real.pi * K1))) * (1 / √(2 * Real.pi * K1))) *
            s106TK K L := by gcongr
      _ = s106W K K1 L := by unfold s106W; ring
      _ ≤ _ := le_add_of_nonneg_right hA0

end point145

section total

variable {n K K1 bb : ℕ} {L τ : ℝ}

/-- **The sum over the sizes**, given a bound for each term. -/
lemma s106_total (F : S106Facts n K K1 bb L τ) (Dh : Finset (Fin 3 × Fin 3))
    (hpt : ∀ a : Fin 3 → ℕ, (∀ i, a i ∈ Icc K1 bb) → (∏ i, (n.choose (a i) : ℝ)) *
      s106Phi n K1 Dh a ≤ (if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) + s106Atiny K K1 L) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 3 => Icc K1 bb),
        (∏ i, (n.choose (a i) : ℝ)) * s106Phi n K1 Dh a ≤
      ((K + 5 - K1 : ℕ) : ℝ) ^ 3 * s106W K K1 L + (bb : ℝ) ^ 3 * s106Atiny K K1 L := by
  classical
  have hW0 : 0 ≤ s106W K K1 L := by unfold s106W; have := s106TK_nonneg K L; positivity
  set B := Fintype.piFinset (fun _ : Fin 3 => Icc K1 bb)
  calc _ ≤ ∑ a ∈ B, ((if ∀ i, a i ≤ K + 4 then s106W K K1 L else 0) + s106Atiny K K1 L) :=
        Finset.sum_le_sum fun a ha => hpt a (Fintype.mem_piFinset.1 ha)
    _ = (B.filter fun a => ∀ i, a i ≤ K + 4).card * s106W K K1 L + B.card * s106Atiny K K1 L := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := by
        have hK1 := F.hK1
        have h1 : (B.filter fun a => ∀ i, a i ≤ K + 4).card ≤ (K + 5 - K1) ^ 3 := by
          calc _ ≤ (Fintype.piFinset (fun _ : Fin 3 => Icc K1 (K + 4))).card :=
                Finset.card_le_card fun a ha => by
                  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
                  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2
                    ⟨(Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h1 i)).1, h2 i⟩
            _ = (K + 5 - K1) ^ 3 := by simp [Fintype.card_piFinset]
        have h2 : B.card ≤ bb ^ 3 := by
          simp only [B, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Nat.card_Icc]
          exact Nat.pow_le_pow_left (by omega) 3
        have hA0 : 0 ≤ s106Atiny K K1 L := by
          unfold s106Atiny s106q; have := s106TK_nonneg K L; positivity
        gcongr
        · exact_mod_cast h1
        · exact_mod_cast h2

end total

end Modal.Random
