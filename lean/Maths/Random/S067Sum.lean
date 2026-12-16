import Maths.Random.S067Prob
import Maths.Random.S066Sum

/-!
# S67, part 2: the two sums tend to zero

Monograph, chapter 4, Theorem `thm:cut-off-cluster`, at `p = 1/2`. With `θ = 15/16`:

* `∑_A` (`|T| ≤ 2`): the term `|T| = 1` carries the factor `2^{-k} = U_k/n` from the pattern, the
  term `|T| = 2` the factor `(3/4)^k ≤ (1 + U_k) n^{-1/4}`; with `P(X = z) ≤ C U^z e^{-U}`
  and Lemma 65 (`θ = 15/16`, `n^{log₂(16/15)} ≤ n^{1/10}`) the sum is at most
  `C (log n + 1)^4 n^{-3/20}` (`s067_A_le`).
* `∑_B` (`|T| ≥ 3`): `C(n,k₀) 2^{-k k₀} ≤ U_k^{k₀}/k₀!`, `2^{-z k₀} ≤ 2^{-3(k₀-4)} 16^{-z}`,
  the generating function in `z`, and `U^{k+k₀} e^{-θU}/(k! k₀!) ≤ (2/θ)^{k+k₀}`; the sum is at
  most `C (log n + 1) n^{1.1} (4/15)^{k₀} + C 8^{-k₀}`, and `(4/15)^{k₀} ≤ n^{-63/40}`
  (`s067_B_le`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

/-! ## Small facts -/

lemma s067_two_pow_ge (k : ℕ) (hk : 1 ≤ k) : (2 * k : ℝ) ≤ 2 ^ k := by
  have : 2 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  exact_mod_cast this

/-- `(k + 2) 2^{-k} ≤ 3/2` for `k ≥ 1`. -/
lemma s067_k2 (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k ≤ 3 / 2 := by
  have h := s067_two_pow_ge k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- `(3/4)^k ≤ (1 + U) e^{-(log n)/4}`, `U = n 2^{-k}`. -/
lemma s067_34 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (3 / 4 : ℝ) ^ k ≤ (1 + n * (1 / 2 : ℝ) ^ k) * Real.exp (-(Real.log n / 4)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k
  have hU0 : 0 ≤ U := by positivity
  have h4 : ((3 / 4 : ℝ) ^ k) ^ 4 ≤ ((1 + U) * Real.exp (-(Real.log n / 4))) ^ 4 := by
    have e1 : ((3 / 4 : ℝ) ^ k) ^ 4 = ((81 / 256 : ℝ)) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : ((1 + U) * Real.exp (-(Real.log n / 4))) ^ 4 =
        (1 + U) ^ 4 * (1 / n) := by
      rw [mul_pow, ← Real.exp_natCast_mul, show ((4 : ℕ) : ℝ) * -(Real.log n / 4) =
        -Real.log n by push_cast; ring, Real.exp_neg, Real.exp_log hn0, one_div]
    rw [e1, e2]
    have h1 : (81 / 256 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h2 : (1 / 2 : ℝ) ^ k = U * (1 / n) := by
      simp only [U]; field_simp
    have h3 : U ≤ (1 + U) ^ 4 := by
      have h1U : (1 : ℝ) ≤ 1 + U := by linarith
      have : (1 : ℝ) ≤ (1 + U) ^ 3 := one_le_pow₀ h1U
      nlinarith
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h4

lemma s067_log_16_15 : Real.log (1 / (15 / 16)) ≤ 1 / 10 * Real.log 2 := by
  have h : (1 / (15 / 16 : ℝ)) ^ 10 ≤ 2 ^ 1 := by norm_num
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

/-- Lemma 65 with `θ = 15/16`. -/
noncomputable def s067S (n r : ℕ) : ℝ :=
  2 ^ r * (s065L (1 / 2) n * ((s065L (1 / 2) n + r) ^ r *
    Real.exp ((s065L (1 / 2) n + r) * Real.log (1 / (15 / 16)))) + Real.exp 1)

lemma s067_S_ge (n r : ℕ) :
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 + n * (1 / 2 : ℝ) ^ k) ^ r *
      Real.exp (-(15 / 16 * (n * (1 / 2 : ℝ) ^ k))) ≤ s067S n r :=
  s065_sum_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) r n

lemma s067_S_le (n r : ℕ) :
    s067S n r ≤ 2 ^ r * (((r : ℝ) + 2) ^ (r + 1) * (Real.log n + 1) ^ (r + 1) *
      ((1 / (15 / 16)) ^ r * Real.exp (1 / 10 * Real.log n)) + Real.exp 1) := by
  unfold s067S
  exact s066_S_le_aux r (s065_L_nonneg (by norm_num) (by norm_num) n) (s066_L_le r n)
    (s066_exp_L_le (θ := 15 / 16) (by norm_num) s067_log_16_15 r n) (Real.exp_pos _).le

/-! ## Real inequalities for the terms -/

lemma s067_t1 {N a U nr P : ℝ} (_hN : 0 ≤ N) (ha : 0 ≤ a) (hnr : 0 < nr) (hU0 : 0 ≤ U)
    (hNa : N * a ≤ U) (haU : a = U / nr) (hP0 : 0 ≤ P) (hP : P ≤ Real.exp 1 * Real.exp (-U)) :
    N * (a * P * a) ≤ Real.exp 1 / nr * (1 + U) ^ 2 * Real.exp (-(15 / 16 * U)) := by
  have hNa1 : N * a * a ≤ U * (U / nr) := by
    rw [← haU]; exact mul_le_mul_of_nonneg_right hNa ha
  have hU2 : U * U ≤ (1 + U) ^ 2 := by nlinarith
  have hEU : Real.exp (-U) ≤ Real.exp (-(15 / 16 * U)) := Real.exp_le_exp.2 (by nlinarith)
  calc N * (a * P * a) = (N * a * a) * P := by ring
    _ ≤ (U * (U / nr)) * (Real.exp 1 * Real.exp (-U)) := by
        apply mul_le_mul hNa1 hP hP0 (by positivity)
    _ = Real.exp 1 / nr * (U * U) * Real.exp (-U) := by ring
    _ ≤ Real.exp 1 / nr * (1 + U) ^ 2 * Real.exp (-(15 / 16 * U)) := by gcongr

lemma s067_t2 {C a U P F D : ℝ} (hC : 0 ≤ C) (hU0 : 0 ≤ U) (hCa : C * a ^ 2 ≤ U ^ 2 / 2)
    (hP0 : 0 ≤ P) (hP : P ≤ Real.exp (3 / 2) * Real.exp (-U)) (hF0 : 0 ≤ F)
    (hF : F ≤ (1 + U) * D) (hD0 : 0 ≤ D) :
    C * (a ^ 2 * P * F) ≤ Real.exp (3 / 2) / 2 * D * (1 + U) ^ 3 *
      Real.exp (-(15 / 16 * U)) := by
  have hU3 : U ^ 2 * (1 + U) ≤ (1 + U) ^ 3 := by nlinarith
  have hEU : Real.exp (-U) ≤ Real.exp (-(15 / 16 * U)) := Real.exp_le_exp.2 (by nlinarith)
  have hCa0 : 0 ≤ C * a ^ 2 := mul_nonneg hC (sq_nonneg a)
  calc C * (a ^ 2 * P * F) = (C * a ^ 2) * P * F := by ring
    _ ≤ (U ^ 2 / 2) * (Real.exp (3 / 2) * Real.exp (-U)) * ((1 + U) * D) := by
        apply mul_le_mul (mul_le_mul hCa hP hP0 (by positivity)) hF hF0 (by positivity)
    _ = Real.exp (3 / 2) / 2 * D * (U ^ 2 * (1 + U)) * Real.exp (-U) := by ring
    _ ≤ Real.exp (3 / 2) / 2 * D * (1 + U) ^ 3 * Real.exp (-(15 / 16 * U)) := by
        gcongr

lemma s067_comb {N C a P1 P2 F p2 X Y : ℝ} (t1 : N * (a * P1 * a) ≤ X)
    (t2 : C * (a ^ 2 * P2 * F) ≤ Y) (hp : 0 ≤ p2) :
    N * (p2 * a * P1 * a) + C * (p2 * a ^ 2 * P2 * F) ≤ p2 * (X + Y) := by
  have := mul_le_mul_of_nonneg_left (add_le_add t1 t2) hp
  calc N * (p2 * a * P1 * a) + C * (p2 * a ^ 2 * P2 * F) =
      p2 * (N * (a * P1 * a) + C * (a ^ 2 * P2 * F)) := by ring
    _ ≤ _ := this

/-! ## The sum `A` -/

/-- `∑_A ≤ e/n · S(2) + e^{3/2}/2 · e^{-(log n)/4} · S(3)`. -/
theorem s067_A_le {n : ℕ} (hn : 1 ≤ n) :
    s067SumA n ≤ Real.exp 1 / n * s067S n 2 +
      Real.exp (3 / 2) / 2 * Real.exp (-(Real.log n / 4)) * s067S n 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set D := Real.exp (-(Real.log n / 4)) with hD
  have hD0 : 0 ≤ D := (Real.exp_pos _).le
  have hk : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1),
      ((n - k).choose z : ℝ) * s067gA n k z ≤
      if 1 ≤ k then (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
        (Real.exp 1 / n * (1 + n * (1 / 2 : ℝ) ^ k) ^ 2 +
          Real.exp (3 / 2) / 2 * D * (1 + n * (1 / 2 : ℝ) ^ k) ^ 3) *
        Real.exp (-(15 / 16 * (n * (1 / 2 : ℝ) ^ k))) else 0 := by
    intro k hk'
    have hkn : k ≤ n := by simp only [mem_range] at hk'; omega
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      set N := n - k with hN
      set a := (1 / 2 : ℝ) ^ k with ha
      set U := (n : ℝ) * a with hU
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hU0 : 0 ≤ U := by positivity
      have hNa : (N : ℝ) * a ≤ U := by
        rw [hU]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) ha0
      have hk2 := s067_k2 k hk1
      rw [← ha] at hk2
      have hka : (k : ℝ) * a ≤ 3 / 2 := by nlinarith
      have hk1a : ((k : ℝ) + 1) * a ≤ 1 := by
        have h2k : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
        rw [ha, one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
        push_cast at h2k; linarith
      have hUk : n ≤ k → U ≤ 1 := fun h => by
        have : (n : ℝ) ≤ k := by exact_mod_cast h
        rw [hU]; nlinarith
      -- only `z = 1, 2` contribute
      have hz : ∑ z ∈ range (N + 1), (N.choose z : ℝ) * s067gA n k z ≤
          ∑ z ∈ range 3, (N.choose z : ℝ) * s067gA n k z := by
        have hnn : ∀ z, 0 ≤ (N.choose z : ℝ) * s067gA n k z := by
          intro z
          unfold s067gA
          split_ifs
          · have : (1 / 2 : ℝ) ^ z ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ z := by linarith
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (s067_IC_nonneg k z)
              (pow_nonneg this _))
          · simp
        rw [← sum_filter_add_sum_filter_not (range (N + 1)) (fun z => z ≤ 2)]
        have h0 : ∑ z ∈ (range (N + 1)).filter (fun z => ¬ z ≤ 2),
            (N.choose z : ℝ) * s067gA n k z = 0 := by
          refine sum_eq_zero fun z hz => ?_
          simp only [mem_filter] at hz
          unfold s067gA
          rw [ite_eq_right_iff.2 (fun h => absurd h.2.2 (by omega)), mul_zero]
        rw [h0, add_zero]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => by
          simp only [mem_filter, mem_range] at hz ⊢; omega) fun z _ _ => hnn z
      have hg0 : s067gA n k 0 = 0 := by unfold s067gA; simp
      have h3 : ∑ z ∈ range 3, (N.choose z : ℝ) * s067gA n k z =
          (N.choose 1 : ℝ) * s067gA n k 1 + (N.choose 2 : ℝ) * s067gA n k 2 := by
        rw [sum_range_succ, sum_range_succ, sum_range_one, hg0, mul_zero, zero_add]
      rw [h3] at hz
      have hg1 : s067gA n k 1 = (1 / 2 : ℝ) ^ (k ^ 2) * a ^ 1 * (1 - a) ^ (n - k - 1) *
          (1 - (1 / 2 : ℝ) ^ 1) ^ k := by
        unfold s067gA; rw [ite_eq_left_iff.2 (fun h => absurd ⟨hk1, le_refl 1, by norm_num⟩ h)]
      have hg2 : s067gA n k 2 = (1 / 2 : ℝ) ^ (k ^ 2) * a ^ 2 * (1 - a) ^ (n - k - 2) *
          (1 - (1 / 2 : ℝ) ^ 2) ^ k := by
        unfold s067gA; rw [ite_eq_left_iff.2 (fun h => absurd ⟨hk1, by norm_num, le_refl 2⟩ h)]
      rw [hg1, hg2, Nat.choose_one_right] at hz
      -- the term `z = 1`
      have hE1 : (1 - a) ^ (n - k - 1) ≤ Real.exp 1 * Real.exp (-U) := by
        rw [← Real.exp_add]
        refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg a) _).trans ?_
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        rcases Nat.lt_or_ge n (k + 1) with h | h
        · have : n - k - 1 = 0 := by omega
          rw [this]; simp; linarith [hUk (by omega)]
        · have : ((n - k - 1 : ℕ) : ℝ) = n - k - 1 := by
            rw [Nat.sub_sub, Nat.cast_sub h]; push_cast; ring
          rw [this, hU]; nlinarith
      have hE2 : (1 - a) ^ (n - k - 2) ≤ Real.exp (3 / 2) * Real.exp (-U) := by
        rw [← Real.exp_add]
        refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg a) _).trans ?_
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        rcases Nat.lt_or_ge n (k + 2) with h | h
        · have : n - k - 2 = 0 := by omega
          rw [this]; simp
          have : (n : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : n ≤ k + 1)
          rw [hU]; nlinarith
        · have : ((n - k - 2 : ℕ) : ℝ) = n - k - 2 := by
            rw [Nat.sub_sub, Nat.cast_sub h]; push_cast; ring
          rw [this, hU]; nlinarith
      have hch2 : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
        have := Nat.choose_le_pow_div (α := ℝ) 2 N
        simpa using this
      have h34 := s067_34 hn k
      rw [← ha, ← hU] at h34
      have hEU : Real.exp (-U) ≤ Real.exp (-(15 / 16 * U)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hC : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) := by positivity
      have hstep : (N : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ 1 * (1 - a) ^ (n - k - 1) *
            (1 - (1 / 2 : ℝ) ^ 1) ^ k) +
          (N.choose 2 : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ 2 * (1 - a) ^ (n - k - 2) *
            (1 - (1 / 2 : ℝ) ^ 2) ^ k) ≤
          (1 / 2 : ℝ) ^ (k ^ 2) * (Real.exp 1 / n * (1 + U) ^ 2 +
            Real.exp (3 / 2) / 2 * D * (1 + U) ^ 3) * Real.exp (-(15 / 16 * U)) := by
        have e1 : (1 - (1 / 2 : ℝ) ^ 1) ^ k = a := by rw [ha]; norm_num
        have e2 : (1 - (1 / 2 : ℝ) ^ 2) ^ k = (3 / 4 : ℝ) ^ k := by norm_num
        rw [e1, e2, pow_one]
        have haU : a = U / n := by rw [hU]; field_simp
        have hCa : (N.choose 2 : ℝ) * a ^ 2 ≤ U ^ 2 / 2 := by
          calc (N.choose 2 : ℝ) * a ^ 2 ≤ (N : ℝ) ^ 2 / 2 * a ^ 2 := by gcongr
            _ = ((N : ℝ) * a) ^ 2 / 2 := by ring
            _ ≤ U ^ 2 / 2 := by gcongr
        have hP1 : 0 ≤ (1 - a) ^ (n - k - 1) := pow_nonneg (by linarith) _
        have hP2 : 0 ≤ (1 - a) ^ (n - k - 2) := pow_nonneg (by linarith) _
        have t1 := s067_t1 (Nat.cast_nonneg N) ha0 hn0 hU0 hNa haU hP1 hE1
        have t2 := s067_t2 (Nat.cast_nonneg (N.choose 2)) hU0 hCa hP2 hE2
          (by positivity) h34 hD0
        refine (s067_comb (p2 := (1 / 2 : ℝ) ^ (k ^ 2)) t1 t2 (by positivity)).trans
          (le_of_eq ?_)
        rw [hD]; ring
      have := mul_le_mul_of_nonneg_left (hz.trans hstep) (Nat.cast_nonneg (n.choose k))
      calc _ ≤ _ := this
        _ = _ := by ring
    · simp only [hk1, ↓reduceIte]
      refine le_of_eq ?_
      rw [mul_eq_zero]; right
      refine sum_eq_zero fun z _ => ?_
      unfold s067gA; rw [ite_eq_right_iff.2 (fun h => absurd h.1 hk1), mul_zero]
  unfold s067SumA
  refine (sum_le_sum hk).trans ?_
  rw [← sum_filter]
  have hfilt : (range (n + 1)).filter (fun k => 1 ≤ k) = Icc 1 n := by
    ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [hfilt]
  have e : ∀ k ∈ Icc 1 n, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
      (Real.exp 1 / n * (1 + n * (1 / 2 : ℝ) ^ k) ^ 2 +
        Real.exp (3 / 2) / 2 * D * (1 + n * (1 / 2 : ℝ) ^ k) ^ 3) *
      Real.exp (-(15 / 16 * (n * (1 / 2 : ℝ) ^ k))) =
      Real.exp 1 / n * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
        (1 + n * (1 / 2 : ℝ) ^ k) ^ 2 * Real.exp (-(15 / 16 * (n * (1 / 2 : ℝ) ^ k)))) +
      Real.exp (3 / 2) / 2 * D * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
        (1 + n * (1 / 2 : ℝ) ^ k) ^ 3 * Real.exp (-(15 / 16 * (n * (1 / 2 : ℝ) ^ k)))) :=
    fun k _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (s067_S_ge n 2) (by positivity))
    (mul_le_mul_of_nonneg_left (s067_S_ge n 3) (by positivity))

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

/-! ## The sum `B` -/

/-- `U^k/k! · U^{k₀}/k₀! · e^{-θU} ≤ (2/θ)^{k+k₀}`. -/
lemma s067_two_pois {U θ : ℝ} (hU : 0 ≤ U) (hθ : 0 < θ) (k k0 : ℕ) :
    U ^ k / (k ! : ℝ) * (U ^ k0 / (k0 ! : ℝ)) * Real.exp (-(θ * U)) ≤ (2 / θ) ^ (k + k0) := by
  have h := s065_pow_exp_le hU hθ (k + k0)
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hf0 : (0 : ℝ) < k0 ! := by exact_mod_cast Nat.factorial_pos k0
  have hch : ((k + k0) ! : ℝ) ≤ 2 ^ (k + k0) * (k ! * k0 !) := by
    have h1 := Nat.add_choose_mul_factorial_mul_factorial k k0
    have h2 := Nat.choose_le_two_pow (k + k0) k0
    have : (k + k0) ! ≤ 2 ^ (k + k0) * (k ! * k0 !) := by
      rw [← h1, mul_assoc]; exact Nat.mul_le_mul_right _ h2
    exact_mod_cast this
  calc U ^ k / (k ! : ℝ) * (U ^ k0 / (k0 ! : ℝ)) * Real.exp (-(θ * U))
      = (U ^ (k + k0) * Real.exp (-(θ * U))) / (k ! * k0 !) := by rw [pow_add]; field_simp
    _ ≤ ((k + k0) ! : ℝ) / θ ^ (k + k0) / (k ! * k0 !) := by gcongr
    _ ≤ 2 ^ (k + k0) * (k ! * k0 !) / θ ^ (k + k0) / (k ! * k0 !) := by gcongr
    _ = (2 / θ) ^ (k + k0) := by rw [div_pow]; field_simp

/-- The explicit bound for `∑_B`. -/
noncomputable def s067BB (n k0 : ℕ) : ℝ :=
  4096 * Real.exp (1 / 2) * (s065L (1 / 2) n * ((4 / 15 : ℝ) ^ k0 *
    Real.exp (s065L (1 / 2) n * Real.log (1 / (15 / 32)))) + Real.exp 1 * (1 / 8 : ℝ) ^ k0)

/-- **`∑_B ≤ s067BB`** for `k₀ ≥ 4`. -/
theorem s067_B_le {k0 : ℕ} (hk0 : 4 ≤ k0) {n : ℕ} (hn : 1 ≤ n) :
    s067SumB n k0 ≤ s067BB n k0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L := s065L (1 / 2) n with hL
  have hL0 : 0 ≤ L := s065_L_nonneg (by norm_num) (by norm_num) n
  have hlog : (0 : ℝ) ≤ Real.log (1 / (15 / 32)) := Real.log_nonneg (by norm_num)
  set G := (4096 : ℝ) * (1 / 8 : ℝ) ^ k0 * Real.exp (1 / 2) with hG
  have hG0 : 0 ≤ G := by positivity
  -- the bound for each `k`
  have hk : ∀ k ∈ range (n + 1), (n.choose k0 : ℝ) * ((n.choose k : ℝ) *
      ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * s067gB n k0 k z) ≤
      if 1 ≤ k then G * (if 1 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k then
        (32 / 15 : ℝ) ^ k0 * Real.exp (L * Real.log (1 / (15 / 32))) else 1 / (k ! : ℝ))
      else 0 := by
    intro k hk'
    have hkn : k ≤ n := by simp only [mem_range] at hk'; omega
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      set a := (1 / 2 : ℝ) ^ k with ha
      set U := (n : ℝ) * a with hU
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hU0 : 0 ≤ U := by positivity
      -- the sum over `z`
      have hz : ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * s067gB n k0 k z ≤
          (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (k * k0) * (4096 * (1 / 8 : ℝ) ^ k0) *
            (Real.exp (1 / 2) * Real.exp (-(15 / 16 * U))) := by
        have hterm : ∀ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * s067gB n k0 k z ≤
            (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (k * k0) * (4096 * (1 / 8 : ℝ) ^ k0) *
              (((n - k).choose z : ℝ) * a ^ z * (1 - a) ^ (n - k - z) * (1 / 16 : ℝ) ^ z) := by
          intro z _
          unfold s067gB
          split_ifs with hc
          · have hzk : (1 / 2 : ℝ) ^ (z * k0) ≤ 4096 * (1 / 8 : ℝ) ^ k0 * (1 / 16 : ℝ) ^ z := by
              have key : 3 * k0 + 4 * z ≤ z * k0 + 12 := by
                obtain ⟨z', rfl⟩ : ∃ z', z = z' + 3 := ⟨z - 3, by omega⟩
                obtain ⟨k', hk'⟩ : ∃ k', k0 = k' + 4 := ⟨k0 - 4, by omega⟩
                rw [hk']; nlinarith [Nat.zero_le (z' * k')]
              have hj : 3 * k0 + 4 * z = (3 * k0 + 4 * z - 12) + 12 := by omega
              have h8 : (1 / 8 : ℝ) ^ k0 * (1 / 16 : ℝ) ^ z = (1 / 2 : ℝ) ^ (3 * k0 + 4 * z) := by
                rw [pow_add, pow_mul, pow_mul]; norm_num
              have e : (4096 : ℝ) * (1 / 8 : ℝ) ^ k0 * (1 / 16 : ℝ) ^ z =
                  (1 / 2 : ℝ) ^ (3 * k0 + 4 * z - 12) := by
                rw [mul_assoc, h8, hj, pow_add]; norm_num; ring
              rw [e]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h0 : 0 ≤ ((n - k).choose z : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ z *
                (1 - a) ^ (n - k - z) * (1 / 2 : ℝ) ^ (k * k0)) := by
              have : 0 ≤ 1 - a := by linarith
              positivity
            calc ((n - k).choose z : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ z * (1 - a) ^ (n - k - z) *
                  ((1 / 2 : ℝ) ^ (k * k0) * (1 / 2 : ℝ) ^ (z * k0)))
                = (((n - k).choose z : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ z *
                    (1 - a) ^ (n - k - z) * (1 / 2 : ℝ) ^ (k * k0))) *
                  (1 / 2 : ℝ) ^ (z * k0) := by ring
              _ ≤ (((n - k).choose z : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ z *
                    (1 - a) ^ (n - k - z) * (1 / 2 : ℝ) ^ (k * k0))) *
                  (4096 * (1 / 8 : ℝ) ^ k0 * (1 / 16 : ℝ) ^ z) :=
                  mul_le_mul_of_nonneg_left hzk h0
              _ = _ := by ring
          · have : 0 ≤ 1 - a := by linarith
            simp only [mul_zero]
            positivity
        refine (sum_le_sum hterm).trans ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hp := s066_pgf (n - k) a (1 / 16)
        rw [hp]
        refine (s066_pgf_le ha0 ha1 (by norm_num) _).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hka : (k : ℝ) * a ≤ 1 / 2 := by
          have h := s067_two_pow_ge k hk1
          rw [ha, one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        have : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn]
        rw [this, hU]
        nlinarith
      -- the factor `C(n,k₀) C(n,k) 2^{-k²} 2^{-k k₀} ≤ U^k/k! · U^{k₀}/k₀!`
      have hc1 : (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) ≤ U ^ k / (k ! : ℝ) :=
        s065_choose_le (by norm_num) n k
      have hc2 : (n.choose k0 : ℝ) * (1 / 2 : ℝ) ^ (k * k0) ≤ U ^ k0 / (k0 ! : ℝ) := by
        have h := Nat.choose_le_pow_div (α := ℝ) k0 n
        have e : U ^ k0 / (k0 ! : ℝ) = (n : ℝ) ^ k0 / (k0 ! : ℝ) * (1 / 2 : ℝ) ^ (k * k0) := by
          rw [hU, ha, mul_pow, ← pow_mul]; ring
        rw [e]; exact mul_le_mul_of_nonneg_right h (by positivity)
      have hEz : 0 ≤ Real.exp (1 / 2) * Real.exp (-(15 / 16 * U)) := by positivity
      have hmain : (n.choose k0 : ℝ) * ((n.choose k : ℝ) *
          ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * s067gB n k0 k z) ≤
          G * (U ^ k / (k ! : ℝ) * (U ^ k0 / (k0 ! : ℝ)) * Real.exp (-(15 / 16 * U))) := by
        have hA0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) := by positivity
        have hB0 : 0 ≤ (n.choose k0 : ℝ) * (1 / 2 : ℝ) ^ (k * k0) := by positivity
        calc (n.choose k0 : ℝ) * ((n.choose k : ℝ) *
              ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * s067gB n k0 k z)
            ≤ (n.choose k0 : ℝ) * ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) *
                (1 / 2 : ℝ) ^ (k * k0) * (4096 * (1 / 8 : ℝ) ^ k0) *
                (Real.exp (1 / 2) * Real.exp (-(15 / 16 * U))))) := by gcongr
          _ = ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) *
              ((n.choose k0 : ℝ) * (1 / 2 : ℝ) ^ (k * k0)) *
              (G * Real.exp (-(15 / 16 * U))) := by rw [hG]; ring
          _ ≤ (U ^ k / (k ! : ℝ)) * (U ^ k0 / (k0 ! : ℝ)) *
              (G * Real.exp (-(15 / 16 * U))) := by
              gcongr
          _ = _ := by ring
      refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hG0)
      split_ifs with hU1
      · have h2 := s067_two_pois hU0 (by norm_num : (0 : ℝ) < 15 / 16) k k0
        refine h2.trans ?_
        rw [show (2 / (15 / 16) : ℝ) = 32 / 15 by norm_num, pow_add, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hkL := s065_le_L (by norm_num) (by norm_num) hU1
        rw [← Real.exp_log (show (0 : ℝ) < (32 / 15) ^ k by positivity), Real.log_pow]
        refine Real.exp_le_exp.2 ?_
        rw [show (1 / (15 / 32) : ℝ) = 32 / 15 by norm_num]
        exact mul_le_mul_of_nonneg_right hkL (Real.log_nonneg (by norm_num))
      · have hU1' : U < 1 := not_le.1 hU1
        have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
        have hf0 : (1 : ℝ) ≤ k0 ! := by exact_mod_cast Nat.factorial_pos k0
        have h1 : U ^ k ≤ 1 := pow_le_one₀ hU0 hU1'.le
        have h2 : U ^ k0 / (k0 ! : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact (pow_le_one₀ hU0 hU1'.le).trans hf0
        have h3 : Real.exp (-(15 / 16 * U)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        calc U ^ k / (k ! : ℝ) * (U ^ k0 / (k0 ! : ℝ)) * Real.exp (-(15 / 16 * U))
            ≤ 1 / (k ! : ℝ) * 1 * 1 := by gcongr
          _ = 1 / (k ! : ℝ) := by ring
    · simp only [hk1, ↓reduceIte]
      refine le_of_eq ?_
      rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
      refine sum_eq_zero fun z _ => ?_
      unfold s067gB; rw [ite_eq_right_iff.2 (fun h => absurd h.1 hk1), mul_zero]
  unfold s067SumB
  rw [mul_sum]
  refine (sum_le_sum hk).trans ?_
  rw [← sum_filter]
  have hfilt : (range (n + 1)).filter (fun k => 1 ≤ k) = Icc 1 n := by
    ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [hfilt, ← mul_sum]
  -- the two parts
  have hsplit : ∀ k ∈ Icc 1 n, (if 1 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k then
      (32 / 15 : ℝ) ^ k0 * Real.exp (L * Real.log (1 / (15 / 32))) else 1 / (k ! : ℝ)) ≤
      (if (k : ℝ) ≤ L then (32 / 15 : ℝ) ^ k0 * Real.exp (L * Real.log (1 / (15 / 32)))
        else 0) + 1 / (k ! : ℝ) := by
    intro k _
    have hf : (0 : ℝ) ≤ 1 / (k ! : ℝ) := by positivity
    split_ifs with h1 h2
    · linarith
    · exact absurd (s065_le_L (by norm_num) (by norm_num) h1) h2
    · have : 0 ≤ (32 / 15 : ℝ) ^ k0 * Real.exp (L * Real.log (1 / (15 / 32))) := by positivity
      linarith
    · linarith
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hsplit) hG0).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((Icc 1 n).filter fun k : ℕ => (k : ℝ) ≤ L).card ≤ L := by
    have hsub : (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ L) ⊆ Icc 1 ⌊L⌋₊ := by
      intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      exact ⟨hk.1.1, Nat.le_floor hk.2⟩
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (((Icc 1 n).filter fun k : ℕ => (k : ℝ) ≤ L).card : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
          exact_mod_cast this
      _ ≤ L := Nat.floor_le hL0
  have he := s065_sum_inv_fact n
  have hM0 : 0 ≤ (32 / 15 : ℝ) ^ k0 * Real.exp (L * Real.log (1 / (15 / 32))) := by positivity
  have hfin : G * ((((Icc 1 n).filter fun k : ℕ => (k : ℝ) ≤ L).card : ℝ) *
      ((32 / 15 : ℝ) ^ k0 * Real.exp (L * Real.log (1 / (15 / 32)))) +
      ∑ k ∈ Icc 1 n, 1 / (k ! : ℝ)) ≤
      G * (L * ((32 / 15 : ℝ) ^ k0 * Real.exp (L * Real.log (1 / (15 / 32)))) + Real.exp 1) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcard hM0) he) hG0
  refine hfin.trans (le_of_eq ?_)
  unfold s067BB
  rw [hG, ← hL]
  have e : (1 / 8 : ℝ) ^ k0 * (32 / 15 : ℝ) ^ k0 = (4 / 15 : ℝ) ^ k0 := by
    rw [← mul_pow]; norm_num
  rw [← e]; ring

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real

/-! ## The limits -/

lemma s067_S_nonneg (n r : ℕ) : 0 ≤ s067S n r := by
  unfold s067S
  have := s065_L_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n
  positivity

/-- `∑_A → 0`. -/
theorem s067_A_tendsto : Tendsto s067SumA atTop (𝓝 0) := by
  set C1 := Real.exp 1 * 4 * (4 ^ 3 * (16 / 15) ^ 2)
  set C2 := Real.exp 1 * 4 * Real.exp 1
  set C3 := Real.exp (3 / 2) / 2 * 8 * (5 ^ 4 * (16 / 15) ^ 3)
  set C4 := Real.exp (3 / 2) / 2 * 8 * Real.exp 1
  have hlim := (((s066_tend 3 (ε := 9 / 10) (by norm_num) C1).add
    (s066_tend 0 (ε := 1) (by norm_num) C2)).add
    (s066_tend 4 (ε := 3 / 20) (by norm_num) C3)).add
    (s066_tend 0 (ε := 1 / 4) (by norm_num) C4)
  simp only [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    unfold s067SumA
    refine sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun z _ =>
      mul_nonneg (Nat.cast_nonneg _) ?_)
    unfold s067gA
    split_ifs
    · have : (1 / 2 : ℝ) ^ z ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_nonneg (s067_IC_nonneg k z) (pow_nonneg (by linarith) _)
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set l := Real.log n with hl
    have hl0 : 0 ≤ l := Real.log_natCast_nonneg n
    refine (s067_A_le hn).trans ?_
    have hS2 := s067_S_le n 2
    have hS3 := s067_S_le n 3
    rw [← hl] at hS2 hS3
    norm_num at hS2 hS3
    have hinv : Real.exp 1 / (n : ℝ) = Real.exp 1 * Real.exp (-l) := by
      rw [Real.exp_neg, hl, Real.exp_log hn0, div_eq_mul_inv]
    rw [hinv]
    set E := Real.exp (1 / 10 * l)
    have e1 : Real.exp (-l) * E = Real.exp (-(9 / 10 * l)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(l / 4)) * E = Real.exp (-(3 / 20 * l)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(l / 4)) = Real.exp (-(1 / 4 * l)) := by ring_nf
    have h2 : 0 ≤ Real.exp 1 * Real.exp (-l) := by positivity
    have h3 : 0 ≤ Real.exp (3 / 2) / 2 * Real.exp (-(l / 4)) := by positivity
    calc Real.exp 1 * Real.exp (-l) * s067S n 2 +
          Real.exp (3 / 2) / 2 * Real.exp (-(l / 4)) * s067S n 3
        ≤ Real.exp 1 * Real.exp (-l) * (4 * (4 ^ 3 * (l + 1) ^ 3 * ((16 / 15) ^ 2 * E) +
            Real.exp 1)) +
          Real.exp (3 / 2) / 2 * Real.exp (-(l / 4)) * (8 * (5 ^ 4 * (l + 1) ^ 4 *
            ((16 / 15) ^ 3 * E) + Real.exp 1)) := by
          gcongr
          · convert hS2 using 3; norm_num
          · convert hS3 using 3; norm_num
      _ = C1 * ((l + 1) ^ 3 * Real.exp (-(9 / 10 * l))) +
            C2 * ((l + 1) ^ 0 * Real.exp (-(1 * l))) +
            C3 * ((l + 1) ^ 4 * Real.exp (-(3 / 20 * l))) +
            C4 * ((l + 1) ^ 0 * Real.exp (-(1 / 4 * l))) := by
          rw [← e1, ← e2, e3, one_mul]; ring

/-- `(4/15)^{k₀} ≤ e^{-(63/40) log n}` for `m ≥ 3`. -/
lemma s067_k0_415 {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    (4 / 15 : ℝ) ^ s017k0 (1 / 2) m n ≤ Real.exp (-(63 / 40 * Real.log n)) := by
  obtain ⟨h1, -⟩ := s066_k0_pows hm n
  set k0 := s017k0 (1 / 2) m n
  have h5 : ((4 / 15 : ℝ) ^ k0) ^ 5 ≤ (Real.exp (-(63 / 40 * Real.log n))) ^ 5 := by
    calc ((4 / 15 : ℝ) ^ k0) ^ 5 = ((4 / 15 : ℝ) ^ 5) ^ k0 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((1 / 2 : ℝ) ^ 9) ^ k0 := pow_le_pow_left₀ (by norm_num) (by norm_num) k0
      _ = ((1 / 2 : ℝ) ^ k0) ^ 9 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (Real.exp (-(7 / 8 * Real.log n))) ^ 9 := pow_le_pow_left₀ (by positivity) h1 9
      _ = (Real.exp (-(63 / 40 * Real.log n))) ^ 5 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; ring_nf
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h5

/-- `∑_B → 0` with `k₀ = s017k0 (1/2) m n`, `m ≥ 3`. -/
theorem s067_BB_tendsto {m : ℕ} (hm : 3 ≤ m) :
    Tendsto (fun n : ℕ => s067BB n (s017k0 (1 / 2) m n)) atTop (𝓝 0) := by
  set C1 := 4096 * Real.exp (1 / 2) * 2
  set C2 := 4096 * Real.exp (1 / 2) * Real.exp 1
  have hlim := (s066_tend 1 (ε := 19 / 40) (by norm_num) C1).add
    (s066_tend 0 (ε := 7 / 8) (by norm_num) C2)
  simp only [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    unfold s067BB
    have := s065_L_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    set l := Real.log n with hl
    have hl0 : 0 ≤ l := Real.log_natCast_nonneg n
    obtain ⟨hX, -⟩ := s066_k0_pows hm n
    have hY := s067_k0_415 hm n
    rw [← hl] at hX hY
    have hL := s066_L_le 0 n
    have hE := s066_exp_L_le (θ := 15 / 32) (by norm_num) s066_log_32_15 0 n
    rw [← hl] at hL hE
    simp only [Nat.cast_zero, add_zero, pow_zero, one_mul, zero_add] at hL hE
    have hL0 := s065_L_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n
    unfold s067BB
    set L := s065L (1 / 2) n
    set k0 := s017k0 (1 / 2) m n
    have h18 : (1 / 8 : ℝ) ^ k0 ≤ Real.exp (-(7 / 8 * l)) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) k0).trans hX
    have e1 : Real.exp (-(63 / 40 * l)) * Real.exp (11 / 10 * l) =
        Real.exp (-(19 / 40 * l)) := by
      rw [← Real.exp_add]; ring_nf
    calc 4096 * Real.exp (1 / 2) * (L * ((4 / 15 : ℝ) ^ k0 *
          Real.exp (L * Real.log (1 / (15 / 32)))) + Real.exp 1 * (1 / 8 : ℝ) ^ k0)
        ≤ 4096 * Real.exp (1 / 2) * (2 * (l + 1) * (Real.exp (-(63 / 40 * l)) *
          Real.exp (11 / 10 * l)) + Real.exp 1 * Real.exp (-(7 / 8 * l))) := by
          gcongr
      _ = C1 * ((l + 1) ^ 1 * Real.exp (-(19 / 40 * l))) +
          C2 * ((l + 1) ^ 0 * Real.exp (-(7 / 8 * l))) := by
          rw [e1]; ring

end Modal.Random
