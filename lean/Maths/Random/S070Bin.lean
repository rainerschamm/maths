import Maths.Random.S070Prob
import Maths.Random.S071Bin
import Maths.Random.S066Tools
import Maths.Random.S002Poisson

/-!
# S70, part 2: the factors of the triple sum

`s070Sum n = ∑_k ∑_c A_k P_{k,c} Y_{k,c}` over `k, c ≥ 1` (`s070_sum_eq`), with
`A_k = C(n,k) 2^{-k²}`, `P_{k,c} = C(n-k,c) 2^{-kc} (1-2^{-k})^{n-k-c}` (a binomial probability)
and `Y_{k,c}` the sum over the size `y` of `Y`. With `U = n 2^{-k}` and `μ = n 2^{-c}`:

* `s070_Y_le_two`, `s070_Y_le_mu`: `Y ≤ 2` and `Y ≤ 2μ`;
* `s070_Y_main`: `Y ≤ 2e^{1/2} 2^{-k-c} μe^{-μ} + (e/2) μ² e^{-μ} (4^{-k}(3/4)^c + 4^{-c}(3/4)^k)
  + ((μ2^{-k})³ + (μ2^{-c})³) e^{-μ/2}` (the terms `y = 1`, `y = 2`, `y ≥ 3`);
* `s070_AP_le`: `A_k P_{k,c} ≤ e 2^{k+c} π(k+c; U)` if `k + c ≤ 2^k` (the book's
  `a_k P(X=c) 2^{-k-c} ≤ C(k+c,k) 2^{-(k+c)} Pois(k+c; U)`, with `C(k+c,k) ≤ 2^{k+c}`);
* `s070_A_le`: `A_k ≤ U^k/k!`; `s070_P_sum`: `∑_c P_{k,c} = 1`; `s070_P_chernoff`:
  `∑_{c < t} P_{k,c} ≤ 2^t e^{-(n-k)2^{-k}/2}`.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real
open scoped Nat

/-- `A_k = C(n,k) 2^{-k²}`. -/
noncomputable def s070A (n k : ℕ) : ℝ := (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)

/-- `P_{k,c} = C(n-k,c) 2^{-kc} (1-2^{-k})^{n-k-c}`. -/
noncomputable def s070P (n k c : ℕ) : ℝ :=
  ((n - k).choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c)

/-- The term of size `y` of the inner sum. -/
noncomputable def s070y (n k c y : ℕ) : ℝ :=
  if 1 ≤ y then ((1 / 2 : ℝ) ^ c) ^ y * (1 - (1 / 2 : ℝ) ^ c) ^ (n - y) * s070W k c y else 0

/-- `Y_{k,c} = ∑_y C(n-k-c,y) 2^{-cy} (1-2^{-c})^{n-y} W(k,c,y)`. -/
noncomputable def s070Y (n k c : ℕ) : ℝ :=
  ∑ y ∈ range (n - k - c + 1), ((n - k - c).choose y : ℝ) * s070y n k c y

lemma s070_half_le (k : ℕ) (hk : 1 ≤ k) : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
  calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 2 := by norm_num

lemma s070A_nonneg (n k : ℕ) : 0 ≤ s070A n k := by unfold s070A; positivity

lemma s070P_nonneg (n k c : ℕ) : 0 ≤ s070P n k c := by
  unfold s070P
  have := s070_half_pow_le k
  have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

lemma s070y_nonneg (n k c y : ℕ) : 0 ≤ s070y n k c y := by
  unfold s070y
  split_ifs
  · have := s070_half_pow_le c
    have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ c := by linarith
    have := s070W_nonneg k c y
    positivity
  · exact le_rfl

lemma s070Y_nonneg (n k c : ℕ) : 0 ≤ s070Y n k c :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (s070y_nonneg n k c y)

/-- The decomposition `s070Sum n = ∑_k ∑_c A_k P_{k,c} Y_{k,c}`. -/
lemma s070_sum_eq (n : ℕ) : s070Sum n = ∑ k ∈ range (n + 1), ∑ c ∈ range (n - k + 1),
    (if 1 ≤ k ∧ 1 ≤ c then s070A n k * s070P n k c * s070Y n k c else 0) := by
  unfold s070Sum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : 1 ≤ k ∧ 1 ≤ c
  · simp only [h, and_self, ↓reduceIte]
    unfold s070A s070P s070Y
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold s070g s070y
    by_cases hy : 1 ≤ y
    · simp only [h.1, h.2, hy, and_self, ↓reduceIte]; ring
    · simp only [hy, and_false, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_))
    unfold s070g
    have : ¬ (1 ≤ k ∧ 1 ≤ c ∧ 1 ≤ y) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp [this]

/-! ## The binomial sums -/

lemma s070_binom_one (M : ℕ) (a : ℝ) :
    ∑ y ∈ range (M + 1), (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (M - y)) = 1 := by
  calc ∑ y ∈ range (M + 1), (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (M - y))
      = ∑ y ∈ range (M + 1), a ^ y * (1 - a) ^ (M - y) * (M.choose y : ℝ) :=
        Finset.sum_congr rfl fun y _ => by ring
    _ = (a + (1 - a)) ^ M := (add_pow a (1 - a) M).symm
    _ = 1 := by rw [show a + (1 - a) = (1 : ℝ) by ring, one_pow]

/-- `∑_c P_{k,c} = 1`. -/
lemma s070_P_sum (n k : ℕ) : ∑ c ∈ range (n - k + 1), s070P n k c = 1 := by
  rw [← s070_binom_one (n - k) ((1 / 2 : ℝ) ^ k)]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold s070P
  rw [Nat.sub_sub]
  ring

lemma s070_P_le_one (n k c : ℕ) : s070P n k c ≤ 1 := by
  by_cases hc : c ≤ n - k
  · rw [← s070_P_sum n k]
    exact Finset.single_le_sum (f := fun c => s070P n k c) (fun c _ => s070P_nonneg n k c)
      (mem_range.2 (by omega))
  · unfold s070P
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The lower tail of the binomial law (Chernoff with `ρ = 1/2`). -/
lemma s070_P_chernoff (n k t : ℕ) :
    ∑ c ∈ range (n - k + 1), (if c < t then s070P n k c else 0) ≤
      2 ^ t * Real.exp (-((1 / 2 : ℝ) ^ k * (1 - 1 / 2) * (n - k : ℕ))) := by
  have hq := s070_half_pow_le k
  have hpgf := s066_pgf (n - k) ((1 / 2 : ℝ) ^ k) (1 / 2)
  have hle := s066_pgf_le (a := (1 / 2 : ℝ) ^ k) (ρ := 1 / 2) (by positivity) hq (by norm_num)
    (n - k)
  calc ∑ c ∈ range (n - k + 1), (if c < t then s070P n k c else 0)
      ≤ ∑ c ∈ range (n - k + 1), 2 ^ t * (((n - k).choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c *
          (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c) * (1 / 2) ^ c) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hP := s070P_nonneg n k c
        split_ifs with h
        · have h2 : (1 : ℝ) ≤ 2 ^ t * (1 / 2) ^ c := by
            rw [show t = c + (t - c) by omega, pow_add, one_div_pow]
            rw [show (2 : ℝ) ^ c * 2 ^ (t - c) * (1 / 2 ^ c) = 2 ^ (t - c) by
              field_simp]
            exact one_le_pow₀ (by norm_num)
          unfold s070P at hP ⊢
          calc _ = (((n - k).choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c *
                (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c)) * 1 := by ring
            _ ≤ (((n - k).choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c *
                (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c)) * (2 ^ t * (1 / 2) ^ c) :=
                mul_le_mul_of_nonneg_left h2 hP
            _ = _ := by ring
        · unfold s070P at hP
          have : (0 : ℝ) ≤ (1 / 2) ^ c := by positivity
          exact mul_nonneg (by positivity) (mul_nonneg hP this)
    _ = 2 ^ t * (1 - (1 / 2 : ℝ) ^ k * (1 - 1 / 2)) ^ (n - k) := by
        rw [← Finset.mul_sum, ← hpgf]
    _ ≤ _ := by gcongr

/-! ## Bounds for `A_k P_{k,c}` -/

lemma s070_A_le (n k : ℕ) : s070A n k ≤ ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ k / k ! := by
  unfold s070A
  have h := Nat.choose_le_pow_div (α := ℝ) k n
  have hq : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k ^ 2) := by positivity
  calc (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) ≤ (n : ℝ) ^ k / k ! * (1 / 2 : ℝ) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_right h hq
    _ = _ := by rw [mul_pow, ← pow_mul, sq]; ring

lemma s070_pois_le_one (j : ℕ) {U : ℝ} (hU : 0 ≤ U) : poissonWeight j U ≤ 1 := by
  unfold poissonWeight
  have h := Real.pow_div_factorial_le_exp U hU j
  have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_one hf]
  rw [div_le_iff₀ hf] at h
  calc U ^ j * Real.exp (-U) ≤ Real.exp U * j ! * Real.exp (-U) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = j ! := by rw [mul_comm (Real.exp U), mul_assoc, ← Real.exp_add]; simp

/-- **`A_k P_{k,c} ≤ e 2^{k+c} π(k+c; U_k)`** when `k + c ≤ 2^k`. -/
lemma s070_AP_le (n k c : ℕ) (hkc : k + c ≤ 2 ^ k) :
    s070A n k * s070P n k c ≤
      Real.exp 1 * 2 ^ (k + c) * poissonWeight (k + c) ((n : ℝ) * (1 / 2 : ℝ) ^ k) := by
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  have hU0 : 0 ≤ U := by positivity
  have hq := s070_half_pow_le k
  have hfk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hfc : (0 : ℝ) < c ! := by exact_mod_cast Nat.factorial_pos c
  have hfkc : (0 : ℝ) < (k + c) ! := by exact_mod_cast Nat.factorial_pos (k + c)
  by_cases hkn : n < k
  · have : s070A n k = 0 := by unfold s070A; rw [Nat.choose_eq_zero_of_lt hkn]; simp
    rw [this, zero_mul]
    exact mul_nonneg (by positivity) (poissonWeight_nonneg _ hU0)
  by_cases hc : c ≤ n - k
  · -- `P ≤ e U^c / c! e^{-U}`
    have hP : s070P n k c ≤ Real.exp 1 * (U ^ c / c ! * Real.exp (-U)) := by
      unfold s070P
      have h1 : ((n - k).choose c : ℝ) ≤ (n : ℝ) ^ c / c ! := by
        refine (Nat.choose_le_pow_div (α := ℝ) c (n - k)).trans ?_
        gcongr
        exact_mod_cast Nat.sub_le n k
      have h2 : (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c) ≤ Real.exp 1 * Real.exp (-U) := by
        have he : (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c) ≤
            Real.exp (-((1 / 2 : ℝ) ^ k)) ^ (n - k - c) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
        refine he.trans ?_
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hcast : ((n - k - c : ℕ) : ℝ) = n - (k + c) := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast, hU]
        have h2k : (1 / 2 : ℝ) ^ k * (k + c) ≤ 1 := by
          have : ((k + c : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hkc
          have h22 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
          push_cast at this
          calc (1 / 2 : ℝ) ^ k * (k + c) ≤ (1 / 2 : ℝ) ^ k * 2 ^ k :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = 1 := h22
        nlinarith
      have h3 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ c := by positivity
      calc ((n - k).choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c)
          ≤ (n : ℝ) ^ c / c ! * ((1 / 2 : ℝ) ^ k) ^ c * (Real.exp 1 * Real.exp (-U)) := by
            gcongr
        _ = Real.exp 1 * (U ^ c / c ! * Real.exp (-U)) := by rw [hU, mul_pow]; ring
    have hA := s070_A_le n k
    have hchoose : (1 : ℝ) / (k ! * c !) ≤ 2 ^ (k + c) / (k + c) ! := by
      have h := Nat.add_choose_mul_factorial_mul_factorial k c
      have h2 : ((k + c).choose c : ℝ) ≤ 2 ^ (k + c) := by
        exact_mod_cast Nat.choose_le_two_pow (k + c) c
      rw [div_le_div_iff₀ (by positivity) hfkc, one_mul]
      have h' : ((k + c) ! : ℝ) = ((k + c).choose c : ℝ) * k ! * c ! := by exact_mod_cast h.symm
      rw [h']
      have : (0 : ℝ) ≤ k ! * c ! := by positivity
      nlinarith
    calc s070A n k * s070P n k c ≤ U ^ k / k ! * (Real.exp 1 * (U ^ c / c ! * Real.exp (-U))) :=
          mul_le_mul hA hP (s070P_nonneg n k c) (by positivity)
      _ = Real.exp 1 * (U ^ (k + c) * Real.exp (-U)) * (1 / (k ! * c !)) := by
          rw [pow_add]; field_simp
      _ ≤ Real.exp 1 * (U ^ (k + c) * Real.exp (-U)) * (2 ^ (k + c) / (k + c) !) :=
          mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ = _ := by unfold poissonWeight; ring
  · have : s070P n k c = 0 := by
      unfold s070P; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this, mul_zero]
    exact mul_nonneg (by positivity) (poissonWeight_nonneg _ hU0)

/-! ## Bounds for `Y_{k,c}` -/

lemma s070W_le_two (k c y : ℕ) : s070W k c y ≤ 2 := by
  unfold s070W
  have h1 := s070_half_pow_le (k * y)
  have h2 := s070_half_pow_le (c * y)
  have h3 := s070_half_pow_le y
  have h3' : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y := by positivity
  have h4 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
  have h4' : 1 - (1 / 2 : ℝ) ^ y ≤ 1 := by linarith
  have h5 : (1 - (1 / 2 : ℝ) ^ y) ^ c ≤ 1 := pow_le_one₀ h4 h4'
  have h6 : (1 - (1 / 2 : ℝ) ^ y) ^ k ≤ 1 := pow_le_one₀ h4 h4'
  have h7 : (1 / 2 : ℝ) ^ (k * y) * (1 - (1 / 2 : ℝ) ^ y) ^ c ≤ 1 :=
    (mul_le_mul h1 h5 (pow_nonneg h4 c) zero_le_one).trans (by norm_num)
  have h8 : (1 / 2 : ℝ) ^ (c * y) * (1 - (1 / 2 : ℝ) ^ y) ^ k ≤ 1 :=
    (mul_le_mul h2 h6 (pow_nonneg h4 k) zero_le_one).trans (by norm_num)
  linarith

/-- `Y ≤ 2 (1 - (1-2^{-c})^{n-k-c})`. -/
lemma s070_Y_le_aux (n k c : ℕ) :
    s070Y n k c ≤ 2 * (1 - (1 - (1 / 2 : ℝ) ^ c) ^ (n - k - c)) := by
  set M := n - k - c
  set a := (1 / 2 : ℝ) ^ c
  have ha := s070_half_pow_le c
  have ha0 : 0 ≤ a := by positivity
  have hM : M ≤ n := by omega
  have hsum := s070_binom_one M a
  rw [Finset.sum_range_succ'] at hsum
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul] at hsum
  unfold s070Y
  rw [Finset.sum_range_succ']
  simp only [s070y, show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero]
  have hterm : ∀ y ∈ range M, (M.choose (y + 1) : ℝ) * (if 1 ≤ y + 1 then a ^ (y + 1) *
      (1 - a) ^ (n - (y + 1)) * s070W k c (y + 1) else 0) ≤
      2 * ((M.choose (y + 1) : ℝ) * (a ^ (y + 1) * (1 - a) ^ (M - (y + 1)))) := by
    intro y hy
    simp only [show 1 ≤ y + 1 by omega, ↓reduceIte]
    have h1 : (1 - a) ^ (n - (y + 1)) ≤ (1 - a) ^ (M - (y + 1)) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have hW := s070W_le_two k c (y + 1)
    have hW0 := s070W_nonneg k c (y + 1)
    have h0 : (0 : ℝ) ≤ (1 - a) ^ (n - (y + 1)) := pow_nonneg (by linarith) _
    have h0' : (0 : ℝ) ≤ (M.choose (y + 1) : ℝ) * a ^ (y + 1) := by positivity
    have : a ^ (y + 1) * (1 - a) ^ (n - (y + 1)) * s070W k c (y + 1) ≤
        2 * (a ^ (y + 1) * (1 - a) ^ (M - (y + 1))) := by
      have hp : 0 ≤ a ^ (y + 1) := by positivity
      calc a ^ (y + 1) * (1 - a) ^ (n - (y + 1)) * s070W k c (y + 1)
          ≤ a ^ (y + 1) * (1 - a) ^ (M - (y + 1)) * 2 := by gcongr
        _ = _ := by ring
    calc (M.choose (y + 1) : ℝ) * (a ^ (y + 1) * (1 - a) ^ (n - (y + 1)) * s070W k c (y + 1))
        ≤ (M.choose (y + 1) : ℝ) * (2 * (a ^ (y + 1) * (1 - a) ^ (M - (y + 1)))) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  linarith

lemma s070_Y_le_two (n k c : ℕ) : s070Y n k c ≤ 2 := by
  refine (s070_Y_le_aux n k c).trans ?_
  have := s070_half_pow_le c
  have : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ c) ^ (n - k - c) := pow_nonneg (by linarith) _
  linarith

/-- `Y ≤ 2μ`, `μ = n 2^{-c}`. -/
lemma s070_Y_le_mu (n k c : ℕ) : s070Y n k c ≤ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ c) := by
  refine (s070_Y_le_aux n k c).trans ?_
  have ha := s070_half_pow_le c
  have ha0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ c := by positivity
  have hb := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ c)) (by linarith) (n - k - c)
  have hM : ((n - k - c : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k - c ≤ n)
  rw [← sub_eq_add_neg] at hb
  nlinarith

/-- `(1-a)^{n-j} ≤ e^{ja} e^{-na}`. -/
lemma s070_pow_le_exp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n j : ℕ) :
    (1 - a) ^ (n - j) ≤ Real.exp (j * a) * Real.exp (-(n * a)) := by
  have h1 : (1 - a) ^ (n - j) ≤ Real.exp (-a) ^ (n - j) :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg a) _
  refine h1.trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (n : ℝ) - j ≤ ((n - j : ℕ) : ℝ) := by
    rcases le_total j n with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith [(Nat.cast_le (α := ℝ)).2 h]
  nlinarith

/-- The tail `y ≥ 3`: `∑_{y ≥ 3} C(M,y) a^y (1-a)^{n-y} ρ^y ≤ (naρ)³ e^{-na/2}`. -/
lemma s070_tail {M n : ℕ} (hM : M ≤ n) {a ρ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2) :
    ∑ y ∈ range (M + 1), (if 3 ≤ y then (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (n - y) * ρ ^ y)
      else 0) ≤ ((n : ℝ) * a * ρ) ^ 3 * Real.exp (-((n : ℝ) * a / 2)) := by
  by_cases hM3 : M < 3
  · rw [Finset.sum_eq_zero fun y hy => by
      have : ¬ 3 ≤ y := by have := mem_range.1 hy; omega
      simp [this]]
    positivity
  push Not at hM3
  have hb : (0 : ℝ) ≤ 1 - a := by linarith
  have hterm : ∀ y ∈ range (M + 1), (if 3 ≤ y then (M.choose y : ℝ) *
      (a ^ y * (1 - a) ^ (n - y) * ρ ^ y) else 0) =
      ρ * (1 - a) ^ (n - M) * (if 3 ≤ y then ρ ^ (y - 1) * (M.choose y : ℝ) * a ^ y *
        (1 - a) ^ (M - y) else 0) := by
    intro y hy
    have hyM : y ≤ M := by have := mem_range.1 hy; omega
    split_ifs with h3
    · have e1 : n - y = (n - M) + (M - y) := by omega
      have e2 : ρ ^ y = ρ * ρ ^ (y - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e1, pow_add, e2]; ring
    · ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have ht := s071_tail3 M hρ0 ha0 hb
  have hρa : 0 ≤ ρ * a + (1 - a) := by positivity
  have hle1 : 1 - a ≤ ρ * a + (1 - a) := by nlinarith
  have hpow : (1 - a) ^ (n - M) * (ρ * a + (1 - a)) ^ (M - 3) ≤
      (ρ * a + (1 - a)) ^ (n - 3) := by
    calc (1 - a) ^ (n - M) * (ρ * a + (1 - a)) ^ (M - 3)
        ≤ (ρ * a + (1 - a)) ^ (n - M) * (ρ * a + (1 - a)) ^ (M - 3) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hexp : (ρ * a + (1 - a)) ^ (n - 3) ≤ Real.exp (3 / 4) * Real.exp (-((n : ℝ) * a / 2)) := by
    have h1 : ρ * a + (1 - a) ≤ 1 - a / 2 := by nlinarith
    calc (ρ * a + (1 - a)) ^ (n - 3) ≤ (1 - a / 2) ^ (n - 3) := pow_le_pow_left₀ hρa h1 _
      _ ≤ Real.exp ((3 : ℕ) * (a / 2)) * Real.exp (-(n * (a / 2))) :=
          s070_pow_le_exp (by linarith) (by linarith) n 3
      _ ≤ _ := by
          gcongr
          · push_cast; linarith
          · ring_nf; exact le_rfl
  have hC : (M.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
    refine (Nat.choose_le_pow_div (α := ℝ) 3 M).trans ?_
    have : (M : ℝ) ≤ n := by exact_mod_cast hM
    norm_num [Nat.factorial]
    gcongr
  have he : Real.exp (3 / 4) ≤ 6 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp (3 / 4) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith
  have hE := Real.exp_pos (-((n : ℝ) * a / 2))
  calc ρ * (1 - a) ^ (n - M) * ∑ y ∈ range (M + 1), (if 3 ≤ y then ρ ^ (y - 1) *
        (M.choose y : ℝ) * a ^ y * (1 - a) ^ (M - y) else 0)
      ≤ ρ * (1 - a) ^ (n - M) * (ρ ^ 2 * (M.choose 3 : ℝ) * a ^ 3 * (ρ * a + (1 - a)) ^ (M - 3)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ρ ^ 3 * (M.choose 3 : ℝ) * a ^ 3 * ((1 - a) ^ (n - M) * (ρ * a + (1 - a)) ^ (M - 3)) := by
        ring
    _ ≤ ρ ^ 3 * (M.choose 3 : ℝ) * a ^ 3 *
          (Real.exp (3 / 4) * Real.exp (-((n : ℝ) * a / 2))) :=
        mul_le_mul_of_nonneg_left (hpow.trans hexp) (by positivity)
    _ ≤ ρ ^ 3 * ((n : ℝ) ^ 3 / 6) * a ^ 3 *
          (Real.exp (3 / 4) * Real.exp (-((n : ℝ) * a / 2))) := by gcongr
    _ ≤ ρ ^ 3 * ((n : ℝ) ^ 3 / 6) * a ^ 3 * (6 * Real.exp (-((n : ℝ) * a / 2))) := by gcongr
    _ = _ := by ring

/-- **The bound for `Y` used in the main range**: the terms `y = 1`, `y = 2`, `y ≥ 3`. -/
lemma s070_Y_main (n k c : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) :
    s070Y n k c ≤
      2 * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ (k + c) *
          ((n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c))) +
        Real.exp 1 / 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 2 *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c))) *
          ((1 / 2 : ℝ) ^ (k * 2) * (3 / 4 : ℝ) ^ c + (1 / 2 : ℝ) ^ (c * 2) * (3 / 4 : ℝ) ^ k) +
        (((n : ℝ) * (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ k) ^ 3 +
          ((n : ℝ) * (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ c) ^ 3) *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)) := by
  set M := n - k - c with hMdef
  set a := (1 / 2 : ℝ) ^ c with ha
  set μ := (n : ℝ) * a with hμ
  have hM : M ≤ n := by omega
  have hMr : (M : ℝ) ≤ n := by exact_mod_cast hM
  have ha2 : a ≤ 1 / 2 := s070_half_le c hc
  have ha0 : 0 ≤ a := by positivity
  have hk2 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := s070_half_le k hk
  have hE := Real.exp_pos (-μ)
  set X1 := 2 * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ (k + c) * (μ * Real.exp (-μ)) with hX1
  set X2 := Real.exp 1 / 2 * (μ ^ 2 * Real.exp (-μ)) *
    ((1 / 2 : ℝ) ^ (k * 2) * (3 / 4 : ℝ) ^ c + (1 / 2 : ℝ) ^ (c * 2) * (3 / 4 : ℝ) ^ k) with hX2
  have hX1n : 0 ≤ X1 := by positivity
  have hX2n : 0 ≤ X2 := by positivity
  have hterm : ∀ y ∈ range (M + 1), (M.choose y : ℝ) * s070y n k c y ≤
      (if y = 1 then X1 else 0) + (if y = 2 then X2 else 0) +
      ((if 3 ≤ y then (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (n - y) * ((1 / 2 : ℝ) ^ k) ^ y)
        else 0) +
       (if 3 ≤ y then (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (n - y) * ((1 / 2 : ℝ) ^ c) ^ y)
        else 0)) := by
    intro y _
    rcases Nat.lt_or_ge y 3 with hy3 | hy3
    · interval_cases y
      · simp [s070y]
      · -- `y = 1`
        simp only [s070y, le_refl, ↓reduceIte, Nat.choose_one_right, pow_one,
          show ¬ (3 ≤ 1) by omega, show (1 : ℕ) ≠ 2 by omega, add_zero]
        have hW : s070W k c 1 = 2 * (1 / 2 : ℝ) ^ (k + c) := by
          unfold s070W; rw [pow_add]; ring
        rw [hW]
        have h1 := s070_pow_le_exp ha0 (by linarith) n 1
        have h1' : Real.exp ((1 : ℕ) * a) ≤ Real.exp (1 / 2) := by
          refine Real.exp_le_exp.2 ?_; push_cast; linarith
        have hMa : (M : ℝ) * a ≤ μ := mul_le_mul_of_nonneg_right hMr ha0
        have hb : (1 - a) ^ (n - 1) ≤ Real.exp (1 / 2) * Real.exp (-μ) :=
          h1.trans (mul_le_mul_of_nonneg_right h1' hE.le)
        have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + c) := by positivity
        calc (M : ℝ) * (a * (1 - a) ^ (n - 1) * (2 * (1 / 2 : ℝ) ^ (k + c)))
            = 2 * (1 / 2 : ℝ) ^ (k + c) * ((M * a) * (1 - a) ^ (n - 1)) := by ring
          _ ≤ 2 * (1 / 2 : ℝ) ^ (k + c) * (μ * (Real.exp (1 / 2) * Real.exp (-μ))) := by
              gcongr
              exact pow_nonneg (by linarith) _
          _ = X1 := by rw [hX1]; ring
      · -- `y = 2`
        simp only [s070y, show 1 ≤ 2 by omega, ↓reduceIte, show ¬ (3 ≤ 2) by omega,
          show (2 : ℕ) ≠ 1 by omega, add_zero, zero_add]
        have hW : s070W k c 2 = (1 / 2 : ℝ) ^ (k * 2) * (3 / 4 : ℝ) ^ c +
            (1 / 2 : ℝ) ^ (c * 2) * (3 / 4 : ℝ) ^ k := by
          unfold s070W; norm_num
        rw [hW]
        have h1 := s070_pow_le_exp ha0 (by linarith) n 2
        have h1' : Real.exp ((2 : ℕ) * a) ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_; push_cast; linarith
        have hb : (1 - a) ^ (n - 2) ≤ Real.exp 1 * Real.exp (-μ) :=
          h1.trans (mul_le_mul_of_nonneg_right h1' hE.le)
        have hC : (M.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
          refine (Nat.choose_le_pow_div (α := ℝ) 2 M).trans ?_
          norm_num [Nat.factorial]
          gcongr
        have hW0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k * 2) * (3 / 4 : ℝ) ^ c +
            (1 / 2 : ℝ) ^ (c * 2) * (3 / 4 : ℝ) ^ k := by positivity
        calc (M.choose 2 : ℝ) * (a ^ 2 * (1 - a) ^ (n - 2) * ((1 / 2 : ℝ) ^ (k * 2) *
              (3 / 4 : ℝ) ^ c + (1 / 2 : ℝ) ^ (c * 2) * (3 / 4 : ℝ) ^ k))
            ≤ (n : ℝ) ^ 2 / 2 * (a ^ 2 * (Real.exp 1 * Real.exp (-μ)) * ((1 / 2 : ℝ) ^ (k * 2) *
              (3 / 4 : ℝ) ^ c + (1 / 2 : ℝ) ^ (c * 2) * (3 / 4 : ℝ) ^ k)) := by
              have : (0 : ℝ) ≤ a ^ 2 * (1 - a) ^ (n - 2) :=
                mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
              gcongr
          _ = X2 := by rw [hX2, hμ]; ring
    · have hy1 : y ≠ 1 := by omega
      have hy2 : y ≠ 2 := by omega
      simp only [s070y, show 1 ≤ y by omega, hy3, hy1, hy2, ↓reduceIte, zero_add]
      have hW : s070W k c y ≤ ((1 / 2 : ℝ) ^ k) ^ y + ((1 / 2 : ℝ) ^ c) ^ y := by
        unfold s070W
        have h3 := s070_half_pow_le y
        have h4 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
        have h4' : 1 - (1 / 2 : ℝ) ^ y ≤ 1 := by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) y]
        have h5 : (1 - (1 / 2 : ℝ) ^ y) ^ c ≤ 1 := pow_le_one₀ h4 h4'
        have h6 : (1 - (1 / 2 : ℝ) ^ y) ^ k ≤ 1 := pow_le_one₀ h4 h4'
        rw [← pow_mul, ← pow_mul]
        have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k * y)
        have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (c * y)
        nlinarith
      have h0 : (0 : ℝ) ≤ (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (n - y)) := by
        have : (0 : ℝ) ≤ 1 - a := by linarith
        positivity
      calc (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (n - y) * s070W k c y)
          = (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (n - y)) * s070W k c y := by ring
        _ ≤ (M.choose y : ℝ) * (a ^ y * (1 - a) ^ (n - y)) *
            (((1 / 2 : ℝ) ^ k) ^ y + ((1 / 2 : ℝ) ^ c) ^ y) :=
            mul_le_mul_of_nonneg_left hW h0
        _ = _ := by ring
  unfold s070Y
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  have t1 := s070_tail (n := n) hM ha0 ha2 (by positivity) hk2
  have t2 := s070_tail (n := n) hM ha0 ha2 ha0 ha2
  have e1 : (if 1 ∈ range (M + 1) then X1 else 0) ≤ X1 := by split_ifs <;> linarith
  have e2 : (if 2 ∈ range (M + 1) then X2 else 0) ≤ X2 := by split_ifs <;> linarith
  rw [← hμ] at t1 t2
  linarith

end Modal.Random
