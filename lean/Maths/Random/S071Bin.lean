import Maths.Random.S071Prob

/-!
# S071, part 2: the triple sum in closed form

The triple sum `s071Triple n m₀` of `S071Prob` is bounded by `∑_{k ≥ 1} (T₁ + T₂ + T₃)`, the
three parts of the proof of Theorem 71 (`|Y| = 1`, `|Y| = 2`, `|Y| ≥ 3`):

* `T₁(n,k) = C(n,k) 2^{-k²} 2^{-k} (n-k) 2^{-k} (1 - 2^{-k-1})^{n-k-1}`,
* `T₂(n,m₀,k) = C(n,k) 2^{-k²} (3/4)^k ρ C(n-k,2) 2^{-2k} (1 - 2^{-k-1})^{n-k-2}`,
* `T₃(n,m₀,k) = C(n,k) 2^{-k²} ρ² C(n-k,3) 2^{-3k} (1 - 2^{-k-1} + ρ 2^{-k})^{n-k-3}`,

with `ρ = 2^{-m₀}`. The sum over the class `Z` is done exactly: for `|Z \ Y| ≥ m₀` and `|Y| = y`,
`2^{-(z-y)y} ≤ ρ^{y-1} 2^{-(z-y)}`, and
`∑_z C(N,z) C(z,y) t^z (1-t)^{N-z} 2^{-(z-y)} = C(N,y) t^y (1 - t/2)^{N-y}` (`s071_binom_shift`).
`T₁` is the book's term with `|P_y| = 1` (no use of `m₀`).
-/

namespace Modal.Random

open Finset

/-! ## Two binomial sums -/

/-- `∑_z C(N,z) C(z,y) a^z b^{N-z} w^{z-y} = C(N,y) a^y (a w + b)^{N-y}`. -/
lemma s071_binom_shift (N y : ℕ) (hy : y ≤ N) (a b w : ℝ) :
    ∑ z ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) * a ^ z * b ^ (N - z) * w ^ (z - y) =
      (N.choose y : ℝ) * a ^ y * (a * w + b) ^ (N - y) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : y ≤ N + 1)]
  have h0 : ∑ z ∈ range y, (N.choose z : ℝ) * (z.choose y : ℝ) * a ^ z * b ^ (N - z) *
      w ^ (z - y) = 0 :=
    Finset.sum_eq_zero fun z hz => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.1 hz)]; simp
  rw [h0, zero_add, Finset.sum_Ico_eq_sum_range, add_pow, Finset.mul_sum]
  have hN : N + 1 - y = N - y + 1 := by omega
  rw [hN]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N - y := by have := mem_range.1 hj; omega
  have hc : (N.choose (y + j) : ℝ) * ((y + j).choose y : ℝ) =
      (N.choose y : ℝ) * ((N - y).choose j : ℝ) := by
    have := Nat.choose_mul (n := N) (k := y + j) (s := y) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have e1 : N - (y + j) = N - y - j := by omega
  have e2 : y + j - y = j := by omega
  rw [e1, e2, mul_pow, pow_add]
  calc (N.choose (y + j) : ℝ) * ((y + j).choose y : ℝ) * (a ^ y * a ^ j) * b ^ (N - y - j) *
        w ^ j
      = ((N.choose (y + j) : ℝ) * ((y + j).choose y : ℝ)) * (a ^ y * a ^ j) *
          b ^ (N - y - j) * w ^ j := by ring
    _ = _ := by rw [hc]; ring

/-- `∑_{y ≥ 3} ρ^{y-1} C(N,y) t^y b^{N-y} ≤ ρ² C(N,3) t³ (ρ t + b)^{N-3}`. -/
lemma s071_tail3 (N : ℕ) {ρ t b : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    ∑ y ∈ range (N + 1), (if 3 ≤ y then ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y * b ^ (N - y)
      else 0) ≤ ρ ^ 2 * (N.choose 3 : ℝ) * t ^ 3 * (ρ * t + b) ^ (N - 3) := by
  by_cases hN : N < 3
  · rw [Finset.sum_eq_zero fun y hy => by
      have : ¬ 3 ≤ y := by have := mem_range.1 hy; omega
      simp [this]]
    positivity
  push Not at hN
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ N + 1)]
  rw [Finset.sum_eq_zero fun y hy => by
    have : ¬ 3 ≤ y := by have := mem_range.1 hy; omega
    simp [this], zero_add, Finset.sum_Ico_eq_sum_range, add_pow, Finset.mul_sum]
  have hN' : N + 1 - 3 = N - 3 + 1 := by omega
  rw [hN']
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ N - 3 := by have := mem_range.1 hj; omega
  simp only [show 3 ≤ 3 + j by omega, ↓reduceIte]
  have hc : (N.choose (3 + j) : ℝ) ≤ (N.choose 3 : ℝ) * ((N - 3).choose j : ℝ) := by
    have h := Nat.choose_mul (n := N) (k := 3 + j) (s := 3) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    have hpos : 1 ≤ (3 + j).choose 3 := Nat.choose_pos (by omega)
    have : N.choose (3 + j) ≤ N.choose 3 * (N - 3).choose j := by
      calc N.choose (3 + j) ≤ N.choose (3 + j) * (3 + j).choose 3 := Nat.le_mul_of_pos_right _ hpos
        _ = _ := h
    exact_mod_cast this
  have e1 : N - (3 + j) = N - 3 - j := by omega
  have e2 : 3 + j - 1 = j + 2 := by omega
  rw [e1, e2]
  calc ρ ^ (j + 2) * (N.choose (3 + j) : ℝ) * t ^ (3 + j) * b ^ (N - 3 - j)
      ≤ ρ ^ (j + 2) * ((N.choose 3 : ℝ) * ((N - 3).choose j : ℝ)) * t ^ (3 + j) *
          b ^ (N - 3 - j) := by gcongr
    _ = _ := by ring

/-! ## The three parts -/

/-- The part `|Y| = 1`. -/
noncomputable def s071T1 (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k / 2) ^ (n - k - 1)

/-- The part `|Y| = 2`. -/
noncomputable def s071T2 (n m0 k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * ((3 / 4 : ℝ) ^ k * (1 / 2 : ℝ) ^ m0 *
    ((n - k).choose 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 * (1 - (1 / 2 : ℝ) ^ k / 2) ^ (n - k - 2))

/-- The part `|Y| ≥ 3`. -/
noncomputable def s071T3 (n m0 k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (((1 / 2 : ℝ) ^ m0) ^ 2 *
    ((n - k).choose 3 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 3 *
    ((1 / 2 : ℝ) ^ m0 * (1 / 2 : ℝ) ^ k + (1 - (1 / 2 : ℝ) ^ k / 2)) ^ (n - k - 3))

lemma s071_half_pow_le_one (k : ℕ) : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The termwise bound of `g`. -/
lemma s071g_le (n m0 k z y : ℕ) :
    s071g n m0 k z y ≤ if 1 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z *
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) * (1 / 2 : ℝ) ^ (z - y) *
      (((1 / 2 : ℝ) ^ m0) ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k) else 0 := by
  have ht := s071_half_pow_le_one k
  have hy1 := s071_half_pow_le_one y
  have h1 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  have h2 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
  unfold s071g
  split_ifs with hc hy
  · -- `2^{-(z-y)y} ≤ ρ^{y-1} 2^{-(z-y)}`
    have hpow : (1 / 2 : ℝ) ^ ((z - y) * y) ≤
        (1 / 2 : ℝ) ^ (z - y) * ((1 / 2 : ℝ) ^ m0) ^ (y - 1) := by
      have e : (z - y) * y = (z - y) + (z - y) * (y - 1) := by
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      rw [e, pow_add, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.mul_le_mul_right _ hc.2.2.2)) (by positivity)
    calc (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) *
          ((1 / 2 : ℝ) ^ ((z - y) * y) * (1 - (1 / 2 : ℝ) ^ y) ^ k)
        ≤ (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) *
          (((1 / 2 : ℝ) ^ (z - y) * ((1 / 2 : ℝ) ^ m0) ^ (y - 1)) *
            (1 - (1 / 2 : ℝ) ^ y) ^ k) := by gcongr
      _ = _ := by ring
  · exact absurd hc.2.1 hy
  · positivity
  · exact le_rfl

lemma s071_T1_nonneg (n k : ℕ) : 0 ≤ s071T1 n k := by
  unfold s071T1
  have h : (1 / 2 : ℝ) ^ k / 2 ≤ 1 := by have := s071_half_pow_le_one k; linarith
  have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k / 2 := by linarith
  positivity

lemma s071_T2_nonneg (n m0 k : ℕ) : 0 ≤ s071T2 n m0 k := by
  unfold s071T2
  have h : (1 / 2 : ℝ) ^ k / 2 ≤ 1 := by have := s071_half_pow_le_one k; linarith
  have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k / 2 := by linarith
  positivity

lemma s071_T3_nonneg (n m0 k : ℕ) : 0 ≤ s071T3 n m0 k := by
  unfold s071T3
  have h : (1 / 2 : ℝ) ^ k / 2 ≤ 1 := by have := s071_half_pow_le_one k; linarith
  have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k / 2 := by linarith
  positivity

/-- For one `k ≥ 1`: the double sum over `z, y` is at most `T₁ + T₂ + T₃` (divided by
`C(n,k) 2^{-k²}`). -/
lemma s071_inner_le (n m0 k : ℕ) (_hk : 1 ≤ k) :
    (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
      ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 k z y ≤
      s071T1 n k + s071T2 n m0 k + s071T3 n m0 k := by
  set N := n - k with hNdef
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0 with hρdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := s071_half_pow_le_one k
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := s071_half_pow_le_one m0
  -- the coefficient of `y`
  set G : ℕ → ℝ := fun y => if 1 ≤ y then
    (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y)
    else 0 with hGdef
  have hstep : ∑ z ∈ range (N + 1), (N.choose z : ℝ) *
      ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 k z y ≤
      (1 / 2 : ℝ) ^ (k ^ 2) * ∑ y ∈ range (N + 1), G y := by
    calc ∑ z ∈ range (N + 1), (N.choose z : ℝ) *
          ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 k z y
        ≤ ∑ z ∈ range (N + 1), ∑ y ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
            (if 1 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) *
              (1 / 2 : ℝ) ^ (z - y) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k) else 0) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzN : z ≤ N := by have := mem_range.1 hz; omega
          rw [Finset.mul_sum]
          calc ∑ y ∈ range (z + 1), (N.choose z : ℝ) * ((z.choose y : ℝ) * s071g n m0 k z y)
              ≤ ∑ y ∈ range (z + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
                  (if 1 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) *
                    (1 / 2 : ℝ) ^ (z - y) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k)
                    else 0) := by
                refine Finset.sum_le_sum fun y _ => ?_
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_left (s071g_le n m0 k z y) (by positivity)
            _ ≤ _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_subset_range.2 (by omega)) fun y _ _ => ?_
                have h1 : (0 : ℝ) ≤ 1 - t := by linarith
                have h2 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by
                  have := s071_half_pow_le_one y; linarith
                split_ifs <;> positivity
      _ = ∑ y ∈ range (N + 1), ∑ z ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
            (if 1 ≤ y then (1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) *
              (1 / 2 : ℝ) ^ (z - y) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k) else 0) :=
          Finset.sum_comm
      _ = (1 / 2 : ℝ) ^ (k ^ 2) * ∑ y ∈ range (N + 1), G y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyN : y ≤ N := by have := mem_range.1 hy; omega
          simp only [hGdef]
          split_ifs with h1
          · have := s071_binom_shift N y hyN t (1 - t) (1 / 2)
            calc ∑ z ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) *
                  ((1 / 2 : ℝ) ^ (k ^ 2) * t ^ z * (1 - t) ^ (N - z) * (1 / 2 : ℝ) ^ (z - y) *
                    (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k))
                = ((1 / 2 : ℝ) ^ (k ^ 2) * (ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k)) *
                    ∑ z ∈ range (N + 1), (N.choose z : ℝ) * (z.choose y : ℝ) * t ^ z *
                      (1 - t) ^ (N - z) * (1 / 2 : ℝ) ^ (z - y) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z _ => by ring
              _ = _ := by
                  rw [this]
                  have : t * (1 / 2) + (1 - t) = 1 - t / 2 := by ring
                  rw [this]; ring
          · simp
  -- the three parts
  have hG : ∑ y ∈ range (N + 1), G y ≤
      (1 / 2 : ℝ) ^ k * (N : ℝ) * t * (1 - t / 2) ^ (N - 1) +
      (3 / 4 : ℝ) ^ k * ρ * (N.choose 2 : ℝ) * t ^ 2 * (1 - t / 2) ^ (N - 2) +
      ρ ^ 2 * (N.choose 3 : ℝ) * t ^ 3 * (ρ * t + (1 - t / 2)) ^ (N - 3) := by
    have h12 : (0 : ℝ) ≤ 1 - t / 2 := by linarith
    have hsplit : ∀ y ∈ range (N + 1), G y ≤
        (if y = 1 then (1 / 2 : ℝ) ^ k * (N : ℝ) * t * (1 - t / 2) ^ (N - 1) else 0) +
        (if y = 2 then (3 / 4 : ℝ) ^ k * ρ * (N.choose 2 : ℝ) * t ^ 2 * (1 - t / 2) ^ (N - 2)
          else 0) +
        (if 3 ≤ y then ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y)
          else 0) := by
      intro y _
      simp only [hGdef]
      rcases Nat.lt_or_ge y 3 with hy | hy
      · interval_cases y
        · simp
        · norm_num
        · norm_num
          first | done | exact le_of_eq (by ring)
      · have hy1 : 1 ≤ y := by omega
        have hne1 : y ≠ 1 := by omega
        have hne2 : y ≠ 2 := by omega
        simp only [hy1, hy, hne1, hne2, ↓reduceIte, zero_add]
        have hk1 : (1 - (1 / 2 : ℝ) ^ y) ^ k ≤ 1 := by
          have := s071_half_pow_le_one y
          have h0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y := by positivity
            nlinarith [pow_le_one₀ (n := y) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
          exact pow_le_one₀ h0 (by linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y)])
        have hpos : 0 ≤ ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y) := by
          positivity
        calc ρ ^ (y - 1) * (1 - (1 / 2 : ℝ) ^ y) ^ k * (N.choose y : ℝ) * t ^ y *
              (1 - t / 2) ^ (N - y)
            = (1 - (1 / 2 : ℝ) ^ y) ^ k * (ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y *
                (1 - t / 2) ^ (N - y)) := by ring
          _ ≤ 1 * (ρ ^ (y - 1) * (N.choose y : ℝ) * t ^ y * (1 - t / 2) ^ (N - y)) :=
              mul_le_mul_of_nonneg_right hk1 hpos
          _ = _ := one_mul _
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA : ∀ (j : ℕ) (X : ℝ), 0 ≤ X →
        ∑ y ∈ range (N + 1), (if y = j then X else 0) ≤ X := by
      intro j X hX
      rw [Finset.sum_ite_eq' (range (N + 1)) j]
      split_ifs
      · exact le_rfl
      · exact hX
    refine add_le_add (add_le_add (hA 1 _ (by positivity)) (hA 2 _ (by positivity))) ?_
    exact s071_tail3 N hρ0 ht0 h12
  -- assemble
  have hCk : (0 : ℝ) ≤ n.choose k := Nat.cast_nonneg _
  calc (n.choose k : ℝ) * ∑ z ∈ range (N + 1), (N.choose z : ℝ) *
        ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 k z y
      ≤ (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * ∑ y ∈ range (N + 1), G y) :=
        mul_le_mul_of_nonneg_left hstep hCk
    _ ≤ (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) *
          ((1 / 2 : ℝ) ^ k * (N : ℝ) * t * (1 - t / 2) ^ (N - 1) +
          (3 / 4 : ℝ) ^ k * ρ * (N.choose 2 : ℝ) * t ^ 2 * (1 - t / 2) ^ (N - 2) +
          ρ ^ 2 * (N.choose 3 : ℝ) * t ^ 3 * (ρ * t + (1 - t / 2)) ^ (N - 3))) := by
        gcongr
    _ = s071T1 n k + s071T2 n m0 k + s071T3 n m0 k := by
        unfold s071T1 s071T2 s071T3
        have e1 : n - k - 1 = N - 1 := rfl
        have e2 : n - k - 2 = N - 2 := rfl
        have e3 : n - k - 3 = N - 3 := rfl
        rw [e1, e2, e3]
        ring

/-- **The triple sum is at most `∑_{1 ≤ k ≤ n} (T₁ + T₂ + T₃)`.** -/
theorem s071_triple_le (n m0 : ℕ) :
    s071Triple n m0 ≤ ∑ k ∈ range (n + 1),
      (if 1 ≤ k then s071T1 n k + s071T2 n m0 k + s071T3 n m0 k else 0) := by
  unfold s071Triple
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with hk
  · exact s071_inner_le n m0 k hk
  · have hk0 : k = 0 := by omega
    subst hk0
    refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ ?_)))
    unfold s071g
    simp

end Modal.Random
