import Maths.Random.S228Prob
import Maths.Random.S071Dens
import Maths.Random.S209Sum

/-!
# S228(c) for `τ₂`: the first-moment sum tends to `0` outside a set of density `0`

`T(n) = ∑_{k=1}^n ∑_{j} e(n,k,j)` (`s228e`, the book's `e^{τ₂}_{k,m}` with `m = j + 2`). With
`u = n 2^{-k}` and `P_k = (u/2)^k e^{-u/2}/k!`:

* `4^k ≤ n` (`s228_regI`): `∑_j e ≤ e^{3/4} n^{k+2} e^{-√n/2}` (binomial theorem, `u ≥ √n`);
* `4^k > n` (`s228_regII`): `∑_j e ≤ 4e(k+1) u P_k + n·2X⁴e^{-X/3} + n·60 n² 2^{-n/2}` (`X = 2^k`),
  by three
  ranges of `j`: the main range (`|E| ≤ 2^k - k` and `≤ n/2`), where `e ≤ (e/8) u² 2^k P_k 2^{-j}
  exp(-n 2^{-j-4})`; `|E|` above `2^k - k`; `|E|` above `n/2 - k`.
* At sizes outside `s228Exc` (`(x_k - 1)² < 45 ln k/k` for some `k`, `x_k = n/(k 2^{k+1})`),
  `(k+1) u P_k ≤ 400/k²` (`s228_good_term`).
* `s228Exc` has density `0` (`s228_Exc_density`; the proof of `s071_Exc_density` with `45`).
* `s228_T_tendsto`: `T(n) → 0` along the sizes outside `s228Exc`.

This replaces the book's steps 1–4 by cruder estimates (no claim of boundedness, no rate).
-/

namespace Modal.S228

open Modal.Random Finset Real Filter Topology

/-- `u = n 2^{-k}`. -/
noncomputable def uu (n k : ℕ) : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ k

lemma uu_nonneg (n k : ℕ) : 0 ≤ uu n k := by unfold uu; positivity

/-- The factor for the triple. -/
noncomputable def AA (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k + 4)

/-- The binomial factor for `|E \ {r,y}| = j`. -/
noncomputable def BB (N k j : ℕ) : ℝ :=
  (N.choose j : ℝ) * ((1 / 2 : ℝ) ^ k) ^ j * (1 - (1 / 2 : ℝ) ^ k) ^ (N - j)

/-- The factor `((1 + 2^{-m})/4)^j`. -/
noncomputable def CC (j : ℕ) : ℝ := ((1 + (1 / 2 : ℝ) ^ (j + 2)) / 4) ^ j

/-- The factor `β_m^{N - j}`. -/
noncomputable def DD (N j : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ (j + 3)) ^ (N - j)

lemma s228e_eq (n k j : ℕ) :
    s228e n k j = AA n k * BB (n - k - 2) k j * CC j * DD (n - k - 2) j := by
  unfold s228e AA BB CC DD
  rw [← pow_mul]
  ring

lemma AA_nonneg (n k : ℕ) : 0 ≤ AA n k := by unfold AA; positivity

lemma half_pow_le_one (k : ℕ) : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma BB_nonneg (N k j : ℕ) : 0 ≤ BB N k j := by
  unfold BB
  have := half_pow_le_one k
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

lemma CC_nonneg (j : ℕ) : 0 ≤ CC j := by unfold CC; positivity

lemma DD_nonneg (N j : ℕ) : 0 ≤ DD N j := by
  unfold DD
  have := half_pow_le_one (j + 3)
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ (j + 3) := by linarith
  positivity

lemma DD_le_one (N j : ℕ) : DD N j ≤ 1 := by
  unfold DD
  have := half_pow_le_one (j + 3)
  have : 0 ≤ (1 / 2 : ℝ) ^ (j + 3) := by positivity
  exact pow_le_one₀ (by linarith) (by linarith)

lemma s228e_nonneg (n k j : ℕ) : 0 ≤ s228e n k j := by
  rw [s228e_eq]
  have := AA_nonneg n k; have := BB_nonneg (n - k - 2) k j; have := CC_nonneg j
  have := DD_nonneg (n - k - 2) j
  positivity

/-- `A ≤ u^{k+2}/(16 k!)`. -/
lemma AA_le (n k : ℕ) : AA n k ≤ uu n k ^ (k + 2) / k.factorial / 16 := by
  have h1 := s071_choose_le n k
  have hu : 0 ≤ uu n k := uu_nonneg n k
  have h2 : ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ uu n k := by
    unfold uu; gcongr; exact_mod_cast Nat.sub_le n k
  have h3 : ((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ uu n k := by
    unfold uu; gcongr; exact_mod_cast (by omega : n - k - 1 ≤ n)
  have e : AA n k = ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) *
      (((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) * (((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) / 16 := by
    unfold AA
    rw [show k ^ 2 + 2 * k + 4 = k ^ 2 + k + k + 4 by ring, pow_add, pow_add, pow_add]
    norm_num; ring
  rw [e]
  have h0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) := by positivity
  have h0' : 0 ≤ ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  have h0'' : 0 ≤ ((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  calc _ ≤ (uu n k ^ k / k.factorial) * uu n k * uu n k / 16 := by
        gcongr
        · exact h1
    _ = _ := by ring

/-- `A ≤ n^{k+2}`. -/
lemma AA_le' (n k : ℕ) : AA n k ≤ (n : ℝ) ^ (k + 2) := by
  unfold AA
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have h2 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have h3 : ((n - k - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k - 1 ≤ n)
  have h4 := half_pow_le_one (k ^ 2 + 2 * k + 4)
  calc _ ≤ (n : ℝ) ^ k * n * n * 1 := by gcongr
    _ = _ := by ring

lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have h := exp_one_lt_d9
  have e : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_natCast_mul]; norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

/-- `C_j ≤ 2 · 4^{-j}`. -/
lemma CC_le (j : ℕ) : CC j ≤ 2 * (1 / 4 : ℝ) ^ j := by
  have e : CC j = (1 + (1 / 2 : ℝ) ^ (j + 2)) ^ j * (1 / 4 : ℝ) ^ j := by
    unfold CC; rw [div_eq_mul_one_div, mul_pow]
  rw [e]
  have hj : (j : ℝ) * (1 / 2 : ℝ) ^ (j + 2) ≤ 1 / 2 := by
    have h1 : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (1 / 2 : ℝ) ^ (j + 2) = (1 / 4) * (1 / 2) ^ j := by rw [pow_add]; norm_num; ring
    have h3 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [h2]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]
  have := (s209_one_add_pow_le (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (j + 2)) j).trans
    ((exp_le_exp.2 hj).trans exp_half_le_two)
  have h4 : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
  calc (1 + (1 / 2 : ℝ) ^ (j + 2)) ^ j * (1 / 4) ^ j ≤ 2 * (1 / 4) ^ j := by gcongr

/-- `C_j ≤ 2^{-j}`. -/
lemma CC_le_half (j : ℕ) : CC j ≤ (1 / 2 : ℝ) ^ j := by
  unfold CC
  have := half_pow_le_one (j + 2)
  exact pow_le_pow_left₀ (by positivity) (by linarith) j

/-- A binomial probability is at most `1`. -/
lemma BB_le_one (N k j : ℕ) : BB N k j ≤ 1 := by
  unfold BB
  set t : ℝ := (1 / 2 : ℝ) ^ k
  have ht : t ≤ 1 := half_pow_le_one k
  have ht0 : 0 ≤ t := by positivity
  by_cases hj : j ≤ N
  · have hsum := add_pow t (1 - t) N
    rw [show t + (1 - t) = 1 by ring, one_pow] at hsum
    have hmem : j ∈ range (N + 1) := mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun m => t ^ m * (1 - t) ^ (N - m) * (N.choose m : ℝ))
      (fun m _ => by have : 0 ≤ 1 - t := by linarith
                     positivity) hmem
    rw [← hsum] at this
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-! ## Regime I: `4^k ≤ n` -/

lemma two_k_le (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k ≤ 3 / 2 := by
  have h1 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

/-- **Regime I.** -/
lemma s228_regI (n k : ℕ) (hk : 1 ≤ k) (h4 : 4 ^ k ≤ n) :
    ∑ j ∈ range (n - k - 2 + 1), s228e n k j ≤
      exp (3 / 4) * (n : ℝ) ^ (k + 2) * exp (-(√n / 2)) := by
  set t : ℝ := (1 / 2 : ℝ) ^ k with ht
  set N := n - k - 2 with hN
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := half_pow_le_one k
  have hk4 : k + 2 ≤ n := by
    have : k + 2 ≤ 4 ^ k := by
      have := Nat.lt_two_pow_self (n := k)
      have h2 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      have h3 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [h2]; nlinarith
    omega
  -- the sum over `j`
  have hsum : ∑ j ∈ range (N + 1), s228e n k j ≤ AA n k * (1 - t / 2) ^ N := by
    have hbin := add_pow (t / 2) (1 - t) N
    rw [show t / 2 + (1 - t) = 1 - t / 2 by ring] at hbin
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [s228e_eq]
    have hA := AA_nonneg n k
    have hB : BB N k j * CC j * DD N j ≤ (t / 2) ^ j * (1 - t) ^ (N - j) * (N.choose j : ℝ) := by
      have h1 := CC_le_half j
      have h2 := DD_le_one N j
      have hB0 := BB_nonneg N k j
      have hC0 := CC_nonneg j
      have hD0 := DD_nonneg N j
      calc BB N k j * CC j * DD N j ≤ BB N k j * (1 / 2) ^ j * 1 := by gcongr
        _ = _ := by unfold BB; rw [ht, div_pow]; ring
    calc AA n k * BB N k j * CC j * DD N j = AA n k * (BB N k j * CC j * DD N j) := by ring
      _ ≤ _ := by gcongr
  refine hsum.trans ?_
  have hn : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  -- `u ≥ √n`
  have hu : √n ≤ (n : ℝ) * t := by
    have h2k : ((2 : ℝ) ^ k) ^ 2 ≤ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact_mod_cast h4
    have hs : (2 : ℝ) ^ k ≤ √n := Real.le_sqrt_of_sq_le h2k
    have hsq : √n * √n = n := Real.mul_self_sqrt (by positivity)
    have h3 : (2 : ℝ) ^ k * t = 1 := by rw [ht, ← mul_pow]; norm_num
    have hs0 : 0 ≤ √n := Real.sqrt_nonneg _
    have h5 : 1 ≤ √n * t := by nlinarith [mul_le_mul_of_nonneg_right hs ht0]
    calc √n = √n * 1 := by ring
      _ ≤ √n * (√n * t) := by gcongr
      _ = (n : ℝ) * t := by rw [← mul_assoc, hsq]
  have hNt : (n : ℝ) * t - 3 / 2 ≤ (N : ℝ) * t := by
    have hNc : (N : ℝ) = n - k - 2 := by
      rw [hN, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hNc]
    have := two_k_le k hk
    nlinarith
  have h1 : (1 - t / 2) ^ N ≤ exp (-(N * (t / 2))) := s071_one_sub_pow_le (by linarith) N
  have h2 : exp (-(N * (t / 2))) ≤ exp (3 / 4) * exp (-(√n / 2)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  calc AA n k * (1 - t / 2) ^ N ≤ (n : ℝ) ^ (k + 2) * (exp (3 / 4) * exp (-(√n / 2))) := by
        exact mul_le_mul (AA_le' n k) (h1.trans h2) (by
          have : 0 ≤ 1 - t / 2 := by linarith
          positivity) (by positivity)
    _ = _ := by ring

/-! ## Regime II: the three ranges of `j` -/

/-- `P_k = (u/2)^k e^{-u/2}/k!`. -/
noncomputable def PP (n k : ℕ) : ℝ := (uu n k / 2) ^ k * exp (-(uu n k / 2)) / k.factorial

lemma PP_nonneg (n k : ℕ) : 0 ≤ PP n k := by unfold PP; have := uu_nonneg n k; positivity

lemma uu_mul (n k : ℕ) : uu n k * 2 ^ k = n := by
  unfold uu; rw [mul_assoc, ← mul_pow]; norm_num

/-- **The main range.** -/
lemma s228_termA (n k j : ℕ) (hA1 : k + j + 2 ≤ 2 ^ k) (hA2 : 2 * (k + j + 2) ≤ n) :
    s228e n k j ≤ exp 1 / 8 * uu n k ^ 2 * 2 ^ k * PP n k * (1 / 2 : ℝ) ^ j *
      exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := by
  set u := uu n k with hu
  set t : ℝ := (1 / 2 : ℝ) ^ k with ht
  have hu0 : 0 ≤ u := uu_nonneg n k
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := half_pow_le_one k
  set N := n - k - 2 with hN
  have hNj : ((N - j : ℕ) : ℝ) = n - (k + j + 2) := by
    rw [hN, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hkt : ((k : ℝ) + j + 2) * t ≤ 1 := by
    have h1 : ((k + j + 2 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hA1
    have h3 : (2 : ℝ) ^ k * t = 1 := by rw [ht, ← mul_pow]; norm_num
    push_cast at h1
    nlinarith
  have hnt : (n : ℝ) * t = u := rfl
  -- the binomial factor
  have hB : BB N k j ≤ u ^ j / j.factorial * exp (1 - u) := by
    unfold BB
    have h1 := s071_choose_le' (show N ≤ n by omega) j ht0
    have h2 : (1 - t) ^ (N - j) ≤ exp (1 - u) := by
      refine (s071_one_sub_pow_le ht1 _).trans (exp_le_exp.2 ?_)
      rw [hNj, ← hnt]; nlinarith
    rw [← ht]
    have : 0 ≤ (1 - t) ^ (N - j) := pow_nonneg (by linarith) _
    calc (N.choose j : ℝ) * t ^ j * (1 - t) ^ (N - j) ≤ ((n : ℝ) * t) ^ j / j.factorial *
          exp (1 - u) := by gcongr
      _ = _ := by rw [hnt]
  -- the factor `β`
  have hD : DD N j ≤ exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := by
    unfold DD
    refine (s071_one_sub_pow_le (half_pow_le_one _) _).trans (exp_le_exp.2 ?_)
    rw [hNj]
    have h2 : (n : ℝ) / 2 ≤ n - (k + j + 2) := by
      have : ((2 * (k + j + 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast hA2
      push_cast at this; linarith
    have h3 : (1 / 2 : ℝ) ^ (j + 4) = (1 / 2) ^ (j + 3) / 2 := by rw [pow_succ]; ring
    rw [h3]
    have h4 : (0 : ℝ) ≤ (1 / 2) ^ (j + 3) := by positivity
    nlinarith
  have hC := CC_le j
  have hA := AA_le n k
  -- the Poisson factors
  have hP1 : u ^ k * exp (-(u / 2)) / k.factorial = 2 ^ k * PP n k := by
    unfold PP; rw [← hu, div_pow]; field_simp
  have hP2 : (u / 4) ^ j * exp (-(u / 2)) / j.factorial ≤ (1 / 2 : ℝ) ^ j := by
    have h := s071_poisson (by positivity : 0 ≤ u / 2) j
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    rw [div_le_iff₀ hf]
    calc (u / 4) ^ j * exp (-(u / 2)) = (1 / 2) ^ j * ((u / 2) ^ j * exp (-(u / 2))) := by
          rw [show u / 4 = 1 / 2 * (u / 2) by ring, mul_pow]; ring
      _ ≤ (1 / 2) ^ j * j.factorial := by gcongr
  have hA0 := AA_nonneg n k
  have hB0 := BB_nonneg N k j
  have hC0 := CC_nonneg j
  have hD0 := DD_nonneg N j
  rw [s228e_eq]
  calc AA n k * BB N k j * CC j * DD N j
      ≤ (u ^ (k + 2) / k.factorial / 16) * (u ^ j / j.factorial * exp (1 - u)) *
          (2 * (1 / 4 : ℝ) ^ j) * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := by
        gcongr
    _ = exp 1 / 8 * u ^ 2 * (u ^ k * exp (-(u / 2)) / k.factorial) *
          ((u / 4) ^ j * exp (-(u / 2)) / j.factorial) *
          exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := by
        rw [show (1 : ℝ) - u = 1 + (-(u / 2) + -(u / 2)) by ring, exp_add, exp_add]
        have h44 : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by rw [← mul_pow]; norm_num
        rw [div_pow, one_div_pow]; field_simp
        linear_combination (-(u ^ 2 * u ^ k * u ^ j * 16)) * h44
    _ ≤ exp 1 / 8 * u ^ 2 * (2 ^ k * PP n k) * (1 / 2 : ℝ) ^ j *
          exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := by
        rw [hP1]
        have : 0 ≤ exp 1 / 8 * u ^ 2 * (2 ^ k * PP n k) := by
          have := PP_nonneg n k; positivity
        gcongr
    _ = _ := by ring

lemma log_four_ge : (4 / 3 : ℝ) ≤ log 4 := by
  have h := log_two_gt_d9
  have : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  rw [this]; linarith

lemma uu_lt (n k : ℕ) (hn4 : n < 4 ^ k) : uu n k < 2 ^ k := by
  have h := uu_mul n k
  have hX : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : (n : ℝ) < (2 ^ k) * 2 ^ k := by
    rw [← mul_pow]; norm_num; exact_mod_cast hn4
  nlinarith

lemma pow_div_fact_le (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    u ^ (k + 2) / k.factorial ≤ u ^ 2 * exp u := by
  have h := pow_div_factorial_le_exp u hu k
  calc u ^ (k + 2) / k.factorial = u ^ 2 * (u ^ k / k.factorial) := by ring
    _ ≤ u ^ 2 * exp u := by gcongr

/-- **`|E|` above `2^k - k`.** -/
lemma s228_termB (n k j : ℕ) (hn4 : n < 4 ^ k) (hB : 2 ^ k < k + j + 2) :
    s228e n k j ≤ 2 * ((2 : ℝ) ^ k) ^ 4 * exp (-((2 : ℝ) ^ k / 3)) := by
  set u := uu n k with hu
  set X : ℝ := 2 ^ k with hX
  have hu0 : 0 ≤ u := uu_nonneg n k
  have hX0 : 0 < X := by positivity
  have huX : u < X := uu_lt n k hn4
  have hj : X - k - 2 ≤ (j : ℝ) := by
    have : ((2 ^ k : ℕ) : ℝ) < ((k + j + 2 : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast at this; linarith
  have hA0 := AA_nonneg n k
  have hC0 := CC_nonneg j
  have hB1 := BB_le_one (n - k - 2) k j
  have hD1 := DD_le_one (n - k - 2) j
  have hB0 := BB_nonneg (n - k - 2) k j
  have hD0 := DD_nonneg (n - k - 2) j
  have h4j : (4 : ℝ) ^ j = exp (j * log 4) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h4k : (4 : ℝ) ^ (k + 2) = exp ((k + 2 : ℕ) * log 4) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hl := log_four_ge
  have key : exp u * (1 / 4 : ℝ) ^ j ≤ 4 ^ (k + 2) * exp (-(X / 3)) := by
    rw [one_div_pow, h4j, h4k, mul_one_div, ← exp_sub, ← exp_add]
    refine exp_le_exp.2 ?_
    push_cast
    nlinarith
  have hXk : X ^ 2 = 4 ^ k := by rw [hX, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [s228e_eq]
  calc AA n k * BB (n - k - 2) k j * CC j * DD (n - k - 2) j
      ≤ (u ^ (k + 2) / k.factorial / 16) * 1 * (2 * (1 / 4 : ℝ) ^ j) * 1 := by
        gcongr
        · exact AA_le n k
        · exact CC_le j
    _ ≤ (u ^ 2 * exp u / 16) * 1 * (2 * (1 / 4 : ℝ) ^ j) * 1 := by
        gcongr; exact pow_div_fact_le u hu0 k
    _ = u ^ 2 * (exp u * (1 / 4 : ℝ) ^ j) / 8 := by ring
    _ ≤ X ^ 2 * (4 ^ (k + 2) * exp (-(X / 3))) / 8 := by gcongr
    _ = 2 * X ^ 4 * exp (-(X / 3)) := by
        rw [pow_add, ← hXk]; ring

/-- `q = √(1/2)`. -/
noncomputable def qq : ℝ := √(1 / 2)

lemma qq_sq : qq ^ 2 = 1 / 2 := by unfold qq; rw [sq_sqrt]; norm_num

lemma qq_nonneg : 0 ≤ qq := Real.sqrt_nonneg _

lemma qq_le_one : qq ≤ 1 := by
  unfold qq; rw [sqrt_le_one]; norm_num

lemma qq_four (j : ℕ) : qq ^ (4 * j) = (1 / 4 : ℝ) ^ j := by
  rw [pow_mul, show qq ^ 4 = (qq ^ 2) ^ 2 by ring, qq_sq]; norm_num

lemma exp_two_le : exp (2 : ℝ) ≤ 15 / 2 := by
  have h := exp_one_lt_d9
  have e : exp (2 : ℝ) = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  rw [e]; nlinarith [exp_pos 1]

/-- **`|E|` above `n/2 - k`.** -/
lemma s228_termC (n k j : ℕ) (hn : 8 ≤ n) (hC1 : k + j + 2 ≤ 2 ^ k)
    (hC2 : n < 2 * (k + j + 2)) :
    s228e n k j ≤ 60 * (n : ℝ) ^ 2 * qq ^ n := by
  set u := uu n k with hu
  have hu0 : 0 ≤ u := uu_nonneg n k
  have hu2 : u ≤ 2 := by
    have h := uu_mul n k
    have h1 : ((n : ℕ) : ℝ) < 2 * ((k + j + 2 : ℕ) : ℝ) := by exact_mod_cast hC2
    have h2 : ((k + j + 2 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hC1
    have hX : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith
  have hA0 := AA_nonneg n k
  have hC0 := CC_nonneg j
  have hB1 := BB_le_one (n - k - 2) k j
  have hD1 := DD_le_one (n - k - 2) j
  have hB0 := BB_nonneg (n - k - 2) k j
  have hD0 := DD_nonneg (n - k - 2) j
  have hq0 := qq_nonneg
  have hq1 := qq_le_one
  have he : u ^ 2 * exp u ≤ u ^ 2 * (15 / 2) :=
    mul_le_mul_of_nonneg_left ((exp_le_exp.2 hu2).trans exp_two_le) (by positivity)
  have hA : AA n k ≤ u ^ 2 * (15 / 2) / 16 :=
    (AA_le n k).trans (by
      have := pow_div_fact_le u hu0 k
      rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hqn : 0 ≤ qq ^ n := pow_nonneg hq0 n
  rw [s228e_eq]
  have hstep : AA n k * BB (n - k - 2) k j * CC j * DD (n - k - 2) j ≤
      u ^ 2 * (15 / 2) / 16 * CC j := by
    calc AA n k * BB (n - k - 2) k j * CC j * DD (n - k - 2) j ≤
        (u ^ 2 * (15 / 2) / 16) * 1 * CC j * 1 := by gcongr
      _ = _ := by ring
  refine hstep.trans ?_
  by_cases h4 : 4 * k ≤ n
  · -- `4j ≥ n - 8`
    have hj : n - 8 ≤ 4 * j := by omega
    have hq : (1 / 4 : ℝ) ^ j ≤ 16 * qq ^ n := by
      rw [← qq_four]
      have h1 : qq ^ (4 * j) ≤ qq ^ (n - 8) := pow_le_pow_of_le_one hq0 hq1 hj
      have h2 : qq ^ n = qq ^ (n - 8) * (1 / 16) := by
        rw [show (1 / 16 : ℝ) = (qq ^ 2) ^ 4 by rw [qq_sq]; norm_num, ← pow_mul, ← pow_add]
        congr 1; omega
      linarith
    have hC := CC_le j
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc u ^ 2 * (15 / 2) / 16 * CC j ≤ 2 ^ 2 * (15 / 2) / 16 * (2 * (16 * qq ^ n)) := by
          gcongr
          exact hC.trans (by linarith)
      _ = 60 * qq ^ n := by ring
      _ ≤ 60 * (n : ℝ) ^ 2 * qq ^ n := by nlinarith
  · -- `u² ≤ n² qⁿ`
    have hu2' : u ^ 2 ≤ (n : ℝ) ^ 2 * qq ^ n := by
      have e : u ^ 2 = (n : ℝ) ^ 2 * qq ^ (4 * k) := by
        rw [qq_four, hu]; unfold uu; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (by positivity)
    have hC : CC j ≤ 2 := (CC_le j).trans (by
      have : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    calc u ^ 2 * (15 / 2) / 16 * CC j ≤ ((n : ℝ) ^ 2 * qq ^ n) * (15 / 2) / 16 * 2 := by
          gcongr
      _ ≤ 60 * (n : ℝ) ^ 2 * qq ^ n := by nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hqn]

lemma mul_exp_neg_le_one (x : ℝ) : x * exp (-x) ≤ 1 := by
  have h := add_one_le_exp x
  have hp := exp_pos (-x)
  have : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  nlinarith

/-- `∑_j 2^{-j} exp(-n 2^{-j-4}) ≤ 16 (log₂ n + 2)/n`. -/
lemma s228_geo (n M : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) ≤
      16 * (Nat.log 2 n + 2) / n := by
  set L := Nat.log 2 n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set f : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  have hfa : ∀ j, f j = 16 / n * (((n : ℝ) * (1 / 2) ^ (j + 4)) *
      exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))) := fun j => by
    simp only [f]; rw [pow_add]; field_simp; norm_num
  set M' := max M (L + 1)
  have h1 : ∑ j ∈ range M, f j ≤ ∑ j ∈ range M', f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_left _ _))
      fun j _ _ => hf0 j
  rw [← Finset.sum_range_add_sum_Ico _ (le_max_right M (L + 1))] at h1
  refine h1.trans ?_
  have hA : ∑ j ∈ range (L + 1), f j ≤ 16 / n * (L + 1) := by
    calc ∑ j ∈ range (L + 1), f j ≤ ∑ j ∈ range (L + 1), 16 / (n : ℝ) * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hfa]; gcongr; exact mul_exp_neg_le_one _
      _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hB : ∑ j ∈ Ico (L + 1) M', f j ≤ 16 / n * 1 := by
    have hlt : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    calc ∑ j ∈ Ico (L + 1) M', f j ≤ ∑ j ∈ Ico (L + 1) M', 16 / (n : ℝ) *
          ((n : ℝ) / 16 * (1 / 2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [f]
          have : exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) ≤ 1 := by
            rw [exp_le_one_iff]; have : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (j + 4) := by positivity
            linarith
          have e : 16 / (n : ℝ) * ((n : ℝ) / 16 * (1 / 2 : ℝ) ^ j) = (1 / 2) ^ j := by
            field_simp
          rw [e]
          calc (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) ≤ (1 / 2) ^ j * 1 := by
                gcongr
            _ = _ := by ring
      _ = 16 / n * ((n : ℝ) / 16 * ∑ j ∈ Ico (L + 1) M', (1 / 2 : ℝ) ^ j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ 16 / n * ((n : ℝ) / 16 * ((1 / 2 : ℝ) ^ (L + 1) / (1 - 1 / 2))) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ ≤ 16 / n * 1 := by
          gcongr
          have h2 : (2 : ℝ) ^ (L + 1) * (1 / 2) ^ (L + 1) = 1 := by rw [← mul_pow]; norm_num
          have h3 : (0 : ℝ) < (1 / 2) ^ (L + 1) := by positivity
          have : (n : ℝ) * (1 / 2) ^ (L + 1) ≤ 1 := by nlinarith
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          nlinarith
  calc ∑ j ∈ range (L + 1), f j + ∑ j ∈ Ico (L + 1) M', f j ≤ 16 / n * (L + 1) + 16 / n * 1 :=
        add_le_add hA hB
    _ = _ := by ring

/-- **Regime II.** -/
lemma s228_regII (n k : ℕ) (hk : 1 ≤ k) (hn4 : n < 4 ^ k) (hn : 8 ≤ n) :
    ∑ j ∈ range (n - k - 2 + 1), s228e n k j ≤
      4 * exp 1 * (k + 1) * uu n k * PP n k + n * (2 * ((2 : ℝ) ^ k) ^ 4 *
        exp (-((2 : ℝ) ^ k / 3))) + n * (60 * (n : ℝ) ^ 2 * qq ^ n) := by
  set fA : ℕ → ℝ := fun j => exp 1 / 8 * uu n k ^ 2 * 2 ^ k * PP n k * (1 / 2 : ℝ) ^ j *
    exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))
  set fB : ℝ := 2 * ((2 : ℝ) ^ k) ^ 4 * exp (-((2 : ℝ) ^ k / 3))
  set fC : ℝ := 60 * (n : ℝ) ^ 2 * qq ^ n
  have hP := PP_nonneg n k
  have hu := uu_nonneg n k
  have hfA : ∀ j, 0 ≤ fA j := fun j => by positivity
  have hfB : 0 ≤ fB := by positivity
  have hfC : 0 ≤ fC := by have := qq_nonneg; positivity
  have hterm : ∀ j ∈ range (n - k - 2 + 1), s228e n k j ≤ fA j + fB + fC := by
    intro j hj
    have hj' : j ≤ n - k - 2 := by have := mem_range.1 hj; omega
    by_cases hb : 2 ^ k < k + j + 2
    · have := s228_termB n k j hn4 hb; linarith [hfA j]
    · push Not at hb
      by_cases hc : n < 2 * (k + j + 2)
      · have := s228_termC n k j hn hb hc; linarith [hfA j]
      · push Not at hc
        have h1 := s228_termA n k j hb hc
        have h2 : fA j = exp 1 / 8 * uu n k ^ 2 * 2 ^ k * PP n k * (1 / 2 : ℝ) ^ j *
            exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := rfl
        linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : ((n - k - 2 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k - 2 + 1 ≤ n)
  have hsumA : ∑ j ∈ range (n - k - 2 + 1), fA j ≤ 4 * exp 1 * (k + 1) * uu n k * PP n k := by
    have e : ∑ j ∈ range (n - k - 2 + 1), fA j = exp 1 / 8 * uu n k ^ 2 * 2 ^ k * PP n k *
        ∑ j ∈ range (n - k - 2 + 1), (1 / 2 : ℝ) ^ j *
          exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp only [fA]; ring
    rw [e]
    have hg := s228_geo n (n - k - 2 + 1) (by omega)
    have hL : (Nat.log 2 n : ℝ) + 2 ≤ 2 * k + 1 := by
      have : Nat.log 2 n < 2 * k := Nat.log_lt_of_lt_pow (by omega) (by
        rw [pow_mul]; norm_num; exact hn4)
      have : (Nat.log 2 n : ℝ) + 1 ≤ 2 * k := by exact_mod_cast this
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hum := uu_mul n k
    calc exp 1 / 8 * uu n k ^ 2 * 2 ^ k * PP n k * ∑ j ∈ range (n - k - 2 + 1),
          (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))
        ≤ exp 1 / 8 * uu n k ^ 2 * 2 ^ k * PP n k * (16 * (Nat.log 2 n + 2) / n) := by
          gcongr
      _ = 2 * exp 1 * uu n k * PP n k * (Nat.log 2 n + 2) := by
          rw [← hum]; field_simp; ring
      _ ≤ 2 * exp 1 * uu n k * PP n k * (2 * k + 2) := by gcongr; linarith
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_right hcard hfB
  have := mul_le_mul_of_nonneg_right hcard hfC
  linarith

/-! ## The good sizes -/

/-- The sizes away from the exceptional ones: `(x_k - 1)² ≥ 45 ln k / k` for all `k ≥ 1`. -/
def s228Good (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 45 * log k / k ≤ (s071x n k - 1) ^ 2

/-- The exceptional sizes. -/
def s228Exc : Set ℕ := {n | ¬ s228Good n}

/-- **At good sizes** `(k+1) u P_k ≤ 400/k²`. -/
lemma s228_good_term (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hg : 45 * log k / k ≤ (s071x n k - 1) ^ 2) :
    ((k : ℝ) + 1) * uu n k * PP n k ≤ 400 / (k : ℝ) ^ 2 := by
  set U := uu n k with hU
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hU0 : 0 < U := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hU]; unfold uu; positivity
  have hp : PP n k ≤ exp (-(k * (√(U / 2 / k) - 1) ^ 2)) := by
    unfold PP; rw [← hU]; exact s071_poi_le hk (by positivity)
  have hP0 := PP_nonneg n k
  set x : ℝ := U / 2 / k with hxdef
  have hx0 : 0 < x := by positivity
  have hs := sqrt_nonneg x
  have h2 : (√x) ^ 2 = x := sq_sqrt hx0.le
  by_cases h8 : 8 * (k : ℝ) ≤ U
  · -- large `u`
    have hx : 4 ≤ x := by rw [hxdef, le_div_iff₀ hk0]; linarith
    have hsq : x / 4 ≤ (√x - 1) ^ 2 := by
      have hs2 : 2 ≤ √x := by nlinarith
      nlinarith
    have hkx : U / 8 ≤ k * (√x - 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hk0.le
      have e : (k : ℝ) * (x / 4) = U / 8 := by rw [hxdef]; field_simp; ring
      linarith
    have hexp : PP n k ≤ exp (-(1 / 8 * U)) := hp.trans (exp_le_exp.2 (by linarith))
    have h4 := s071_pow_exp hU0.le (by norm_num : (0 : ℝ) < 1 / 8) 4
    have hk2 : 2 * (k : ℝ) ≤ U / 4 := by linarith
    calc ((k : ℝ) + 1) * U * PP n k ≤ (U / 4) * U * exp (-(1 / 8 * U)) := by
          gcongr; linarith
      _ = U ^ 4 * exp (-(1 / 8 * U)) / (4 * U ^ 2) := by field_simp
      _ ≤ (Nat.factorial 4 / (1 / 8) ^ 4) / (4 * (64 * (k : ℝ) ^ 2)) := by
          gcongr
          nlinarith
      _ ≤ 400 / (k : ℝ) ^ 2 := by
          norm_num [Nat.factorial]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (k : ℝ)]
  · push Not at h8
    have hx4 : x < 4 := by rw [hxdef, div_lt_iff₀ hk0]; linarith
    have h9 : (x - 1) ^ 2 ≤ 9 * (√x - 1) ^ 2 := by
      have hs2 : √x < 2 := by nlinarith
      have e : x - 1 = (√x - 1) * (√x + 1) := by nlinarith
      rw [e, mul_pow]
      have : (√x + 1) ^ 2 ≤ 9 := by nlinarith
      nlinarith [sq_nonneg (√x - 1)]
    have hxs : s071x n k = x := by rw [s071x_eq, hxdef, hU]; unfold uu; ring
    have hlogk : 5 * log k ≤ k * (√x - 1) ^ 2 := by
      have h1 : 45 * log k / k ≤ 9 * (√x - 1) ^ 2 := by rw [← hxs]; exact hg.trans (hxs ▸ h9)
      rw [div_le_iff₀ hk0] at h1
      nlinarith
    have hexp : PP n k ≤ 1 / (k : ℝ) ^ 5 := by
      refine hp.trans ?_
      calc exp (-(k * (√x - 1) ^ 2)) ≤ exp (-(5 * log k)) := exp_le_exp.2 (by linarith)
        _ = 1 / (k : ℝ) ^ 5 := by
            rw [show -(5 * log (k : ℝ)) = log (((k : ℝ) ^ 5)⁻¹) by
              rw [log_inv, log_pow]; push_cast; ring, exp_log (by positivity)]
            ring
    calc ((k : ℝ) + 1) * U * PP n k ≤ (2 * k) * (8 * k) * (1 / (k : ℝ) ^ 5) := by
          gcongr; linarith
      _ = 16 / (k : ℝ) ^ 3 := by field_simp; ring
      _ ≤ 400 / (k : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
          nlinarith [pow_pos hk0 2]

lemma s228_mem_Exc {n : ℕ} :
    n ∈ s228Exc ↔ ∃ k, 1 ≤ k ∧ (s071x n k - 1) ^ 2 < 45 * log k / k := by
  simp only [s228Exc, s228Good, Set.mem_ofPred_eq, not_forall, not_le, exists_prop]

/-- The bound for one `η`. -/
lemma s228_dens_bound {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {m : ℕ} (_hm1 : 1 ≤ m)
    (hlog : ∀ k, m ≤ k → 45 * log k / k ≤ η ^ 2) (hmη : 1 ≤ η * m) (N : ℕ) :
    ((s228Exc ∩ Set.Iio N).ncard : ℝ) ≤ 8 * 2 ^ (m + 1) * m + 12 * η * N := by
  classical
  rw [s071_ncard_eq]
  set B : ℕ := 8 * 2 ^ (m + 1) * m
  set c : ℕ → ℝ := fun k => (2 : ℝ) ^ (k + 1) * k with hcdef
  set K := (range N).filter (fun k => m ≤ k ∧ k * 2 ^ k < N)
  have hsub : (range N).filter (· ∈ s228Exc) ⊆ range B ∪
      K.biUnion (fun k => (range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hnN, hE⟩ := hn
    obtain ⟨k, hk1, hk⟩ := s228_mem_Exc.1 hE
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hc0 : 0 < c k := by simp only [hcdef]; positivity
    have hx : s071x n k = (n : ℝ) / c k := by simp only [s071x, hcdef]
    rw [hx] at hk
    by_cases hkm : k < m
    · refine mem_union_left _ (mem_range.2 ?_)
      -- `(x - 1)² < 45`, so `x < 8`
      have hlk : log k ≤ k := (log_le_sub_one_of_pos hk0).trans (by linarith)
      have h27 : 45 * log k / k ≤ 45 := by
        rw [div_le_iff₀ hk0]; linarith
      have hx7 : (n : ℝ) / c k < 8 := by
        by_contra h
        push Not at h
        nlinarith
      rw [div_lt_iff₀ hc0] at hx7
      have hck : c k ≤ (2 : ℝ) ^ (m + 1) * m := by
        simp only [hcdef]
        have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
        have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      have : (n : ℝ) < B := by
        simp only [B]; push_cast; nlinarith
      exact_mod_cast this
    · push Not at hkm
      have hlt : (n / c k - 1) ^ 2 < η ^ 2 := hk.trans_le (hlog k hkm)
      have habs : |(n : ℝ) / c k - 1| < η := abs_lt_of_sq_lt_sq hlt hη0.le
      have habs' : |(n : ℝ) - c k| < η * c k := by
        have e : (n : ℝ) - c k = c k * ((n : ℝ) / c k - 1) := by field_simp
        rw [e, abs_mul, abs_of_pos hc0]
        nlinarith [abs_nonneg ((n : ℝ) / c k - 1)]
      refine mem_union_right _ (mem_biUnion.2 ⟨k, ?_, ?_⟩)
      · -- `k 2^k < n < N`
        have hgt : c k / 2 < n := by
          have := (abs_lt.1 habs').1
          nlinarith
        have hk2 : ((k * 2 ^ k : ℕ) : ℝ) < n := by
          push_cast; simp only [hcdef, pow_succ] at hgt; linarith
        have hk2' : k * 2 ^ k < n := by exact_mod_cast hk2
        have : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
        simp only [K, mem_filter, mem_range]
        exact ⟨by omega, hkm, by omega⟩
      · simp only [mem_filter, mem_range]; exact ⟨hnN, habs'⟩
  have hcard := card_le_card hsub
  have hcu := card_union_le (range B)
    (K.biUnion (fun k => (range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)))
  have hcb := card_biUnion_le (s := K)
    (t := fun k => (range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k))
  -- each interval has at most `3 η c_k` integers
  have hint : ∀ k ∈ K, ((((range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)).card : ℕ)
      : ℝ) ≤ 6 * η * ((k : ℝ) * 2 ^ k) := by
    intro k hk
    simp only [K, mem_filter] at hk
    have hc0 : 0 ≤ c k := by simp only [hcdef]; positivity
    refine (s071_interval_card N (c k) (η * c k) (by positivity)).trans ?_
    have h1 : 1 ≤ η * c k := by
      refine hmη.trans ?_
      simp only [hcdef]
      have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk.2.1
      have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      have : (m : ℝ) ≤ 2 ^ (k + 1) * k := by nlinarith
      gcongr
    have e : c k = 2 * ((k : ℝ) * 2 ^ k) := by simp only [hcdef, pow_succ]; ring
    rw [e] at h1 ⊢
    linarith
  have hsumK := s071_sum_k2k K N (fun k hk => by simp only [K, mem_filter] at hk; exact hk.2.2)
  calc (((range N).filter (· ∈ s228Exc)).card : ℝ)
      ≤ ((range B).card : ℝ) + ∑ k ∈ K,
          (((range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)).card : ℝ) := by
        have := hcard.trans (hcu.trans (Nat.add_le_add_left hcb _))
        exact_mod_cast this
    _ ≤ B + ∑ k ∈ K, 6 * η * ((k : ℝ) * 2 ^ k) := by
        rw [card_range]; exact add_le_add le_rfl (Finset.sum_le_sum hint)
    _ = B + 6 * η * ∑ k ∈ K, ((k : ℝ) * 2 ^ k) := by rw [Finset.mul_sum]
    _ ≤ B + 6 * η * (2 * N) := by gcongr
    _ = 8 * 2 ^ (m + 1) * m + 12 * η * N := by simp only [B]; push_cast; ring

/-- **The exceptional sizes have density `0`.** -/
theorem s228_Exc_density : DensityZero s228Exc := by
  unfold DensityZero
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 26) (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη : η ≤ 1 / 2 := min_le_right _ _
  have hηε : η ≤ ε / 26 := min_le_left _ _
  -- `45 ln k / k ≤ η²` for large `k`
  have hlim : Tendsto (fun k : ℕ => 45 * (log k / k)) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    have h2 := h.const_mul 45
    rw [mul_zero] at h2
    exact h2.congr fun k => by simp
  obtain ⟨m1, hm1⟩ := (eventually_atTop.1 (hlim.eventually (ge_mem_nhds (pow_pos hη0 2))))
  set m : ℕ := max (max m1 1) ⌈1 / η⌉₊ with hmdef
  have hm1' : 1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlog : ∀ k, m ≤ k → 45 * log k / k ≤ η ^ 2 := fun k hk => by
    have := hm1 k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk)
    rw [mul_div_assoc]; exact this
  have hmη : 1 ≤ η * m := by
    have h1 : 1 / η ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hη0] at h1; linarith
  -- the bound
  have hB : Tendsto (fun N : ℕ => (8 * 2 ^ (m + 1) * m : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hB (ε / 2) (by linarith)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hb := hN0 N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityFrac_nonneg _ _)]
  have hd := s228_dens_bound hη0 hη hm1' hlog hmη N
  unfold densityFrac
  calc ((s228Exc ∩ Set.Iio N).ncard : ℝ) / N ≤ (8 * 2 ^ (m + 1) * m + 12 * η * N) / N :=
        div_le_div_of_nonneg_right hd hNr.le
    _ = (8 * 2 ^ (m + 1) * m : ℝ) / N + 12 * η := by field_simp
    _ < ε := by nlinarith

/-! ## Limits -/

lemma s228_log4_tendsto : Tendsto (fun n : ℕ => Nat.log 4 n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  exact ⟨4 ^ M, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩

lemma s228_lim2 : Tendsto (fun n : ℕ => (1 / (Nat.log 4 n : ℝ))) atTop (𝓝 0) :=
  (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp s228_log4_tendsto))

lemma s228_lim3 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (Nat.log 4 n)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp s228_log4_tendsto

lemma s228_lim4 : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * qq ^ n) atTop (𝓝 0) := by
  refine tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 ?_
  rw [abs_of_nonneg qq_nonneg]
  unfold qq; rw [sqrt_lt' (by norm_num)]; norm_num

/-- `(log n)² ≤ √n/12` eventually. -/
lemma s228_log_sq : ∀ᶠ n : ℕ in atTop, log n ^ 2 ≤ √n / 12 := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 12)
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h'] with n ⟨hn, hn1⟩
  have hl : 0 ≤ log (n : ℝ) := log_nonneg hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast] at hn
  linarith

lemma s228_lim1 : Tendsto (fun n : ℕ => exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) *
    exp (-(√n / 2))) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => exp (3 / 4) * exp (-(√(n : ℝ) / 4))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => √(n : ℝ) / 4) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul (exp (3 / 4))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hs
  filter_upwards [s228_log_sq, eventually_ge_atTop 21] with n hl hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 3 ≤ log (n : ℝ) := by
    rw [le_log_iff_exp_le hn0]
    have : exp 3 ≤ 21 := by
      have h := exp_one_lt_d9
      have e : exp (3 : ℝ) = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
      have h1 : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos 1).le h.le 3
      rw [e]; norm_num at h1; linarith
    have : (21 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : (Nat.log 2 n : ℝ) ≤ 2 * log n := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : (1 / 2 : ℝ) ≤ log 2 := by have := log_two_gt_d9; linarith
    nlinarith
  have hpow : (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) = exp ((Nat.log 2 n + 3 : ℕ) * log n) := by
    rw [← Real.log_pow, exp_log (by positivity)]; ring
  rw [show exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√(n : ℝ) / 2)) =
    exp (3 / 4) * ((n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2)) * exp (-(√(n : ℝ) / 2)) by ring,
    hpow, mul_assoc, ← exp_add]
  gcongr
  push_cast
  have hs0 : 0 ≤ √(n : ℝ) := sqrt_nonneg _
  nlinarith

/-! ## The whole sum -/

/-- The first-moment sum `T(n)` of S228(b). -/
noncomputable def s228T (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k - 2 + 1), s228e n k j

lemma s228_fB_le (n k : ℕ) (hn4 : n < 4 ^ k) :
    (n : ℝ) * (2 * ((2 : ℝ) ^ k) ^ 4 * exp (-((2 : ℝ) ^ k / 3))) ≤
      22044960 * (1 / 2 : ℝ) ^ k := by
  set X : ℝ := 2 ^ k with hX
  have hX0 : 0 < X := by positivity
  have hnX : (n : ℝ) ≤ X ^ 2 := by
    rw [hX, ← pow_mul, mul_comm, pow_mul]; norm_num; exact_mod_cast hn4.le
  have h7 := s071_pow_exp hX0.le (by norm_num : (0 : ℝ) < 1 / 3) 7
  have hXh : X * (1 / 2 : ℝ) ^ k = 1 := by rw [hX, ← mul_pow]; norm_num
  have he : exp (-(X / 3)) = exp (-(1 / 3 * X)) := by ring_nf
  rw [he]
  have h0 : 0 ≤ exp (-(1 / 3 * X)) := (exp_pos _).le
  calc (n : ℝ) * (2 * X ^ 4 * exp (-(1 / 3 * X))) ≤ X ^ 2 * (2 * X ^ 4 * exp (-(1 / 3 * X))) := by
        gcongr
    _ = 2 * (X ^ 7 * exp (-(1 / 3 * X))) * (1 / 2 : ℝ) ^ k := by
        rw [show (1 / 2 : ℝ) ^ k = 1 / X by rw [eq_div_iff hX0.ne']; linarith]
        field_simp
    _ ≤ 2 * (Nat.factorial 7 / (1 / 3) ^ 7) * (1 / 2 : ℝ) ^ k := by gcongr
    _ = 22044960 * (1 / 2 : ℝ) ^ k := by norm_num [Nat.factorial]

/-- **The bound for `T(n)` at good sizes.** -/
theorem s228_T_le (n : ℕ) (hg : s228Good n) (hn : 16 ≤ n) :
    s228T n ≤ exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) +
      1600 * exp 1 * (1 / (Nat.log 4 n : ℝ)) + 22044960 * (1 / 2 : ℝ) ^ (Nat.log 4 n) +
      60 * ((n : ℝ) ^ 4 * qq ^ n) := by
  unfold s228T
  set a := Nat.log 4 n with ha
  have ha2 : 2 ≤ a := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun k => 4 ^ k ≤ n)]
  have hI : ∑ k ∈ (Icc 1 n).filter (fun k => 4 ^ k ≤ n), ∑ j ∈ range (n - k - 2 + 1),
      s228e n k j ≤ exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
    calc _ ≤ ∑ k ∈ (Icc 1 n).filter (fun k => 4 ^ k ≤ n),
          exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          have hk1' := (Finset.mem_Icc.1 hk1).1
          refine (s228_regI n k hk1' hk4).trans ?_
          have hkL : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num)
            ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) k).trans hk4)
          gcongr
      _ ≤ (n : ℝ) * (exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have := Finset.card_filter_le (Icc 1 n) (fun k => 4 ^ k ≤ n)
          rw [Nat.card_Icc] at this
          exact_mod_cast (by omega : ((Icc 1 n).filter (fun k => 4 ^ k ≤ n)).card ≤ n)
      _ = _ := by ring
  set K := (Icc 1 n).filter (fun k => ¬ 4 ^ k ≤ n)
  have hKsub : K ⊆ Ico (a + 1) (n + 1) := by
    intro k hk
    obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
    push Not at hk4
    have := Nat.log_lt_of_lt_pow (by omega) hk4
    rw [Finset.mem_Ico]; rw [Finset.mem_Icc] at hk1; omega
  have hII : ∑ k ∈ K, ∑ j ∈ range (n - k - 2 + 1), s228e n k j ≤
      1600 * exp 1 * (1 / (a : ℝ)) + 22044960 * (1 / 2 : ℝ) ^ a + 60 * ((n : ℝ) ^ 4 * qq ^ n) := by
    have hq := qq_nonneg
    calc _ ≤ ∑ k ∈ K, (1600 * exp 1 * (1 / (k : ℝ) ^ 2) + 22044960 * (1 / 2 : ℝ) ^ k +
          (n : ℝ) * (60 * (n : ℝ) ^ 2 * qq ^ n)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          push Not at hk4
          have hk1' := (Finset.mem_Icc.1 hk1).1
          refine (s228_regII n k hk1' hk4 (by omega)).trans ?_
          have h1 := s228_good_term n k hk1' (by omega) (hg k hk1')
          have h2 := s228_fB_le n k hk4
          have : 4 * exp 1 * (k + 1) * uu n k * PP n k ≤ 1600 * exp 1 * (1 / (k : ℝ) ^ 2) := by
            have e : 4 * exp 1 * (k + 1) * uu n k * PP n k =
                4 * exp 1 * (((k : ℝ) + 1) * uu n k * PP n k) := by ring
            rw [e]
            calc 4 * exp 1 * (((k : ℝ) + 1) * uu n k * PP n k)
                ≤ 4 * exp 1 * (400 / (k : ℝ) ^ 2) := by
                  gcongr
              _ = _ := by ring
          linarith
      _ = 1600 * exp 1 * ∑ k ∈ K, (1 / (k : ℝ) ^ 2) + 22044960 * ∑ k ∈ K, (1 / 2 : ℝ) ^ k +
          K.card * ((n : ℝ) * (60 * (n : ℝ) ^ 2 * qq ^ n)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1600 * exp 1 * (1 / (a : ℝ)) + 22044960 * (1 / 2 : ℝ) ^ a +
          (n : ℝ) * ((n : ℝ) * (60 * (n : ℝ) ^ 2 * qq ^ n)) := by
          gcongr
          · refine (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => by positivity).trans ?_
            exact s071_sum_inv_sq' a (by omega) (n + 1)
          · refine (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => by positivity).trans ?_
            refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
            rw [pow_succ]; ring
          · have hc : K.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast hc
      _ = _ := by ring
  linarith

/-- **S228(c) for `τ₂`, the limit**: `T(n) → 0` along the sizes outside `s228Exc`. -/
theorem s228_T_tendsto : Tendsto s228T (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  have hsum := ((((s228_lim1.add (s228_lim2.const_mul (1600 * exp 1))).add
    (s228_lim3.const_mul 22044960)).add (s228_lim4.const_mul 60)))
  simp only [mul_zero, add_zero] at hsum
  have hT0 : ∀ n, 0 ≤ s228T n := fun n => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun j _ => s228e_nonneg n k j
  refine squeeze_zero' (Eventually.of_forall hT0) ?_ (hsum.mono_left inf_le_left)
  have h1 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, 16 ≤ n :=
    (eventually_ge_atTop 16).filter_mono inf_le_left
  have h2 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, n ∈ s228Excᶜ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with n hn hg
  have hg' : s228Good n := by simpa [s228Exc] using hg
  exact s228_T_le n hg' hn

end Modal.S228
