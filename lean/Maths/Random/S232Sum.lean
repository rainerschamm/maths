import Maths.Random.S232Prob
import Maths.Random.S228Sum

/-!
# S232(d): the first-moment sums of `υ₁, υ₂, υ₃`

`T(n) = ∑_{k=1}^n ∑_j e(n,k,j)` (`s232T fD fE`, with `s232e fD fE`, the book's `e^{υ}_{k,m}` at
`m = j + 1`; both flags: `υ₁`, `fD` alone: `υ₂`, `fE` alone: `υ₃`). With `u = n 2^{-k}`,
`P_k = (u/2)^k e^{-u/2}/k!` and `X = 2^k`:

* `4^k ≤ n` (`s232_regI`): `∑_j e ≤ e^{3/4} n^{k+2} e^{-√n/2}`;
* `4^k > n` (`s232_regII`): three ranges of `j`. In the main range (`|E| + k + 1 ≤ 2^k` and
  `≤ n/4`), `e ≤ (e/16) k n² P_k 2^{-j} exp(-n 2^{-j-4})`, times `2·2^{-k}` with the flag `fD` and
  times `2·2^{-j}` with the flag `fE` (`s232_termA`); the sums over `j` are at most `32/n` and
  `1024/n²` by telescoping (`s232_geo1`, `s232_geo2`). Otherwise `e ≤ X⁶e^{-X/3}` or
  `e ≤ 55 n³ 2^{-n/8}`.
* So the main term is `256e·k 2^{-k} P_k` for `υ₁`, `4e·k u P_k` for `υ₂` and `128e·k P_k` for
  `υ₃`. The first is summable over `k > log₄ n` with a sum that tends to `0` at **all** sizes
  (`s232_T1_tendsto`); the other two tend to `0` along the sizes outside `s228Exc`, the
  exceptional set of S228 (`s232_T2_tendsto`, `s232_T3_tendsto`).

This replaces the book's comparison with `τ₂''` and its steps 1–4 by cruder direct estimates (no
rate: the book's `O(log n/n)` for `υ₁` is not verified, only the limit `0`).
-/

namespace Modal.S232

open Modal.S228 Modal.Random Finset Real Filter Topology

/-- The factor for the quadruple. -/
noncomputable def A1 (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ (k ^ 2 + k + 2)

/-- The factor `β_m^{N - j}`, `m = j + 1`. -/
noncomputable def bet (N j : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (N - j)

/-- The factor `h^{k-1}` (flag `fD`). -/
noncomputable def FD (f : Bool) (k j : ℕ) : ℝ := if f then hh j ^ (k - 1) else 1

/-- The factor `h^{m-1}` (flag `fE`). -/
noncomputable def FE (f : Bool) (j : ℕ) : ℝ := if f then hh j ^ j else 1

lemma s232e_eq (fD fE : Bool) (n k j : ℕ) : s232e fD fE n k j =
    A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j * bet (n - k - 2) j * FD fD k j *
      FE fE j := by
  unfold s232e A1 BB bet FD FE
  rw [← pow_mul]
  ring

lemma A1_nonneg (n k : ℕ) : 0 ≤ A1 n k := by unfold A1; positivity

lemma hh_nonneg (j : ℕ) : 0 ≤ hh j := by unfold hh; positivity

lemma hh_le_one (j : ℕ) : hh j ≤ 1 := by
  unfold hh
  have := half_pow_le_one (j + 1)
  linarith

lemma bet_nonneg (N j : ℕ) : 0 ≤ bet N j := by
  unfold bet
  have := half_pow_le_one (j + 2)
  exact pow_nonneg (by linarith) _

lemma bet_le_one (N j : ℕ) : bet N j ≤ 1 := by
  unfold bet
  have := half_pow_le_one (j + 2)
  have : 0 ≤ (1 / 2 : ℝ) ^ (j + 2) := by positivity
  exact pow_le_one₀ (by linarith) (by linarith)

lemma FD_nonneg (f : Bool) (k j : ℕ) : 0 ≤ FD f k j := by
  unfold FD; split_ifs
  · exact pow_nonneg (hh_nonneg j) _
  · norm_num

lemma FD_le_one (f : Bool) (k j : ℕ) : FD f k j ≤ 1 := by
  unfold FD; split_ifs
  · exact pow_le_one₀ (hh_nonneg j) (hh_le_one j)
  · exact le_rfl

lemma FE_nonneg (f : Bool) (j : ℕ) : 0 ≤ FE f j := by
  unfold FE; split_ifs
  · exact pow_nonneg (hh_nonneg j) _
  · norm_num

lemma FE_le_one (f : Bool) (j : ℕ) : FE f j ≤ 1 := by
  unfold FE; split_ifs
  · exact pow_le_one₀ (hh_nonneg j) (hh_le_one j)
  · exact le_rfl

lemma s232e_nonneg (fD fE : Bool) (n k j : ℕ) : 0 ≤ s232e fD fE n k j := by
  rw [s232e_eq]
  have := A1_nonneg n k; have := BB_nonneg (n - k - 2) k j; have := bet_nonneg (n - k - 2) j
  have := FD_nonneg fD k j; have := FE_nonneg fE j
  positivity

/-- The crude bound: drop `β` and `h`. -/
lemma s232e_le (fD fE : Bool) (n k j : ℕ) :
    s232e fD fE n k j ≤ A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j := by
  rw [s232e_eq]
  have h0 : 0 ≤ A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j := by
    have := A1_nonneg n k; have := BB_nonneg (n - k - 2) k j; positivity
  have h1 := mul_le_of_le_one_right h0 (bet_le_one (n - k - 2) j)
  have h2 := mul_le_of_le_one_right (mul_nonneg h0 (bet_nonneg (n - k - 2) j))
    (FD_le_one fD k j)
  have h3 := mul_le_of_le_one_right (mul_nonneg (mul_nonneg h0 (bet_nonneg (n - k - 2) j))
    (FD_nonneg fD k j)) (FE_le_one fE j)
  linarith

/-- `A ≤ k n u^{k+1}/(4 k!)`. -/
lemma A1_le (n k : ℕ) : A1 n k ≤ k * n * uu n k ^ (k + 1) / k.factorial / 4 := by
  have h1 := s071_choose_le n k
  have hu : 0 ≤ uu n k := uu_nonneg n k
  have h2 : ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ uu n k := by
    unfold uu; gcongr; exact_mod_cast Nat.sub_le n k
  have h3 : ((n - k - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k - 1 ≤ n)
  have e : A1 n k = ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) * k *
      (((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) * ((n - k - 1 : ℕ) : ℝ) / 4 := by
    unfold A1
    rw [pow_add, pow_add]
    norm_num; ring
  rw [e]
  have h0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) := by positivity
  have h0' : 0 ≤ ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  calc _ ≤ (uu n k ^ k / k.factorial) * k * uu n k * n / 4 := by
        gcongr
        · exact h1
    _ = _ := by ring

/-- `A ≤ n^{k+2}`. -/
lemma A1_le' (n k : ℕ) : A1 n k ≤ (n : ℝ) ^ (k + 2) := by
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have h2 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have h3 : ((n - k - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k - 1 ≤ n)
  have h4 : (k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) ≤ 1 := by
    have h5 : (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have h6 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h7 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h8 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have h9 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have e : A1 n k = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
      ((k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2 + k + 2)) := by unfold A1; ring
  rw [e]
  calc _ ≤ (n : ℝ) ^ k * n * n * 1 := by gcongr
    _ = _ := by ring

/-- The crude bound with `u e^u`. -/
lemma s232e_crude (fD fE : Bool) (n k j : ℕ) :
    s232e fD fE n k j ≤ k * n * uu n k * exp (uu n k) / 4 * (1 / 4 : ℝ) ^ (j + 1) := by
  have hu := uu_nonneg n k
  have h1 := s232e_le fD fE n k j
  have hA := A1_le n k
  have hB0 := BB_nonneg (n - k - 2) k j
  have hB1 := BB_le_one (n - k - 2) k j
  have hA0 := A1_nonneg n k
  have hp := pow_div_factorial_le_exp (uu n k) hu k
  have hA' : A1 n k ≤ k * n * uu n k * exp (uu n k) / 4 := by
    refine hA.trans ?_
    have e : (k : ℝ) * n * uu n k ^ (k + 1) / k.factorial / 4 =
        k * n * uu n k * (uu n k ^ k / k.factorial) / 4 := by ring
    rw [e]; gcongr
  calc s232e fD fE n k j ≤ A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j := h1
    _ ≤ (k * n * uu n k * exp (uu n k) / 4) * (1 / 4 : ℝ) ^ (j + 1) * 1 := by gcongr
    _ = _ := by ring

/-! ## Regime I: `4^k ≤ n` -/

/-- **Regime I.** -/
lemma s232_regI (fD fE : Bool) (n k : ℕ) (hk : 1 ≤ k) (h4 : 4 ^ k ≤ n) :
    ∑ j ∈ range (n - k - 2 + 1), s232e fD fE n k j ≤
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
  have hsum : ∑ j ∈ range (N + 1), s232e fD fE n k j ≤ A1 n k * (1 - t / 2) ^ N := by
    have hbin := add_pow (t / 2) (1 - t) N
    rw [show t / 2 + (1 - t) = 1 - t / 2 by ring] at hbin
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (s232e_le fD fE n k j).trans ?_
    have hA := A1_nonneg n k
    have hq : (1 / 4 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ j := by
      have h1 : (1 / 4 : ℝ) ^ (j + 1) ≤ (1 / 4) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
    have hB0 := BB_nonneg N k j
    calc A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB N k j ≤ A1 n k * (1 / 2) ^ j * BB N k j := by gcongr
      _ = A1 n k * ((t / 2) ^ j * (1 - t) ^ (N - j) * (N.choose j : ℝ)) := by
          unfold BB; rw [ht, div_eq_mul_one_div, mul_pow]; ring
  refine hsum.trans ?_
  have hn : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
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
  calc A1 n k * (1 - t / 2) ^ N ≤ (n : ℝ) ^ (k + 2) * (exp (3 / 4) * exp (-(√n / 2))) := by
        exact mul_le_mul (A1_le' n k) (h1.trans h2) (by
          have : 0 ≤ 1 - t / 2 := by linarith
          positivity) (by positivity)
    _ = _ := by ring

/-! ## Regime II: the main range -/

/-- The factor of the flag `fD` in the main range. -/
noncomputable def cD (f : Bool) (k : ℕ) : ℝ := if f then 2 * (1 / 2 : ℝ) ^ k else 1

/-- The factor of the flag `fE` in the main range. -/
noncomputable def cE (f : Bool) (j : ℕ) : ℝ := if f then 2 * (1 / 2 : ℝ) ^ j else 1

lemma cD_nonneg (f : Bool) (k : ℕ) : 0 ≤ cD f k := by unfold cD; split_ifs <;> positivity

lemma cE_nonneg (f : Bool) (j : ℕ) : 0 ≤ cE f j := by unfold cE; split_ifs <;> positivity

/-- The part without `β` and `h`. -/
lemma s232_base (n k j : ℕ) (hA1 : k + j + 2 ≤ 2 ^ k) (hA2 : 4 * (k + j + 2) ≤ n) :
    A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j ≤
      exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * (1 / 2 : ℝ) ^ j := by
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
  have hA := A1_le n k
  have hP1 : u ^ k * exp (-(u / 2)) / k.factorial = 2 ^ k * PP n k := by
    unfold PP; rw [← hu, div_pow]; field_simp
  have hP2 : (u / 4) ^ j * exp (-(u / 2)) / j.factorial ≤ (1 / 2 : ℝ) ^ j := by
    have h := s071_poisson (by positivity : 0 ≤ u / 2) j
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    rw [div_le_iff₀ hf]
    calc (u / 4) ^ j * exp (-(u / 2)) = (1 / 2) ^ j * ((u / 2) ^ j * exp (-(u / 2))) := by
          rw [show u / 4 = 1 / 2 * (u / 2) by ring, mul_pow]; ring
      _ ≤ (1 / 2) ^ j * j.factorial := by gcongr
  have hA0 := A1_nonneg n k
  have hB0 := BB_nonneg N k j
  have hP0 := PP_nonneg n k
  have hum := uu_mul n k
  rw [← hu] at hum hA
  calc A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB N k j
      ≤ (k * n * u ^ (k + 1) / k.factorial / 4) * (1 / 4 : ℝ) ^ (j + 1) *
          (u ^ j / j.factorial * exp (1 - u)) := by gcongr
    _ = exp 1 / 16 * k * n * u * (u ^ k * exp (-(u / 2)) / k.factorial) *
          ((u / 4) ^ j * exp (-(u / 2)) / j.factorial) := by
        rw [show (1 : ℝ) - u = 1 + (-(u / 2) + -(u / 2)) by ring, exp_add, exp_add,
          show u / 4 = u * (1 / 4) by ring, mul_pow]
        ring
    _ ≤ exp 1 / 16 * k * n * u * (2 ^ k * PP n k) * (1 / 2 : ℝ) ^ j := by
        rw [hP1]
        have : 0 ≤ exp 1 / 16 * k * n * u * (2 ^ k * PP n k) := by positivity
        gcongr
    _ = _ := by
        linear_combination (exp 1 / 16 * k * n * PP n k * (1 / 2 : ℝ) ^ j) * hum

/-- The factors `β^{N-j}` and `h^{k-1}` in the main range. -/
lemma s232_decay (f : Bool) (n k j : ℕ) (hk : 1 ≤ k) (hA2 : 4 * (k + j + 2) ≤ n) :
    bet (n - k - 2) j * FD f k j ≤ cD f k * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) := by
  set N := n - k - 2 with hN
  set x : ℝ := (1 / 2 : ℝ) ^ (j + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : (1 / 2 : ℝ) ^ (j + 2) = x / 2 := by rw [hx, pow_succ]; ring
  have hx4 : (1 / 2 : ℝ) ^ (j + 4) = x / 8 := by
    rw [hx, show j + 4 = j + 1 + 3 by ring, pow_add]; norm_num; ring
  have hNj : ((N - j : ℕ) : ℝ) = n - (k + j + 2) := by
    rw [hN, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hn4 : (4 : ℝ) * (k + j + 2) ≤ n := by exact_mod_cast hA2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hbet : bet N j ≤ exp (-((n - (k + j + 2)) * (x / 2))) := by
    unfold bet
    have := s071_one_sub_pow_le (half_pow_le_one (j + 2)) (N - j)
    rw [hNj] at this
    rw [← hx2]; exact this
  rw [hx4]
  cases f
  · simp only [FD, cD, Bool.false_eq_true, ite_false, mul_one, one_mul]
    refine hbet.trans (exp_le_exp.2 ?_)
    have hc : (n : ℝ) / 8 ≤ (n - (k + j + 2)) / 2 := by linarith
    have := mul_le_mul_of_nonneg_right hc hx0
    linarith
  · simp only [FD, cD, ite_true]
    have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
      rw [Nat.cast_sub hk]; simp
    have hF : hh j ^ (k - 1) ≤ 2 * (1 / 2 : ℝ) ^ k * exp ((k - 1) * x) := by
      have h1 := s209_one_add_pow_le hx0 (k - 1)
      rw [hk1] at h1
      have e : hh j ^ (k - 1) = (1 + x) ^ (k - 1) * (2 * (1 / 2 : ℝ) ^ k) := by
        unfold hh
        rw [← hx, div_eq_mul_one_div, mul_pow]
        congr 1
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [show k' + 1 - 1 = k' by omega, pow_succ]; ring
      rw [e]
      have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
      nlinarith
    have hb0 := bet_nonneg N j
    have hh0 : 0 ≤ hh j ^ (k - 1) := pow_nonneg (hh_nonneg j) _
    calc bet N j * hh j ^ (k - 1)
        ≤ exp (-((n - (k + j + 2)) * (x / 2))) * (2 * (1 / 2 : ℝ) ^ k * exp ((k - 1) * x)) := by
          gcongr
      _ = 2 * (1 / 2 : ℝ) ^ k * exp (-((n - (k + j + 2)) * (x / 2)) + (k - 1) * x) := by
          rw [exp_add]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ k * exp (-((n : ℝ) * (x / 8))) := by
          gcongr
          have hc : (k : ℝ) - 1 - (n - (k + j + 2)) / 2 ≤ -(n / 8) := by linarith
          have := mul_le_mul_of_nonneg_right hc hx0
          linarith

/-- The factor `h^{m-1}`. -/
lemma s232_FE_le (f : Bool) (j : ℕ) : FE f j ≤ cE f j := by
  cases f
  · simp [FE, cE]
  · simp only [FE, cE, ite_true]
    have hx0 : (0 : ℝ) ≤ (1 / 2) ^ (j + 1) := by positivity
    have hj : (j : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      have h1 : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2) ^ j := by rw [pow_succ]; ring
      have h3 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [h2]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]
    have h := (s209_one_add_pow_le hx0 j).trans ((exp_le_exp.2 hj).trans exp_half_le_two)
    have e : hh j ^ j = (1 + (1 / 2 : ℝ) ^ (j + 1)) ^ j * (1 / 2) ^ j := by
      unfold hh; rw [div_eq_mul_one_div, mul_pow]
    rw [e]
    have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    nlinarith

/-- **The main range.** -/
lemma s232_termA (fD fE : Bool) (n k j : ℕ) (hk : 1 ≤ k) (hA1 : k + j + 2 ≤ 2 ^ k)
    (hA2 : 4 * (k + j + 2) ≤ n) :
    s232e fD fE n k j ≤ exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * cD fD k *
      ((1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) * cE fE j) := by
  have h1 := s232_base n k j hA1 hA2
  have h2 := s232_decay fD n k j hk hA2
  have h3 := s232_FE_le fE j
  have hA0 := A1_nonneg n k
  have hB0 := BB_nonneg (n - k - 2) k j
  have hb0 := bet_nonneg (n - k - 2) j
  have hD0 := FD_nonneg fD k j
  have hE0 := FE_nonneg fE j
  have hP0 := PP_nonneg n k
  have hc0 := cD_nonneg fD k
  rw [s232e_eq]
  calc A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j * bet (n - k - 2) j * FD fD k j *
        FE fE j
      = (A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j) *
          (bet (n - k - 2) j * FD fD k j) * FE fE j := by ring
    _ ≤ (exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * (1 / 2 : ℝ) ^ j) *
          (cD fD k * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))) * cE fE j := by
        gcongr
    _ = _ := by ring

/-! ### The sums over `j`, by telescoping -/

lemma s232_tel1 (y : ℝ) : y * exp (-y) ≤ 2 * (exp (-(y / 2)) - exp (-y)) := by
  have h1 := add_one_le_exp (y / 2)
  have h2 : exp (-(y / 2)) = exp (y / 2) * exp (-y) := by rw [← exp_add]; ring_nf
  have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos (-y)).le
  rw [h2]; linarith

lemma s232_tel2 (y : ℝ) (hy : 0 ≤ y) :
    y ^ 2 * exp (-y) ≤ 4 * ((1 + y / 2) * exp (-(y / 2)) - (1 + y) * exp (-y)) := by
  have h1 := add_one_le_exp (y / 2)
  have h2 : exp (-(y / 2)) = exp (y / 2) * exp (-y) := by rw [← exp_add]; ring_nf
  have h3 : (1 + y / 2) * (y / 2 + 1) ≤ (1 + y / 2) * exp (y / 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-y)).le
  rw [h2]; nlinarith

lemma s232_g_le_one (y : ℝ) : (1 + y) * exp (-y) ≤ 1 := by
  have h1 := add_one_le_exp y
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-y)).le
  have h3 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  linarith

/-- `∑_j 2^{-j} exp(-n 2^{-j-4}) ≤ 32/n`. -/
lemma s232_geo1 (n M : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) ≤ 32 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℕ → ℝ := fun j => (n : ℝ) * (1 / 2 : ℝ) ^ (j + 4) with hy
  have hstep : ∀ j, y (j + 1) = y j / 2 := fun j => by
    simp only [hy]; rw [show j + 1 + 4 = j + 4 + 1 by ring, pow_succ]; ring
  have hterm : ∀ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) ≤
      32 / n * (exp (-y (j + 1)) - exp (-y j)) := by
    intro j _
    have h := s232_tel1 (y j)
    rw [hstep]
    have e : (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) =
        16 / n * (y j * exp (-y j)) := by
      simp only [hy]; rw [pow_add]; field_simp; norm_num
    rw [e]
    have : (0 : ℝ) ≤ 16 / n := by positivity
    calc 16 / (n : ℝ) * (y j * exp (-y j)) ≤ 16 / n * (2 * (exp (-(y j / 2)) - exp (-y j))) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => exp (-y j))]
  have h1 : exp (-y M) ≤ 1 := by
    rw [exp_le_one_iff]; simp only [hy]
    have : (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (M + 4) := by positivity
    linarith
  have h2 := exp_pos (-y 0)
  have : (0 : ℝ) ≤ 32 / n := by positivity
  calc 32 / (n : ℝ) * (exp (-y M) - exp (-y 0)) ≤ 32 / n * 1 := by gcongr; linarith
    _ = _ := by ring

/-- `∑_j 4^{-j} exp(-n 2^{-j-4}) ≤ 1024/n²`. -/
lemma s232_geo2 (n M : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) *
      (1 / 2 : ℝ) ^ j ≤ 1024 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℕ → ℝ := fun j => (n : ℝ) * (1 / 2 : ℝ) ^ (j + 4) with hy
  have hy0 : ∀ j, 0 ≤ y j := fun j => by simp only [hy]; positivity
  have hstep : ∀ j, y (j + 1) = y j / 2 := fun j => by
    simp only [hy]; rw [show j + 1 + 4 = j + 4 + 1 by ring, pow_succ]; ring
  set g : ℕ → ℝ := fun j => (1 + y j) * exp (-y j) with hg
  have hterm : ∀ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) *
      (1 / 2 : ℝ) ^ j ≤ 1024 / (n : ℝ) ^ 2 * (g (j + 1) - g j) := by
    intro j _
    have h := s232_tel2 (y j) (hy0 j)
    simp only [hg]
    rw [hstep]
    have e : (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) * (1 / 2 : ℝ) ^ j =
        256 / (n : ℝ) ^ 2 * (y j ^ 2 * exp (-y j)) := by
      simp only [hy]; rw [pow_add]; field_simp; norm_num
    rw [e]
    have : (0 : ℝ) ≤ 256 / (n : ℝ) ^ 2 := by positivity
    calc 256 / (n : ℝ) ^ 2 * (y j ^ 2 * exp (-y j))
        ≤ 256 / (n : ℝ) ^ 2 * (4 * ((1 + y j / 2) * exp (-(y j / 2)) -
            (1 + y j) * exp (-y j))) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub g]
  have h1 : g M ≤ 1 := s232_g_le_one (y M)
  have h2 : 0 ≤ g 0 := by
    simp only [hg]; have := hy0 0; positivity
  have : (0 : ℝ) ≤ 1024 / (n : ℝ) ^ 2 := by positivity
  calc 1024 / (n : ℝ) ^ 2 * (g M - g 0) ≤ 1024 / (n : ℝ) ^ 2 * 1 := by gcongr; linarith
    _ = _ := by ring

/-- The sum over `j` in the main range, with the factor of the flag `fE`. -/
noncomputable def gE (f : Bool) (n : ℕ) : ℝ := if f then 2048 / (n : ℝ) ^ 2 else 32 / n

lemma s232_geo (f : Bool) (n M : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) * cE f j ≤
      gE f n := by
  cases f
  · simp only [cE, gE, Bool.false_eq_true, ite_false, mul_one]
    exact s232_geo1 n M hn
  · simp only [cE, gE, ite_true]
    have h := s232_geo2 n M hn
    have e : ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) *
        (2 * (1 / 2 : ℝ) ^ j) = 2 * ∑ j ∈ range M, (1 / 2 : ℝ) ^ j *
          exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) * (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [e]
    calc 2 * ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) *
          (1 / 2 : ℝ) ^ j ≤ 2 * (1024 / (n : ℝ) ^ 2) := by gcongr
      _ = _ := by ring

/-! ### The other ranges -/

/-- `r = 2^{-1/8}`. -/
noncomputable def r8 : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 8)

lemma r8_pos : 0 < r8 := Real.rpow_pos_of_pos (by norm_num) _

lemma r8_lt_one : r8 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

lemma r8_pow : r8 ^ 8 = 1 / 2 := by
  unfold r8
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma half_pow_le_r8 {m n : ℕ} (h : n ≤ 8 * m) : (1 / 2 : ℝ) ^ m ≤ r8 ^ n := by
  rw [← r8_pow, ← pow_mul]
  exact pow_le_pow_of_le_one r8_pos.le r8_lt_one.le h

lemma exp_four_le : exp (4 : ℝ) ≤ 55 := by
  have h := exp_one_lt_d9
  have e : exp (4 : ℝ) = exp 1 ^ 4 := by rw [← exp_natCast_mul]; norm_num
  have h1 : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos 1).le h.le 4
  rw [e]; norm_num at h1; linarith

/-- **`|E|` above `2^k - k`.** -/
lemma s232_termB (fD fE : Bool) (n k j : ℕ) (hn4 : n < 4 ^ k) (hB : 2 ^ k < k + j + 2) :
    s232e fD fE n k j ≤ ((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3)) := by
  set u := uu n k with hu
  set X : ℝ := 2 ^ k with hX
  have hu0 : 0 ≤ u := uu_nonneg n k
  have hX0 : 0 < X := by positivity
  have huX : u < X := uu_lt n k hn4
  have hj : X - k - 2 ≤ (j : ℝ) := by
    have : ((2 ^ k : ℕ) : ℝ) < ((k + j + 2 : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast at this; linarith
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
  have hnX : (n : ℝ) ≤ X ^ 2 := by rw [hXk]; exact_mod_cast hn4.le
  have hkX : (k : ℝ) ≤ X := by rw [hX]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine (s232e_crude fD fE n k j).trans ?_
  calc k * n * u * exp u / 4 * (1 / 4 : ℝ) ^ (j + 1)
      = k * n * u * (exp u * (1 / 4 : ℝ) ^ j) / 16 := by rw [pow_succ]; ring
    _ ≤ X * X ^ 2 * X * (4 ^ (k + 2) * exp (-(X / 3))) / 16 := by gcongr
    _ = X ^ 6 * exp (-(X / 3)) := by rw [pow_add, ← hXk]; ring

/-- **`|E|` above `n/4 - k`.** -/
lemma s232_termC (fD fE : Bool) (n k j : ℕ) (hn : 32 ≤ n) (hkn : k ≤ n)
    (hC1 : k + j + 2 ≤ 2 ^ k) (hC2 : n < 4 * (k + j + 2)) :
    s232e fD fE n k j ≤ 55 * (n : ℝ) ^ 3 * r8 ^ n := by
  set u := uu n k with hu
  have hu0 : 0 ≤ u := uu_nonneg n k
  have hu4 : u ≤ 4 := by
    have h := uu_mul n k
    have h1 : ((n : ℕ) : ℝ) < 4 * ((k + j + 2 : ℕ) : ℝ) := by exact_mod_cast hC2
    have h2 : ((k + j + 2 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hC1
    have hX : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith
  have he : exp u ≤ 55 := (exp_le_exp.2 hu4).trans exp_four_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hrn : 0 < r8 ^ n := pow_pos r8_pos n
  have hq1 : (1 / 4 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (s232e_crude fD fE n k j).trans ?_
  by_cases h8 : 8 * k ≤ n
  · have hq : (1 / 4 : ℝ) ^ (j + 1) ≤ r8 ^ n := by
      have h1 : (1 / 4 : ℝ) ^ (j + 1) ≤ (1 / 4) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (1 / 4 : ℝ) ^ j = (1 / 2) ^ (2 * j) := by rw [pow_mul]; norm_num
      rw [h2] at h1
      exact h1.trans (half_pow_le_r8 (by omega))
    have h23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
    calc k * n * u * exp u / 4 * (1 / 4 : ℝ) ^ (j + 1)
        ≤ n * n * 4 * 55 / 4 * r8 ^ n := by gcongr
      _ = 55 * (n : ℝ) ^ 2 * r8 ^ n := by ring
      _ ≤ 55 * (n : ℝ) ^ 3 * r8 ^ n := by gcongr
  · have hur : u ≤ n * r8 ^ n := by
      rw [hu]; unfold uu; gcongr; exact half_pow_le_r8 (by omega)
    have h3 : 0 ≤ (n : ℝ) ^ 3 * r8 ^ n := by positivity
    calc k * n * u * exp u / 4 * (1 / 4 : ℝ) ^ (j + 1)
        ≤ n * n * (n * r8 ^ n) * 55 / 4 * 1 := by gcongr
      _ ≤ 55 * (n : ℝ) ^ 3 * r8 ^ n := by nlinarith

/-- The main term of regime II. -/
noncomputable def s232M (fD fE : Bool) (n k : ℕ) : ℝ :=
  exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * cD fD k * gE fE n

lemma gE_nonneg (f : Bool) (n : ℕ) : 0 ≤ gE f n := by unfold gE; split_ifs <;> positivity

lemma s232M_nonneg (fD fE : Bool) (n k : ℕ) : 0 ≤ s232M fD fE n k := by
  unfold s232M
  have := PP_nonneg n k; have := cD_nonneg fD k; have := gE_nonneg fE n
  positivity

/-- **Regime II.** -/
lemma s232_regII (fD fE : Bool) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hn4 : n < 4 ^ k)
    (hn : 32 ≤ n) :
    ∑ j ∈ range (n - k - 2 + 1), s232e fD fE n k j ≤
      s232M fD fE n k + n * (((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3))) +
        n * (55 * (n : ℝ) ^ 3 * r8 ^ n) := by
  set c : ℝ := exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * cD fD k with hc
  set fA : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) * cE fE j
  set fB : ℝ := ((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3))
  set fC : ℝ := 55 * (n : ℝ) ^ 3 * r8 ^ n
  have hP := PP_nonneg n k
  have hcD := cD_nonneg fD k
  have hc0 : 0 ≤ c := by positivity
  have hfA : ∀ j, 0 ≤ fA j := fun j => by
    have := cE_nonneg fE j
    positivity
  have hfB : 0 ≤ fB := by positivity
  have hfC : 0 ≤ fC := by have := r8_pos; positivity
  have hterm : ∀ j ∈ range (n - k - 2 + 1), s232e fD fE n k j ≤ c * fA j + fB + fC := by
    intro j _
    have hcA := mul_nonneg hc0 (hfA j)
    by_cases hb : 2 ^ k < k + j + 2
    · have := s232_termB fD fE n k j hn4 hb; linarith
    · push Not at hb
      by_cases hcc : n < 4 * (k + j + 2)
      · have := s232_termC fD fE n k j hn hkn hb hcc; linarith
      · push Not at hcc
        have h1 := s232_termA fD fE n k j hk hb hcc
        have h2 : c * fA j = exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * cD fD k *
            ((1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) * cE fE j) := rfl
        linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : ((n - k - 2 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k - 2 + 1 ≤ n)
  have hsumA : c * ∑ j ∈ range (n - k - 2 + 1), fA j ≤ s232M fD fE n k := by
    unfold s232M
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (s232_geo fE n _ (by omega)) hc0
  have := mul_le_mul_of_nonneg_right hcard hfB
  have := mul_le_mul_of_nonneg_right hcard hfC
  linarith

/-! ## The whole sum -/

/-- The first-moment sum `T(n)` of S232(b). -/
noncomputable def s232T (fD fE : Bool) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k - 2 + 1), s232e fD fE n k j

lemma s232T_nonneg (fD fE : Bool) (n : ℕ) : 0 ≤ s232T fD fE n :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => s232e_nonneg fD fE n k j

lemma s232_fB_le (n k : ℕ) (hn4 : n < 4 ^ k) :
    (n : ℝ) * (((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3))) ≤
      7142567040 * (1 / 2 : ℝ) ^ k := by
  set X : ℝ := 2 ^ k with hX
  have hX0 : 0 < X := by positivity
  have hnX : (n : ℝ) ≤ X ^ 2 := by
    rw [hX, ← pow_mul, mul_comm, pow_mul]; norm_num; exact_mod_cast hn4.le
  have h9 := s071_pow_exp hX0.le (by norm_num : (0 : ℝ) < 1 / 3) 9
  have hXh : X * (1 / 2 : ℝ) ^ k = 1 := by rw [hX, ← mul_pow]; norm_num
  have he : exp (-(X / 3)) = exp (-(1 / 3 * X)) := by ring_nf
  rw [he]
  have h0 : 0 ≤ exp (-(1 / 3 * X)) := (exp_pos _).le
  calc (n : ℝ) * (X ^ 6 * exp (-(1 / 3 * X))) ≤ X ^ 2 * (X ^ 6 * exp (-(1 / 3 * X))) := by
        gcongr
    _ = (X ^ 9 * exp (-(1 / 3 * X))) * (1 / 2 : ℝ) ^ k := by
        rw [show (1 / 2 : ℝ) ^ k = 1 / X by rw [eq_div_iff hX0.ne']; linarith]
        field_simp
    _ ≤ (Nat.factorial 9 / (1 / 3) ^ 9) * (1 / 2 : ℝ) ^ k := by gcongr
    _ = 7142567040 * (1 / 2 : ℝ) ^ k := by norm_num [Nat.factorial]

/-- **The bound for `T(n)`**: the main terms of regime II and a remainder. -/
theorem s232_T_le (fD fE : Bool) (n : ℕ) (hn : 32 ≤ n) :
    s232T fD fE n ≤ exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) +
      ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s232M fD fE n k +
      7142567040 * (1 / 2 : ℝ) ^ (Nat.log 4 n) + 55 * ((n : ℝ) ^ 5 * r8 ^ n) := by
  unfold s232T
  set a := Nat.log 4 n with ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun k => 4 ^ k ≤ n)]
  have hI : ∑ k ∈ (Icc 1 n).filter (fun k => 4 ^ k ≤ n), ∑ j ∈ range (n - k - 2 + 1),
      s232e fD fE n k j ≤
        exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
    calc _ ≤ ∑ k ∈ (Icc 1 n).filter (fun k => 4 ^ k ≤ n),
          exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          have hk1' := (Finset.mem_Icc.1 hk1).1
          refine (s232_regI fD fE n k hk1' hk4).trans ?_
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
  have hII : ∑ k ∈ K, ∑ j ∈ range (n - k - 2 + 1), s232e fD fE n k j ≤
      ∑ k ∈ Ico (a + 1) (n + 1), s232M fD fE n k + 7142567040 * (1 / 2 : ℝ) ^ a +
        55 * ((n : ℝ) ^ 5 * r8 ^ n) := by
    have hq := r8_pos
    calc _ ≤ ∑ k ∈ K, (s232M fD fE n k + 7142567040 * (1 / 2 : ℝ) ^ k +
          (n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          push Not at hk4
          obtain ⟨hk1', hkn⟩ := Finset.mem_Icc.1 hk1
          refine (s232_regII fD fE n k hk1' hkn hk4 hn).trans ?_
          have h2 := s232_fB_le n k hk4
          linarith
      _ = ∑ k ∈ K, s232M fD fE n k + 7142567040 * ∑ k ∈ K, (1 / 2 : ℝ) ^ k +
          K.card * ((n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Ico (a + 1) (n + 1), s232M fD fE n k + 7142567040 * (1 / 2 : ℝ) ^ a +
          (n : ℝ) * ((n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n)) := by
          gcongr
          · exact fun k _ _ => s232M_nonneg fD fE n k
          · refine (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => by positivity).trans ?_
            refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
            rw [pow_succ]; ring
          · have hc : K.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast hc
      _ = _ := by ring
  linarith

/-! ## The main terms -/

lemma PP_le_one (n k : ℕ) : PP n k ≤ 1 := by
  unfold PP
  have h := s071_poisson (by have := uu_nonneg n k; positivity : 0 ≤ uu n k / 2) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_one hf]; exact h

/-- `k 2^{-k} ≤ 2 (3/4)^k`. -/
lemma s232_k_half (k : ℕ) : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 * (3 / 4 : ℝ) ^ k := by
  have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) k
  have e : (3 / 4 : ℝ) ^ k = (1 + 1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  have h0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  rw [e]
  nlinarith

/-- The main term for `υ₁`. -/
lemma s232_M1_le (n k : ℕ) (hn : 1 ≤ n) : s232M true true n k ≤ 512 * exp 1 * (3 / 4 : ℝ) ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 := PP_nonneg n k
  have hP1 := PP_le_one n k
  have hk := s232_k_half k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  have e : s232M true true n k = 256 * exp 1 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) * PP n k := by
    simp only [s232M, cD, gE, ite_true]
    field_simp
    ring
  rw [e]
  calc 256 * exp 1 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) * PP n k
      ≤ 256 * exp 1 * (2 * (3 / 4 : ℝ) ^ k) * 1 := by gcongr
    _ = _ := by ring

/-- The main term for `υ₂`, at good sizes. -/
lemma s232_M2_le (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hg : 45 * log k / k ≤ (s071x n k - 1) ^ 2) :
    s232M true false n k ≤ 1600 * exp 1 * (1 / (k : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 := PP_nonneg n k
  have hu0 := uu_nonneg n k
  have h := s228_good_term n k hk hn hg
  have e : s232M true false n k = 4 * exp 1 * ((k : ℝ) * uu n k * PP n k) := by
    simp only [s232M, cD, gE, ite_true, Bool.false_eq_true, ite_false, uu]
    field_simp
    ring
  rw [e]
  have hle : (k : ℝ) * uu n k * PP n k ≤ ((k : ℝ) + 1) * uu n k * PP n k := by
    gcongr; linarith
  calc 4 * exp 1 * ((k : ℝ) * uu n k * PP n k) ≤ 4 * exp 1 * (400 / (k : ℝ) ^ 2) := by
        gcongr; exact hle.trans h
    _ = _ := by ring

/-- The main term for `υ₃`, at good sizes. -/
lemma s232_M3_le (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hg : 45 * log k / k ≤ (s071x n k - 1) ^ 2) :
    s232M false true n k ≤ 128 * exp 1 * (400 * (1 / (k : ℝ) ^ 2) + 2 * (3 / 4 : ℝ) ^ k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hP0 := PP_nonneg n k
  have hu0 := uu_nonneg n k
  have e : s232M false true n k = 128 * exp 1 * ((k : ℝ) * PP n k) := by
    simp only [s232M, cD, gE, ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  rw [e]
  have h34 : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
  have hk2 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
  have key : (k : ℝ) * PP n k ≤ 400 * (1 / (k : ℝ) ^ 2) + 2 * (3 / 4 : ℝ) ^ k := by
    by_cases hu1 : 1 ≤ uu n k
    · have h := s228_good_term n k hk hn hg
      have h1 : (k : ℝ) * PP n k ≤ ((k : ℝ) + 1) * uu n k * PP n k := by
        have : (k : ℝ) * 1 ≤ ((k : ℝ) + 1) * uu n k := by
          apply mul_le_mul _ hu1 (by norm_num) (by linarith)
          linarith
        nlinarith
      have e2 : 400 * (1 / (k : ℝ) ^ 2) = 400 / (k : ℝ) ^ 2 := by ring
      linarith
    · push Not at hu1
      have hP : PP n k ≤ (1 / 2 : ℝ) ^ k := by
        unfold PP
        have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
        have h1 : (uu n k / 2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
        have h2 : exp (-(uu n k / 2)) ≤ 1 := by rw [exp_le_one_iff]; linarith
        rw [div_le_iff₀ (by linarith)]
        calc (uu n k / 2) ^ k * exp (-(uu n k / 2)) ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr
          _ ≤ (1 / 2 : ℝ) ^ k * k.factorial := by gcongr
      have := s232_k_half k
      have : (k : ℝ) * PP n k ≤ (k : ℝ) * (1 / 2 : ℝ) ^ k := by gcongr
      linarith
  gcongr

/-! ## Limits -/

lemma s232_lim34 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ (Nat.log 4 n)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp s228_log4_tendsto

lemma s232_lim5 : Tendsto (fun n : ℕ => (n : ℝ) ^ 5 * r8 ^ n) atTop (𝓝 0) := by
  refine tendsto_pow_const_mul_const_pow_of_abs_lt_one 5 ?_
  rw [abs_of_nonneg r8_pos.le]
  exact r8_lt_one

lemma s232_sum34 (a M : ℕ) : ∑ k ∈ Ico (a + 1) M, (3 / 4 : ℝ) ^ k ≤ 3 * (3 / 4 : ℝ) ^ a := by
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
  rw [pow_succ]; ring

/-- **`υ₁`**: `T(n) → 0` at all sizes. -/
theorem s232_T1_tendsto : Tendsto (s232T true true) atTop (𝓝 0) := by
  have hsum := ((((s228_lim1.add (s232_lim34.const_mul (1536 * exp 1))).add
    (s228_lim3.const_mul 7142567040)).add (s232_lim5.const_mul 55)))
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall (s232T_nonneg true true)) ?_ hsum
  filter_upwards [eventually_ge_atTop 32] with n hn
  refine (s232_T_le true true n hn).trans ?_
  have hM : ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s232M true true n k ≤
      1536 * exp 1 * (3 / 4 : ℝ) ^ (Nat.log 4 n) := by
    calc _ ≤ ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), 512 * exp 1 * (3 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => s232_M1_le n k (by omega)
      _ = 512 * exp 1 * ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), (3 / 4 : ℝ) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ 512 * exp 1 * (3 * (3 / 4 : ℝ) ^ (Nat.log 4 n)) := by
          gcongr; exact s232_sum34 _ _
      _ = _ := by ring
  linarith

/-- **`υ₂`**: `T(n) → 0` along the sizes outside `s228Exc`. -/
theorem s232_T2_tendsto : Tendsto (s232T true false) (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  have hsum := ((((s228_lim1.add (s228_lim2.const_mul (1600 * exp 1))).add
    (s228_lim3.const_mul 7142567040)).add (s232_lim5.const_mul 55)))
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall (s232T_nonneg true false)) ?_
    (hsum.mono_left inf_le_left)
  have h1 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, 32 ≤ n :=
    (eventually_ge_atTop 32).filter_mono inf_le_left
  have h2 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, n ∈ s228Excᶜ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with n hn hg
  have hg' : s228Good n := by simpa [s228Exc] using hg
  refine (s232_T_le true false n hn).trans ?_
  have ha2 : 1 ≤ Nat.log 4 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hM : ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s232M true false n k ≤
      1600 * exp 1 * (1 / (Nat.log 4 n : ℝ)) := by
    calc _ ≤ ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), 1600 * exp 1 * (1 / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k hk => by
            have hk1 : 1 ≤ k := by rw [Finset.mem_Ico] at hk; omega
            exact s232_M2_le n k hk1 (by omega) (hg' k hk1)
      _ = 1600 * exp 1 * ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), (1 / (k : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          gcongr; exact s071_sum_inv_sq' _ ha2 _
  linarith

/-- **`υ₃`**: `T(n) → 0` along the sizes outside `s228Exc`. -/
theorem s232_T3_tendsto : Tendsto (s232T false true) (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  have hsum := (((((s228_lim1.add (s228_lim2.const_mul (51200 * exp 1))).add
    (s232_lim34.const_mul (768 * exp 1))).add
    (s228_lim3.const_mul 7142567040)).add (s232_lim5.const_mul 55)))
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall (s232T_nonneg false true)) ?_
    (hsum.mono_left inf_le_left)
  have h1 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, 32 ≤ n :=
    (eventually_ge_atTop 32).filter_mono inf_le_left
  have h2 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, n ∈ s228Excᶜ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with n hn hg
  have hg' : s228Good n := by simpa [s228Exc] using hg
  refine (s232_T_le false true n hn).trans ?_
  have ha2 : 1 ≤ Nat.log 4 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hM : ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s232M false true n k ≤
      51200 * exp 1 * (1 / (Nat.log 4 n : ℝ)) + 768 * exp 1 * (3 / 4 : ℝ) ^ (Nat.log 4 n) := by
    calc _ ≤ ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1),
          128 * exp 1 * (400 * (1 / (k : ℝ) ^ 2) + 2 * (3 / 4 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k hk => by
            have hk1 : 1 ≤ k := by rw [Finset.mem_Ico] at hk; omega
            exact s232_M3_le n k hk1 (by omega) (hg' k hk1)
      _ = 128 * exp 1 * (400 * ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), (1 / (k : ℝ) ^ 2) +
          2 * ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), (3 / 4 : ℝ) ^ k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 128 * exp 1 * (400 * (1 / (Nat.log 4 n : ℝ)) +
          2 * (3 * (3 / 4 : ℝ) ^ (Nat.log 4 n))) := by
          gcongr
          · exact s071_sum_inv_sq' _ ha2 _
          · exact s232_sum34 _ _
      _ = _ := by ring
  linarith

end Modal.S232
