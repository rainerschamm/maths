import Maths.Random.S231Prob
import Maths.Random.S232Sum

/-!
# S228(c) for the siblings `τ₂'`, `τ₂''`: the first-moment sums tend to `0` at almost all sizes

`T'(n) = ∑_{k=1}^n ∑_m e^{τ₂'}_{k,m}(n)` (`s231_T'`) and `T''(n) = ∑_{k=1}^n ∑_m e^{τ₂''}_{k,m}(n)`
(`s231_T''`), with the summands of `Maths/Random/S231Prob.lean`. Both tend to `0` along the
sizes outside `s228Exc`, the exceptional set of S228 (density `0`).

The sums are compared with those of Theorem 232 (`Maths/Random/S232Sum.lean`), by two exact
identities:

* `s231_e'_succ`: `m · e^{τ₂'}_{k,m} = e^{υ₂}_{k,m}` for `m ≥ 1`. So `T' ≤ T^{υ₂} +` the terms
  with `m = 0` (`E = ∅`), and those are at most `2 n² 2^{-n/2}` each (`s231_e'_zero_le`).
* `s231_e''_mul`: `(n - k - m) 2^{-m} e^{τ₂''}_{k,m} = 2 e^{υ₃}_{k,m} (1 - 2^{-k}) β_m` for
  `m ≤ n - k - 1`. So `e^{τ₂''} ≤ 8 e` with `e` the summand of Theorem 232 without flags
  (`s231_e''_le`), and in the main range of `Maths/Random/S232Sum.lean`
  `e^{τ₂''} ≤ (16/n) · (e/16) k n² P_k 2^{-j} exp(-n 2^{-j-4})` (`s231_termA`), whose sum over
  `j` is at most a quarter of the main term of `υ₃`. The term with `m = n - k` (`E` everything
  outside `D`) is again at most `2 n² 2^{-n/2}`.

No rate, and none of the book's steps 1–4: `sup_n S^τ(n) < ∞`, the bound along
`⌈2√2 k 2^k⌉` and the estimate (E) are not verified.
-/

namespace Modal.S231

open Modal.S228 Modal.S232 Modal.Random Finset Real Filter Topology

/-- The first-moment sum of `τ₂'`. -/
noncomputable def s231_T' (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, ∑ m ∈ range (n - k - 1 + 1), s231_e' n k m

/-- The first-moment sum of `τ₂''`. -/
noncomputable def s231_T'' (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k - 1 + 1), s231_e'' n k j

lemma s231_eps_nonneg (k : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by
  have := half_pow_le_one k; linarith

lemma s231_eps_le_one (k : ℕ) : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  linarith

lemma s231_e'_nonneg (n k m : ℕ) : 0 ≤ s231_e' n k m := by
  unfold s231_e'
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (s231_eps_nonneg k) _))
    (pow_nonneg (s231_eps_nonneg (m + 1)) _)

lemma s231_e''_nonneg (n k j : ℕ) : 0 ≤ s231_e'' n k j := by
  unfold s231_e''
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (s231_eps_nonneg k) _))
    (pow_nonneg (s231_eps_nonneg (j + 2)) _)

lemma s231_T'_nonneg (n : ℕ) : 0 ≤ s231_T' n :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => s231_e'_nonneg n k m

lemma s231_T''_nonneg (n : ℕ) : 0 ≤ s231_T'' n :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => s231_e''_nonneg n k m

/-! ## The terms with `E = ∅` or `E` everything -/

lemma s231_sq_le_pow : ∀ L : ℕ, 8 ≤ L → 2 * (L + 2) ^ 2 ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ 2 L]
    have h : (L + 1 + 2) ^ 2 ≤ 2 * (L + 2) ^ 2 := by nlinarith
    linarith

/-- `C(n,k) 2^{-k²} 2^{-(n-k-1)} ≤ 2 · 2^{-n/2}`. -/
lemma s231_tiny {n : ℕ} (hn : 256 ≤ n) (k : ℕ) :
    (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (n - k - 1) ≤ 2 * qq ^ n := by
  set L := Nat.log 2 n with hLdef
  have hL : 8 ≤ L := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hn)
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hq := s231_sq_le_pow L hL
  have h1 : (n.choose k : ℝ) ≤ 2 ^ ((L + 1) * k) := by
    have : n.choose k ≤ 2 ^ ((L + 1) * k) := by
      rw [pow_mul]
      exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_left hlt.le k)
    exact_mod_cast this
  have h2 : (1 / 2 : ℝ) ^ (n - k - 1) ≤ 2 ^ (k + 1) * (1 / 2) ^ n := by
    have hnk : n ≤ (n - k - 1) + (k + 1) := by omega
    have h : (1 / 2 : ℝ) ^ ((n - k - 1) + (k + 1)) ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hnk
    have h' : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    have e : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ ((n - k - 1) + (k + 1)) = (1 / 2) ^ (n - k - 1) := by
      rw [pow_add]; linear_combination (1 / 2 : ℝ) ^ (n - k - 1) * h'
    rw [← e]
    gcongr
  have h3 : (2 : ℝ) ^ ((L + 1) * k) * 2 ^ (k + 1) * (1 / 2) ^ (k ^ 2) ≤
      2 ^ ((L + 2) ^ 2 + 1) := by
    have hnat : (L + 1) * k + (k + 1) ≤ (L + 2) ^ 2 + 1 + k ^ 2 := by
      rcases le_total k (L + 2) with h | h
      · nlinarith [Nat.mul_le_mul_left (L + 2) h]
      · nlinarith [Nat.mul_le_mul_right k h]
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnat
    rw [pow_add, pow_add ((2 : ℝ)) ((L + 2) ^ 2 + 1)] at h
    have hk2 : (2 : ℝ) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2) = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ ((L + 1) * k) * 2 ^ (k + 1) * (1 / 2) ^ (k ^ 2)
        ≤ (2 ^ ((L + 2) ^ 2 + 1) * 2 ^ (k ^ 2)) * (1 / 2) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by rw [mul_assoc, hk2, mul_one]
  have h4 : (2 : ℝ) ^ ((L + 2) ^ 2) * (1 / 2) ^ n ≤ qq ^ n := by
    have hqn : qq ^ n ≤ qq ^ (2 * (L + 2) ^ 2) :=
      pow_le_pow_of_le_one qq_nonneg qq_le_one (by omega)
    have e1 : qq ^ (2 * (L + 2) ^ 2) = (1 / 2 : ℝ) ^ ((L + 2) ^ 2) := by rw [pow_mul, qq_sq]
    have e2 : (1 / 2 : ℝ) ^ n = qq ^ n * qq ^ n := by
      rw [← qq_sq, ← pow_mul, two_mul, pow_add]
    have e3 : (2 : ℝ) ^ ((L + 2) ^ 2) * (1 / 2) ^ ((L + 2) ^ 2) = 1 := by
      rw [← mul_pow]; norm_num
    have hq0 : 0 ≤ qq ^ n := pow_nonneg qq_nonneg n
    rw [e1] at hqn
    calc (2 : ℝ) ^ ((L + 2) ^ 2) * (1 / 2) ^ n = (2 ^ ((L + 2) ^ 2) * qq ^ n) * qq ^ n := by
          rw [e2]; ring
      _ ≤ (2 ^ ((L + 2) ^ 2) * (1 / 2) ^ ((L + 2) ^ 2)) * qq ^ n := by gcongr
      _ = qq ^ n := by rw [e3, one_mul]
  calc (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (n - k - 1)
      ≤ 2 ^ ((L + 1) * k) * (1 / 2 : ℝ) ^ (k ^ 2) * (2 ^ (k + 1) * (1 / 2) ^ n) := by gcongr
    _ = (2 ^ ((L + 1) * k) * 2 ^ (k + 1) * (1 / 2 : ℝ) ^ (k ^ 2)) * (1 / 2) ^ n := by ring
    _ ≤ 2 ^ ((L + 2) ^ 2 + 1) * (1 / 2) ^ n := by gcongr
    _ = 2 * ((2 : ℝ) ^ ((L + 2) ^ 2) * (1 / 2) ^ n) := by rw [pow_succ]; ring
    _ ≤ 2 * qq ^ n := by gcongr

/-- The term of `τ₂'` with `E = ∅`. -/
lemma s231_e'_zero_le {n : ℕ} (hn : 256 ≤ n) {k : ℕ} (hkn : k ≤ n) :
    s231_e' n k 0 ≤ 2 * (n : ℝ) ^ 2 * qq ^ n := by
  have h := s231_tiny hn k
  have hk : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hnk : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have h0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (n - k - 1) := by
    positivity
  have he : (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1) ≤ 1 :=
    pow_le_one₀ (s231_eps_nonneg k) (s231_eps_le_one k)
  have he0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1) := pow_nonneg (s231_eps_nonneg k) _
  have e : s231_e' n k 0 = (k : ℝ) * ((n - k : ℕ) : ℝ) * (1 / 4) *
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1) *
      ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (n - k - 1)) := by
    unfold s231_e'
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero, Nat.sub_zero,
      zero_add, pow_one]
    rw [show ((1 + 1 : ℝ) / 2) = 1 by norm_num, one_pow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      pow_add]
    ring
  rw [e]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnk0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (k : ℝ) * ((n - k : ℕ) : ℝ) * (1 / 4) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 1) *
        ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (n - k - 1))
      ≤ (n : ℝ) * n * 1 * 1 * (2 * qq ^ n) := by gcongr; norm_num
    _ = _ := by ring

/-- The term of `τ₂''` with `E` everything outside `D`. -/
lemma s231_e''_top_le {n : ℕ} (hn : 256 ≤ n) {k : ℕ} (hkn : k ≤ n) :
    s231_e'' n k (n - k - 1) ≤ 2 * (n : ℝ) ^ 2 * qq ^ n := by
  have h := s231_tiny hn k
  have hk : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hnk : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have h0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ (n - k - 1) := by
    positivity
  set N := n - k - 1 with hN
  have hh1 : ((1 + (1 / 2 : ℝ) ^ (N + 1)) / 2) ^ N ≤ 1 := by
    have := half_pow_le_one (N + 1)
    exact pow_le_one₀ (by positivity) (by linarith)
  have hh0 : 0 ≤ ((1 + (1 / 2 : ℝ) ^ (N + 1)) / 2) ^ N := by positivity
  have hp1 : (1 / 2 : ℝ) ^ (k * N) ≤ 1 := half_pow_le_one _
  have hp2 : (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ 1 := half_pow_le_one _
  have e : s231_e'' n k N = (k : ℝ) * ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1) *
      ((1 + (1 / 2 : ℝ) ^ (N + 1)) / 2) ^ N * (1 / 2 : ℝ) ^ (k * N) *
      ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ N) := by
    unfold s231_e''
    rw [Nat.choose_self, Nat.sub_self, pow_zero, pow_zero]
    simp only [Nat.cast_one, mul_one]
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  rw [e]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnk0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (k : ℝ) * ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 1) *
        ((1 + (1 / 2 : ℝ) ^ (N + 1)) / 2) ^ N * (1 / 2 : ℝ) ^ (k * N) *
        ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 / 2 : ℝ) ^ N)
      ≤ (n : ℝ) * n * 1 * 1 * 1 * (2 * qq ^ n) := by gcongr
    _ = _ := by ring

lemma s231_lim_tiny : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 4 * qq ^ n)) atTop (𝓝 0) := by
  simpa using s228_lim4.const_mul 2

/-! ## `τ₂'`: comparison with `υ₂` -/

/-- **`m · e^{τ₂'}_{k,m} = e^{υ₂}_{k,m}`** (`m = j + 1`). -/
lemma s231_e'_succ (n k j : ℕ) :
    s231_e' n k (j + 1) * ((j : ℝ) + 1) = s232e true false n k j := by
  have hch : ((n - k - 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      ((n - k - 1 : ℕ) : ℝ) * ((n - k - 2).choose j : ℝ) := by
    rcases Nat.eq_zero_or_pos (n - k - 1) with h | h
    · rw [h]; simp
    · obtain ⟨N, hN⟩ : ∃ N, n - k - 1 = N + 1 := ⟨n - k - 2, by omega⟩
      rw [hN, show n - k - 2 = N by omega]
      have h2 : (((N + 1) * N.choose j : ℕ) : ℝ) = ((N + 1).choose (j + 1) * (j + 1) : ℕ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N j
      push_cast at h2 ⊢
      linarith
  unfold s231_e' s232e hh
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_one]
  rw [show n - k - 1 - (j + 1) = n - k - 2 - j by omega]
  linear_combination ((n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2 + 2) *
    ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ (k - 1) * (1 / 4 : ℝ) ^ (j + 1) *
    (1 / 2 : ℝ) ^ (k * (j + 1)) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) *
    (1 - (1 / 2 : ℝ) ^ (j + 1 + 1)) ^ (n - k - 2 - j)) * hch

lemma s231_e'_le (n k j : ℕ) : s231_e' n k (j + 1) ≤ s232e true false n k j := by
  rw [← s231_e'_succ]
  have h0 := s231_e'_nonneg n k (j + 1)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- **`T' ≤ T^{υ₂} + 2 n³ 2^{-n/2}`.** -/
theorem s231_T'_le {n : ℕ} (hn : 256 ≤ n) :
    s231_T' n ≤ s232T true false n + 2 * ((n : ℝ) ^ 4 * qq ^ n) := by
  unfold s231_T' s232T
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hq0 : 0 ≤ qq ^ n := pow_nonneg qq_nonneg n
  have hk : ∀ k ∈ Icc 1 n, ∑ m ∈ range (n - k - 1 + 1), s231_e' n k m ≤
      ∑ j ∈ range (n - k - 2 + 1), s232e true false n k j + 2 * (n : ℝ) ^ 2 * qq ^ n := by
    intro k hk
    rw [Finset.sum_range_succ']
    refine add_le_add ?_ (s231_e'_zero_le hn (Finset.mem_Icc.1 hk).2)
    calc ∑ j ∈ range (n - k - 1), s231_e' n k (j + 1)
        ≤ ∑ j ∈ range (n - k - 1), s232e true false n k j :=
          Finset.sum_le_sum fun j _ => s231_e'_le n k j
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (by omega)) fun j _ _ => s232e_nonneg _ _ _ _ _
  refine (Finset.sum_le_sum hk).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((n + 1 - 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 * qq ^ n) ≤ 2 * ((n : ℝ) ^ 4 * qq ^ n) := by
    rw [Nat.add_sub_cancel]
    have h34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    nlinarith
  linarith

/-- **`τ₂'`**: `T'(n) → 0` along the sizes outside `s228Exc`. -/
theorem s231_T'_tendsto : Tendsto s231_T' (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  have hsum := s232_T2_tendsto.add (s231_lim_tiny.mono_left inf_le_left)
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall s231_T'_nonneg) ?_ hsum
  have h1 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, 256 ≤ n :=
    (eventually_ge_atTop 256).filter_mono inf_le_left
  filter_upwards [h1] with n hn
  exact s231_T'_le hn

/-! ## `τ₂''`: comparison with `υ₃` -/

/-- **`(n - k - m) 2^{-m} e^{τ₂''}_{k,m} = 2 e^{υ₃}_{k,m} (1 - 2^{-k}) β_m`** (`m = j + 1`). -/
lemma s231_e''_mul (n k j : ℕ) (hj : k + j + 2 ≤ n) :
    s231_e'' n k j * ((n - k - 1 - j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 1) =
      2 * s232e false true n k j * (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (j + 2)) := by
  obtain ⟨N, hN⟩ : ∃ N, n - k - 1 = N + 1 := ⟨n - k - 2, by omega⟩
  have hN2 : n - k - 2 = N := by omega
  have hjN : j ≤ N := by omega
  have hch : ((N + 1).choose j : ℝ) * ((N + 1 - j : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) * (N.choose j : ℝ) := by
    have h2 : ((N.choose j * (N + 1) : ℕ) : ℝ) = (((N + 1).choose j * (N + 1 - j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq N j
    push_cast at h2 ⊢
    linarith
  have h4 : (1 / 4 : ℝ) ^ (j + 1) = (1 / 2) ^ (j + 1) * (1 / 2) ^ (j + 1) := by
    rw [← mul_pow]; norm_num
  unfold s231_e'' s232e hh
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_one]
  rw [hN, hN2, h4, show N + 1 - j = N - j + 1 by omega, pow_succ (1 - (1 / 2 : ℝ) ^ k),
    pow_succ (1 - (1 / 2 : ℝ) ^ (j + 2))] at *
  linear_combination ((n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2 + k + 1) *
    ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 * ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ j *
    (1 / 2 : ℝ) ^ (k * j) * (1 - (1 / 2 : ℝ) ^ k) ^ (N - j) * (1 - (1 / 2 : ℝ) ^ k) *
    (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (N - j) * (1 - (1 / 2 : ℝ) ^ (j + 2))) * hch

/-- `e^{υ₃} ≤ 2 · 2^{-j} e` with `e` the summand without flags. -/
lemma s231_ups3_le (n k j : ℕ) :
    s232e false true n k j ≤ s232e false false n k j * (2 * (1 / 2 : ℝ) ^ j) := by
  rw [s232e_eq, s232e_eq]
  have hP : 0 ≤ A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j * bet (n - k - 2) j *
      FD false k j := by
    have := A1_nonneg n k; have := BB_nonneg (n - k - 2) k j; have := bet_nonneg (n - k - 2) j
    have := FD_nonneg false k j
    positivity
  have h := mul_le_mul_of_nonneg_left (s232_FE_le true j) hP
  have e1 : FE false j = 1 := by simp [FE]
  have e2 : cE true j = 2 * (1 / 2 : ℝ) ^ j := by simp [cE]
  rw [e1, mul_one, ← e2]
  exact h

/-- What the identity gives: `c 2^{-(j+1)} e^{τ₂''} ≤ 2 e^{υ₃}` for `c ≤ n - k - m`. -/
lemma s231_e''_aux (n k j : ℕ) (hj : k + j + 2 ≤ n) {c : ℝ}
    (hc : c ≤ ((n - k - 1 - j : ℕ) : ℝ)) :
    s231_e'' n k j * c * (1 / 2 : ℝ) ^ (j + 1) ≤ 2 * s232e false true n k j := by
  have h := s231_e''_mul n k j hj
  have h0 := s231_e''_nonneg n k j
  have hu := s232e_nonneg false true n k j
  have hX : (0 : ℝ) ≤ (1 / 2) ^ (j + 1) := by positivity
  have h1 : 2 * s232e false true n k j * (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ≤
      2 * s232e false true n k j * 1 * 1 := by
    have := s231_eps_nonneg k; have := s231_eps_nonneg (j + 2)
    have := s231_eps_le_one k; have := s231_eps_le_one (j + 2)
    gcongr
  calc s231_e'' n k j * c * (1 / 2 : ℝ) ^ (j + 1)
      ≤ s231_e'' n k j * ((n - k - 1 - j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by gcongr
    _ ≤ 2 * s232e false true n k j := by rw [h]; linarith

/-- **`e^{τ₂''} ≤ 8 e`** for `m ≤ n - k - 1`. -/
lemma s231_e''_le (n k j : ℕ) (hj : k + j + 2 ≤ n) :
    s231_e'' n k j ≤ 8 * s232e false false n k j := by
  have h1 : (1 : ℝ) ≤ ((n - k - 1 - j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ n - k - 1 - j)
  have h := s231_e''_aux n k j hj h1
  have h2 := s231_ups3_le n k j
  have hX : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hX
  have e : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
  rw [mul_one] at h
  rw [e] at h ⊢
  linarith

/-- **The main range for `τ₂''`.** -/
lemma s231_termA (n k j : ℕ) (hk : 1 ≤ k) (hA1 : k + j + 2 ≤ 2 ^ k)
    (hA2 : 4 * (k + j + 2) ≤ n) :
    s231_e'' n k j ≤ exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * (16 / n) *
      ((1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (n : ℝ) / 2 ≤ ((n - k - 1 - j : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - k - 1 - j) := by omega
    have h' : (n : ℝ) ≤ 2 * ((n - k - 1 - j : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h := s231_e''_aux n k j (by omega) hc
  have hA := s232_termA false true n k j hk hA1 hA2
  have eD : cD false k = 1 := by simp [cD]
  have eE : cE true j = 2 * (1 / 2 : ℝ) ^ j := by simp [cE]
  rw [eD, eE, mul_one] at hA
  set c : ℝ := exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k with hcdef
  set fA : ℝ := (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) with hfA
  have hX : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have e : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
  rw [e] at h
  have hpos : (0 : ℝ) < n / 4 * (1 / 2) ^ j := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have e2 : c * (16 / n) * fA * (n / 4 * (1 / 2) ^ j) = 4 * (c * (fA * (2 * (1 / 2) ^ j))) / 2 := by
    field_simp
    ring
  rw [e2]
  have e3 : s231_e'' n k j * (n / 4 * (1 / 2) ^ j) =
      s231_e'' n k j * (n / 2) * ((1 / 2) ^ j / 2) := by ring
  rw [e3]
  linarith

/-- **Regime II for `τ₂''`**, without the term `E = V \ D`. -/
lemma s231_regII (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (hn4 : n < 4 ^ k) (hn : 32 ≤ n) :
    ∑ j ∈ range (n - k - 2 + 1), s231_e'' n k j ≤
      s232M false true n k + 8 * (n * (((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3)))) +
        8 * (n * (55 * (n : ℝ) ^ 3 * r8 ^ n)) := by
  set c : ℝ := exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * (16 / n) with hc
  set fA : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))
  set fB : ℝ := ((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3))
  set fC : ℝ := 55 * (n : ℝ) ^ 3 * r8 ^ n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP := PP_nonneg n k
  have hc0 : 0 ≤ c := by positivity
  have hfA : ∀ j, 0 ≤ fA j := fun j => by positivity
  have hfB : 0 ≤ fB := by positivity
  have hfC : 0 ≤ fC := by have := r8_pos; positivity
  have hterm : ∀ j ∈ range (n - k - 2 + 1), s231_e'' n k j ≤ c * fA j + 8 * fB + 8 * fC := by
    intro j hj
    have hjn : k + j + 2 ≤ n := by rw [Finset.mem_range] at hj; omega
    have hcA := mul_nonneg hc0 (hfA j)
    have h8 := s231_e''_le n k j hjn
    by_cases hb : 2 ^ k < k + j + 2
    · have := s232_termB false false n k j hn4 hb; linarith
    · push Not at hb
      by_cases hcc : n < 4 * (k + j + 2)
      · have := s232_termC false false n k j hn (by omega) hb hcc; linarith
      · push Not at hcc
        have h1 := s231_termA n k j hk hb hcc
        have h2 : c * fA j = exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * (16 / n) *
            ((1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4)))) := rfl
        linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : ((n - k - 2 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k - 2 + 1 ≤ n)
  have hsumA : c * ∑ j ∈ range (n - k - 2 + 1), fA j ≤ s232M false true n k := by
    have hg := s232_geo1 n (n - k - 2 + 1) (by omega)
    have e : s232M false true n k = c * (128 / n) := by
      simp only [s232M, cD, gE, ite_true, Bool.false_eq_true, ite_false, hc]
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (hg.trans ?_) hc0
    gcongr
    norm_num
  have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8 * fB)
  have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8 * fC)
  linarith

/-- **Regime I for `τ₂''`**, without the term `E = V \ D`. -/
lemma s231_regI (n k : ℕ) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (h4 : 4 ^ k ≤ n) :
    ∑ j ∈ range (n - k - 2 + 1), s231_e'' n k j ≤
      8 * (exp (3 / 4) * (n : ℝ) ^ (k + 2) * exp (-(√n / 2))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s232_regI false false n k hk h4) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact s231_e''_le n k j (by rw [Finset.mem_range] at hj; omega)

/-- The inner sum for one `k`: the term `E = V \ D` and the rest. -/
lemma s231_inner (n k : ℕ) (hn : 256 ≤ n) (hkn : k ≤ n) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : k + 2 ≤ n → ∑ j ∈ range (n - k - 2 + 1), s231_e'' n k j ≤ R) :
    ∑ j ∈ range (n - k - 1 + 1), s231_e'' n k j ≤ R + 2 * (n : ℝ) ^ 2 * qq ^ n := by
  rw [Finset.sum_range_succ]
  refine add_le_add ?_ (s231_e''_top_le hn hkn)
  by_cases h : k + 2 ≤ n
  · rw [show n - k - 1 = n - k - 2 + 1 by omega]
    exact hR h
  · rw [show n - k - 1 = 0 by omega]
    simpa using hR0

/-- **The bound for `T''(n)`.** -/
theorem s231_T''_le (n : ℕ) (hn : 256 ≤ n) :
    s231_T'' n ≤ 8 * (exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2))) +
      ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s232M false true n k +
      8 * (7142567040 * (1 / 2 : ℝ) ^ (Nat.log 4 n)) + 8 * (55 * ((n : ℝ) ^ 5 * r8 ^ n)) +
      2 * ((n : ℝ) ^ 4 * qq ^ n) := by
  unfold s231_T''
  set a := Nat.log 4 n with ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hq0 : 0 ≤ qq ^ n := pow_nonneg qq_nonneg n
  have hr0 := r8_pos
  set tiny : ℝ := 2 * (n : ℝ) ^ 2 * qq ^ n with htiny
  have htiny0 : 0 ≤ tiny := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun k => 4 ^ k ≤ n)]
  set K1 := (Icc 1 n).filter (fun k => 4 ^ k ≤ n)
  set K := (Icc 1 n).filter (fun k => ¬ 4 ^ k ≤ n)
  have hc1N : K1.card + K.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Icc 1 n) (fun k => 4 ^ k ≤ n)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact this
  have hc1 : (K1.card : ℝ) + K.card = n := by exact_mod_cast hc1N
  have hI : ∑ k ∈ K1, ∑ j ∈ range (n - k - 1 + 1), s231_e'' n k j ≤
      8 * (exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2))) +
        K1.card * tiny := by
    calc _ ≤ ∑ k ∈ K1, (8 * (exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2))) +
          tiny) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          obtain ⟨hk1', hkn⟩ := Finset.mem_Icc.1 hk1
          have hkL : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num)
            ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) k).trans hk4)
          refine s231_inner n k hn hkn _ (by positivity) fun hk2 => ?_
          refine (s231_regI n k hk1' hk2 hk4).trans ?_
          gcongr
      _ = K1.card * (8 * (exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)))) +
          K1.card * tiny := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
            nsmul_eq_mul]
      _ ≤ (n : ℝ) * (8 * (exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)))) +
          K1.card * tiny := by
          gcongr
          omega
      _ = _ := by ring
  have hKsub : K ⊆ Ico (a + 1) (n + 1) := by
    intro k hk
    obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
    push Not at hk4
    have := Nat.log_lt_of_lt_pow (by omega) hk4
    rw [Finset.mem_Ico]; rw [Finset.mem_Icc] at hk1; omega
  have hII : ∑ k ∈ K, ∑ j ∈ range (n - k - 1 + 1), s231_e'' n k j ≤
      ∑ k ∈ Ico (a + 1) (n + 1), s232M false true n k + 8 * (7142567040 * (1 / 2 : ℝ) ^ a) +
        8 * (55 * ((n : ℝ) ^ 5 * r8 ^ n)) + K.card * tiny := by
    calc _ ≤ ∑ k ∈ K, (s232M false true n k + 8 * (7142567040 * (1 / 2 : ℝ) ^ k) +
          8 * ((n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n)) + tiny) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          push Not at hk4
          obtain ⟨hk1', hkn⟩ := Finset.mem_Icc.1 hk1
          have hM := s232M_nonneg false true n k
          refine s231_inner n k hn hkn _ (by positivity) fun hk2 => ?_
          refine (s231_regII n k hk1' hk2 hk4 (by omega)).trans ?_
          have h2 := s232_fB_le n k hk4
          linarith
      _ = ∑ k ∈ K, s232M false true n k + 8 * (7142567040 * ∑ k ∈ K, (1 / 2 : ℝ) ^ k) +
          K.card * (8 * ((n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n))) + K.card * tiny := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.mul_sum, Finset.mul_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
            nsmul_eq_mul]
      _ ≤ ∑ k ∈ Ico (a + 1) (n + 1), s232M false true n k +
          8 * (7142567040 * (1 / 2 : ℝ) ^ a) +
          (n : ℝ) * (8 * ((n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n))) + K.card * tiny := by
          gcongr
          · exact fun k _ _ => s232M_nonneg false true n k
          · refine (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => by positivity).trans ?_
            refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
            rw [pow_succ]; ring
          · omega
      _ = _ := by ring
  have htop : (K1.card : ℝ) * tiny + K.card * tiny ≤ 2 * ((n : ℝ) ^ 4 * qq ^ n) := by
    rw [← add_mul, hc1, htiny]
    have h34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    nlinarith
  linarith

/-- **`τ₂''`**: `T''(n) → 0` along the sizes outside `s228Exc`. -/
theorem s231_T''_tendsto : Tendsto s231_T'' (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  have hsum := ((((((s228_lim1.const_mul 8).add (s228_lim2.const_mul (51200 * exp 1))).add
    (s232_lim34.const_mul (768 * exp 1))).add
    ((s228_lim3.const_mul 7142567040).const_mul 8)).add
    ((s232_lim5.const_mul 55).const_mul 8)).add s231_lim_tiny)
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall s231_T''_nonneg) ?_ (hsum.mono_left inf_le_left)
  have h1 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, 256 ≤ n :=
    (eventually_ge_atTop 256).filter_mono inf_le_left
  have h2 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, n ∈ s228Excᶜ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with n hn hg
  have hg' : s228Good n := by simpa [s228Exc] using hg
  refine (s231_T''_le n hn).trans ?_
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

end Modal.S231
