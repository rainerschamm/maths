import Maths.Statements.S181Bad
import Maths.Statements.S189
import Maths.Statements.S195c

/-!
# S181 (monograph Theorem 10.31): a small simple frame and a random block that it does not see

Notation of `Maths/Statements/S189.lean`: a gadget `RF` on `Option V` (central point `none`),
further points `W`, a member of `𝒲(RF, |W|)` given by the arrows `e : W × (V ⊕ W) → Bool` from
the points of `W`, read as the frame `s189G RF e` on `Option (V ⊕ W)`. `N(v)`: the points of `V`
to which `v` has no arrow. Simple: `S225Simple`. Logarithms to base 2.

**Theorem 181.**
(a) For every `m ≥ 1` there is a simple frame `𝓕_m` with `m` non-central points and
  `|N(v)| ≥ (m - 1)/3` for every `v`. — `S181a`, by the gadget `s189Gad m` of Theorem 189(a)
  (`|N(v)| ≥ m - 1`), not by the book's construction inside the family `T_m` of Theorem 175(d).
(b) Let `k ≥ 181`, `m = ⌈24 log k⌉`, `n = k - m`, `𝓕` simple with `m` non-central points and
  `|N(v)| ≥ m/4` for every `v`. Then at least `(1 - 5/k) 2^{nk}` frames of `𝒲(𝓕, n)` are simple.
  — `S181b` (the book's form, `V = Fin m`, `W = Fin (k - m)`, `m = s181m k`), and
  `S181b_general`: any finite `V`, `W` with `k = |V| + |W| ≥ 181`, `k^24 ≤ 2^{|V|}` (that is,
  `|V| ≥ 24 log k`) and `|V| ≤ 4 |N(v)|`.
(c) For every `0 < p < 1` and `k ≥ 181`:
  `log N_k ≥ k(k - ⌈24 log k⌉) - log k! - 1 ≥ k² - 25 k log k`. — `S181c`: a set `S` of
  pairwise non-isomorphic (no `FrameIso` at all between distinct members) labelled simple frames
  with `k` non-central points (`s175L k`, read by `s198Frame`), so axiom frames for every
  `0 < p < 1` (`S189d_axiom`), with `2^{(k-m)k} ≤ 2 k! |S|` and both lower bounds for `log₂ |S|`;
  `S181c_Nk`: the second bound for the number of relabelling classes (`s172Cls`) of axiom frames
  for `p`. `S181c_of_189`: for `k ≥ 2^10` the bound `k² - 25 k log k` also follows from Theorem
  189(d) (`S189d`), since `3k log k + 34k ≤ 25k log k` there.

**Proof.** (b): the deterministic part and the union bound are those of Theorem 189(b)
(`s189_bad`, the labellings of `S189Frame.lean` and `S189Sums.lean`), with the gadget hypothesis
`|N(v)| ≥ m - 3` replaced by `|N(v)| ≥ a := ⌈m/4⌉` (`s181_bad_count`, a copy of
`s189_bad_count`); so the book's two regimes with `K = 6 log k` are replaced by the three
regimes of Theorem 189's proof (`4d ≤ k`; `4d > k` with `|S| ≥ ⌈log k⌉ + 14`; `|S| < ⌈log k⌉ +
14`), each of which is at most `1/k` here (`s181_total`), using `2^a ≥ k^6`, `2^{B₀} ≥ k^21` and
`2^k ≥ 256 k^12` (from `k^24 ≤ 2^{k-1}` for `k ≥ 181`, `s181_pow24`). (c) as in the book, with
Stirling's bound (`s199d_factorial_le`) for `log k!`, and the classes as in Theorem 189(d).

**Deviations.** (a) uses another frame (with a stronger bound). (b) is proved with `1 - 3/k` in
place of `1 - 5/k` (the stated `1 - 5/k` follows). The book's union bound (regimes with
`σ ≥ 6 log k` and `σ < 6 log k`, its count of divisions) is not followed; the bound of Theorem
189's proof is reused.

**Not formalised.** The comparison with Theorem 172 in (c) (`log N_k = k² - Θ(k log k)`), and
the remark that the constant `1/2` of Theorem 175 is improved.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225 Modal.Random

/-! ## Arithmetic -/

lemma s181_exp_half : exp (1 / 2 : ℝ) ≤ 2 := by
  have h4 : exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
    rw [← exp_natCast_mul]
    have := exp_one_lt_d9
    norm_num at this ⊢
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h4

lemma s181_succ_pow {k : ℕ} (hk : 48 ≤ k) : (k + 1) ^ 24 ≤ 2 * k ^ 24 := by
  have hkr : (48 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : (1 + 1 / (k : ℝ)) ^ 24 ≤ exp (24 / k) := by
    calc (1 + 1 / (k : ℝ)) ^ 24 ≤ exp (1 / k) ^ 24 :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / (k : ℝ))]) _
      _ = exp (24 / k) := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : exp (24 / (k : ℝ)) ≤ 2 := by
    have : 24 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
    exact (exp_le_exp.2 this).trans s181_exp_half
  have h3 : ((k + 1 : ℕ) : ℝ) ^ 24 ≤ 2 * (k : ℝ) ^ 24 := by
    have e : ((k + 1 : ℕ) : ℝ) = k * (1 + 1 / k) := by push_cast; field_simp
    rw [e, mul_pow]
    have : (0 : ℝ) ≤ (k : ℝ) ^ 24 := by positivity
    nlinarith
  exact_mod_cast h3

/-- `k^24 ≤ 2^{k-1}` for `k ≥ 181`. -/
lemma s181_pow24 {k : ℕ} (hk : 181 ≤ k) : k ^ 24 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ 2 (n - 1), mul_comm]
    rw [e]
    exact (s181_succ_pow (by omega)).trans (Nat.mul_le_mul_left 2 ih)

/-- The size of the gadget, `m = ⌈24 log₂ k⌉`. -/
noncomputable def s181m (k : ℕ) : ℕ := ⌈24 * logb 2 k⌉₊

/-- For `k ≥ 181`: `k^24 ≤ 2^m`, `m < 24 log₂ k + 1`, `m + 1 ≤ k`, and `24 log₂ k ≤ k - 1`. -/
lemma s181m_prop {k : ℕ} (hk : 181 ≤ k) :
    k ^ 24 ≤ 2 ^ s181m k ∧ (s181m k : ℝ) < 24 * logb 2 k + 1 ∧ s181m k + 1 ≤ k ∧
      24 * logb 2 k ≤ k - 1 := by
  have hk1 : (181 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  set x := logb 2 (k : ℝ) with hxdef
  have hx : (2 : ℝ) ^ x = k := rpow_logb (by norm_num) (by norm_num) hkpos
  have hx0 : 0 ≤ x := logb_nonneg (by norm_num) (by linarith)
  have hP := s181_pow24 hk
  have hPr : (k : ℝ) ^ 24 ≤ 2 ^ (k - 1 : ℕ) := by exact_mod_cast hP
  have hlog : 24 * x ≤ k - 1 := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hPr
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  refine ⟨?_, Nat.ceil_lt_add_one (by positivity), ?_, hlog⟩
  · have h1 : 24 * x ≤ (s181m k : ℝ) := Nat.le_ceil _
    have : (k : ℝ) ^ 24 ≤ 2 ^ (s181m k : ℝ) := by
      calc (k : ℝ) ^ 24 = 2 ^ (24 * x) := by
            rw [mul_comm, rpow_mul (by norm_num), hx]; norm_cast
        _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [rpow_natCast] at this
    exact_mod_cast this
  · have : s181m k ≤ k - 1 := Nat.ceil_le.2 (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    omega

/-- The powers of two: `K₁ ≤ m + 1`, `2^{B₀} ≥ k^21`, `2^{K₁} ≥ 2^14 k`. -/
lemma s181_powers {m k : ℕ} (hk : 181 ≤ k) (hm : k ^ 24 ≤ 2 ^ m) :
    Nat.clog 2 k + 14 ≤ m + 1 ∧ k ^ 21 ≤ 2 ^ (m + 1 - (Nat.clog 2 k + 14)) ∧
      2 ^ 14 * k ≤ 2 ^ (Nat.clog 2 k + 14) := by
  generalize hL : Nat.clog 2 k = L
  have hL1 : k ≤ 2 ^ L := hL ▸ Nat.le_pow_clog (by norm_num) k
  have hL2 : 2 ^ L ≤ 2 * k := by
    have h : 2 ^ L.pred < k := hL ▸ Nat.pow_pred_clog_lt_self 2 (x := k) (by omega)
    have hLpos : 0 < L := hL ▸ Nat.clog_pos (by norm_num) (by omega)
    have hL' : L = L.pred + 1 := (Nat.succ_pred_eq_of_pos hLpos).symm
    have : 2 ^ L = 2 * 2 ^ L.pred := by
      conv_lhs => rw [hL']
      rw [pow_succ, mul_comm]
    omega
  have hK15 : 2 ^ (L + 14) ≤ 2 ^ 15 * k := by
    rw [pow_add]
    calc 2 ^ L * 2 ^ 14 ≤ (2 * k) * 2 ^ 14 := Nat.mul_le_mul_right _ hL2
      _ = 2 ^ 15 * k := by ring
  have h23 : 2 ^ 23 ≤ k ^ 23 := Nat.pow_le_pow_left (by omega) 23
  have hkk : 2 ^ 15 * k ≤ k ^ 24 := by
    calc 2 ^ 15 * k ≤ k ^ 23 * k := Nat.mul_le_mul_right _ (le_trans (by norm_num) h23)
      _ = k ^ 24 := by ring
  have hK1m : L + 14 ≤ m + 1 := by
    have h1 : 2 ^ (L + 14) ≤ 2 ^ (m + 1) := by
      rw [pow_succ]
      calc 2 ^ (L + 14) ≤ k ^ 24 := hK15.trans hkk
        _ ≤ 2 ^ m := hm
        _ ≤ 2 ^ m * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  refine ⟨hK1m, ?_, ?_⟩
  · have hsplit : 2 ^ (m + 1 - (L + 14)) * 2 ^ (L + 14) = 2 ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hk2 : 2 ^ 14 ≤ k ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 128 ≤ k) 2)
    have hkk2 : k ^ 21 * (2 ^ 15 * k) ≤ 2 ^ (m + 1 - (L + 14)) * (2 ^ 15 * k) := by
      calc k ^ 21 * (2 ^ 15 * k) = 2 * (2 ^ 14 * k ^ 22) := by ring
        _ ≤ 2 * (k ^ 2 * k ^ 22) := by gcongr
        _ = 2 * k ^ 24 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left _ hm
        _ = 2 ^ (m + 1 - (L + 14)) * 2 ^ (L + 14) := by rw [hsplit, pow_succ, mul_comm]
        _ ≤ 2 ^ (m + 1 - (L + 14)) * (2 ^ 15 * k) := Nat.mul_le_mul_left _ hK15
    exact Nat.le_of_mul_le_mul_right hkk2 (by positivity)
  · rw [pow_add, mul_comm (2 ^ L)]; exact Nat.mul_le_mul_left _ hL1

/-- Term A of the union bound: at most `1/k`. -/
lemma s181_termA {k n : ℕ} {C : ℝ} (hk1 : (181 : ℝ) ≤ k) (hnk : (n : ℝ) ≤ k) (hC0 : 0 ≤ C)
    (hC : C ≤ 1 / (4 * (k : ℝ) ^ 3)) : (1 + ((k : ℝ) + 2) * C) ^ n - 1 ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by linarith
  have hk3 : (k : ℝ) * ((k + k) * (1 / (4 * (k : ℝ) ^ 3))) = 1 / (2 * k) := by
    field_simp; ring
  have hna : (n : ℝ) * ((k + 2) * C) ≤ 1 / (2 * k) := by
    rw [← hk3]
    gcongr
    linarith
  have hle1 : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine (s189_one_add_pow (mul_nonneg (by positivity) hC0) (hna.trans hle1)).trans ?_
  have e : 2 * (1 / (2 * (k : ℝ))) = 1 / k := by field_simp
  rw [← e]
  gcongr

/-- Term B of the union bound: at most `1/k`. -/
lemma s181_termB {k n K1 : ℕ} {C : ℝ} (hk1 : (181 : ℝ) ≤ k) (hnk : n ≤ k)
    (hK1r : (2 : ℝ) ^ 14 * k ≤ 2 ^ K1) (hCdef : C = s189c0 ^ k)
    (hC : C ≤ 1 / (4 * (k : ℝ) ^ 3)) :
    (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by linarith
  have hC0 : 0 ≤ C := by rw [hCdef]; exact pow_nonneg s189c0_nonneg _
  have hb : ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1) ≤ 1 / 4 := by
    rw [one_div_pow, show ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2 ^ K1)) = (k + 1) * 2 ^ 11 / 2 ^ K1
      by ring, div_le_iff₀ (by positivity)]
    linarith
  have hbase : (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ≤ 11 / 8 := by linarith
  have h0 : (0 : ℝ) ≤ 1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1) := by positivity
  have h1 : (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤
      (11 / 16) ^ k := by
    calc (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n
        ≤ (1 / 2) ^ k * (11 / 8) ^ n := by gcongr
      _ ≤ (1 / 2) ^ k * (11 / 8) ^ k := by
          gcongr
          norm_num
      _ = (11 / 16) ^ k := by rw [← mul_pow]; norm_num
  have h2 : ((11 / 16 : ℝ) ^ k) ≤ C := by
    refine (pow_le_pow_iff_left₀ (by positivity) hC0 (n := 4) (by norm_num)).1 ?_
    rw [hCdef, ← pow_mul, ← pow_mul, mul_comm k 4, pow_mul, pow_mul, s189c0_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hk3 : 1 / (4 * (k : ℝ) ^ 3) ≤ 1 / k := by
    refine one_div_le_one_div_of_le hkpos ?_
    have : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  exact h1.trans (h2.trans (hC.trans hk3))

/-- Term C of the union bound: at most `1/k`. -/
lemma s181_termC {k m n a B0 : ℕ} (hk1 : (181 : ℝ) ≤ k) (hmk : (m : ℝ) ≤ k) (hnk : (n : ℝ) ≤ k)
    (hB0r : (k : ℝ) ^ 21 ≤ 2 ^ B0) (ha6r : (k : ℝ) ^ 6 ≤ 2 ^ a) :
    (1 / 8 : ℝ) ^ B0 * (1 + (1 / 2) ^ B0 + (m : ℝ) * (8 * (1 / 2) ^ a)) ^ n ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by linarith
  have hk2 : 2 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hkpos.le
  have hx1 : ((1 : ℝ) / 2) ^ B0 ≤ 1 / (2 * k) := by
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ hB0r)
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hx2 : (m : ℝ) * (8 * (1 / 2) ^ a) ≤ 1 / (2 * k) := by
    rw [one_div_pow, show (m : ℝ) * (8 * (1 / 2 ^ a)) = 8 * m / 2 ^ a by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have : (181 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk1 4
      linarith
    have h5 : (16 : ℝ) * k ≤ (k : ℝ) ^ 5 := by
      calc (16 : ℝ) * k ≤ (k : ℝ) ^ 4 * k := mul_le_mul_of_nonneg_right h4 hkpos.le
        _ = (k : ℝ) ^ 5 := by ring
    calc 8 * (m : ℝ) * (2 * k) ≤ 8 * k * (2 * k) := by gcongr
      _ = (16 * k) * k := by ring
      _ ≤ (k : ℝ) ^ 5 * k := by gcongr
      _ = 1 * (k : ℝ) ^ 6 := by ring
      _ ≤ 1 * 2 ^ a := by gcongr
  have hhalf : (k : ℝ) * (1 / (2 * k) + 1 / (2 * k)) = 1 := by
    rw [show 1 / (2 * (k : ℝ)) + 1 / (2 * k) = 1 / k by ring]
    field_simp
  have hnx : (n : ℝ) * ((1 / 2) ^ B0 + (m : ℝ) * (8 * (1 / 2) ^ a)) ≤ 1 := by
    calc (n : ℝ) * ((1 / 2) ^ B0 + (m : ℝ) * (8 * (1 / 2) ^ a))
        ≤ k * (1 / (2 * k) + 1 / (2 * k)) := by gcongr
      _ = 1 := hhalf
  have hpow := s189_one_add_pow_le (by positivity) hnx
  have h3 : (3 : ℝ) * k ≤ (k : ℝ) ^ 63 := by
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 63 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (3 : ℝ) * k ≤ (k : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hkpos.le
    linarith
  have h18 : (1 / 8 : ℝ) ^ B0 ≤ 1 / (3 * k) := by
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (3 : ℝ) * k ≤ (k ^ 21) ^ 3 := by rw [← pow_mul]; exact h3
      _ ≤ (2 ^ B0) ^ 3 := by gcongr
      _ = 8 ^ B0 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [add_assoc]
  have e : 1 / (3 * (k : ℝ)) * 3 = 1 / k := by field_simp
  rw [← e]
  gcongr

/-- **The total of the three regimes is at most `3/k`** (for `k ≥ 181`, `k^24 ≤ 2^m`,
`m ≤ 4a`). -/
theorem s181_total {m n a : ℕ} (hk : 181 ≤ m + n) (hm : (m + n) ^ 24 ≤ 2 ^ m) (ha : m ≤ 4 * a) :
    ((1 + ((m : ℝ) + n + 2) * s189c0 ^ (m + n)) ^ n - 1) +
      (1 / 2) ^ (m + n) *
        (1 + 1 / 8 + ((m : ℝ) + n + 1) * (2 ^ 11 * (1 / 2) ^ (Nat.clog 2 (m + n) + 14))) ^ n +
      (1 / 8) ^ (m + 1 - (Nat.clog 2 (m + n) + 14)) *
        (1 + (1 / 2) ^ (m + 1 - (Nat.clog 2 (m + n) + 14)) +
          (m : ℝ) * (8 * (1 / 2) ^ a)) ^ n ≤ 3 / ((m + n : ℕ) : ℝ) := by
  obtain ⟨-, hB0, hK14⟩ := s181_powers hk hm
  have hk1 : (181 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast hk
  have hkc : ((m : ℝ) + n) = ((m + n : ℕ) : ℝ) := by push_cast; ring
  have hnk : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmk : (m : ℝ) ≤ ((m + n : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hB0r : (((m + n : ℕ) : ℝ)) ^ 21 ≤ 2 ^ (m + 1 - (Nat.clog 2 (m + n) + 14)) := by
    exact_mod_cast hB0
  have hK1r : (2 : ℝ) ^ 14 * ((m + n : ℕ) : ℝ) ≤ 2 ^ (Nat.clog 2 (m + n) + 14) := by
    exact_mod_cast hK14
  have ha6 : (m + n) ^ 6 ≤ 2 ^ a := by
    have h1 : ((m + n) ^ 6) ^ 4 ≤ (2 ^ a) ^ 4 := by
      rw [← pow_mul, ← pow_mul]
      calc (m + n) ^ (6 * 4) = (m + n) ^ 24 := rfl
        _ ≤ 2 ^ m := hm
        _ ≤ 2 ^ (a * 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  have ha6r : (((m + n : ℕ) : ℝ)) ^ 6 ≤ 2 ^ a := by exact_mod_cast ha6
  have hk2 : 256 * (m + n) ^ 12 ≤ 2 ^ (m + n) := by
    have h := s181_pow24 hk
    have h12 : 256 ≤ (m + n) ^ 12 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ m + n) 12)
    calc 256 * (m + n) ^ 12 ≤ (m + n) ^ 12 * (m + n) ^ 12 := Nat.mul_le_mul_right _ h12
      _ = (m + n) ^ 24 := by ring
      _ ≤ 2 ^ (m + n - 1) := h
      _ ≤ 2 ^ (m + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk2r : (256 : ℝ) * (((m + n : ℕ) : ℝ)) ^ 12 ≤ 2 ^ (m + n) := by exact_mod_cast hk2
  have hC0 : 0 ≤ s189c0 ^ (m + n) := pow_nonneg s189c0_nonneg _
  have hC : s189c0 ^ (m + n) ≤ 1 / (4 * (((m + n : ℕ) : ℝ)) ^ 3) := by
    have h4 : (s189c0 ^ (m + n)) ^ 4 ≤ (1 / (4 * (((m + n : ℕ) : ℝ)) ^ 3)) ^ 4 := by
      rw [← pow_mul, mul_comm (m + n) 4, pow_mul, s189c0_pow, one_div_pow, one_div_pow]
      calc 1 / (2 : ℝ) ^ (m + n) ≤ 1 / (256 * (((m + n : ℕ) : ℝ)) ^ 12) :=
            one_div_le_one_div_of_le (by positivity) hk2r
        _ = 1 / (4 * (((m + n : ℕ) : ℝ)) ^ 3) ^ 4 := by ring
    exact (pow_le_pow_iff_left₀ hC0 (by positivity) (by norm_num)).1 h4
  have hA := s181_termA (n := n) hk1 hnk hC0 hC
  have hB := s181_termB (n := n) (K1 := Nat.clog 2 (m + n) + 14) hk1 (by omega) hK1r
    (show s189c0 ^ (m + n) = s189c0 ^ (m + n) from rfl) hC
  have hCt := s181_termC hk1 hmk hnk hB0r ha6r (a := a)
  rw [hkc]
  have e : (3 : ℝ) / ((m + n : ℕ) : ℝ) =
      1 / ((m + n : ℕ) : ℝ) + 1 / ((m + n : ℕ) : ℝ) + 1 / ((m + n : ℕ) : ℝ) := by ring
  rw [e]
  exact add_le_add (add_le_add hA hB) hCt

/-! ## (a) -/

open Classical in
/-- **Theorem 181(a)**: for every `m ≥ 1` a simple frame with `m` non-central points and
`|N(v)| ≥ (m - 1)/3` for every `v` (the gadget `s189Gad m` of Theorem 189(a)). -/
theorem S181a (m : ℕ) (hm : 1 ≤ m) :
    ∃ RF : Option (Fin m) → Option (Fin m) → Prop, IsCentral RF none ∧ S225Simple RF none ∧
      ∀ v : Fin m, ((m : ℝ) - 1) / 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card := by
  obtain ⟨h1, h2, h3⟩ := S189a m hm
  refine ⟨s189Gad m, h1, h2, fun v => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans (b := ((m - 1 : ℕ) : ℝ)) ?_ ?_
  · rw [Nat.cast_sub hm]; push_cast; linarith
  · exact_mod_cast (show m - 1 ≤ _ by convert h3 v)

/-! ## (b) -/

open Classical in
/-- **Theorem 181(b)**, general form: any gadget with `|V| ≥ 24 log k` (`k^24 ≤ 2^{|V|}`) and
`|V| ≤ 4 |N(v)|`, `k = |V| + |W| ≥ 181`. -/
theorem S181b_general {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [LinearOrder W]
    {RF : Option V → Option V → Prop} (hc : IsCentral RF none) (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V ≤ 4 * (univ.filter fun u => ¬ RF (some v) (some u)).card)
    (hk : 181 ≤ Fintype.card V + Fintype.card W)
    (hm : (Fintype.card V + Fintype.card W) ^ 24 ≤ 2 ^ Fintype.card V) :
    (1 - 5 / ((Fintype.card V + Fintype.card W : ℕ) : ℝ)) *
        2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) ≤
      ((univ.filter fun e : W × (V ⊕ W) → Bool => S225Simple (s189G RF e) none).card : ℝ) := by
  have hV : 0 < Fintype.card V := by
    by_contra h
    have h0 : Fintype.card V = 0 := by omega
    rw [h0, pow_zero] at hm
    have : 1 < (0 + Fintype.card W) ^ 24 := Nat.one_lt_pow (by norm_num) (by omega)
    omega
  have : Nonempty V := Fintype.card_pos_iff.1 hV
  set a := (Fintype.card V + 3) / 4
  have hbad := s181_bad_count (W := W) hc hs a (fun v => by have := hN v; omega)
    (Nat.clog 2 (Fintype.card V + Fintype.card W) + 14) s189c0_nonneg s189c0_le_one s189c0_pow
  have htot := s181_total (m := Fintype.card V) (n := Fintype.card W) (a := a) hk hm (by omega)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (W × (V ⊕ W) → Bool)))
    (fun e => S225Simple (s189G RF e) none)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at hsplit
  have hN' : Fintype.card (W × (V ⊕ W)) = Fintype.card W * (Fintype.card V + Fintype.card W) := by
    rw [Fintype.card_prod, Fintype.card_sum]
  rw [hN'] at hsplit hbad
  have hsplitR : ((univ.filter fun e : W × (V ⊕ W) → Bool => S225Simple (s189G RF e) none).card
      : ℝ) + ((univ.filter fun e : W × (V ⊕ W) → Bool =>
        ¬ S225Simple (s189G RF e) none).card : ℝ) =
      2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) := by exact_mod_cast hsplit
  have hpos : (0 : ℝ) ≤ 2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) := by positivity
  have h2 := hbad.trans (mul_le_mul_of_nonneg_left htot hpos)
  have hkk0 : (181 : ℝ) ≤ ((Fintype.card V + Fintype.card W : ℕ) : ℝ) := by exact_mod_cast hk
  set X : ℝ := 2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W))
  set kk : ℝ := ((Fintype.card V + Fintype.card W : ℕ) : ℝ)
  have hkk : 0 < kk := by linarith
  have h35 : X * (3 / kk) ≤ X * (5 / kk) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hkk.le) hpos
  have e : (1 - 5 / kk) * X = X - X * (5 / kk) := by ring
  rw [e]
  linarith

open Classical in
/-- **Theorem 181(b)**, the book's form: `k ≥ 181`, `m = ⌈24 log₂ k⌉`, `n = k - m`, `𝓕` simple
with `m` non-central points and `|N(v)| ≥ m/4`: at least `(1 - 5/k) 2^{nk}` of the `2^{nk}`
frames of `𝒲(𝓕, n)` are simple. -/
theorem S181b {k : ℕ} (hk : 181 ≤ k)
    {RF : Option (Fin (s181m k)) → Option (Fin (s181m k)) → Prop}
    (hc : IsCentral RF none) (hs : S225Simple RF none)
    (hN : ∀ v, (s181m k : ℝ) / 4 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card) :
    (1 - 5 / (k : ℝ)) * 2 ^ ((k - s181m k) * k) ≤
      ((univ.filter fun e : Fin (k - s181m k) × (Fin (s181m k) ⊕ Fin (k - s181m k)) → Bool =>
        S225Simple (s189G RF e) none).card : ℝ) := by
  obtain ⟨hm1, -, hm3, -⟩ := s181m_prop hk
  have hmk : s181m k + (k - s181m k) = k := by omega
  have hN' : ∀ v, s181m k ≤ 4 * (univ.filter fun u => ¬ RF (some v) (some u)).card := by
    intro v
    have h := hN v
    have : (s181m k : ℝ) ≤ 4 * ((univ.filter fun u => ¬ RF (some v) (some u)).card : ℝ) := by
      linarith
    exact_mod_cast this
  have := S181b_general (V := Fin (s181m k)) (W := Fin (k - s181m k)) hc hs
    (by simpa using hN') (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; rw [hmk]; exact hm1)
  simp only [Fintype.card_fin, hmk] at this
  convert this using 3

/-! ## (c) -/

/-- `log₂ e ≥ 1.44`. -/
lemma s181_log2e : (1.44 : ℝ) ≤ logb 2 (exp 1) := by
  rw [logb, log_exp, le_div_iff₀ (log_pos one_lt_two)]
  linarith [log_two_lt_d9]

open Classical in
/-- **Theorem 181(c)**: for `k ≥ 181` there is a set `S` of pairwise non-isomorphic labelled
simple frames with `k` non-central points (axiom frames for every `0 < p < 1`, `S189d_axiom`)
with `2^{(k-m)k} ≤ 2 k! |S|`, `m = ⌈24 log₂ k⌉`, and
`k(k - m) - log₂ k! - 1 ≤ log₂ |S|` and `k² - 25 k log₂ k ≤ log₂ |S|`. -/
theorem S181c {k : ℕ} (hk : 181 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      2 ^ ((k - s181m k) * k) ≤ 2 * k.factorial * S.card ∧
      (k : ℝ) * (k - s181m k) - logb 2 k.factorial - 1 ≤ logb 2 S.card ∧
      (k : ℝ) ^ 2 - 25 * k * logb 2 k ≤ logb 2 S.card := by
  obtain ⟨hm1, hm2, hm3, hlogk⟩ := s181m_prop hk
  set m := s181m k with hmdef
  set n := k - m with hndef
  have hmn : m + n = k := by omega
  have hm1' : 2 ≤ m := by
    by_contra h
    have h2 : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ 24 ≤ k ^ 24 := Nat.pow_le_pow_left (by omega) 24
    have h4 := (h3.trans hm1).trans h2
    norm_num at h4
  let σ : Fin m ⊕ Fin n ≃ Fin k := finSumFinEquiv.trans (finCongr hmn)
  obtain ⟨-, hgs, hgN⟩ := S189a m (by omega)
  have hb0 := S181b_general (V := Fin m) (W := Fin n) (s189Gad_central m) hgs
    (fun v => by
      rw [Fintype.card_fin]
      refine le_trans (show m ≤ 4 * (m - 1) by omega) (Nat.mul_le_mul_left 4 ?_)
      convert hgN v)
    (by simp only [Fintype.card_fin]; omega)
    (by simp only [Fintype.card_fin]; rw [hmn]; exact hm1)
  have hb : (1 - 5 / (k : ℝ)) * 2 ^ (n * k) ≤
      ((univ.filter fun e : Fin n × (Fin m ⊕ Fin n) → Bool =>
        S225Simple (s189G (s189Gad m) e) none).card : ℝ) := by
    simp only [Fintype.card_fin, hmn] at hb0
    exact hb0
  set G := univ.filter fun e : Fin n × (Fin m ⊕ Fin n) → Bool =>
    S225Simple (s189G (s189Gad m) e) none
  set T := G.image (s189Lab' σ (s189Gad m))
  have hTcard : T.card = G.card := card_image_of_injective _ (s189Lab'_inj σ _)
  have hTs : ∀ e ∈ T, S225Simple (s198Frame e) none := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := mem_image.1 he
    have := s189_simple_iso (Equiv.optionCongr σ) (s189Lab'_iso σ (s189Gad m) e0)
      (mem_filter.1 he0).2
    simpa using this
  obtain ⟨S, hSsub, hiso, hST⟩ := s189_classes T hTs
  have hk1 : (181 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hT2 : (2 : ℝ) ^ (n * k) ≤ 2 * T.card := by
    rw [hTcard]
    have h3 : (1 : ℝ) / 2 ≤ 1 - 5 / (k : ℝ) := by
      have : 5 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hkpos]; linarith
      linarith
    have hpos : (0 : ℝ) ≤ 2 ^ (n * k) := by positivity
    have := (mul_le_mul_of_nonneg_right h3 hpos).trans hb
    linarith only [this]
  have hmain : 2 ^ (n * k) ≤ 2 * k.factorial * S.card := by
    have : (2 : ℝ) ^ (n * k) ≤ 2 * k.factorial * S.card := by
      calc (2 : ℝ) ^ (n * k) ≤ 2 * T.card := hT2
        _ ≤ 2 * (k.factorial * S.card) := by gcongr; exact_mod_cast hST
        _ = 2 * k.factorial * S.card := by ring
    exact_mod_cast this
  have hSpos : (0 : ℝ) < S.card := by
    by_contra h
    have h0 : (S.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    have : (2 : ℝ) ^ (n * k) ≤ 2 * k.factorial * S.card := by exact_mod_cast hmain
    rw [h0, mul_zero] at this
    have : (0 : ℝ) < 2 ^ (n * k) := by positivity
    linarith
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hR : (2 : ℝ) ^ (n * k) ≤ 2 * k.factorial * S.card := by exact_mod_cast hmain
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hR
  rw [logb_mul (by positivity) hSpos.ne', logb_mul (by norm_num) hfpos.ne', logb_pow,
    logb_self_eq_one (by norm_num)] at hlog
  have hcast : ((n * k : ℕ) : ℝ) = k * (k - m) := by
    have hn : (n : ℝ) = k - m := by rw [← hmn]; push_cast; ring
    rw [Nat.cast_mul, hn]; ring
  rw [hcast] at hlog
  have hfirst : (k : ℝ) * (k - m) - logb 2 k.factorial - 1 ≤ logb 2 S.card := by linarith
  refine ⟨S, fun e he => hTs e (hSsub he), hiso, hmain, hfirst, ?_⟩
  -- the second bound
  have hsq : logb 2 (√(k : ℝ)) = logb 2 k / 2 := by
    rw [logb, logb, log_sqrt hkpos.le]; ring
  have hle2 : logb 2 (exp 1) ≤ 2 := by
    rw [logb, log_exp, div_le_iff₀ (log_pos one_lt_two)]
    linarith [log_two_gt_d9]
  set L := logb 2 (k : ℝ)
  set le := logb 2 (exp 1)
  have hle := s181_log2e
  have hF := s199d_factorial_le (n := k) (by omega)
  have hlogF : logb 2 (k.factorial : ℝ) ≤ le + L / 2 + k * (L - le) := by
    have h1 := logb_le_logb_of_le (b := 2) (by norm_num) hfpos hF
    have e : logb 2 (exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k) = le + L / 2 + k * (L - le) := by
      rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
        logb_pow, logb_div hkpos.ne' (by positivity), hsq]
    rwa [e] at h1
  have hmr : (m : ℝ) ≤ 24 * L + 1 := hm2.le
  have hkm : (k : ℝ) * m ≤ k * (24 * L + 1) := mul_le_mul_of_nonneg_left hmr hkpos.le
  have hkle : (k : ℝ) * 1.44 ≤ k * le := mul_le_mul_of_nonneg_left hle hkpos.le
  have hL0 : 0 ≤ L := logb_nonneg (by norm_num) (by linarith)
  have : (k : ℝ) ^ 2 - 25 * k * L ≤ (k : ℝ) * (k - m) - logb 2 k.factorial - 1 := by
    have e1 : (k : ℝ) * (k - m) = (k : ℝ) ^ 2 - k * m := by ring
    have e2 : (k : ℝ) * (24 * L + 1) = 24 * (k * L) + k := by ring
    have e3 : (k : ℝ) * (L - le) = k * L - k * le := by ring
    rw [e1]
    rw [e2] at hkm
    rw [e3] at hlogF
    have e4 : 25 * (k : ℝ) * L = 25 * (k * L) := by ring
    rw [e4]
    linarith
  linarith

/-- **Theorem 181(c), relabelling classes**: for `0 < p < 1` and `k ≥ 181` the number of
relabelling classes (`s172Cls`) of axiom frames for `p` with `k` non-central points satisfies
`log₂ ≥ k² - 25 k log₂ k`. -/
theorem S181c_Nk {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 181 ≤ k) :
    (k : ℝ) ^ 2 - 25 * k * logb 2 k ≤
      logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) :
        ℝ) := by
  obtain ⟨S, hS, hiso, hmain, -, hlog⟩ := S181c hk
  have hc := s195c_card_le_cls (fun e : s175L k => s168Axiom p (s198Frame e)) S
    (fun e he => S189d_axiom hp0 hp1 (by omega) (hS e he)) hiso
  have hSpos : (0 : ℝ) < S.card := by
    have : 0 < S.card := by
      by_contra h
      have h0 : S.card = 0 := by omega
      rw [h0, mul_zero] at hmain
      have : 0 < 2 ^ ((k - s181m k) * k) := by positivity
      omega
    exact_mod_cast this
  refine hlog.trans (logb_le_logb_of_le (by norm_num) hSpos ?_)
  exact_mod_cast hc

/-- **Theorem 181(c) from Theorem 189(d)**: for `k ≥ 2^10` the bound `k² - 25 k log₂ k` for a
set of pairwise non-isomorphic labelled simple frames follows from `S189d`. -/
theorem S181c_of_189 {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (k : ℝ) ^ 2 - 25 * k * logb 2 k ≤ logb 2 S.card := by
  obtain ⟨S, h1, h2, -, h4⟩ := S189d hk
  refine ⟨S, h1, h2, le_trans ?_ h4⟩
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : (10 : ℝ) ≤ logb 2 k := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hk1
    rwa [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
      at this
  have : (34 : ℝ) * k ≤ 22 * k * logb 2 k := by nlinarith
  linarith

end Modal
