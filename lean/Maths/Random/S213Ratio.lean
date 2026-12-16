import Maths.Random.S213Pair
import Maths.Random.S207Asym

/-!
# S213: the ratio `E[Y²]/E[Y]²`, termwise (no limits yet)

`ratio n s = ∑_{i ≤ s} T_i`, `T_i = a_i (b(i,i+1)/((n-s)P²) + b(i,i)/P²)`, `a_i = C(s,i)
C(n-s,s-i)/C(n,s)` (S207's `aa n s i`). The first summand is the pairs with `r' = r`, the second
the pairs with `r' ≠ r`. With `L = 2 log₂ s + 2` (so `s² ≤ 2^L`, the book's `⌈2 log s⌉`) and
`β = 1 - 2^{-s-1}`:

* `i = 0`, pairs with `r' ≠ r`: at most `r₀ = (1 + 2·4^{-s})^n (1/β)^{2s+2}` (the book's `π_0`);
* `1 ≤ i ≤ s - L`, pairs with `r' ≠ r`: at most `4 e^{16} s^{-i}` (the book's `u^{-i}`);
* `i ≤ s - L`, pairs with `r' = r`: at most `8 e^{16} (4/s)^i / (n-s)` (the book's
  `(4/u)^i 2/(n-s)`);
* `i > s - L`: at most `Q (1 + 2^{2s+1}/(n-s)) b^{s-i}` with `Q = 2^{s²} (1/β)^n / C(n,s)`,
  `b = s n 4^{-s} 2^L` (the book's `Σ`, in the form `Q 2^{2s+1}/(n-s) = 1/Λ`, `Λ` the main factor
  of `E[Y]`).

`ratio_le` collects them under `s ≥ 5`, `s 2^{s+1} ≤ n < (s+1) 2^{s+2}`, `b < 1`.
-/

namespace Modal.S213

open Modal.Random Finset Real
open Modal.S207 (beta beta_pos beta_ge34 beta_le_one gam gam_le aa aa_nonneg aa_le aa_le'
  half_pow_ratio geom_le inv_beta_pow_le Qq bq LL LL_ge LL_le)

variable {n s : ℕ}

/-- The term `T_i`. -/
noncomputable def Tq (n s i : ℕ) : ℝ :=
  aa n s i * (bnd2 n s i (i + 1) / ((n - s : ℕ) * P1 n s ^ 2) + bnd2 n s i i / P1 n s ^ 2)

lemma ratio_eq (hsn : s < n) : ratio n s = ∑ i ∈ range (s + 1), Tq n s i := by
  have hch : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn.le
  have hns : (0 : ℝ) < (n - s : ℕ) := by exact_mod_cast (by omega : 0 < n - s)
  have hP := P1_pos n s
  unfold ratio Tq aa fpair
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- The `γ`-branch, for `|S ∩ S'| = j`. -/
lemma bnd2_gam (hs : 1 ≤ s) (h2 : 2 * (s + 1) ≤ n) {i j : ℕ} (hj : j ≤ s + 1) :
    bnd2 n s i j / P1 n s ^ 2 ≤
      2 ^ (j ^ 2) * ((1 + 2 * (1 / 2) ^ (2 * s - i)) ^ n * (1 / beta s) ^ (2 * (s + 1))) := by
  have hb : 0 < beta s := beta_pos s
  have hb1 := beta_le_one s
  unfold bnd2 P1
  set K := s + 1 with hK
  have hn1 : n - s - 1 = n - K := by omega
  rw [hn1]
  have hrat := half_pow_ratio (k := K) (i := j) hj
  set N' := n - (2 * K - j) with hN'
  set x : ℝ := 2 * (1 / 2) ^ (2 * s - i)
  have hx : 0 ≤ x := by positivity
  have hg0 := gam_nonneg s i
  have hpow : gam s i ^ N' ≤ (beta s ^ 2) ^ N' * (1 + x) ^ N' := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hg0 (gam_le hs) N'
  have hb2 : (beta s ^ (n - K)) ^ 2 = (beta s ^ 2) ^ N' * beta s ^ (2 * (K - j)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  have hxn : (1 + x) ^ N' ≤ (1 + x) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  have hbk : (1 / beta s) ^ (2 * (K - j)) ≤ (1 / beta s) ^ (2 * K) :=
    pow_le_pow_right₀ (by rw [le_div_iff₀ hb]; linarith) (by omega)
  have e : (1 / 2 : ℝ) ^ (2 * K ^ 2 - j ^ 2) * min (gam s i ^ N') (beta s ^ N') /
      ((1 / 2) ^ (K ^ 2) * beta s ^ (n - K)) ^ 2 =
      ((1 / 2 : ℝ) ^ (2 * K ^ 2 - j ^ 2) / ((1 / 2) ^ (K ^ 2)) ^ 2) *
        (min (gam s i ^ N') (beta s ^ N') / (beta s ^ (n - K)) ^ 2) := by
    rw [mul_pow]; field_simp
  rw [e, hrat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc min (gam s i ^ N') (beta s ^ N') / (beta s ^ (n - K)) ^ 2
      ≤ gam s i ^ N' / (beta s ^ (n - K)) ^ 2 := by
        gcongr; exact min_le_left _ _
    _ ≤ (beta s ^ 2) ^ N' * (1 + x) ^ N' / ((beta s ^ 2) ^ N' * beta s ^ (2 * (K - j))) := by
        rw [hb2]; gcongr
    _ = (1 + x) ^ N' * (1 / beta s) ^ (2 * (K - j)) := by
        field_simp
        rw [← mul_pow, mul_one_div_cancel hb.ne', one_pow]
    _ ≤ (1 + x) ^ n * (1 / beta s) ^ (2 * K) := by gcongr

/-- The `β`-branch. -/
lemma bnd2_beta (h2 : 2 * (s + 1) ≤ n) {i j : ℕ} (hj : j ≤ s + 1) :
    bnd2 n s i j / P1 n s ^ 2 ≤ 2 ^ (j ^ 2) * (1 / beta s) ^ n := by
  have hb : 0 < beta s := beta_pos s
  have hb1 := beta_le_one s
  unfold bnd2 P1
  set K := s + 1 with hK
  have hn1 : n - s - 1 = n - K := by omega
  rw [hn1]
  have hrat := half_pow_ratio (k := K) (i := j) hj
  set N' := n - (2 * K - j) with hN'
  have hb2 : (beta s ^ (n - K)) ^ 2 = beta s ^ N' * beta s ^ (n - j) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hbk : (1 / beta s) ^ (n - j) ≤ (1 / beta s) ^ n :=
    pow_le_pow_right₀ (by rw [le_div_iff₀ hb]; linarith) (by omega)
  have e : (1 / 2 : ℝ) ^ (2 * K ^ 2 - j ^ 2) * min (gam s i ^ N') (beta s ^ N') /
      ((1 / 2) ^ (K ^ 2) * beta s ^ (n - K)) ^ 2 =
      ((1 / 2 : ℝ) ^ (2 * K ^ 2 - j ^ 2) / ((1 / 2) ^ (K ^ 2)) ^ 2) *
        (min (gam s i ^ N') (beta s ^ N') / (beta s ^ (n - K)) ^ 2) := by
    rw [mul_pow]; field_simp
  rw [e, hrat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc min (gam s i ^ N') (beta s ^ N') / (beta s ^ (n - K)) ^ 2
      ≤ beta s ^ N' / (beta s ^ (n - K)) ^ 2 := by
        gcongr; exact min_le_right _ _
    _ = (1 / beta s) ^ (n - j) := by
        rw [hb2]; field_simp
        rw [← mul_pow, mul_one_div_cancel hb.ne', one_pow]
    _ ≤ (1 / beta s) ^ n := hbk

/-- `(1/β)^{2s+2} ≤ 4`. -/
lemma inv_beta_pow_le4 (hs : 1 ≤ s) : (1 / beta s) ^ (2 * (s + 1)) ≤ 4 := by
  have hb := beta_pos s
  have h1 := inv_beta_pow_le hs
  have h34 := beta_ge34 hs
  have h2 : (1 / beta s) ^ 2 ≤ 2 := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]; nlinarith
  rw [show 2 * (s + 1) = 2 * s + 2 by ring, pow_add]
  have : (0 : ℝ) ≤ (1 / beta s) ^ (2 * s) := by positivity
  nlinarith

/-- `a_i 2^{i²} ≤ s^{-i}` for `i ≤ s - L`. -/
lemma aa_mid (hs : 1 ≤ s) (hlow : s * 2 ^ (s + 1) ≤ n) {L : ℕ} (hL : s ^ 2 ≤ 2 ^ L)
    (hLs : L ≤ s) {i : ℕ} (hi : i ≤ s - L) : aa n s i * 2 ^ (i ^ 2) ≤ (1 / s : ℝ) ^ i := by
  have h2k : 2 * s ≤ n := by
    have : 2 ≤ 2 ^ (s + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hkn : s < n := by omega
  have hik : i ≤ s := le_trans hi (Nat.sub_le s L)
  have hk0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hnk : (0 : ℝ) < (n - s : ℕ) := by exact_mod_cast (by omega : 0 < n - s)
  have h2i : (2 : ℝ) ^ i * s ^ 2 ≤ 2 ^ s := by
    have : 2 ^ i * s ^ 2 ≤ 2 ^ s := by
      calc 2 ^ i * s ^ 2 ≤ 2 ^ i * 2 ^ L := Nat.mul_le_mul_left _ hL
        _ = 2 ^ (i + L) := (pow_add 2 i L).symm
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hnk2 : (s : ℝ) * 2 ^ s ≤ (n - s : ℕ) := by
    have : s * 2 ^ s ≤ n - s := by
      have : s ≤ s * 2 ^ s := Nat.le_mul_of_pos_right s (by positivity)
      have : s * 2 ^ (s + 1) = 2 * (s * 2 ^ s) := by ring
      omega
    exact_mod_cast this
  have h1 := aa_le hkn i hik
  have hc : (s.choose i : ℝ) ≤ (s : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow s i
  have hbase : (s : ℝ) * ((s : ℝ) / (n - s : ℕ)) * 2 ^ i ≤ 1 / s := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hnk hk0]
    nlinarith
  calc aa n s i * 2 ^ (i ^ 2) ≤ (s : ℝ) ^ i * ((s : ℝ) / (n - s : ℕ)) ^ i * (2 ^ i) ^ i := by
        rw [← pow_mul, ← sq]
        gcongr
        exact h1.trans (by gcongr)
    _ = ((s : ℝ) * ((s : ℝ) / (n - s : ℕ)) * 2 ^ i) ^ i := by rw [mul_pow, mul_pow]
    _ ≤ (1 / s : ℝ) ^ i := by gcongr

/-- `(1 + 2·2^{-(2s-i)})^n ≤ e^{16}` for `i ≤ s - L`. -/
lemma pow_mid (hs : 1 ≤ s) (hup : n < (s + 1) * 2 ^ (s + 2)) {L : ℕ} (hL : s ^ 2 ≤ 2 ^ L)
    (hLs : L ≤ s) {i : ℕ} (hi : i ≤ s - L) : (1 + 2 * (1 / 2 : ℝ) ^ (2 * s - i)) ^ n ≤ exp 16 := by
  refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
  have hup' : (n : ℝ) < (s + 1) * 2 ^ (s + 2) := by exact_mod_cast hup
  have hpow : (2 : ℝ) ^ (2 * s - i) ≥ 2 ^ (s + L) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL' : ((s : ℝ)) ^ 2 ≤ 2 ^ L := by exact_mod_cast hL
  have e2 : (2 : ℝ) ^ (s + L) = 2 ^ s * 2 ^ L := pow_add _ _ _
  have e3 : (2 : ℝ) ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; norm_num; ring
  have hk1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hmain : (n : ℝ) * (1 / 2) ^ (2 * s - i) ≤ 8 := by
    have hq : (1 / 2 : ℝ) ^ (2 * s - i) = 1 / 2 ^ (2 * s - i) := by rw [one_div_pow]
    rw [hq, mul_one_div, div_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 8 * (2 ^ s * s ^ 2) := by
      have : (s + 1 : ℝ) * 4 ≤ 8 * s ^ 2 := by nlinarith
      rw [e3] at hup'
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) s]
    calc (n : ℝ) ≤ 8 * (2 ^ s * s ^ 2) := this
      _ ≤ 8 * (2 ^ s * 2 ^ L) := by gcongr
      _ = 8 * 2 ^ (s + L) := by rw [e2]
      _ ≤ 8 * 2 ^ (2 * s - i) := by gcongr
  nlinarith

/-- The top range: `a_i 2^{i²} (1/β)^n ≤ Q b^{s-i}`. -/
lemma core_top (hsn : s < n) {L : ℕ} {i : ℕ} (hi : s - L < i) (hik : i ≤ s) :
    aa n s i * 2 ^ (i ^ 2) * (1 / beta s) ^ n ≤ Qq n s * bq n s L ^ (s - i) := by
  have ha := aa_le' hsn i hik
  have hch : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn.le
  have hb := beta_pos s
  set l := s - i with hl
  have hil : i + l = s := by omega
  have hexp : (2 : ℝ) ^ (i ^ 2) * 4 ^ (s * l) = 2 ^ (s ^ 2) * 2 ^ (l ^ 2) := by
    have : i ^ 2 + 2 * (s * l) = s ^ 2 + l ^ 2 := by
      rw [← hil]; ring
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, this]
  have h2l : (2 : ℝ) ^ l ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2i : (2 : ℝ) ^ (i ^ 2) = 2 ^ (s ^ 2) * ((1 / 4) ^ s * 2 ^ l) ^ l := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    rw [eq_comm, ← sub_eq_zero]
    have : (1 / 4 : ℝ) ^ (s * l) * 4 ^ (s * l) = 1 := by rw [← mul_pow]; norm_num
    have e : (2 : ℝ) ^ (s ^ 2) * (1 / 4) ^ (s * l) * 2 ^ (l * l) - 2 ^ (i ^ 2) =
        ((2 : ℝ) ^ (s ^ 2) * 2 ^ (l ^ 2) - 2 ^ (i ^ 2) * 4 ^ (s * l)) * (1 / 4) ^ (s * l) := by
      rw [sq l]; linear_combination (2 : ℝ) ^ (i ^ 2) * this
    rw [e, hexp, sub_self, zero_mul]
  calc aa n s i * 2 ^ (i ^ 2) * (1 / beta s) ^ n
      ≤ ((s : ℝ) * n) ^ l / n.choose s * 2 ^ (i ^ 2) * (1 / beta s) ^ n := by
        gcongr
    _ = Qq n s * ((s : ℝ) * n * ((1 / 4) ^ s * 2 ^ l)) ^ l := by
        rw [h2i, Qq, mul_pow (s * (n : ℝ))]
        field_simp
    _ ≤ Qq n s * bq n s L ^ l := by
        have hQ : 0 ≤ Qq n s := by unfold Qq; positivity
        gcongr
        unfold bq
        rw [show (s : ℝ) * n * (1 / 4) ^ s * 2 ^ L = (s : ℝ) * n * ((1 / 4) ^ s * 2 ^ L) by ring]
        gcongr

/-- `r₀ = (1 + 2·4^{-s})^n (1/β)^{2s+2}`. -/
noncomputable def r0 (n s : ℕ) : ℝ := (1 + 2 * (1 / 4) ^ s) ^ n * (1 / beta s) ^ (2 * (s + 1))

/-- The four-part bound for one term. -/
noncomputable def Fq (n s L i : ℕ) : ℝ :=
  (if i = 0 then r0 n s else 0) + 4 * exp 16 * (if 1 ≤ i then (1 / s : ℝ) ^ i else 0) +
    8 * exp 16 * (4 / s : ℝ) ^ i / (n - s : ℕ) +
    Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) * bq n s L ^ (s - i)

lemma Tq_le (hs : 1 ≤ s) (hlow : s * 2 ^ (s + 1) ≤ n) (hup : n < (s + 1) * 2 ^ (s + 2))
    {L : ℕ} (hL : s ^ 2 ≤ 2 ^ L) (hLs : L ≤ s) {i : ℕ} (hik : i ≤ s) : Tq n s i ≤ Fq n s L i := by
  have h2s : 2 * (s + 1) ≤ n := by
    have : 4 ≤ 2 ^ (s + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hsn : s < n := by omega
  have hns : (0 : ℝ) < (n - s : ℕ) := by exact_mod_cast (by omega : 0 < n - s)
  have hk0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hb := beta_pos s
  have ha0 := aa_nonneg n s i
  have hQ : 0 ≤ Qq n s := by unfold Qq; positivity
  have hbq : 0 ≤ bq n s L := by unfold bq; positivity
  have hr0 : 0 ≤ r0 n s := by unfold r0; positivity
  have he : 0 ≤ exp 16 := (exp_pos 16).le
  set A := bnd2 n s i i / P1 n s ^ 2
  set B := bnd2 n s i (i + 1) / ((n - s : ℕ) * P1 n s ^ 2)
  have hB' : B = bnd2 n s i (i + 1) / P1 n s ^ 2 / (n - s : ℕ) := by
    simp only [B]; rw [div_div, mul_comm]
  have hTq : Tq n s i = aa n s i * B + aa n s i * A := by unfold Tq; ring
  have t3 : 0 ≤ 8 * exp 16 * (4 / s : ℝ) ^ i / (n - s : ℕ) := by positivity
  have t4 : 0 ≤ Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) * bq n s L ^ (s - i) := by
    positivity
  have t1 : 0 ≤ (if i = 0 then r0 n s else 0) := by split_ifs <;> simp [hr0]
  have t2 : 0 ≤ 4 * exp 16 * (if 1 ≤ i then (1 / s : ℝ) ^ i else 0) := by
    split_ifs <;> positivity
  rw [hTq]
  by_cases hmid : i ≤ s - L
  · -- the γ-branch for both parts
    have hpm := pow_mid hs hup hL hLs hmid
    have hib := inv_beta_pow_le4 hs
    have ham := aa_mid hs hlow hL hLs hmid
    have hgB := bnd2_gam (i := i) hs h2s (j := i + 1) (by omega)
    have hgA := bnd2_gam (i := i) hs h2s (j := i) (by omega)
    set X := (1 + 2 * (1 / 2 : ℝ) ^ (2 * s - i)) ^ n * (1 / beta s) ^ (2 * (s + 1))
    have hX : X ≤ exp 16 * 4 := by
      have : 0 ≤ (1 / beta s) ^ (2 * (s + 1)) := by positivity
      exact mul_le_mul hpm hib this he
    have hX0 : 0 ≤ X := by positivity
    -- the pairs with `r' = r`
    have hBb : aa n s i * B ≤ 8 * exp 16 * (4 / s : ℝ) ^ i / (n - s : ℕ) := by
      rw [hB']
      have e1 : (2 : ℝ) ^ ((i + 1) ^ 2) = 2 ^ (i ^ 2) * (2 * 4 ^ i) := by
        have h4 : (2 : ℝ) ^ (2 * i) = 4 ^ i := by rw [pow_mul]; norm_num
        rw [show (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 by ring, pow_succ, pow_add, h4]; ring
      have hB1 : bnd2 n s i (i + 1) / P1 n s ^ 2 ≤ 2 ^ (i ^ 2) * (2 * 4 ^ i) * X := by
        rw [← e1]; exact hgB
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hns]
      calc aa n s i * (bnd2 n s i (i + 1) / P1 n s ^ 2)
          ≤ aa n s i * (2 ^ (i ^ 2) * (2 * 4 ^ i) * X) := by gcongr
        _ = (aa n s i * 2 ^ (i ^ 2)) * (2 * 4 ^ i * X) := by ring
        _ ≤ (1 / s : ℝ) ^ i * (2 * 4 ^ i * (exp 16 * 4)) := by gcongr
        _ = 8 * exp 16 * (4 / s : ℝ) ^ i := by
            rw [show (4 / s : ℝ) = 4 * (1 / s) by ring, mul_pow]; ring
    by_cases h0 : i = 0
    · subst h0
      have hq : (1 / 2 : ℝ) ^ (2 * s - 0) = (1 / 4) ^ s := by
        rw [Nat.sub_zero, pow_mul]; norm_num
      have hXr : X = r0 n s := by simp only [X, r0, hq]
      have ha1 : aa n s 0 ≤ 1 := by
        have hch : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn.le
        unfold aa
        rw [div_le_one hch, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        exact_mod_cast Nat.choose_le_choose s (Nat.sub_le n s)
      have hA0 : 0 ≤ A := div_nonneg (bnd2_nonneg _ _ _ _) (by positivity)
      have hA1 : A ≤ r0 n s := by
        have h := hgA; rw [hXr] at h; simpa using h
      have hA : aa n s 0 * A ≤ r0 n s := by nlinarith
      have hn1 : ¬ (1 ≤ 0) := by omega
      simp only [Fq, ↓reduceIte, hn1, mul_zero, add_zero]
      linarith
    · have hA : aa n s i * A ≤ 4 * exp 16 * (1 / s : ℝ) ^ i := by
        calc aa n s i * A ≤ aa n s i * (2 ^ (i ^ 2) * X) := by gcongr
          _ = (aa n s i * 2 ^ (i ^ 2)) * X := by ring
          _ ≤ (1 / s : ℝ) ^ i * (exp 16 * 4) := by gcongr
          _ = _ := by ring
      simp only [Fq, h0, ↓reduceIte, show 1 ≤ i by omega]
      linarith
  · -- the β-branch for both parts
    have hct := core_top hsn (L := L) (i := i) (by omega) hik
    have hbA := bnd2_beta (i := i) h2s (j := i) (by omega)
    have hbB := bnd2_beta (i := i) h2s (j := i + 1) (by omega)
    set Z := aa n s i * 2 ^ (i ^ 2) * (1 / beta s) ^ n
    have hA : aa n s i * A ≤ Qq n s * bq n s L ^ (s - i) := by
      calc aa n s i * A ≤ aa n s i * (2 ^ (i ^ 2) * (1 / beta s) ^ n) := by gcongr
        _ = Z := by ring
        _ ≤ _ := hct
    have hBb : aa n s i * B ≤ 2 ^ (2 * s + 1) / (n - s : ℕ) * (Qq n s * bq n s L ^ (s - i)) := by
      rw [hB']
      have e1 : (2 : ℝ) ^ ((i + 1) ^ 2) = 2 ^ (i ^ 2) * 2 ^ (2 * i + 1) := by
        rw [show (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) by ring, pow_add]
      have h2 : (2 : ℝ) ^ (2 * i + 1) ≤ 2 ^ (2 * s + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hZ0 : 0 ≤ Z := by positivity
      calc aa n s i * (bnd2 n s i (i + 1) / P1 n s ^ 2 / (n - s : ℕ))
          = aa n s i * (bnd2 n s i (i + 1) / P1 n s ^ 2) / (n - s : ℕ) := by ring
        _ ≤ aa n s i * (2 ^ ((i + 1) ^ 2) * (1 / beta s) ^ n) / (n - s : ℕ) := by gcongr
        _ = 2 ^ (2 * i + 1) * Z / (n - s : ℕ) := by rw [e1]; ring
        _ ≤ 2 ^ (2 * s + 1) * (Qq n s * bq n s L ^ (s - i)) / (n - s : ℕ) := by gcongr
        _ = _ := by ring
    have hF : Fq n s L i ≥ Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) * bq n s L ^ (s - i) := by
      unfold Fq; linarith
    nlinarith [hA, hBb, hF]

/-- **The ratio, termwise collected.** -/
theorem ratio_le (hs : 5 ≤ s) (hlow : s * 2 ^ (s + 1) ≤ n) (hup : n < (s + 1) * 2 ^ (s + 2))
    {L : ℕ} (hL : s ^ 2 ≤ 2 ^ L) (hLs : L ≤ s) (hb : bq n s L < 1) :
    ratio n s ≤ r0 n s + 4 * exp 16 * ((1 / s : ℝ) / (1 - 1 / s)) +
      8 * exp 16 * (1 / (1 - 4 / s)) / (n - s : ℕ) +
      Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) * (1 / (1 - bq n s L)) := by
  have hs1 : 1 ≤ s := by omega
  have h2s : 2 * s ≤ n := by
    have : 2 ≤ 2 ^ (s + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hsn : s < n := by omega
  have hk0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hns : (0 : ℝ) < (n - s : ℕ) := by exact_mod_cast (by omega : 0 < n - s)
  have hs5 : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hx1 : (1 / s : ℝ) < 1 := by rw [div_lt_one hk0]; linarith
  have hx0 : (0 : ℝ) ≤ 1 / s := by positivity
  have hy1 : (4 / s : ℝ) < 1 := by rw [div_lt_one hk0]; linarith
  have hy0 : (0 : ℝ) ≤ 4 / s := by positivity
  have hQ : 0 ≤ Qq n s := by unfold Qq; have := beta_pos s; positivity
  have hb0 : 0 ≤ bq n s L := by unfold bq; positivity
  rw [ratio_eq hsn]
  refine (Finset.sum_le_sum fun i hi => Tq_le hs1 hlow hup hL hLs
    (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans ?_
  simp only [Fq, Finset.sum_add_distrib]
  have s1 : ∑ i ∈ range (s + 1), (if i = 0 then r0 n s else 0) = r0 n s := by
    rw [Finset.sum_ite_eq' (range (s + 1)) 0]; simp
  have s2 : ∑ i ∈ range (s + 1), 4 * exp 16 * (if 1 ≤ i then (1 / s : ℝ) ^ i else 0) ≤
      4 * exp 16 * ((1 / s : ℝ) / (1 - 1 / s)) := by
    rw [← Finset.mul_sum]
    gcongr
    have e : ∑ i ∈ range (s + 1), (if 1 ≤ i then (1 / s : ℝ) ^ i else 0) =
        ∑ i ∈ range (s + 1), (1 / s : ℝ) ^ i - 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
    rw [e]
    have := geom_le hx0 hx1 (s + 1)
    have e2 : (1 / s : ℝ) / (1 - 1 / s) = 1 / (1 - 1 / s) - 1 := by
      have hne : (1 : ℝ) - 1 / s ≠ 0 := by linarith
      rw [eq_sub_iff_add_eq, div_add_one hne]; congr 1; ring
    rw [e2]; linarith
  have s3 : ∑ i ∈ range (s + 1), 8 * exp 16 * (4 / s : ℝ) ^ i / (n - s : ℕ) ≤
      8 * exp 16 * (1 / (1 - 4 / s)) / (n - s : ℕ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    gcongr
    exact geom_le hy0 hy1 (s + 1)
  have s4 : ∑ i ∈ range (s + 1), Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) *
      bq n s L ^ (s - i) ≤ Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) *
        (1 / (1 - bq n s L)) := by
    rw [← Finset.mul_sum]
    gcongr
    have e : ∑ i ∈ range (s + 1), bq n s L ^ (s - i) =
        ∑ i ∈ range (s + 1), (fun j => bq n s L ^ j) (s + 1 - 1 - i) :=
      Finset.sum_congr rfl fun i _ => by simp only [Nat.add_sub_cancel]
    rw [e, Finset.sum_range_reflect (fun j => bq n s L ^ j) (s + 1)]
    exact geom_le hb0 hb (s + 1)
  rw [s1]
  linarith

end Modal.S213
