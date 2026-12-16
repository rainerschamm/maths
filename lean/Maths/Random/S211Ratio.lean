import Maths.Random.S211Moment

/-!
# S211: the ratio `E[Z²]/E[Z]²`, termwise (no limits yet)

With `q = |Q|`, `a = |Qᶜ|`, `a_i = C(k,i) C(a-k,k-i)/C(a,k)` (`aa a k i` of S207),
`G_e(i) = γ_e^{n-(2k-i+4)}/β^{2(n-k-1)}` (`Gq`):

  `ratio2 = ∑_i a_i 2^{i²} Φ(i)`,
  `Φ(i) = 2·4^i G₁/(q(q-1)) + (G₁ + 4^i G₀)/q + (q-1) G₀/q`  (`ratio2_eq`, from `Bd_eq`).

The book's ranges:

* small `i` (`i ≤ k - L`): `G_e ≤ (1 + 2·2^{-(2k-i)})^n (1/β)^{2k+6}` (`Gq_small`, from S207's
  `γ_i ≤ β²(1 + 2·2^{-(2k-i)})`);
* large `i`: `G₁ ≤ (1/β)^{n+2}` (`γ₁ ≤ β`, the book's Case I) and
  `G₀ ≤ (1 - ¾ 2^{-k})^{n-2k-4} (1/β)^{2n}` (the book's Case II).

`ratio2_le` collects them for `q = 2^k`:

  `ratio2 ≤ Γ₀ (1 + 2/q + 2/(q(q-1))) + 36 e^{18} (4/k)/(1 - 4/k) + (5ρ₁ + 2^{k+1} ρ₀) Q_a/(1-b)`,

`Γ₀ = (1 + 2·4^{-k})^n (1/β)^{2k+6}`, `ρ₁ = (1/β)^{n+2}`, `ρ₀ = (1 - ¾2^{-k})^{n-2k-4}(1/β)^{2n}`,
`Q_a = 2^{k²}/C(a,k)`, `b = k a 4^{-k} 2^L`.
-/

namespace Modal.S211

open Modal.Random Modal.S207 Finset Real

variable {n k : ℕ}

/-- `G_e(i)`. -/
noncomputable def Gq (n k i : ℕ) (e : Bool) : ℝ :=
  gm k i e ^ (n - (2 * k - i + 4)) / beta k ^ (2 * (n - k - 1))

/-- The coefficient of `B_{ef}`. -/
noncomputable def cc (i : ℕ) (e f : Bool) : ℝ := if f then (if e then 2 * 4 ^ i else 4 ^ i) else 1

lemma Gq_nonneg (n k i : ℕ) (e : Bool) : 0 ≤ Gq n k i e := by
  unfold Gq; have := gm_nonneg k i e; have := beta_pos k; positivity

lemma half_sub {A B : ℕ} (h : B ≤ A) :
    (1 / 2 : ℝ) ^ (A - B) = (1 / 2) ^ A * 2 ^ B := by
  have e : (1 / 2 : ℝ) ^ A = (1 / 2) ^ (A - B) * (1 / 2) ^ B := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [e, mul_assoc, ← mul_pow]; norm_num

/-- `B_{ef} = P² 2^{i²} c_{ef} G_e`. -/
lemma Bd_eq {i : ℕ} (hi : i ≤ k) (e f : Bool) :
    Bd n k i e f = P1 n k ^ 2 * (2 ^ (i ^ 2) * cc i e f * Gq n k i e) := by
  have hb := (beta_pos k).ne'
  have h1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) = (1 / 2) ^ (2 * k ^ 2) * 2 ^ (i ^ 2) :=
    half_sub (by nlinarith)
  have h2 : (1 / 2 : ℝ) ^ (2 * (2 * k - i)) = (1 / 2) ^ (4 * k) * 4 ^ i := by
    rw [show 2 * (2 * k - i) = 4 * k - 2 * i by omega, half_sub (by omega)]
    congr 1; rw [pow_mul]; norm_num
  have hP : P1 n k ^ 2 = (1 / 2) ^ (2 * k ^ 2) * (1 / 2) ^ (4 * k) * (1 / 4) *
      beta k ^ (2 * (n - k - 1)) := by
    rw [P1, mul_pow, ← pow_mul, ← pow_mul, show (k ^ 2 + 2 * k + 1) * 2 = 2 * k ^ 2 + 4 * k + 2
      by ring, pow_add, pow_add, mul_comm (n - k - 1) 2]
    norm_num
  rw [Bd, Gq, h1, hP]
  cases e <;> cases f <;> simp only [cc, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte, h2] <;> field_simp <;> ring

/-- `ratio2 = ∑_i a_i 2^{i²} Φ(i)`. -/
noncomputable def Phi (n k q i : ℕ) : ℝ :=
  2 * 4 ^ i * Gq n k i true / ((q : ℝ) * (q - 1)) +
    (Gq n k i true + 4 ^ i * Gq n k i false) / q + ((q : ℝ) - 1) * Gq n k i false / q

lemma ratio2_eq {q a : ℕ} (hq : 2 ≤ q) (hka : k ≤ a) :
    ratio2 n k q a = ∑ i ∈ range (k + 1), aa a k i * 2 ^ (i ^ 2) * Phi n k q i := by
  have hch : (0 : ℝ) < a.choose k := by exact_mod_cast Nat.choose_pos hka
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hP := P1_pos n k
  unfold ratio2
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [Hh, Bd_eq hik, Bd_eq hik, Bd_eq hik, Bd_eq hik, aa, Phi]
  simp only [cc, ↓reduceIte, Bool.false_eq_true]
  field_simp

/-! ## The bounds for `G` -/

lemma pow_two_mul (x : ℝ) (m : ℕ) : x ^ (2 * m) = (x ^ 2) ^ m := by rw [pow_mul]

/-- Small `i`. -/
lemma Gq_small (hk : 1 ≤ k) (hn : 2 * k + 4 ≤ n) {i : ℕ} (hi : i ≤ k) (e : Bool) :
    Gq n k i e ≤ (1 + 2 * (1 / 2) ^ (2 * k - i)) ^ n * (1 / beta k) ^ (2 * k + 6) := by
  have hb := beta_pos k
  have hb1 := beta_le_one k
  set x : ℝ := 2 * (1 / 2) ^ (2 * k - i)
  have hx : 0 ≤ x := by positivity
  have hgm : gm k i e ≤ gam k i := by
    unfold gm gam
    have : (1 / 2 : ℝ) ^ (if e then 1 else 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i) := by positivity
    nlinarith
  set N := n - (2 * k - i + 4)
  have hN : 2 * (n - k - 1) = 2 * N + 2 * (k - i + 3) := by omega
  have hpow : gm k i e ^ N ≤ (beta k ^ 2) ^ N * (1 + x) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (gm_nonneg k i e) (hgm.trans (gam_le hk)) N
  have hxn : (1 + x) ^ N ≤ (1 + x) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  have hbk : (1 / beta k) ^ (2 * (k - i + 3)) ≤ (1 / beta k) ^ (2 * k + 6) :=
    pow_le_pow_right₀ (by rw [le_div_iff₀ hb]; linarith) (by omega)
  unfold Gq
  rw [hN, pow_add, pow_two_mul (beta k) N]
  calc gm k i e ^ N / ((beta k ^ 2) ^ N * beta k ^ (2 * (k - i + 3)))
      ≤ (beta k ^ 2) ^ N * (1 + x) ^ N / ((beta k ^ 2) ^ N * beta k ^ (2 * (k - i + 3))) := by
        gcongr
    _ = (1 + x) ^ N * (1 / beta k) ^ (2 * (k - i + 3)) := by
        field_simp
        rw [← mul_pow, mul_one_div_cancel hb.ne', one_pow]
    _ ≤ (1 + x) ^ n * (1 / beta k) ^ (2 * k + 6) := by gcongr

/-- `G₁ ≤ (1/β)^{n+2}`. -/
lemma Gq_one (hn : 2 * k + 4 ≤ n) {i : ℕ} (hi : i ≤ k) :
    Gq n k i true ≤ (1 / beta k) ^ (n + 2) := by
  have hb := beta_pos k
  have hb1 := beta_le_one k
  have hgm : gm k i true ≤ beta k := by
    unfold gm beta
    have h1 : (1 / 2 : ℝ) ^ (2 * k - i) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simp only [↓reduceIte, pow_one, pow_succ]
    nlinarith
  set N := n - (2 * k - i + 4)
  have hN : 2 * (n - k - 1) = N + (n - i + 2) := by omega
  unfold Gq
  rw [hN, pow_add]
  calc gm k i true ^ N / (beta k ^ N * beta k ^ (n - i + 2))
      ≤ beta k ^ N / (beta k ^ N * beta k ^ (n - i + 2)) := by
        gcongr; exact gm_nonneg k i true
    _ = (1 / beta k) ^ (n - i + 2) := by
        field_simp
        rw [← mul_pow, mul_one_div_cancel hb.ne', one_pow]
    _ ≤ (1 / beta k) ^ (n + 2) :=
        pow_le_pow_right₀ (by rw [le_div_iff₀ hb]; linarith) (by omega)

/-- `G₀ ≤ (1 - ¾2^{-k})^{n-2k-4} (1/β)^{2n}`. -/
lemma Gq_zero (hn : 2 * k + 4 ≤ n) {i : ℕ} (hi : i ≤ k) :
    Gq n k i false ≤ (1 - 3 / 4 * (1 / 2) ^ k) ^ (n - 2 * k - 4) * (1 / beta k) ^ (2 * n) := by
  have hb := beta_pos k
  have hb1 := beta_le_one k
  have ht : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hgm : gm k i false ≤ 1 - 3 / 4 * (1 / 2) ^ k := by
    unfold gm
    have h1 : (1 / 2 : ℝ) ^ (2 * k - i) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte]
    nlinarith
  have hd0 : 0 ≤ 1 - 3 / 4 * (1 / 2 : ℝ) ^ k := by linarith
  set N := n - (2 * k - i + 4)
  unfold Gq
  have h1 : gm k i false ^ N ≤ (1 - 3 / 4 * (1 / 2) ^ k) ^ (n - 2 * k - 4) :=
    (pow_le_pow_left₀ (gm_nonneg k i false) hgm N).trans
      (pow_le_pow_of_le_one hd0 (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])
        (by omega))
  have h2 : 1 / beta k ^ (2 * (n - k - 1)) ≤ (1 / beta k) ^ (2 * n) := by
    rw [← one_div_pow]
    exact pow_le_pow_right₀ (by rw [le_div_iff₀ hb]; linarith) (by omega)
  rw [div_eq_mul_one_div]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-! ## The combinatorial factors -/

/-- `a_i 2^{i²} ≤ (1/k)^i` for `1 ≤ i ≤ k - L`. -/
lemma aa_mid {a : ℕ} (hk : 1 ≤ k) (hka : (k : ℝ) * 2 ^ k ≤ (a - k : ℕ)) (hkl : k < a)
    {L : ℕ} (hL : k ^ 2 ≤ 2 ^ L) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k - L) :
    aa a k i * 2 ^ (i ^ 2) ≤ (1 / k : ℝ) ^ i := by
  have hik : i ≤ k := le_trans hi (Nat.sub_le k L)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (a - k : ℕ) := by
    have : (0 : ℝ) < k * 2 ^ k := by positivity
    linarith
  have h2i : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k := by
    have : 2 ^ i * k ^ 2 ≤ 2 ^ k := by
      calc 2 ^ i * k ^ 2 ≤ 2 ^ i * 2 ^ L := Nat.mul_le_mul_left _ hL
        _ = 2 ^ (i + L) := (pow_add 2 i L).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have h1 := aa_le hkl i hik
  have hc : (k.choose i : ℝ) ≤ (k : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow k i
  have hbase : (k : ℝ) * ((k : ℝ) / (a - k : ℕ)) * 2 ^ i ≤ 1 / k := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hnk hk0]
    nlinarith
  calc aa a k i * 2 ^ (i ^ 2) ≤ (k : ℝ) ^ i * ((k : ℝ) / (a - k : ℕ)) ^ i * (2 ^ i) ^ i := by
        rw [← pow_mul, ← sq]
        gcongr
        exact h1.trans (by gcongr)
    _ = ((k : ℝ) * ((k : ℝ) / (a - k : ℕ)) * 2 ^ i) ^ i := by rw [mul_pow, mul_pow]
    _ ≤ (1 / k : ℝ) ^ i := by gcongr

/-- `Q_a = 2^{k²}/C(a,k)`. -/
noncomputable def Qa (a k : ℕ) : ℝ := 2 ^ (k ^ 2) / a.choose k

/-- `a_i 2^{i²} ≤ Q_a b^{k-i}` for `k - L < i ≤ k`. -/
lemma aa_top {a : ℕ} (hkl : k < a) {L : ℕ} {i : ℕ} (hi : k - L < i) (hik : i ≤ k) :
    aa a k i * 2 ^ (i ^ 2) ≤ Qa a k * bq a k L ^ (k - i) := by
  have ha := aa_le' hkl i hik
  have hch : (0 : ℝ) < a.choose k := by exact_mod_cast Nat.choose_pos hkl.le
  set l := k - i with hl
  have hil : i + l = k := by omega
  have hexp : (2 : ℝ) ^ (i ^ 2) * 4 ^ (k * l) = 2 ^ (k ^ 2) * 2 ^ (l ^ 2) := by
    have : i ^ 2 + 2 * (k * l) = k ^ 2 + l ^ 2 := by
      rw [← hil]; ring
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, this]
  have h2l : (2 : ℝ) ^ l ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2i : (2 : ℝ) ^ (i ^ 2) = 2 ^ (k ^ 2) * ((1 / 4) ^ k * 2 ^ l) ^ l := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    rw [eq_comm, ← sub_eq_zero]
    have : (1 / 4 : ℝ) ^ (k * l) * 4 ^ (k * l) = 1 := by rw [← mul_pow]; norm_num
    have e : (2 : ℝ) ^ (k ^ 2) * (1 / 4) ^ (k * l) * 2 ^ (l * l) - 2 ^ (i ^ 2) =
        ((2 : ℝ) ^ (k ^ 2) * 2 ^ (l ^ 2) - 2 ^ (i ^ 2) * 4 ^ (k * l)) * (1 / 4) ^ (k * l) := by
      rw [sq l]; linear_combination (2 : ℝ) ^ (i ^ 2) * this
    rw [e, hexp, sub_self, zero_mul]
  calc aa a k i * 2 ^ (i ^ 2) ≤ ((k : ℝ) * a) ^ l / a.choose k * 2 ^ (i ^ 2) := by gcongr
    _ = Qa a k * ((k : ℝ) * a * ((1 / 4) ^ k * 2 ^ l)) ^ l := by
        rw [h2i, Qa, mul_pow (k * (a : ℝ))]
        field_simp
    _ ≤ Qa a k * bq a k L ^ l := by
        have hQ : 0 ≤ Qa a k := by unfold Qa; positivity
        gcongr
        unfold bq
        rw [show (k : ℝ) * a * (1 / 4) ^ k * 2 ^ L = (k : ℝ) * a * ((1 / 4) ^ k * 2 ^ L) by ring]
        gcongr

/-! ## The ratio -/

/-- `Γ₀`, `ρ₁`, `ρ₀`. -/
noncomputable def Gam0 (n k : ℕ) : ℝ := (1 + 2 * (1 / 4) ^ k) ^ n * (1 / beta k) ^ (2 * k + 6)
noncomputable def rho1 (n k : ℕ) : ℝ := (1 / beta k) ^ (n + 2)
noncomputable def rho0 (n k : ℕ) : ℝ :=
  (1 - 3 / 4 * (1 / 2) ^ k) ^ (n - 2 * k - 4) * (1 / beta k) ^ (2 * n)

/-- `(1/β)^{2k+6} ≤ 12`. -/
lemma inv_beta_pow_le12 (hk : 1 ≤ k) : (1 / beta k) ^ (2 * k + 6) ≤ 12 := by
  have hb := beta_pos k
  have h1 := inv_beta_pow_le hk
  have h2' : 1 / beta k ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hb (by norm_num)]; linarith [beta_ge34 hk]
  have h2 : (1 / beta k) ^ 6 ≤ (4 / 3) ^ 6 := pow_le_pow_left₀ (by positivity) h2' 6
  rw [pow_add]
  calc (1 / beta k) ^ (2 * k) * (1 / beta k) ^ 6 ≤ 2 * (4 / 3) ^ 6 :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ ≤ 12 := by norm_num

lemma phi_alg {T F G1 G0 r1 r0 : ℝ} (hT : 2 ≤ T) (hF : 1 ≤ F) (hF4 : F ≤ T * T)
    (hG1 : 0 ≤ G1) (hG0 : 0 ≤ G0) (h1 : G1 ≤ r1) (h0 : G0 ≤ r0) :
    2 * F * G1 / (T * (T - 1)) + (G1 + F * G0) / T + (T - 1) * G0 / T ≤ 5 * r1 + T * 2 * r0 := by
  have hT1 : 0 < T - 1 := by linarith
  have hT0 : 0 < T := by linarith
  have hr1 : 0 ≤ r1 := hG1.trans h1
  have hr0 : 0 ≤ r0 := hG0.trans h0
  have c1 : 2 * F * G1 / (T * (T - 1)) ≤ 4 * r1 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * F * G1 ≤ 2 * (T * T) * r1 := by
      have := mul_le_mul hF4 h1 hG1 (by positivity); nlinarith
    nlinarith [mul_nonneg (mul_nonneg hr1 hT0.le) (sub_nonneg.2 hT)]
  have c2 : (G1 + F * G0) / T ≤ r1 + T * r0 := by
    rw [div_le_iff₀ hT0]
    have : F * G0 ≤ T * T * r0 := mul_le_mul hF4 h0 hG0 (by positivity)
    nlinarith
  have c3 : (T - 1) * G0 / T ≤ r0 := by
    rw [div_le_iff₀ hT0]
    have : (T - 1) * G0 ≤ (T - 1) * r0 := mul_le_mul_of_nonneg_left h0 hT1.le
    nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The ratio, termwise collected** (`q = 2^k`, `a = n - 2^k`). -/
theorem ratio2_le (hk : 5 ≤ k) (hn : 2 * k + 4 ≤ n) (hqn : 2 ^ k + k < n)
    (hka : (k : ℝ) * 2 ^ k ≤ (n - 2 ^ k - k : ℕ)) (hn18 : (n : ℝ) ≤ 9 * 2 ^ k * k ^ 2)
    {L : ℕ} (hL : k ^ 2 ≤ 2 ^ L) (hb : bq (n - 2 ^ k) k L < 1) :
    ratio2 n k (2 ^ k) (n - 2 ^ k) ≤
      Gam0 n k * (1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1))) +
        36 * exp 18 * ((4 / k : ℝ) / (1 - 4 / k)) +
        (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) *
          (Qa (n - 2 ^ k) k / (1 - bq (n - 2 ^ k) k L)) := by
  set a := n - 2 ^ k with ha
  set q : ℕ := 2 ^ k with hqdef
  have hk1 : 1 ≤ k := by omega
  have hkl : k < a := by omega
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqcast : ((q : ℕ) : ℝ) = (2 : ℝ) ^ k := by rw [hqdef]; push_cast; ring
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (4 / k : ℝ) < 1 := by rw [div_lt_one hk0]; linarith
  have hx0 : (0 : ℝ) ≤ 4 / k := by positivity
  have hb0 : 0 ≤ bq a k L := by unfold bq; positivity
  have hQa : 0 ≤ Qa a k := by unfold Qa; positivity
  have hr1 : 0 ≤ rho1 n k := by unfold rho1; have := beta_pos k; positivity
  have hr0 : 0 ≤ rho0 n k := by
    unfold rho0
    have := beta_pos k
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 - 3 / 4 * (1 / 2 : ℝ) ^ k := by linarith
    positivity
  have hG0 : 0 ≤ Gam0 n k := by unfold Gam0; have := beta_pos k; positivity
  rw [ratio2_eq hq2 hkl.le]
  -- the three ranges
  set F : ℕ → ℝ := fun i => (if i = 0 then Gam0 n k * (1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1)))
      else 0) + 36 * exp 18 * (if 1 ≤ i then (4 / k : ℝ) ^ i else 0) +
      (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) * (Qa a k * bq a k L ^ (k - i))
  have hPhi0 : ∀ i, 0 ≤ Phi n k q i := fun i => by
    unfold Phi
    have := Gq_nonneg n k i true; have := Gq_nonneg n k i false
    positivity
  have hterm : ∀ i ∈ range (k + 1), aa a k i * 2 ^ (i ^ 2) * Phi n k q i ≤ F i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hG1 := Gq_nonneg n k i true
    have hG0' := Gq_nonneg n k i false
    have hl0 : 0 ≤ (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) * (Qa a k * bq a k L ^ (k - i)) := by
      positivity
    have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    by_cases hsmall : i ≤ k - L
    · -- `Φ ≤ Γ_i (...)`
      set Γ := (1 + 2 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ n * (1 / beta k) ^ (2 * k + 6)
      have hs1 := Gq_small hk1 hn hik true (n := n)
      have hs0 := Gq_small hk1 hn hik false (n := n)
      have hΓ : 0 ≤ Γ := le_trans hG1 hs1
      have hPhi : Phi n k q i ≤ Γ * (2 * 4 ^ i / ((q : ℝ) * (q - 1)) + (1 + 4 ^ i) / q +
          ((q : ℝ) - 1) / q) := by
        unfold Phi
        have e : Γ * (2 * 4 ^ i / ((q : ℝ) * (q - 1)) + (1 + 4 ^ i) / q + ((q : ℝ) - 1) / q) =
            2 * 4 ^ i * Γ / ((q : ℝ) * (q - 1)) + (Γ + 4 ^ i * Γ) / q + ((q : ℝ) - 1) * Γ / q := by
          field_simp
        rw [e]
        gcongr
      by_cases h0 : i = 0
      · subst h0
        have ha0 : aa a k 0 ≤ 1 := by
          have hch : (0 : ℝ) < a.choose k := by exact_mod_cast Nat.choose_pos hkl.le
          unfold aa
          rw [div_le_one hch, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          exact_mod_cast Nat.choose_le_choose k (Nat.sub_le a k)
        have hΓ0 : Γ = Gam0 n k := by
          simp only [Γ, Gam0, Nat.sub_zero]; congr 2; rw [pow_mul]; norm_num
        have hco : 2 * 4 ^ 0 / ((q : ℝ) * (q - 1)) + (1 + 4 ^ 0) / q + ((q : ℝ) - 1) / q ≤
            1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1)) := by
          rw [hqcast]
          have h2k : (2 : ℝ) ≤ 2 ^ k := by rw [← hqcast]; exact hqR
          have : (0 : ℝ) < 2 ^ k - 1 := by linarith
          rw [div_add_div _ _ (by positivity) (by positivity),
            div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
        have hF : F 0 = Gam0 n k * (1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1))) +
            (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) * (Qa a k * bq a k L ^ (k - 0)) := by
          simp [F]
        rw [hF]
        calc aa a k 0 * 2 ^ (0 ^ 2) * Phi n k q 0 = aa a k 0 * Phi n k q 0 := by norm_num
          _ ≤ 1 * (Gam0 n k * (1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1)))) := by
              rw [← hΓ0]
              exact mul_le_mul ha0 (hPhi.trans (mul_le_mul_of_nonneg_left hco hΓ))
                (hPhi0 0) (by norm_num)
          _ ≤ _ := by rw [one_mul]; linarith
      · -- `1 ≤ i ≤ k - L`
        have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 h0
        have hco : 2 * 4 ^ i / ((q : ℝ) * (q - 1)) + (1 + 4 ^ i) / q + ((q : ℝ) - 1) / q ≤
            3 * 4 ^ i := by
          have hqq : (2 : ℝ) ≤ q * (q - 1) := by nlinarith
          have h40 : (0 : ℝ) ≤ 4 ^ i := by positivity
          have e1 : 2 * 4 ^ i / ((q : ℝ) * (q - 1)) ≤ 4 ^ i := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left hqq h40]
          have e2 : (1 + 4 ^ i) / (q : ℝ) ≤ 4 ^ i := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          have e3 : ((q : ℝ) - 1) / q ≤ 4 ^ i := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
        have hΓle : Γ ≤ exp 18 * 12 := by
          have hx : (1 + 2 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ n ≤ exp 18 := by
            refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
            have hL' : ((k : ℝ)) ^ 2 ≤ 2 ^ L := by exact_mod_cast hL
            have hpow : (2 : ℝ) ^ (k + L) ≤ 2 ^ (2 * k - i) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hq : (1 / 2 : ℝ) ^ (2 * k - i) = 1 / 2 ^ (2 * k - i) := by rw [one_div_pow]
            have : (n : ℝ) * (1 / 2) ^ (2 * k - i) ≤ 9 := by
              rw [hq, mul_one_div, div_le_iff₀ (by positivity)]
              calc (n : ℝ) ≤ 9 * (2 ^ k * k ^ 2) := by linarith
                _ ≤ 9 * (2 ^ k * 2 ^ L) := by gcongr
                _ = 9 * 2 ^ (k + L) := by rw [pow_add]
                _ ≤ 9 * 2 ^ (2 * k - i) := by gcongr
            nlinarith
          exact mul_le_mul hx (inv_beta_pow_le12 hk1) (by have := beta_pos k; positivity)
            (exp_pos _).le
        have haa := aa_mid hk1 hka hkl hL hi1 hsmall
        have h2 : 0 ≤ aa a k i * 2 ^ (i ^ 2) := by have := aa_nonneg a k i; positivity
        have hF : F i = 36 * exp 18 * (4 / k : ℝ) ^ i +
            (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) * (Qa a k * bq a k L ^ (k - i)) := by
          simp [F, h0, hi1]
        rw [hF]
        calc aa a k i * 2 ^ (i ^ 2) * Phi n k q i
            ≤ (1 / k : ℝ) ^ i * ((exp 18 * 12) * (3 * 4 ^ i)) := by
              refine mul_le_mul haa (hPhi.trans ?_) (hPhi0 i) (by positivity)
              exact mul_le_mul hΓle hco (by positivity) (by positivity)
          _ = 36 * exp 18 * (4 / k : ℝ) ^ i := by rw [div_pow, div_pow, one_pow]; ring
          _ ≤ _ := by linarith
    · -- large `i`
      have hi0 : i ≠ 0 := by omega
      have hi1 : 1 ≤ i := by omega
      have hPhi : Phi n k q i ≤ 5 * rho1 n k + 2 ^ (k + 1) * rho0 n k := by
        have g1 := Gq_one hn hik (n := n)
        have g0 := Gq_zero hn hik (n := n)
        have h4k : (4 : ℝ) ^ i ≤ 2 ^ k * 2 ^ k := by
          rw [← mul_pow]; norm_num; exact pow_le_pow_right₀ (by norm_num) hik
        have h2k : (2 : ℝ) ≤ 2 ^ k := by rw [← hqcast]; exact hqR
        unfold Phi
        rw [hqcast, pow_succ]
        exact phi_alg h2k h4 h4k (Gq_nonneg n k i true) (Gq_nonneg n k i false) g1 g0
      have haa := aa_top (L := L) hkl (by omega) hik
      have h2 : 0 ≤ aa a k i * 2 ^ (i ^ 2) := by have := aa_nonneg a k i; positivity
      have hF : F i = 36 * exp 18 * (4 / k : ℝ) ^ i +
          (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) * (Qa a k * bq a k L ^ (k - i)) := by
        simp [F, hi0, hi1]
      rw [hF]
      have : 0 ≤ 36 * exp 18 * (4 / k : ℝ) ^ i := by positivity
      calc aa a k i * 2 ^ (i ^ 2) * Phi n k q i
          ≤ Qa a k * bq a k L ^ (k - i) * (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) :=
            mul_le_mul haa hPhi (hPhi0 i) (by positivity)
        _ ≤ _ := by nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i ∈ range (k + 1), (if i = 0 then Gam0 n k * (1 + 2 / 2 ^ k +
      2 / (2 ^ k * (2 ^ k - 1))) else 0) = Gam0 n k * (1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1)))
      := by
    rw [Finset.sum_ite_eq' (range (k + 1)) 0]; simp
  have s2 : ∑ i ∈ range (k + 1), (if 1 ≤ i then (4 / k : ℝ) ^ i else 0) ≤
      (4 / k : ℝ) / (1 - 4 / k) := by
    have e : ∑ i ∈ range (k + 1), (if 1 ≤ i then (4 / k : ℝ) ^ i else 0) =
        ∑ i ∈ range (k + 1), (4 / k : ℝ) ^ i - 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
    rw [e]
    have := geom_le hx0 hx1 (k + 1)
    have e2 : (4 / k : ℝ) / (1 - 4 / k) = 1 / (1 - 4 / k) - 1 := by
      have hne : (1 : ℝ) - 4 / k ≠ 0 := by linarith
      rw [eq_sub_iff_add_eq, div_add_one hne]; congr 1; ring
    rw [e2]; linarith
  have s3 : Qa a k * ∑ i ∈ range (k + 1), bq a k L ^ (k - i) ≤ Qa a k / (1 - bq a k L) := by
    have e : ∑ i ∈ range (k + 1), bq a k L ^ (k - i) =
        ∑ i ∈ range (k + 1), (fun j => bq a k L ^ j) (k + 1 - 1 - i) :=
      Finset.sum_congr rfl fun i _ => by simp only [Nat.add_sub_cancel]
    rw [e, Finset.sum_range_reflect (fun j => bq a k L ^ j) (k + 1)]
    calc Qa a k * ∑ j ∈ range (k + 1), bq a k L ^ j ≤ Qa a k * (1 / (1 - bq a k L)) :=
          mul_le_mul_of_nonneg_left (geom_le hb0 hb (k + 1)) hQa
      _ = Qa a k / (1 - bq a k L) := by rw [mul_one_div]
  rw [s1]
  have he : 0 ≤ 36 * exp 18 := by positivity
  have hc : 0 ≤ 5 * rho1 n k + 2 ^ (k + 1) * rho0 n k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s2 he, mul_le_mul_of_nonneg_left s3 hc]

end Modal.S211
