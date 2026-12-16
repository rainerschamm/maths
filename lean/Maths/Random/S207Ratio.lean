import Maths.Random.S207Moment
import Maths.Random.S093Poisson

/-!
# S207: the ratio `E[Y²]/E[Y]²`, termwise (no limits yet)

`ratioR n k = ∑_{i ≤ k} T_i`, `T_i = C(k,i) C(n-k,k-i) b(i) / (C(n,k) P²)`. With `β = 1 - 2^{-k-1}`:

* `Tt_le_gam`: `T_i ≤ a_i 2^{i²} (1 + 2·2^{-(2k-i)})^n (1/β)^{2k}`, from
  `γ_i ≤ β² (1 + 2·2^{-(2k-i)})`;
* `Tt_le_beta`: `T_i ≤ a_i 2^{i²} (1/β)^n`;

where `a_i = C(k,i) C(n-k,k-i)/C(n,k)`, and `a_i ≤ C(k,i) (k/(n-k))^i` (`choose_shift`). The book's
three ranges: `i = 0`; `1 ≤ i ≤ k - L` (the book's `i ≤ i₀`, with `2^L ≥ k²`); `i > k - L`.
`ratioR_le` collects them:

  `ratioR ≤ r₀ + 2e^{16} (1/k)/(1 - 1/k) + Q/(1 - b)`,

`r₀ = (1 + 2·4^{-k})^n (1/β)^{2k}`, `Q = 2^{k²} (1/β)^n / C(n,k)`, `b = k n 4^{-k} 2^L`,
under `k ≥ 2`, `k 2^{k+1} ≤ n < (k+1) 2^{k+2}`, `k² ≤ 2^L` and `b < 1`.
-/

namespace Modal.S207

open Modal.Random Finset Real

/-! ## Elementary facts -/

lemma beta_ge34 {k : ℕ} (hk : 1 ≤ k) : 3 / 4 ≤ beta k := by
  unfold beta
  have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  linarith

lemma beta_le_one (k : ℕ) : beta k ≤ 1 := by
  unfold beta; have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  linarith

/-- `γ_i ≤ β² (1 + 2·2^{-(2k-i)})`. -/
lemma gam_le {k i : ℕ} (hk : 1 ≤ k) :
    gam k i ≤ beta k ^ 2 * (1 + 2 * (1 / 2) ^ (2 * k - i)) := by
  have hb := beta_ge34 hk
  have hx : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i) := by positivity
  have hb2 : beta k ^ 2 = 1 - (1 / 2) ^ k + (1 / 2) ^ (2 * k + 2) := by
    unfold beta
    have e1 : (1 / 2 : ℝ) ^ (2 * k + 2) = ((1 / 2) ^ (k + 1)) ^ 2 := by
      rw [← pow_mul]; ring_nf
    have e2 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
    rw [e1, e2]; ring
  have h22 : (0 : ℝ) ≤ (1 / 2) ^ (2 * k + 2) := by positivity
  have hbsq : 1 / 2 ≤ beta k ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right hbsq hx
  unfold gam
  nlinarith

/-- `C(n, k-i) (n-k)^i ≤ C(n,k) k^i`. -/
lemma choose_shift {n k : ℕ} (hkn : k ≤ n) :
    ∀ i, i ≤ k → n.choose (k - i) * (n - k) ^ i ≤ n.choose k * k ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    set j := k - (i + 1) with hj
    have hj1 : j + 1 = k - i := by omega
    have hstep := Nat.choose_succ_right_eq n j
    rw [hj1] at hstep
    calc n.choose j * (n - k) ^ (i + 1) = n.choose j * (n - k) * (n - k) ^ i := by ring
      _ ≤ n.choose j * (n - j) * (n - k) ^ i := by
          gcongr; omega
      _ = n.choose (k - i) * (k - i) * (n - k) ^ i := by rw [← hstep]
      _ ≤ n.choose (k - i) * k * (n - k) ^ i := by gcongr; omega
      _ = k * (n.choose (k - i) * (n - k) ^ i) := by ring
      _ ≤ k * (n.choose k * k ^ i) := by gcongr
      _ = n.choose k * k ^ (i + 1) := by ring

/-! ## The terms -/

variable {n k : ℕ}

/-- The term `T_i`. -/
noncomputable def Tt (n k i : ℕ) : ℝ :=
  (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * bnd n k i /
    (n.choose k * ((1 / 2) ^ (k ^ 2) * beta k ^ (n - k)) ^ 2)

/-- `a_i`. -/
noncomputable def aa (n k i : ℕ) : ℝ :=
  (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) / n.choose k

lemma ratioR_eq (hkn : k ≤ n) : ratioR n k = ∑ i ∈ range (k + 1), Tt n k i := by
  unfold ratioR Tt
  rw [Finset.sum_div]

lemma aa_nonneg (n k i : ℕ) : 0 ≤ aa n k i := by unfold aa; positivity

/-- `(1/2)^{2k²-i²} / ((1/2)^{k²})² = 2^{i²}`. -/
lemma half_pow_ratio {k i : ℕ} (hi : i ≤ k) :
    (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) / ((1 / 2) ^ (k ^ 2)) ^ 2 = 2 ^ (i ^ 2) := by
  have hle : i ^ 2 ≤ 2 * k ^ 2 := by nlinarith
  have e : ((1 / 2 : ℝ) ^ (k ^ 2)) ^ 2 = (1 / 2) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (i ^ 2) := by
    rw [← pow_add, Nat.sub_add_cancel hle, ← pow_mul]; congr 1; ring
  have h2 : (2 : ℝ) ^ (i ^ 2) * (1 / 2) ^ (i ^ 2) = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (1 / 2) ^ (2 * k ^ 2 - i ^ 2) := by positivity
  have hpos2 : (0 : ℝ) < (1 / 2) ^ (i ^ 2) := by positivity
  rw [e, div_eq_iff (by positivity)]
  calc (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) =
      (1 / 2) ^ (2 * k ^ 2 - i ^ 2) * (2 ^ (i ^ 2) * (1 / 2) ^ (i ^ 2)) := by rw [h2, mul_one]
    _ = _ := by ring

lemma Tt_eq (hkn : k < n) (i : ℕ) (hi : i ≤ k) :
    Tt n k i = aa n k i * 2 ^ (i ^ 2) *
      (min (gam k i ^ (n - (2 * k - i))) (beta k ^ (n - (2 * k - i))) /
        (beta k ^ (n - k)) ^ 2) := by
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hb : 0 < beta k := beta_pos k
  unfold Tt aa bnd
  rw [← half_pow_ratio hi]
  field_simp

/-- **`T_i` by the `γ`-branch.** -/
lemma Tt_le_gam (hk : 1 ≤ k) (h2k : 2 * k ≤ n) (i : ℕ) (hi : i ≤ k) :
    Tt n k i ≤ aa n k i * 2 ^ (i ^ 2) * ((1 + 2 * (1 / 2) ^ (2 * k - i)) ^ n *
      (1 / beta k) ^ (2 * k)) := by
  have hkn : k < n := by omega
  rw [Tt_eq hkn i hi]
  have hb : 0 < beta k := beta_pos k
  have hb1 := beta_le_one k
  refine mul_le_mul_of_nonneg_left ?_ (by have := aa_nonneg n k i; positivity)
  set N' := n - (2 * k - i) with hN'
  set x : ℝ := 2 * (1 / 2) ^ (2 * k - i)
  have hx : 0 ≤ x := by positivity
  have hg0 : 0 ≤ gam k i := by
    unfold gam
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i) := by positivity
    linarith
  have hpow : gam k i ^ N' ≤ (beta k ^ 2) ^ N' * (1 + x) ^ N' := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hg0 (gam_le hk) N'
  have hN : 2 * N' + 2 * (k - i) = 2 * (n - k) := by omega
  have hb2 : (beta k ^ (n - k)) ^ 2 = (beta k ^ 2) ^ N' * beta k ^ (2 * (k - i)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  have hxn : (1 + x) ^ N' ≤ (1 + x) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  have hbk : (1 / beta k) ^ (2 * (k - i)) ≤ (1 / beta k) ^ (2 * k) :=
    pow_le_pow_right₀ (by rw [le_div_iff₀ hb]; linarith) (by omega)
  calc min (gam k i ^ N') (beta k ^ N') / (beta k ^ (n - k)) ^ 2
      ≤ gam k i ^ N' / (beta k ^ (n - k)) ^ 2 := by
        gcongr; exact min_le_left _ _
    _ ≤ (beta k ^ 2) ^ N' * (1 + x) ^ N' / ((beta k ^ 2) ^ N' * beta k ^ (2 * (k - i))) := by
        rw [hb2]; gcongr
    _ = (1 + x) ^ N' * (1 / beta k) ^ (2 * (k - i)) := by
        field_simp
        rw [← mul_pow, mul_one_div_cancel hb.ne', one_pow]
    _ ≤ (1 + x) ^ n * (1 / beta k) ^ (2 * k) := by gcongr

/-- **`T_i` by the `β`-branch.** -/
lemma Tt_le_beta (hk : 1 ≤ k) (h2k : 2 * k ≤ n) (i : ℕ) (hi : i ≤ k) :
    Tt n k i ≤ aa n k i * 2 ^ (i ^ 2) * (1 / beta k) ^ n := by
  have hkn : k < n := by omega
  rw [Tt_eq hkn i hi]
  have hb : 0 < beta k := beta_pos k
  have hb1 := beta_le_one k
  refine mul_le_mul_of_nonneg_left ?_ (by have := aa_nonneg n k i; positivity)
  set N' := n - (2 * k - i) with hN'
  have hb2 : (beta k ^ (n - k)) ^ 2 = beta k ^ N' * beta k ^ (n - i) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hbk : (1 / beta k) ^ (n - i) ≤ (1 / beta k) ^ n :=
    pow_le_pow_right₀ (by rw [le_div_iff₀ hb]; linarith) (by omega)
  calc min (gam k i ^ N') (beta k ^ N') / (beta k ^ (n - k)) ^ 2
      ≤ beta k ^ N' / (beta k ^ (n - k)) ^ 2 := by
        gcongr; exact min_le_right _ _
    _ = (1 / beta k) ^ (n - i) := by
        rw [hb2]; field_simp
        rw [← mul_pow, mul_one_div_cancel hb.ne', one_pow]
    _ ≤ (1 / beta k) ^ n := hbk

/-- `a_i ≤ C(k,i) (k/(n-k))^i`. -/
lemma aa_le (hkn : k < n) (i : ℕ) (hi : i ≤ k) :
    aa n k i ≤ k.choose i * ((k : ℝ) / (n - k : ℕ)) ^ i := by
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hnk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have h1 : ((n - k).choose (k - i) : ℝ) ≤ n.choose (k - i) := by
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le n k)
  have h2 : (n.choose (k - i) : ℝ) * ((n - k : ℕ) : ℝ) ^ i ≤ n.choose k * (k : ℝ) ^ i := by
    exact_mod_cast choose_shift hkn.le i hi
  have h3 : (n.choose (k - i) : ℝ) ≤ n.choose k * (k : ℝ) ^ i / ((n - k : ℕ) : ℝ) ^ i := by
    rw [le_div_iff₀ (by positivity)]; exact h2
  unfold aa
  calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) / n.choose k
      ≤ (k.choose i : ℝ) * (n.choose k * (k : ℝ) ^ i / ((n - k : ℕ) : ℝ) ^ i) / n.choose k := by
        gcongr; exact h1.trans h3
    _ = _ := by rw [div_pow]; field_simp

/-- `a_i ≤ k^l n^l / C(n,k)`, `l = k - i`. -/
lemma aa_le' (hkn : k < n) (i : ℕ) (hi : i ≤ k) :
    aa n k i ≤ ((k : ℝ) * n) ^ (k - i) / n.choose k := by
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  unfold aa
  gcongr
  have h1 : (k.choose i : ℝ) ≤ (k : ℝ) ^ (k - i) := by
    rw [← Nat.choose_symm hi]; exact_mod_cast Nat.choose_le_pow k (k - i)
  have h2 : ((n - k).choose (k - i) : ℝ) ≤ (n : ℝ) ^ (k - i) := by
    calc ((n - k).choose (k - i) : ℝ) ≤ ((n - k : ℕ) : ℝ) ^ (k - i) := by
          exact_mod_cast Nat.choose_le_pow _ _
      _ ≤ (n : ℝ) ^ (k - i) := by gcongr; exact_mod_cast Nat.sub_le n k
  rw [mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end Modal.S207

namespace Modal.S207

open Modal.Random Finset Real

variable {n k : ℕ}

/-- `∑_{i < m} x^i ≤ 1/(1-x)`. -/
lemma geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ i ∈ range m, x ^ i ≤ 1 / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have e : ∑ i ∈ range m, x ^ i = (1 - x ^ m) / (1 - x) := by
    rw [geom_sum_eq (by linarith) m]
    rw [div_eq_div_iff (by linarith) h1.ne']; ring
  rw [e]
  gcongr
  linarith [pow_nonneg hx0 m]

/-- `(1/β)^{2k} ≤ 2` for `k ≥ 1`. -/
lemma inv_beta_pow_le (hk : 1 ≤ k) : (1 / beta k) ^ (2 * k) ≤ 2 := by
  have hb := beta_pos k
  have hbern : 1 + (2 * k : ℕ) * (-(1 / 2 : ℝ) ^ (k + 1)) ≤ beta k ^ (2 * k) := by
    unfold beta
    have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ (k + 1)) (by
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (2 * k)
    simpa [sub_eq_add_neg] using this
  have hk2 : (k : ℝ) * (1 / 2) ^ k ≤ 1 / 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
    have h' : 2 * ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast h2
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hge : 1 / 2 ≤ beta k ^ (2 * k) := by
    have e : ((2 * k : ℕ) : ℝ) * (-(1 / 2 : ℝ) ^ (k + 1)) = -((k : ℝ) * (1 / 2) ^ k) := by
      push_cast; rw [pow_succ]; ring
    rw [e] at hbern; linarith
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  linarith

/-- The constants of `ratioR_le`. -/
noncomputable def r0 (n k : ℕ) : ℝ := (1 + 2 * (1 / 4) ^ k) ^ n * (1 / beta k) ^ (2 * k)
noncomputable def Qq (n k : ℕ) : ℝ := 2 ^ (k ^ 2) * (1 / beta k) ^ n / n.choose k
noncomputable def bq (n k L : ℕ) : ℝ := k * n * (1 / 4) ^ k * 2 ^ L

/-- `i = 0`. -/
lemma Tt_zero (hk : 1 ≤ k) (h2k : 2 * k ≤ n) : Tt n k 0 ≤ r0 n k := by
  have hkn : k < n := by omega
  have h := Tt_le_gam hk h2k 0 (Nat.zero_le _)
  have ha : aa n k 0 ≤ 1 := by
    have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
    unfold aa
    rw [div_le_one hch, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n k)
  have hq : (1 / 2 : ℝ) ^ (2 * k - 0) = (1 / 4) ^ k := by
    rw [Nat.sub_zero, pow_mul]; norm_num
  rw [hq] at h
  have hpos : 0 ≤ (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n * (1 / beta k) ^ (2 * k) := by
    have := beta_pos k; positivity
  calc Tt n k 0 ≤ _ := h
    _ ≤ 1 * 2 ^ (0 ^ 2) * ((1 + 2 * (1 / 4) ^ k) ^ n * (1 / beta k) ^ (2 * k)) := by
        gcongr
    _ = r0 n k := by simp [r0]

/-- `1 ≤ i ≤ k - L`. -/
lemma Tt_mid (hk : 1 ≤ k) (hlow : k * 2 ^ (k + 1) ≤ n) (hup : n < (k + 1) * 2 ^ (k + 2))
    {L : ℕ} (hL : k ^ 2 ≤ 2 ^ L) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ k - L) :
    Tt n k i ≤ 2 * exp 16 * (1 / k : ℝ) ^ i := by
  have h2k : 2 * k ≤ n := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hkn : k < n := by omega
  have hik : i ≤ k := le_trans hi (Nat.sub_le k L)
  have h := Tt_le_gam hk h2k i hik
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  -- `2^i k² ≤ 2^k`
  have h2i : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k := by
    have : 2 ^ i * k ^ 2 ≤ 2 ^ k := by
      calc 2 ^ i * k ^ 2 ≤ 2 ^ i * 2 ^ L := Nat.mul_le_mul_left _ hL
        _ = 2 ^ (i + L) := (pow_add 2 i L).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  -- `k 2^k ≤ n - k`
  have hnk2 : (k : ℝ) * 2 ^ k ≤ (n - k : ℕ) := by
    have : k * 2 ^ k ≤ n - k := by
      have : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
      have : k * 2 ^ (k + 1) = 2 * (k * 2 ^ k) := by ring
      omega
    exact_mod_cast this
  -- the combinatorial factor
  have ha : aa n k i * 2 ^ (i ^ 2) ≤ (1 / k : ℝ) ^ i := by
    have h1 := aa_le hkn i hik
    have hc : (k.choose i : ℝ) ≤ (k : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow k i
    have hbase : (k : ℝ) * ((k : ℝ) / (n - k : ℕ)) * 2 ^ i ≤ 1 / k := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hnk hk0]
      nlinarith
    calc aa n k i * 2 ^ (i ^ 2) ≤ (k : ℝ) ^ i * ((k : ℝ) / (n - k : ℕ)) ^ i * (2 ^ i) ^ i := by
          rw [← pow_mul, ← sq]
          gcongr
          exact h1.trans (by gcongr)
      _ = ((k : ℝ) * ((k : ℝ) / (n - k : ℕ)) * 2 ^ i) ^ i := by rw [mul_pow, mul_pow]
      _ ≤ (1 / k : ℝ) ^ i := by gcongr
  -- the exponential factor
  have hx : (1 + 2 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ n ≤ exp 16 := by
    refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
    have hup' : (n : ℝ) < (k + 1) * 2 ^ (k + 2) := by exact_mod_cast hup
    have e1 : (1 / 2 : ℝ) ^ (2 * k - i) * 2 ^ (2 * k - i) = 1 := by rw [← mul_pow]; norm_num
    have hpow : (2 : ℝ) ^ (2 * k - i) ≥ 2 ^ (k + L) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hL' : ((k : ℝ)) ^ 2 ≤ 2 ^ L := by exact_mod_cast hL
    have e2 : (2 : ℝ) ^ (k + L) = 2 ^ k * 2 ^ L := pow_add _ _ _
    have e3 : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; norm_num; ring
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    -- `n 2^{-(2k-i)} ≤ 4(k+1)/k² ≤ 8`
    have hmain : (n : ℝ) * (1 / 2) ^ (2 * k - i) ≤ 8 := by
      have hq : (1 / 2 : ℝ) ^ (2 * k - i) = 1 / 2 ^ (2 * k - i) := by rw [one_div_pow]
      rw [hq, mul_one_div, div_le_iff₀ (by positivity)]
      have : (n : ℝ) ≤ 8 * (2 ^ k * k ^ 2) := by
        have : (k + 1 : ℝ) * 4 ≤ 8 * k ^ 2 := by nlinarith
        rw [e3] at hup'
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
      calc (n : ℝ) ≤ 8 * (2 ^ k * k ^ 2) := this
        _ ≤ 8 * (2 ^ k * 2 ^ L) := by gcongr
        _ = 8 * 2 ^ (k + L) := by rw [e2]
        _ ≤ 8 * 2 ^ (2 * k - i) := by gcongr
    nlinarith
  have hb := inv_beta_pow_le hk
  calc Tt n k i ≤ aa n k i * 2 ^ (i ^ 2) * ((1 + 2 * (1 / 2) ^ (2 * k - i)) ^ n *
        (1 / beta k) ^ (2 * k)) := h
    _ ≤ (1 / k : ℝ) ^ i * (exp 16 * 2) := by
        have : 0 ≤ aa n k i * 2 ^ (i ^ 2) := by have := aa_nonneg n k i; positivity
        have : 0 ≤ (1 + 2 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ n * (1 / beta k) ^ (2 * k) := by
          have := beta_pos k; positivity
        have : 0 ≤ (1 / beta k) ^ (2 * k) := by have := beta_pos k; positivity
        gcongr
    _ = 2 * exp 16 * (1 / k : ℝ) ^ i := by ring

/-- `k - L < i ≤ k`. -/
lemma Tt_top (hk : 1 ≤ k) (h2k : 2 * k ≤ n) {L : ℕ} (i : ℕ) (hi : k - L < i) (hik : i ≤ k) :
    Tt n k i ≤ Qq n k * bq n k L ^ (k - i) := by
  have hkn : k < n := by omega
  have h := Tt_le_beta hk h2k i hik
  have ha := aa_le' hkn i hik
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hb := beta_pos k
  set l := k - i with hl
  have hil : i + l = k := by omega
  -- `2^{i²} 4^{kl} = 2^{k²} 2^{l²}`
  have hexp : (2 : ℝ) ^ (i ^ 2) * 4 ^ (k * l) = 2 ^ (k ^ 2) * 2 ^ (l ^ 2) := by
    have : i ^ 2 + 2 * (k * l) = k ^ 2 + l ^ 2 := by
      rw [← hil]; ring
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, this]
  have h2l : (2 : ℝ) ^ l ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2i : (2 : ℝ) ^ (i ^ 2) = 2 ^ (k ^ 2) * ((1 / 4) ^ k * 2 ^ l) ^ l := by
    have h4 : (0 : ℝ) < 4 ^ (k * l) := by positivity
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    rw [eq_comm, ← sub_eq_zero]
    have : (1 / 4 : ℝ) ^ (k * l) * 4 ^ (k * l) = 1 := by rw [← mul_pow]; norm_num
    have e : (2 : ℝ) ^ (k ^ 2) * (1 / 4) ^ (k * l) * 2 ^ (l * l) - 2 ^ (i ^ 2) =
        ((2 : ℝ) ^ (k ^ 2) * 2 ^ (l ^ 2) - 2 ^ (i ^ 2) * 4 ^ (k * l)) * (1 / 4) ^ (k * l) := by
      rw [sq l]; linear_combination (2 : ℝ) ^ (i ^ 2) * this
    rw [e, hexp, sub_self, zero_mul]
  calc Tt n k i ≤ aa n k i * 2 ^ (i ^ 2) * (1 / beta k) ^ n := h
    _ ≤ ((k : ℝ) * n) ^ l / n.choose k * 2 ^ (i ^ 2) * (1 / beta k) ^ n := by
        gcongr
    _ = Qq n k * ((k : ℝ) * n * ((1 / 4) ^ k * 2 ^ l)) ^ l := by
        rw [h2i, Qq, mul_pow (k * (n : ℝ))]
        field_simp
    _ ≤ Qq n k * bq n k L ^ l := by
        have hQ : 0 ≤ Qq n k := by unfold Qq; positivity
        gcongr
        unfold bq
        rw [show (k : ℝ) * n * (1 / 4) ^ k * 2 ^ L = (k : ℝ) * n * ((1 / 4) ^ k * 2 ^ L) by ring]
        gcongr

/-- **The ratio, termwise collected.** -/
theorem ratioR_le (hk : 2 ≤ k) (hlow : k * 2 ^ (k + 1) ≤ n) (hup : n < (k + 1) * 2 ^ (k + 2))
    {L : ℕ} (hL : k ^ 2 ≤ 2 ^ L) (hb : bq n k L < 1) :
    ratioR n k ≤ r0 n k + 2 * exp 16 * ((1 / k : ℝ) / (1 - 1 / k)) +
      Qq n k * (1 / (1 - bq n k L)) := by
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k ≤ n := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hkn : k < n := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hx1 : (1 / k : ℝ) < 1 := by
    rw [div_lt_one hk0]; exact_mod_cast (by omega : 1 < k)
  have hx0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hQ : 0 ≤ Qq n k := by unfold Qq; have := beta_pos k; positivity
  have hb0 : 0 ≤ bq n k L := by unfold bq; positivity
  have hr0 : 0 ≤ r0 n k := by unfold r0; have := beta_pos k; positivity
  rw [ratioR_eq hkn.le]
  set F : ℕ → ℝ := fun i => (if i = 0 then r0 n k else 0) +
    2 * exp 16 * (if 1 ≤ i then (1 / k : ℝ) ^ i else 0) + Qq n k * bq n k L ^ (k - i)
  have hterm : ∀ i ∈ range (k + 1), Tt n k i ≤ F i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hQb : 0 ≤ Qq n k * bq n k L ^ (k - i) := by positivity
    have he : 0 ≤ 2 * exp 16 := by positivity
    by_cases h0 : i = 0
    · subst h0
      have := Tt_zero hk1 h2k
      simp only [F, ↓reduceIte]
      have : (0 : ℝ) ≤ 2 * exp 16 * (if 1 ≤ 0 then (1 / k : ℝ) ^ 0 else 0) := by simp
      linarith
    · by_cases hmid : i ≤ k - L
      · have := Tt_mid hk1 hlow hup hL i (by omega) hmid
        simp only [F, h0, ↓reduceIte, show 1 ≤ i by omega]
        linarith
      · have := Tt_top hk1 h2k (L := L) i (by omega) hik
        simp only [F, h0, ↓reduceIte, show 1 ≤ i by omega]
        have : 0 ≤ 2 * exp 16 * (1 / k : ℝ) ^ i := by positivity
        linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i ∈ range (k + 1), (if i = 0 then r0 n k else 0) = r0 n k := by
    rw [Finset.sum_ite_eq' (range (k + 1)) 0]; simp
  have s2 : ∑ i ∈ range (k + 1), (if 1 ≤ i then (1 / k : ℝ) ^ i else 0) ≤
      (1 / k : ℝ) / (1 - 1 / k) := by
    have e : ∑ i ∈ range (k + 1), (if 1 ≤ i then (1 / k : ℝ) ^ i else 0) =
        ∑ i ∈ range (k + 1), (1 / k : ℝ) ^ i - 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
    rw [e]
    have := geom_le hx0 hx1 (k + 1)
    have e2 : (1 / k : ℝ) / (1 - 1 / k) = 1 / (1 - 1 / k) - 1 := by
      have hne : (1 : ℝ) - 1 / k ≠ 0 := by linarith
      rw [eq_sub_iff_add_eq, div_add_one hne]; congr 1; ring
    rw [e2]; linarith
  have s3 : ∑ i ∈ range (k + 1), bq n k L ^ (k - i) ≤ 1 / (1 - bq n k L) := by
    have e : ∑ i ∈ range (k + 1), bq n k L ^ (k - i) =
        ∑ i ∈ range (k + 1), (fun j => bq n k L ^ j) (k + 1 - 1 - i) :=
      Finset.sum_congr rfl fun i _ => by simp only [Nat.add_sub_cancel]
    rw [e, Finset.sum_range_reflect (fun j => bq n k L ^ j) (k + 1)]
    exact geom_le hb0 hb (k + 1)
  rw [s1]
  have he : 0 ≤ 2 * exp 16 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s2 he, mul_le_mul_of_nonneg_left s3 hQ]

end Modal.S207
