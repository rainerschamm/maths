import Maths.Random.S212Ratio

/-!
# S212: the bounds for `Γ` and for the binomial coefficients used by `ratio_le`
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

lemma beta_eq (k : ℕ) : β k = 1 - (1 / 2) ^ k / 2 := by
  unfold Modal.S207.beta; rw [pow_succ]; ring

lemma beta_ge_half (k : ℕ) : 1 / 2 ≤ β k := by
  rw [beta_eq]
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h0 := (exp_pos (1 / 2 : ℝ)).le
  nlinarith

/-- `Γ ≤ 4` for small overlaps. -/
lemma Gam_small {n k i : ℕ} (hi : i ≤ k) (hn : 2 * k + 4 ≤ n)
    (hx : (n : ℝ) * (1 / 2) ^ (2 * k - i) ≤ 1 / 2) (ht : ((k : ℝ) + 3) * (1 / 2) ^ k ≤ 1 / 2)
    (e0 : Bool) : Gam n k i e0 ≤ 4 := by
  set t : ℝ := (1 / 2) ^ k
  set x : ℝ := (1 / 2) ^ (2 * k - i)
  have ht0 : 0 ≤ t := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hβ := beta_pos' k
  have hβ2 : 1 / 2 ≤ β k := beta_ge_half k
  have hg : gpair k i e0 ≤ β k ^ 2 * (1 + x) := by
    unfold gpair
    refine (min_le_right _ _).trans ?_
    have h1 : (1 / 2 : ℝ) ^ (2 * k - i + if e0 then 1 else 2) ≤ x / 2 := by
      have : (1 / 2 : ℝ) ^ (2 * k - i + if e0 then 1 else 2) ≤ (1 / 2) ^ (2 * k - i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by split_ifs <;> omega)
      rw [pow_succ] at this; linarith
    rw [beta_eq]
    have : (1 / 2 : ℝ) ≤ (1 - t / 2) ^ 2 := by
      have : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    nlinarith
  set m := n - (2 * k + 4)
  have hm : (m : ℝ) * x ≤ 1 / 2 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n _
    nlinarith
  have hpow : gpair k i e0 ^ m ≤ (β k ^ 2) ^ m * 2 := by
    calc gpair k i e0 ^ m ≤ (β k ^ 2 * (1 + x)) ^ m :=
          pow_le_pow_left₀ (gpair_nonneg k i e0) hg m
      _ = (β k ^ 2) ^ m * (1 + x) ^ m := mul_pow _ _ _
      _ ≤ (β k ^ 2) ^ m * exp (m * x) := by
          gcongr
          calc (1 + x) ^ m ≤ exp x ^ m := pow_le_pow_left₀ (by linarith) (by
                  have := Real.add_one_le_exp x; linarith) m
            _ = exp (m * x) := by rw [← Real.exp_nat_mul]
      _ ≤ (β k ^ 2) ^ m * 2 := by
          gcongr
          exact (exp_le_exp.2 hm).trans exp_half_le_two
  have hsplit : 2 * (n - k - 1) = 2 * m + 2 * (k + 3) := by omega
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hβk : 1 / 2 ≤ β k ^ (2 * (k + 3)) := by
    rw [beta_eq, show (1 : ℝ) - t / 2 = 1 + (-(t / 2)) by ring]
    have := one_add_mul_le_pow (a := -(t / 2)) (by linarith) (2 * (k + 3))
    push_cast at this
    nlinarith
  rw [← pow_mul] at hpow
  unfold Gam
  rw [hsplit, pow_add]
  rw [div_le_iff₀ (by positivity)]
  calc gpair k i e0 ^ m ≤ β k ^ (2 * m) * 2 := hpow
    _ ≤ 4 * (β k ^ (2 * m) * β k ^ (2 * (k + 3))) := by
        have : 0 ≤ β k ^ (2 * m) := by positivity
        nlinarith

/-- `Γ ≤ β^{-(n+2)}`. -/
lemma Gam_Bb {n k i : ℕ} (hn : 2 * k + 4 ≤ n) (e0 : Bool) :
    Gam n k i e0 ≤ 1 / β k ^ (n + 2) := by
  have hβ := beta_pos' k
  unfold Gam
  have hsplit : 2 * (n - k - 1) = (n - (2 * k + 4)) + (n + 2) := by omega
  rw [hsplit, pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have := pow_le_pow_left₀ (gpair_nonneg k i e0) (min_le_left (β k) _) (n - (2 * k + 4))
  unfold gpair at this ⊢
  nlinarith [pow_pos hβ (n + 2)]

/-- `Γ_F ≤ (1 - 3t/4)^m / β^{2n'}`. -/
lemma Gam_Gf {n k i : ℕ} (hi : i ≤ k) :
    Gam n k i false ≤ (1 - 3 / 4 * (1 / 2) ^ k) ^ (n - (2 * k + 4)) / β k ^ (2 * (n - k - 1)) := by
  have hβ := beta_pos' k
  unfold Gam
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (gpair_nonneg k i false)
  unfold gpair
  refine (min_le_right _ _).trans ?_
  simp only [Bool.false_eq_true, if_false]
  have : (1 / 2 : ℝ) ^ (2 * k - i + 2) ≤ (1 / 2) ^ k * (1 / 4) := by
    calc (1 / 2 : ℝ) ^ (2 * k - i + 2) ≤ (1 / 2) ^ (k + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by rw [pow_add]; norm_num
  linarith

/-- The binomial ratio for small overlaps. -/
lemma choose_small {n k q i : ℕ} (hi : i ≤ k) (hqk : q + k ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hAD : (((n - k : ℕ) : ℝ) / ((n - q + 1 - k : ℕ) : ℝ)) ^ k ≤ 2)
    (hρ : 4 * (k : ℝ) ^ 2 * 2 ^ i / ((n - k : ℕ) : ℝ) ≤ 1 / 2) :
    (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * 4 ^ i ≤
      (n - q).choose k * (2 * (1 / 2) ^ i) := by
  set A : ℝ := ((n - k : ℕ) : ℝ)
  set D : ℝ := ((n - q + 1 - k : ℕ) : ℝ)
  have hA : 0 < A := by unfold A; exact_mod_cast (by omega : 0 < n - k)
  have hD : 0 < D := by unfold D; exact_mod_cast (by omega : 0 < n - q + 1 - k)
  have hkf : (0 : ℝ) < (k - i).factorial := by exact_mod_cast Nat.factorial_pos _
  have hkf' : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  -- `C(n-k, k-i) ≤ A^{k-i}/(k-i)!` and `k!/(k-i)! ≤ k^i`
  have h1 : ((n - k).choose (k - i) : ℝ) ≤ A ^ (k - i) / (k - i).factorial :=
    Nat.choose_le_pow_div (k - i) (n - k)
  have h2 : (k.factorial : ℝ) ≤ (k - i).factorial * (k : ℝ) ^ i := by
    have := Nat.factorial_mul_descFactorial hi
    have h3 := Nat.descFactorial_le_pow k i
    have : k.factorial ≤ (k - i).factorial * k ^ i := by
      rw [← this]; exact Nat.mul_le_mul_left _ h3
    exact_mod_cast this
  have h3 : D ^ k / k.factorial ≤ ((n - q).choose k : ℝ) := by
    have := Nat.pow_le_choose (α := ℝ) k (n - q)
    have e : n - q + 1 - k = n - q + 1 - k := rfl
    exact this
  have hci : (k.choose i : ℝ) ≤ (k : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow k i
  -- combine
  have hAi : A ^ (k - i) * A ^ i = A ^ k := by rw [← pow_add, Nat.sub_add_cancel hi]
  have key : (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) ≤
      ((n - q).choose k : ℝ) * (A / D) ^ k * ((k : ℝ) ^ 2 / A) ^ i := by
    have hC0 : (0 : ℝ) ≤ (n - k).choose (k - i) := Nat.cast_nonneg _
    calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ)
        ≤ (k : ℝ) ^ i * (A ^ (k - i) / (k - i).factorial) :=
          mul_le_mul hci h1 hC0 (by positivity)
      _ = (k : ℝ) ^ i * A ^ (k - i) * k.factorial / ((k - i).factorial * k.factorial) := by
          field_simp
      _ ≤ (k : ℝ) ^ i * A ^ (k - i) * ((k - i).factorial * (k : ℝ) ^ i) /
            ((k - i).factorial * k.factorial) := by gcongr
      _ = (k : ℝ) ^ i * A ^ (k - i) * (k : ℝ) ^ i / k.factorial := by field_simp
      _ = (D ^ k / k.factorial) * (A / D) ^ k * ((k : ℝ) ^ 2 / A) ^ i := by
          rw [div_pow, div_pow, ← hAi]; field_simp; ring
      _ ≤ ((n - q).choose k : ℝ) * (A / D) ^ k * ((k : ℝ) ^ 2 / A) ^ i := by gcongr
  have hρ' : ((k : ℝ) ^ 2 / A) ^ i * 2 ^ (i ^ 2) * 4 ^ i ≤ (1 / 2) ^ i := by
    have e : ((k : ℝ) ^ 2 / A) ^ i * 2 ^ (i ^ 2) * 4 ^ i = (4 * (k : ℝ) ^ 2 * 2 ^ i / A) ^ i := by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq i, pow_mul]; ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) hρ i
  have hC0 : (0 : ℝ) ≤ (n - q).choose k := Nat.cast_nonneg _
  calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * 4 ^ i
      ≤ ((n - q).choose k : ℝ) * (A / D) ^ k * ((k : ℝ) ^ 2 / A) ^ i * 2 ^ (i ^ 2) * 4 ^ i := by
        gcongr
    _ = ((n - q).choose k : ℝ) * (A / D) ^ k * (((k : ℝ) ^ 2 / A) ^ i * 2 ^ (i ^ 2) * 4 ^ i) := by
        ring
    _ ≤ ((n - q).choose k : ℝ) * 2 * (1 / 2) ^ i := by gcongr
    _ = _ := by ring

/-- The binomial ratio for large overlaps. -/
lemma choose_large {n k i : ℕ} (hi : i ≤ k)
    (hb : (k : ℝ) * n * 2 ^ (k - i) * (1 / 4) ^ k ≤ 1 / 2) :
    (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) ≤
      2 ^ (k ^ 2) * (1 / 2) ^ (k - i) := by
  set l := k - i
  have hil : i = k - l := by omega
  have h1 : (k.choose i : ℝ) ≤ (k : ℝ) ^ l := by
    rw [← Nat.choose_symm hi]; exact_mod_cast Nat.choose_le_pow k l
  have h2 : ((n - k).choose l : ℝ) ≤ (n : ℝ) ^ l := by
    have : ((n - k).choose l : ℝ) ≤ ((n - k : ℕ) : ℝ) ^ l := by
      exact_mod_cast Nat.choose_le_pow (n - k) l
    refine this.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ l)
    exact_mod_cast Nat.sub_le n k
  have h3 : (2 : ℝ) ^ (i ^ 2) * (4 ^ k) ^ l = 2 ^ (k ^ 2) * 2 ^ (l * l) := by
    have hexp : i ^ 2 + 2 * k * l = k ^ 2 + l * l := by
      rw [hil]; have : l ≤ k := Nat.sub_le k i
      zify [this]; ring
    rw [show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, ← pow_mul, ← pow_add,
      ← pow_add, hexp]
  have h4 : (2 : ℝ) ^ (i ^ 2) = 2 ^ (k ^ 2) * (2 ^ l * (1 / 4) ^ k) ^ l := by
    have h4k : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by rw [← mul_pow]; norm_num
    have : (2 : ℝ) ^ (i ^ 2) = 2 ^ (i ^ 2) * ((4 ^ k) ^ l * ((1 / 4) ^ k) ^ l) := by
      rw [← mul_pow, h4k, one_pow, mul_one]
    rw [this, ← mul_assoc, h3, mul_pow, ← pow_mul]; ring
  rw [h4]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ l := by positivity
  calc (k.choose i : ℝ) * ((n - k).choose l : ℝ) * (2 ^ (k ^ 2) * (2 ^ l * (1 / 4) ^ k) ^ l)
      ≤ (k : ℝ) ^ l * (n : ℝ) ^ l * (2 ^ (k ^ 2) * (2 ^ l * (1 / 4) ^ k) ^ l) := by gcongr
    _ = 2 ^ (k ^ 2) * ((k : ℝ) * n * 2 ^ l * (1 / 4) ^ k) ^ l := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ 2 ^ (k ^ 2) * (1 / 2) ^ l := by gcongr

end Modal.S212
