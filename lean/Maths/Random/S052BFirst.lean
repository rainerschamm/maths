import Maths.Random.S052BFacts

/-!
# S52(a) at general `p`: the first moment of the good triples (the book's Lemma 46 for `q`)

`s052b_EW_ge_exp`: with `U = n q^k = γ L`, `μ = n q^c = β L`, `L ≤ j ≤ L + 1` and
`L - y ≤ k, c`, the expected number of good triples is at least

`exp (L (Φ₁(γ) + Φ₂(β)) - (2y + 2) A - 3 log (L+1) - 11)`,

where `A` bounds `|1 + log γ|` and `|1 + log β|`. This is the book's "Lemma 46 becomes
`E[W] ≥ L^{-C} e^{δ L}`" (statement 052, proof of (a)), by the argument of
`Maths/Statements/S045.lean` (`EW_ge_P`, `EW_ge_exp`), with `β` free (not `γ/4`).
-/

namespace Modal.S052B

open Modal.Random Modal.S045 Finset Real

section l46

variable {q M : ℝ} {n k c j l1 l2 l3 : ℕ} {L : ℝ} (F : S052BFacts q M n k c j l1 l2 l3 L)
include F

/-- Step A: `E W ≥ (1/4) e^{-5} (kcj)^{-1} (eU/k)^k (eU/c)^c (eμ/j)^j e^{-U-2μ}`. -/
lemma s052b_EW_ge_P (hsq : 8 * M ^ 2 * L ^ 2 ≤ n) (hj1 : (n : ℝ) * q ^ j ≤ 1) :
    (1 / 4) * Real.exp (-5) / (k * c * j) * (Real.exp 1 * (n * q ^ k) / k) ^ k *
      (Real.exp 1 * (n * q ^ k) / c) ^ c *
      (Real.exp 1 * (n * q ^ c) / j) ^ j *
      Real.exp (-(n * q ^ k + 2 * (n * q ^ c))) ≤ s052bEW q n k c j := by
  have hn := F.npos
  have hL := F.L1
  have hq0 := F.hq0
  have hq1 := F.hq1
  have hM0 := F.M0
  have hk1 := F.hk
  have hc1 : 1 ≤ c := F.hk.trans F.hkc
  have hj1' : 1 ≤ j := F.hk.trans F.hkj
  have ht : k + c + j < n := by have := F.hnt; omega
  set U : ℝ := n * q ^ k with hU
  set μ : ℝ := n * q ^ c with hμ
  have hU0 : 0 < U := by positivity
  have hμ0 : 0 < μ := by positivity
  set m : ℝ := ((n - (k + c + j) : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Nat.sub_pos_of_lt ht
  have hmn : m ≤ n := by rw [hm]; exact_mod_cast Nat.sub_le _ _
  -- binomials
  have b1 : m ^ k / k.factorial ≤ n.choose k := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.pow_sub_le_descFactorial n k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    calc m ^ k ≤ ((n + 1 - k : ℕ) : ℝ) ^ k :=
          pow_le_pow_left₀ hm0.le (by rw [hm]; exact_mod_cast (by omega)) k
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast this
  have b2 : m ^ c / c.factorial ≤ (n - k).choose c := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.pow_sub_le_descFactorial (n - k) c
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    calc m ^ c ≤ ((n - k + 1 - c : ℕ) : ℝ) ^ c :=
          pow_le_pow_left₀ hm0.le (by rw [hm]; exact_mod_cast (by omega)) c
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast this
  have b3 : m ^ j / j.factorial ≤ (n - k - c).choose j := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.pow_sub_le_descFactorial (n - k - c) j
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    calc m ^ j ≤ ((n - k - c + 1 - j : ℕ) : ℝ) ^ j :=
          pow_le_pow_left₀ hm0.le (by rw [hm]; exact_mod_cast (by omega)) j
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast this
  -- `(m/n)^t ≥ 1/2`
  have hmt : (1 / 2 : ℝ) ≤ (m / n) ^ (k + c + j) := by
    have h1 : m / n = 1 - ((k + c + j : ℕ) : ℝ) / n := by
      rw [hm, Nat.cast_sub ht.le]; field_simp
    have h2 := Modal.S045.one_sub_pow_ge (x := ((k + c + j : ℕ) : ℝ) / n)
      (by rw [div_le_one hn]; exact_mod_cast ht.le) (k + c + j)
    rw [h1]
    have h3 : ((k + c + j : ℕ) : ℝ) * (((k + c + j : ℕ) : ℝ) / n) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hn]
      have := F.ht; have := F.big
      have h4 : ((k + c + j : ℕ) : ℝ) * ((k + c + j : ℕ) : ℝ) ≤ (3 * L + 3) ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ (by positivity) F.ht 2
      linarith
    linarith
  -- the `π` part
  have hpi := piG_eq q n k c j
  have hι := F.iota_half
  -- `e₀^{n-t} ≥ e^{-U-2μ-2}`
  have he0 : Real.exp (-(U + 2 * μ) - 2) ≤ e0 q k c j ^ (n - (k + c + j)) := by
    have hd : q ^ j ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le F.hkj
    have hb : q ^ c ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le F.hkc
    have ha : q ^ k ≤ M * L / n := F.ak
    have ha8 : q ^ k ≤ 1 / 8 := ha.trans F.eps0
    have hpos : ∀ z : ℕ, 0 ≤ q ^ z := fun z => by positivity
    have l1 := log_one_sub_ge (x := q ^ k) (by linarith)
    have l2 := log_one_sub_ge (x := q ^ c) (by linarith)
    have l3 := log_one_sub_ge (x := q ^ j) (by linarith)
    have he0pos : 0 < e0 q k c j := F.e0_pos
    have hlog : Real.log (e0 q k c j) = Real.log (1 - q ^ k) + 2 * Real.log (1 - q ^ c) +
        Real.log (1 - q ^ j) := by
      unfold e0
      have a1 : 0 < 1 - q ^ k := by linarith
      have a2 : 0 < 1 - q ^ c := by linarith
      have a3 : 0 < 1 - q ^ j := by linarith
      rw [Real.log_mul (by positivity) a3.ne', Real.log_mul a1.ne' (by positivity),
        Real.log_pow]; push_cast; ring
    have hsq' : (n : ℝ) * (q ^ k) ^ 2 ≤ 1 / 8 := by
      have h1 : (n : ℝ) * (q ^ k) ^ 2 ≤ n * (M * L / n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos k) ha 2) hn.le
      have h2 : (n : ℝ) * (M * L / n) ^ 2 = M ^ 2 * L ^ 2 / n := by field_simp
      have h3 : M ^ 2 * L ^ 2 / (n : ℝ) ≤ 1 / 8 := by
        rw [div_le_iff₀ hn]; linarith
      linarith
    have hnlog : -(U + 2 * μ) - 2 ≤ n * Real.log (e0 q k c j) := by
      rw [hlog]
      have s1 : (n : ℝ) * (q ^ c) ^ 2 ≤ n * (q ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos c) hb 2) hn.le
      have s2 : (n : ℝ) * (q ^ j) ^ 2 ≤ n * (q ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos j) hd 2) hn.le
      have m1 := mul_le_mul_of_nonneg_left l1 hn.le
      have m2 := mul_le_mul_of_nonneg_left l2 hn.le
      have m3 := mul_le_mul_of_nonneg_left l3 hn.le
      have eU : (n : ℝ) * (-q ^ k - 2 * (q ^ k) ^ 2) = -U - 2 * (n * (q ^ k) ^ 2) := by
        rw [hU]; ring
      have eμ : (n : ℝ) * (-q ^ c - 2 * (q ^ c) ^ 2) = -μ - 2 * (n * (q ^ c) ^ 2) := by
        rw [hμ]; ring
      have eν : (n : ℝ) * (-q ^ j - 2 * (q ^ j) ^ 2) = -(n * q ^ j) - 2 * (n * (q ^ j) ^ 2) := by
        ring
      rw [eU] at m1
      rw [eμ] at m2
      rw [eν] at m3
      linarith
    calc Real.exp (-(U + 2 * μ) - 2) ≤ Real.exp (n * Real.log (e0 q k c j)) :=
          Real.exp_le_exp.2 hnlog
      _ = e0 q k c j ^ n := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ e0 q k c j ^ (n - (k + c + j)) :=
          pow_le_pow_of_le_one he0pos.le F.e0_le (Nat.sub_le _ _)
  -- factorials
  have f1 := fact_le k hk1
  have f2 := fact_le c hc1
  have f3 := fact_le j hj1'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1'
  have hfac : (1 : ℝ) / (Real.exp 3 * (k * c * j) * ((k / Real.exp 1) ^ k * (c / Real.exp 1) ^ c *
      (j / Real.exp 1) ^ j)) ≤ 1 / (k.factorial * c.factorial * j.factorial) := by
    apply one_div_le_one_div_of_le (by positivity)
    calc (k.factorial : ℝ) * c.factorial * j.factorial ≤
        (Real.exp 1 * k * (k / Real.exp 1) ^ k) * (Real.exp 1 * c * (c / Real.exp 1) ^ c) *
          (Real.exp 1 * j * (j / Real.exp 1) ^ j) := by gcongr
      _ = _ := by
          rw [show Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num]
          ring
  -- assemble
  unfold s052bEW
  rw [hpi]
  have hpow : q ^ (k ^ 2 + c * (k + j)) = (q ^ k) ^ k * (q ^ k) ^ c * (q ^ c) ^ j := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [hpow]
  have hmU : m * q ^ k = U * (m / n) := by rw [hU]; field_simp
  have hmμ : m * q ^ c = μ * (m / n) := by rw [hμ]; field_simp
  have key : (1 / 2 : ℝ) * (U ^ k * U ^ c * μ ^ j) / (k.factorial * c.factorial *
      j.factorial) ≤ n.choose k * (n - k).choose c * (n - k - c).choose j *
        ((q ^ k) ^ k * (q ^ k) ^ c * (q ^ c) ^ j) := by
    have e1 : (n.choose k : ℝ) * (q ^ k) ^ k ≥ (m * q ^ k) ^ k / k.factorial := by
      rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right b1 (by positivity)
    have e2 : ((n - k).choose c : ℝ) * (q ^ k) ^ c ≥ (m * q ^ k) ^ c / c.factorial := by
      rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right b2 (by positivity)
    have e3 : ((n - k - c).choose j : ℝ) * (q ^ c) ^ j ≥ (m * q ^ c) ^ j / j.factorial := by
      rw [mul_pow, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right b3 (by positivity)
    have e4 : (m * q ^ k) ^ k / k.factorial * ((m * q ^ k) ^ c / c.factorial) *
        ((m * q ^ c) ^ j / j.factorial) =
        (m / n) ^ (k + c + j) * (U ^ k * U ^ c * μ ^ j) /
          (k.factorial * c.factorial * j.factorial) := by
      rw [hmU, hmμ]; field_simp; ring
    calc (1 / 2 : ℝ) * (U ^ k * U ^ c * μ ^ j) / (k.factorial * c.factorial * j.factorial)
        ≤ (m / n) ^ (k + c + j) * (U ^ k * U ^ c * μ ^ j) /
          (k.factorial * c.factorial * j.factorial) := by gcongr
      _ = (m * q ^ k) ^ k / k.factorial * ((m * q ^ k) ^ c / c.factorial) *
          ((m * q ^ c) ^ j / j.factorial) := e4.symm
      _ ≤ (n.choose k * (q ^ k) ^ k) * ((n - k).choose c * (q ^ k) ^ c) *
          ((n - k - c).choose j * (q ^ c) ^ j) := by
          apply mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
            (by positivity)
      _ = _ := by ring
  calc (1 / 4) * Real.exp (-5) / (k * c * j) * (Real.exp 1 * U / k) ^ k *
        (Real.exp 1 * U / c) ^ c * (Real.exp 1 * μ / j) ^ j * Real.exp (-(U + 2 * μ))
      = ((1 / 2 : ℝ) * (U ^ k * U ^ c * μ ^ j) *
          (1 / (Real.exp 3 * (k * c * j) * ((k / Real.exp 1) ^ k * (c / Real.exp 1) ^ c *
            (j / Real.exp 1) ^ j)))) * ((1 / 2) * Real.exp (-(U + 2 * μ) - 2)) := by
        have h1 : (Real.exp 1 * U / k) ^ k = U ^ k / (k / Real.exp 1) ^ k := by
          simp only [div_pow, mul_pow]; field_simp
        have h2 : (Real.exp 1 * U / c) ^ c = U ^ c / (c / Real.exp 1) ^ c := by
          simp only [div_pow, mul_pow]; field_simp
        have h3 : (Real.exp 1 * μ / j) ^ j = μ ^ j / (j / Real.exp 1) ^ j := by
          simp only [div_pow, mul_pow]; field_simp
        rw [h1, h2, h3, show Real.exp (-5) = Real.exp (-3) * Real.exp (-2) by
          rw [← Real.exp_add]; norm_num, Real.exp_sub, Real.exp_neg, Real.exp_neg,
          Real.exp_neg]
        have hK : (k / Real.exp 1) ^ k ≠ 0 := by positivity
        have hC : (c / Real.exp 1) ^ c ≠ 0 := by positivity
        have hJ : (j / Real.exp 1) ^ j ≠ 0 := by positivity
        have he3 : Real.exp 3 ≠ 0 := by positivity
        generalize (k / Real.exp 1) ^ k = K at hK ⊢
        generalize (c / Real.exp 1) ^ c = C' at hC ⊢
        generalize (j / Real.exp 1) ^ j = J' at hJ ⊢
        field_simp
        norm_num
    _ ≤ ((1 / 2 : ℝ) * (U ^ k * U ^ c * μ ^ j) *
          (1 / (k.factorial * c.factorial * j.factorial))) *
          (iota q k c j * e0 q k c j ^ (n - (k + c + j))) := by
        have hA : 0 ≤ (1 / 2 : ℝ) * (U ^ k * U ^ c * μ ^ j) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfac hA)
          (mul_le_mul hι he0 (by positivity) (by linarith)) (by positivity)
          (mul_nonneg hA (by positivity))
    _ ≤ (n.choose k * (n - k).choose c * (n - k - c).choose j *
          ((q ^ k) ^ k * (q ^ k) ^ c * (q ^ c) ^ j)) *
          (iota q k c j * e0 q k c j ^ (n - (k + c + j))) := by
        have hX : 0 ≤ iota q k c j * e0 q k c j ^ (n - (k + c + j)) := by
          have := F.e0_pos; have : (0 : ℝ) ≤ iota q k c j := by linarith
          positivity
        exact mul_le_mul_of_nonneg_right (by rw [mul_one_div]; exact key) hX
    _ = _ := by ring

/-- Step B: the exponent. -/
lemma s052b_EW_ge_exp (hsq : 8 * M ^ 2 * L ^ 2 ≤ n) (hj1 : (n : ℝ) * q ^ j ≤ 1)
    {γ β A y δ : ℝ} (hUγ : (n : ℝ) * q ^ k = γ * L) (hμβ : (n : ℝ) * q ^ c = β * L)
    (hγ0 : 0 < γ) (hβ0 : 0 < β) (hAγ : |1 + Real.log γ| ≤ A) (hAβ : |1 + Real.log β| ≤ A)
    (hy0 : 0 ≤ y) (hky : L - y ≤ k) (hcy : L - y ≤ c) (hjL : L ≤ j) (hjL' : (j : ℝ) ≤ L + 1)
    (hδ : δ ≤ (2 + 2 * Real.log γ - γ) + (1 + Real.log β - 2 * β)) :
    Real.exp (δ * L - (2 * y + 2) * A - 3 * Real.log (L + 1) - 11) ≤ s052bEW q n k c j := by
  refine le_trans ?_ (s052b_EW_ge_P F hsq hj1)
  have hn := F.npos
  have hL := F.L1
  have hL16 := F.hL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast F.hk
  have hc0 : (0 : ℝ) < c := by exact_mod_cast F.hk.trans F.hkc
  have hj0 : (0 : ℝ) < j := by exact_mod_cast F.hk.trans F.hkj
  rw [hUγ, hμβ]
  set U : ℝ := γ * L with hU
  set μ : ℝ := β * L with hμ
  have hU0 : 0 < U := by positivity
  have hμ0 : 0 < μ := by positivity
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hAγ
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hUL : Real.log U = Real.log γ + Real.log L := by
    rw [hU, Real.log_mul hγ0.ne' (by linarith)]
  have hμL : Real.log μ = Real.log β + Real.log L := by
    rw [hμ, Real.log_mul hβ0.ne' (by linarith)]
  have hlogL1 : Real.log (L + 1) ≤ Real.log L + 1 / L := by
    have e : L + 1 = L * (1 + 1 / L) := by field_simp
    have h2 := Real.log_le_sub_one_of_pos (x := 1 + 1 / L) (by positivity)
    rw [e, Real.log_mul (by linarith) (by positivity)]
    linarith
  have hlogL0 : Real.log L ≤ Real.log (L + 1) := Real.log_le_log (by linarith) (by linarith)
  have hkL : (k : ℝ) ≤ L := F.hkL
  have hcL : (c : ℝ) ≤ L + 1 := F.hc1
  -- the logarithms of the three bases
  have lk : 1 + Real.log γ ≤ Real.log (Real.exp 1 * U / k) := by
    rw [Real.log_div (x := Real.exp 1 * U) (y := k) (by positivity) hk0.ne',
      Real.log_mul (by positivity) hU0.ne',
      Real.log_exp, hUL]
    linarith [Real.log_le_log hk0 hkL]
  have lc : 1 + Real.log γ - 1 / L ≤ Real.log (Real.exp 1 * U / c) := by
    rw [Real.log_div (x := Real.exp 1 * U) (y := c) (by positivity) hc0.ne',
      Real.log_mul (by positivity) hU0.ne',
      Real.log_exp, hUL]
    linarith [Real.log_le_log hc0 hcL]
  have lj : 1 + Real.log β - 1 / L ≤ Real.log (Real.exp 1 * μ / j) := by
    rw [Real.log_div (x := Real.exp 1 * μ) (y := j) (by positivity) hj0.ne',
      Real.log_mul (by positivity) hμ0.ne', Real.log_exp, hμL]
    linarith [Real.log_le_log hj0 hjL']
  have hLinv : 0 < 1 / L := by positivity
  -- products `(L - r) (1 + log ·) ≤ … A`
  have prod : ∀ a b B : ℝ, |a| ≤ B → |b| ≤ A → a * b ≤ B * A := by
    intro a b B ha hb
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have pk := prod (L - k) (1 + Real.log γ) y (abs_le.2 ⟨by linarith, by linarith⟩) hAγ
  have pc := prod (L - c) (1 + Real.log γ) (y + 1) (abs_le.2 ⟨by linarith, by linarith⟩) hAγ
  have pj := prod (L - j) (1 + Real.log β) 1 (abs_le.2 ⟨by linarith, by linarith⟩) hAβ
  -- the terms
  have tk : L * (1 + Real.log γ) - y * A ≤ k * Real.log (Real.exp 1 * U / k) := by
    have h1 : (k : ℝ) * (1 + Real.log γ) ≤ k * Real.log (Real.exp 1 * U / k) :=
      mul_le_mul_of_nonneg_left lk hk0.le
    nlinarith
  have tc : L * (1 + Real.log γ) - (y + 1) * A - 2 ≤ c * Real.log (Real.exp 1 * U / c) := by
    have h1 : (c : ℝ) * (1 + Real.log γ - 1 / L) ≤ c * Real.log (Real.exp 1 * U / c) :=
      mul_le_mul_of_nonneg_left lc hc0.le
    have h2 : (c : ℝ) * (1 / L) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have tj : L * (1 + Real.log β) - A - 2 ≤ j * Real.log (Real.exp 1 * μ / j) := by
    have h1 : (j : ℝ) * (1 + Real.log β - 1 / L) ≤ j * Real.log (Real.exp 1 * μ / j) :=
      mul_le_mul_of_nonneg_left lj hj0.le
    have h2 : (j : ℝ) * (1 / L) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have tlog : Real.log (k * c * j) ≤ 3 * Real.log (L + 1) := by
    rw [Real.log_mul (by positivity) hj0.ne', Real.log_mul hk0.ne' hc0.ne']
    have := Real.log_le_log hk0 (by linarith : (k : ℝ) ≤ L + 1)
    have := Real.log_le_log hc0 hcL
    have := Real.log_le_log hj0 hjL'
    linarith
  -- assemble
  have hQ : δ * L - (2 * y + 2) * A - 3 * Real.log (L + 1) - 11 ≤
      Real.log (1 / 4) - 5 - Real.log (k * c * j) + k * Real.log (Real.exp 1 * U / k) +
        c * Real.log (Real.exp 1 * U / c) + j * Real.log (Real.exp 1 * μ / j) -
        (U + 2 * μ) := by
    have h4 : Real.log (1 / 4) ≥ -1.4 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith
    have p1 : δ * L ≤ ((2 + 2 * Real.log γ - γ) + (1 + Real.log β - 2 * β)) * L :=
      mul_le_mul_of_nonneg_right hδ (by linarith)
    have e1 : ((2 + 2 * Real.log γ - γ) + (1 + Real.log β - 2 * β)) * L =
        2 * (L * (1 + Real.log γ)) + L * (1 + Real.log β) - (U + 2 * μ) := by
      rw [hU, hμ]; ring
    linarith
  have hexp : ∀ (r : ℕ) (B : ℝ), 0 < B → Real.exp (r * Real.log B) = B ^ r := fun r B hB => by
    rw [← Real.log_pow, Real.exp_log (pow_pos hB r)]
  calc Real.exp (δ * L - (2 * y + 2) * A - 3 * Real.log (L + 1) - 11)
      ≤ Real.exp (Real.log (1 / 4) - 5 - Real.log (k * c * j) + k * Real.log (Real.exp 1 * U / k) +
        c * Real.log (Real.exp 1 * U / c) + j * Real.log (Real.exp 1 * μ / j) -
        (U + 2 * μ)) := Real.exp_le_exp.2 hQ
    _ = _ := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub,
          Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4),
          Real.exp_log (by positivity : (0 : ℝ) < k * c * j),
          hexp k _ (by positivity), hexp c _ (by positivity), hexp j _ (by positivity),
          Real.exp_neg (U + 2 * μ)]
        field_simp
        rw [← Real.exp_add]; norm_num

end l46

end Modal.S052B
