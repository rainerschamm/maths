import Maths.Statements.S201Sum

/-!
# S201(a) (monograph Lemma 10.45(a), `lem:near-kernels-explicit`): an explicit bound for
near-kernels

For an integer `κ ≥ 1`,
`E*(κ) = ∑_{b=1}^{κ} C(κ,b) 2^{-b²} (1 - 2^{-b} + 4^{-b})^{κ-b}` (`s201E`), the expected number
of sets `B'` as in condition (E4) of Theorem 199 among `κ` points with independent fair arrows.

**Lemma 201(a).** `E*(κ) ≤ 1/10` for every `κ ≥ 2^30`. — `S201a`.

**Proof, and how it differs from the book's.** With `x = κ 2^{-b}` and `δ_b = κ 4^{-b} + b 2^{-b}`
every term is at most `x^b/b! · e^{-x+δ_b}` (`s201_T_le`, as in the book). The book splits the
`b` into `b = 1`, large (`b ≥ L + 1`), small (`b ≤ L - 2 log L`) and middle `b`, `L = log₂ κ`.
Here the split is by `u = x/b` instead:
* `b = 1`: at most `32/κ` (`s201_T_one`);
* `b ≥ 2`, `u ≥ 20`: at most `(1/400)^b` (`s201_T_small`; `b! ≥ (b/e)^b`);
* `b ≥ 2`, `u < 20` (the book's middle and large `b` together): then `b ≥ 22`, `δ_b ≤ 1/9000`,
  and by Stirling's bound (`Stirling.le_factorial_stirling`) the term is at most
  `1.0002 φ(u)^{22}/√(2π·22)` with `φ(u) = u e^{1-u}` (`s201_T_middle`); the sum of the
  `φ(u_b)^{22}` is at most `1.0915` (`s201_sum_phi`, `Maths/Statements/S201Sum.lean`, an analytic
  bound in place of the book's computed `S(21) ≤ 1.0196`).
All in all `E*(κ) ≤ 0.0930 < 1/10` (the book: `0.0889`).

**Not formalised.** Part (b) (Theorems 199(c) and 200 for `k ≥ 2^38`): it is a list of the
conditions "for large `k`" in the proof of Theorem 199(c), whose construction is not formalised
(see `Maths/Statements/S199LemmaA.lean`). That `E*(κ)` bounds the probability that a set as in
(E4) exists is `s201_pr_E4` in `Maths/Statements/S201E4.lean`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Real Finset

/-- The term of `b` in `E*(κ)`. -/
noncomputable def s201T (κ b : ℕ) : ℝ :=
  (κ.choose b : ℝ) * (1 / 2) ^ (b ^ 2) * (1 - (1 / 2) ^ b + (1 / 4) ^ b) ^ (κ - b)

/-- `E*(κ) = ∑_{b=1}^{κ} C(κ,b) 2^{-b²} (1 - 2^{-b} + 4^{-b})^{κ-b}`. -/
noncomputable def s201E (κ : ℕ) : ℝ := ∑ b ∈ Icc 1 κ, s201T κ b

lemma s201_T_nonneg (κ b : ℕ) : 0 ≤ s201T κ b := by
  unfold s201T
  have : (1 / 4 : ℝ) ^ b ≥ 0 := by positivity
  have : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ b + (1 / 4) ^ b := by linarith
  positivity

/-- **The general bound**: `T_b ≤ x^b/b! · e^{-x+δ}`, `x = κ 2^{-b}`, `δ = κ 4^{-b} + b 2^{-b}`. -/
lemma s201_T_le {κ b : ℕ} (hbk : b ≤ κ) :
    s201T κ b ≤ ((κ : ℝ) * (1 / 2) ^ b) ^ b / b.factorial *
      exp (-((κ : ℝ) * (1 / 2) ^ b) + ((κ : ℝ) * (1 / 4) ^ b + b * (1 / 2) ^ b)) := by
  unfold s201T
  set h := (1 / 2 : ℝ) ^ b with hh
  set f := (1 / 4 : ℝ) ^ b with hf
  have hf0 : 0 ≤ f := by positivity
  have hfh : f ≤ h := by
    rw [hf, hh]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) b
  have hh1 : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbase0 : 0 ≤ 1 - h + f := by linarith
  have h1 : (κ.choose b : ℝ) ≤ (κ : ℝ) ^ b / b.factorial := Nat.choose_le_pow_div b κ
  have h2 : (κ : ℝ) ^ b * (1 / 2) ^ (b ^ 2) = ((κ : ℝ) * h) ^ b := by
    rw [mul_pow, hh, ← pow_mul, sq]
  have h3 : (1 - h + f) ^ (κ - b) ≤
      exp (-((κ : ℝ) * h) + ((κ : ℝ) * f + b * h)) := by
    have e1 : 1 - h + f ≤ exp (-(h - f)) := by
      have := add_one_le_exp (-(h - f)); linarith
    have e2 : (1 - h + f) ^ (κ - b) ≤ exp (-(h - f)) ^ (κ - b) :=
      pow_le_pow_left₀ hbase0 e1 _
    refine e2.trans ?_
    rw [← exp_natCast_mul]
    apply exp_le_exp.2
    rw [Nat.cast_sub hbk]
    have : 0 ≤ f * b := by positivity
    nlinarith
  have hp2 : (0 : ℝ) ≤ (1 / 2) ^ (b ^ 2) := by positivity
  calc (κ.choose b : ℝ) * (1 / 2) ^ (b ^ 2) * (1 - h + f) ^ (κ - b)
      ≤ (κ : ℝ) ^ b / b.factorial * (1 / 2) ^ (b ^ 2) *
          exp (-((κ : ℝ) * h) + ((κ : ℝ) * f + b * h)) := by gcongr
    _ = ((κ : ℝ) * h) ^ b / b.factorial *
          exp (-((κ : ℝ) * h) + ((κ : ℝ) * f + b * h)) := by
        rw [← h2]; ring

/-- `b = 1`: `T_1 ≤ 32/κ`. -/
lemma s201_T_one {κ : ℕ} (hκ : 1 ≤ κ) : s201T κ 1 ≤ 32 / κ := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  refine (s201_T_le hκ).trans ?_
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hexp : exp (-(κ * (1 / 2 : ℝ)) + (κ * (1 / 4) + 1 * (1 / 2))) =
      exp (1 / 2) / exp (κ / 4) := by
    rw [← exp_sub]; congr 1; ring
  rw [hexp]
  have hq := quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ κ / 4)
  have he := s201_exp_half_le
  have hpos : 0 < exp ((κ : ℝ) / 4) := exp_pos _
  rw [mul_div_assoc', div_le_div_iff₀ hpos hκ0]
  nlinarith [exp_pos (1 / 2 : ℝ)]

lemma s201_exp_nine : (8000 : ℝ) ≤ exp 9 := by
  have h := exp_one_gt_d9
  have : exp 9 = exp 1 ^ 9 := by rw [← exp_natCast_mul]; norm_num
  rw [this]
  calc (8000 : ℝ) ≤ 2.7182818283 ^ 9 := by norm_num
    _ ≤ exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h.le 9

/-- `u e^{-u/2} ≤ 20 e^{-10}` for `u ≥ 20`. -/
lemma s201_u_exp {u : ℝ} (hu : 20 ≤ u) : u * exp (-(u / 2)) ≤ 20 * exp (-10) := by
  have h1 : exp (-10) = exp (-(u / 2)) * exp ((u - 20) / 2) := by rw [← exp_add]; ring_nf
  have h2 := add_one_le_exp ((u - 20) / 2)
  have hp : 0 < exp (-(u / 2)) := exp_pos _
  rw [h1]
  nlinarith

/-- `b ≥ 2` and `x ≥ 20 b`: `T_b ≤ (1/400)^b`. -/
lemma s201_T_small {κ b : ℕ} (hb : 2 ≤ b) (hbk : b ≤ κ)
    (hu : 20 * (b : ℝ) ≤ κ * (1 / 2) ^ b) : s201T κ b ≤ (1 / 400) ^ b := by
  set x := (κ : ℝ) * (1 / 2) ^ b with hx
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hh4 : (1 / 2 : ℝ) ^ b ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
      _ = 1 / 4 := by norm_num
  have hδ : (κ : ℝ) * (1 / 4) ^ b + b * (1 / 2) ^ b ≤ x / 2 := by
    have : (κ : ℝ) * (1 / 4) ^ b = x * (1 / 2) ^ b := by
      rw [hx, mul_assoc, ← mul_pow]; norm_num
    rw [this]
    have hx0 : 0 ≤ x := by positivity
    nlinarith
  refine (s201_T_le hbk).trans ?_
  -- `1/b! ≤ e^b / b^b`
  have hfac : (1 : ℝ) / b.factorial ≤ exp b / (b : ℝ) ^ b := by
    have := pow_div_factorial_le_exp (b : ℝ) hb0.le b
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  set u := x / b with hudef
  have hu20 : 20 ≤ u := by rw [hudef, le_div_iff₀ hb0]; linarith
  have hxu : x = u * b := by rw [hudef]; field_simp
  have key : exp 1 * u * exp (-(u / 2)) ≤ 1 / 400 := by
    have h1 := s201_u_exp hu20
    have h2 : exp 1 * exp (-10) = 1 / exp 9 := by
      rw [← exp_add, show (1 : ℝ) + -10 = -9 by norm_num, exp_neg, one_div]
    have h3 := s201_exp_nine
    have h4 : exp 1 * (u * exp (-(u / 2))) ≤ exp 1 * (20 * exp (-10)) :=
      mul_le_mul_of_nonneg_left h1 (exp_pos 1).le
    have h5 : exp 1 * (20 * exp (-10)) ≤ 1 / 400 := by
      rw [show exp 1 * (20 * exp (-10)) = 20 * (exp 1 * exp (-10)) by ring, h2]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hx0 : 0 ≤ x := by positivity
  calc x ^ b / b.factorial * exp (-x + ((κ : ℝ) * (1 / 4) ^ b + b * (1 / 2) ^ b))
      ≤ x ^ b * (exp b / (b : ℝ) ^ b) * exp (-(x / 2)) := by
        rw [div_eq_mul_one_div (x ^ b)]
        gcongr
        linarith
    _ = (exp 1 * u * exp (-(u / 2))) ^ b := by
        have e1 : exp 1 ^ b = exp b := by rw [← exp_natCast_mul, mul_one]
        have e2 : exp (-(u / 2)) ^ b = exp (-(x / 2)) := by
          rw [← exp_natCast_mul, hxu]; ring_nf
        have e3 : u ^ b = x ^ b / (b : ℝ) ^ b := by rw [hudef, div_pow]
        rw [mul_pow (exp 1 * u), mul_pow (exp 1), e1, e2, e3]
        field_simp
    _ ≤ (1 / 400) ^ b := pow_le_pow_left₀ (by positivity) key b

/-- `b ≥ 22` when `κ ≥ 2^30` and `x < 20 b`. -/
lemma s201_b_ge {κ b : ℕ} (hκ : 2 ^ 30 ≤ κ) (hu : (κ : ℝ) * (1 / 2) ^ b < 20 * b) : 22 ≤ b := by
  by_contra h
  push Not at h
  have h1 : (κ : ℝ) < 20 * b * 2 ^ b := by
    have hp : (1 / 2 : ℝ) ^ b * 2 ^ b = 1 := by rw [← mul_pow]; norm_num
    have := mul_lt_mul_of_pos_right hu (pow_pos (two_pos : (0 : ℝ) < 2) b)
    rwa [mul_assoc, hp, mul_one] at this
  have h2 : 20 * b * 2 ^ b ≤ 20 * 21 * 2 ^ 21 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : (κ : ℝ) < 20 * 21 * 2 ^ 21 := by
    calc (κ : ℝ) < 20 * b * 2 ^ b := h1
      _ ≤ 20 * 21 * 2 ^ 21 := by exact_mod_cast h2
  have h4 : (2 : ℝ) ^ 30 ≤ κ := by exact_mod_cast hκ
  norm_num at h3 h4
  linarith

/-- `b 2^{22} ≤ 22 · 2^b` for `b ≥ 22`. -/
lemma s201_b_pow {b : ℕ} (hb : 22 ≤ b) : b * 2 ^ 22 ≤ 22 * 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    calc (b + 1) * 2 ^ 22 ≤ 2 * (b * 2 ^ 22) := by nlinarith
      _ ≤ 2 * (22 * 2 ^ b) := Nat.mul_le_mul_left 2 ih
      _ = 22 * 2 ^ (b + 1) := by ring

/-- The middle terms: `b ≥ 2`, `x < 20 b`, `κ ≥ 2^30`. -/
lemma s201_T_middle {κ b : ℕ} (hκ : 2 ^ 30 ≤ κ) (hb : 2 ≤ b) (hbk : b ≤ κ)
    (hu : (κ : ℝ) * (1 / 2) ^ b < 20 * b) :
    s201T κ b ≤ 10002 / 10000 / (47 / 4) * s201φ ((κ : ℝ) * (1 / 2) ^ b / b) ^ 22 := by
  have hb22 := s201_b_ge hκ hu
  set x := (κ : ℝ) * (1 / 2) ^ b with hx
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hx0 : 0 < x := by positivity
  -- `δ ≤ 1/9000`
  have hδ : (κ : ℝ) * (1 / 4) ^ b + b * (1 / 2) ^ b ≤ 1 / 9000 := by
    have e1 : (κ : ℝ) * (1 / 4) ^ b = x * (1 / 2) ^ b := by
      rw [hx, mul_assoc, ← mul_pow]; norm_num
    have e2 : (b : ℝ) * (1 / 2) ^ b ≤ 22 * (1 / 2) ^ 22 := by
      have h := s201_b_pow hb22
      have h' : (b : ℝ) * 2 ^ 22 ≤ 22 * 2 ^ b := by exact_mod_cast h
      have hp : (1 / 2 : ℝ) ^ b * 2 ^ b = 1 := by rw [← mul_pow]; norm_num
      have hp2 : (1 / 2 : ℝ) ^ 22 * 2 ^ 22 = 1 := by rw [← mul_pow]; norm_num
      have hq : 0 < (1 / 2 : ℝ) ^ b * (1 / 2) ^ 22 := by positivity
      nlinarith
    rw [e1]
    have hh0 : 0 ≤ (1 / 2 : ℝ) ^ b := by positivity
    have : x * (1 / 2) ^ b ≤ 20 * (b * (1 / 2) ^ b) := by nlinarith
    norm_num at e2 ⊢
    nlinarith
  have hexpδ : exp ((κ : ℝ) * (1 / 4) ^ b + b * (1 / 2) ^ b) ≤ 10002 / 10000 := by
    refine (exp_le_exp.2 hδ).trans ?_
    have h := add_one_le_exp (-(1 / 9000 : ℝ))
    have h2 : exp (1 / 9000 : ℝ) * exp (-(1 / 9000)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (1 / 9000 : ℝ)]
  -- Stirling
  have hst := Stirling.le_factorial_stirling b
  have hsq : (47 / 4 : ℝ) ≤ √(2 * π * b) := by
    rw [show (47 / 4 : ℝ) = √((47 / 4) ^ 2) by rw [sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    have := pi_gt_d2
    have : (22 : ℝ) ≤ b := by exact_mod_cast hb22
    nlinarith
  have hfac : (47 / 4 : ℝ) * ((b : ℝ) / exp 1) ^ b ≤ b.factorial :=
    le_trans (mul_le_mul_of_nonneg_right hsq (by positivity)) hst
  set u := x / b with hudef
  have hxu : x = u * b := by rw [hudef]; field_simp
  have hu0 : 0 < u := by positivity
  refine (s201_T_le hbk).trans ?_
  rw [← hx, exp_add]
  have hφ1 := s201_phi_le_one u
  have hφ0 := (s201_phi_pos hu0).le
  have hpowb : s201φ u ^ b ≤ s201φ u ^ 22 := pow_le_pow_of_le_one hφ0 hφ1 hb22
  have hmain : x ^ b / b.factorial * exp (-x) ≤ s201φ u ^ b / (47 / 4) := by
    have hbe : 0 < ((b : ℝ) / exp 1) ^ b := by positivity
    have h1 : x ^ b / b.factorial ≤ x ^ b / ((47 / 4) * ((b : ℝ) / exp 1) ^ b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    have h2 : x ^ b / ((47 / 4) * ((b : ℝ) / exp 1) ^ b) * exp (-x) =
        s201φ u ^ b / (47 / 4) := by
      have e1 : ((b : ℝ) / exp 1) ^ b = (b : ℝ) ^ b / exp b := by
        rw [div_pow, ← exp_natCast_mul, mul_one]
      have e2 : s201φ u ^ b = x ^ b / (b : ℝ) ^ b * exp b * exp (-x) := by
        unfold s201φ
        rw [mul_pow, ← exp_natCast_mul, hudef, div_pow, mul_assoc, ← exp_add]
        congr 2
        field_simp
        ring
      rw [e1, e2]
      field_simp
    calc x ^ b / b.factorial * exp (-x)
        ≤ x ^ b / ((47 / 4) * ((b : ℝ) / exp 1) ^ b) * exp (-x) := by gcongr
      _ = _ := h2
  calc x ^ b / b.factorial * (exp (-x) * exp ((κ : ℝ) * (1 / 4) ^ b + b * (1 / 2) ^ b))
      = (x ^ b / b.factorial * exp (-x)) *
          exp ((κ : ℝ) * (1 / 4) ^ b + b * (1 / 2) ^ b) := by ring
    _ ≤ (s201φ u ^ b / (47 / 4)) * (10002 / 10000) := by
        gcongr
    _ ≤ (s201φ u ^ 22 / (47 / 4)) * (10002 / 10000) := by gcongr
    _ = _ := by ring

/-- **Lemma 201(a)**: `E*(κ) ≤ 1/10` for every `κ ≥ 2^30`. -/
theorem S201a {κ : ℕ} (hκ : 2 ^ 30 ≤ κ) : s201E κ ≤ 1 / 10 := by
  classical
  have hκ1 : 1 ≤ κ := le_trans (by norm_num) hκ
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ1
  set c : ℝ := 10002 / 10000 / (47 / 4) with hc
  let u : ℕ → ℝ := fun b => (κ : ℝ) * (1 / 2) ^ b / (max b 1 : ℕ)
  have hu_eq : ∀ b, 1 ≤ b → u b = (κ : ℝ) * (1 / 2) ^ b / b := fun b hb => by
    simp only [u, max_eq_left hb]
  have hupos : ∀ b, 0 < u b := fun b => by
    have : (0 : ℝ) < (max b 1 : ℕ) := by exact_mod_cast (by omega : 0 < max b 1)
    positivity
  have hudec : ∀ b, 1 ≤ b → u (b + 1) ≤ u b / 2 := by
    intro b hb
    rw [hu_eq b hb, hu_eq (b + 1) (by omega)]
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    set y := (κ : ℝ) * (1 / 2) ^ b with hy
    have hy0 : 0 ≤ y := by positivity
    have e : (κ : ℝ) * (1 / 2) ^ (b + 1) = y / 2 := by rw [pow_succ, hy]; ring
    rw [e]
    push_cast
    rw [div_div, div_div]
    apply div_le_div_of_nonneg_left hy0 (by positivity)
    linarith
  -- the split of the sum
  let P : ℕ → Prop := fun b => 20 * (b : ℝ) ≤ κ * (1 / 2) ^ b
  have hsplit : s201E κ = s201T κ 1 +
      (∑ b ∈ ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter P, s201T κ b +
       ∑ b ∈ ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter (fun b => ¬ P b), s201T κ b) := by
    unfold s201E
    have e1 := sum_filter_add_sum_filter_not (Icc 1 κ) (fun b => b = 1) (s201T κ)
    have e2 := sum_filter_add_sum_filter_not ((Icc 1 κ).filter (fun b => ¬ b = 1)) P (s201T κ)
    have : (Icc 1 κ).filter (fun b => b = 1) = {1} := by
      ext b; simp only [mem_filter, mem_Icc, mem_singleton]; omega
    rw [this, sum_singleton] at e1
    rw [← e1, e2]
  have hA : s201T κ 1 ≤ 32 / 2 ^ 30 := by
    refine (s201_T_one hκ1).trans ?_
    have hκ' : (2 : ℝ) ^ 30 ≤ κ := by exact_mod_cast hκ
    gcongr
  have hB : ∑ b ∈ ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter P, s201T κ b ≤
      (1 / 400) ^ 2 / (1 - 1 / 400) := by
    have hle : ∀ b ∈ ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter P,
        s201T κ b ≤ (1 / 400 : ℝ) ^ b := by
      intro b hb
      obtain ⟨hb1, hP⟩ := mem_filter.1 hb
      obtain ⟨hb2, hb3⟩ := mem_filter.1 hb1
      rw [mem_Icc] at hb2
      exact s201_T_small (by omega) hb2.2 hP
    have hsub : ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter P ⊆ Ico 2 (κ + 1) := by
      intro b hb
      obtain ⟨hb1, -⟩ := mem_filter.1 hb
      obtain ⟨hb2, hb3⟩ := mem_filter.1 hb1
      rw [mem_Icc] at hb2
      exact mem_Ico.2 ⟨by omega, by omega⟩
    calc _ ≤ ∑ b ∈ ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter P, (1 / 400 : ℝ) ^ b :=
          sum_le_sum hle
      _ ≤ ∑ b ∈ Ico 2 (κ + 1), (1 / 400 : ℝ) ^ b :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ _ := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  have hD : ∑ b ∈ ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter (fun b => ¬ P b), s201T κ b ≤
      c * (10915 / 10000) := by
    have hle : ∀ b ∈ ((Icc 1 κ).filter (fun b => ¬ b = 1)).filter (fun b => ¬ P b),
        s201T κ b ≤ c * s201φ (u b) ^ 22 := by
      intro b hb
      obtain ⟨hb1, hP⟩ := mem_filter.1 hb
      obtain ⟨hb2, hb3⟩ := mem_filter.1 hb1
      rw [mem_Icc] at hb2
      have h3 : (κ : ℝ) * (1 / 2) ^ b < 20 * b := lt_of_not_ge hP
      have := s201_T_middle hκ (by omega) hb2.2 h3
      rw [← hu_eq b hb2.1] at this
      exact this
    have hc0 : 0 ≤ c := by rw [hc]; norm_num
    refine (sum_le_sum hle).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    refine (s201_sum_phi u hupos hudec _ fun b hb => ?_).trans s201_sum_phi_num
    exact (mem_Icc.1 (mem_filter.1 (mem_filter.1 hb).1).1).1
  have hnum : (32 : ℝ) / 2 ^ 30 + ((1 / 400) ^ 2 / (1 - 1 / 400) + c * (10915 / 10000)) <
      1 / 10 := by
    rw [hc]; norm_num
  rw [hsplit]
  linarith

end Modal
