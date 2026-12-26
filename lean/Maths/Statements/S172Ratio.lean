import Maths.Statements.S172Moment

/-!
# S172, the second-moment ratio (monograph Theorem 10.21, `thm:almost-no-axiom-frames`, Step 1)

Notation of `S172Moment.lean`: `q = 2^{-t}`, `α = 1 - q(1-q)`, `n = k - t`, `ρ = t²/(k-t)`.

* `s172_ratio_le`: for `2t ≤ k`, `1 ≤ t`,
  `R ≤ 1/(C(k,t) α^n) + α^{-2t} ∑_{i<t} ρ^i exp(2k 2^{-(2t-i)})`.
  (The book: `c_i ≤ (t²/(d-2t))^i` and the ratio of the pair probability to `Pr(G1)²` at most
  `ρ' exp(ω' 2^{i-t})`; here `c_i ≤ (t²/(k-t))^i` and `1 - 2β + x ≤ α² e^{2x}`.)
* Real helpers: `s172_one_sub_pow_le` (`(1 - 1/M)^n ≤ 2^{-⌊n/M⌋}`), `s172_exp_le_eight`
  (`e^x ≤ 8^m` for `x ≤ 2m`), `s172_one_sub_pow_ge` (`(1-q)^n ≥ e^{-2qn}` for `q ≤ 1/2`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real

/-- `(1 - 1/M)^n ≤ 2^{-⌊n/M⌋}`. -/
lemma s172_one_sub_pow_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    (1 - 1 / (M : ℝ)) ^ n ≤ (1 / 2 : ℝ) ^ (n / M) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : 0 ≤ 1 - 1 / (M : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hM'
  have h1 : 1 - 1 / (M : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith
  have hbase : (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
    have := Real.one_sub_div_pow_le_exp_neg (n := M) (t := 1) hM'
    refine this.trans ?_
    have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  calc (1 - 1 / (M : ℝ)) ^ n ≤ (1 - 1 / (M : ℝ)) ^ (M * (n / M)) :=
        pow_le_pow_of_le_one h0 h1 (Nat.mul_div_le n M)
    _ = ((1 - 1 / (M : ℝ)) ^ M) ^ (n / M) := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (n / M) := pow_le_pow_left₀ (pow_nonneg h0 _) hbase _

/-- `e^x ≤ 8^m` for `x ≤ 2m`. -/
lemma s172_exp_le_eight {x : ℝ} {m : ℕ} (h : x ≤ 2 * m) : exp x ≤ (8 : ℝ) ^ m := by
  have he : exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [this]
    have h0 : 0 < exp 1 := exp_pos 1
    nlinarith
  calc exp x ≤ exp (2 * m) := exp_le_exp.2 h
    _ = exp 2 ^ m := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ 8 ^ m := pow_le_pow_left₀ (exp_pos 2).le he _

/-- `(1 - q)^n ≥ e^{-2qn}` for `0 ≤ q ≤ 1/2`. -/
lemma s172_one_sub_pow_ge {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    exp (-(2 * q * n)) ≤ (1 - q) ^ n := by
  have hb : exp (-(2 * q)) ≤ 1 - q := by
    have h1 : 1 + 2 * q ≤ exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]
    have h2 : exp (-(2 * q)) ≤ 1 / (1 + 2 * q) := by
      rw [exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by linarith) h1
    have h3 : 1 / (1 + 2 * q) ≤ 1 - q := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  calc exp (-(2 * q * n)) = exp (-(2 * q)) ^ n := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ (1 - q) ^ n := pow_le_pow_left₀ (exp_pos _).le hb _

/-! ## The ratio -/

/-- `C(t,i) C(k-t,t-i) (k-t)^i ≤ t^{2i} C(k,t)`. -/
lemma s172_choose_ratio {k t i : ℕ} (hi : i ≤ t) (htk : t < k) :
    (t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) ≤
      ((t : ℝ) ^ 2 / (k - t : ℕ)) ^ i * (k.choose t : ℝ) := by
  have hkt : (0 : ℝ) < (k - t : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt htk
  have h1 : (t.choose i : ℝ) ≤ (t : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow t i
  have h2 : ((k - t).choose (t - i) : ℝ) ≤ ((k - t : ℕ) : ℝ) ^ (t - i) / (t - i).factorial :=
    Nat.choose_le_pow_div (t - i) (k - t)
  have h3 : ((k + 1 - t : ℕ) : ℝ) ^ t / t.factorial ≤ (k.choose t : ℝ) := Nat.pow_le_choose t k
  have h4 : ((k - t : ℕ) : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hfac : (t.factorial : ℝ) = (t - i).factorial * t.descFactorial i := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hi).symm
  have hdesc : (t.descFactorial i : ℝ) ≤ (t : ℝ) ^ i := by
    exact_mod_cast Nat.descFactorial_le_pow t i
  have hf0 : (0 : ℝ) < (t - i).factorial := by exact_mod_cast Nat.factorial_pos _
  have hd0 : (0 : ℝ) ≤ t.descFactorial i := by positivity
  -- `(k-t)^t ≤ t! C(k,t)`
  have h5 : ((k - t : ℕ) : ℝ) ^ t ≤ t.factorial * (k.choose t : ℝ) := by
    have := (div_le_iff₀' (by exact_mod_cast Nat.factorial_pos t : (0 : ℝ) < t.factorial)).1 h3
    exact (pow_le_pow_left₀ hkt.le h4 t).trans this
  have hsplit : ((k - t : ℕ) : ℝ) ^ t = ((k - t : ℕ) : ℝ) ^ (t - i) * ((k - t : ℕ) : ℝ) ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, ← pow_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * ((k - t : ℕ) : ℝ) ^ i
      ≤ (t : ℝ) ^ i * (((k - t : ℕ) : ℝ) ^ (t - i) / (t - i).factorial) *
          ((k - t : ℕ) : ℝ) ^ i := by gcongr
    _ = (t : ℝ) ^ i * ((k - t : ℕ) : ℝ) ^ t / (t - i).factorial := by rw [hsplit]; ring
    _ ≤ (t : ℝ) ^ i * (t.factorial * (k.choose t : ℝ)) / (t - i).factorial := by gcongr
    _ = (t : ℝ) ^ i * t.descFactorial i * (k.choose t : ℝ) := by
        rw [hfac]; field_simp
    _ ≤ (t : ℝ) ^ i * (t : ℝ) ^ i * (k.choose t : ℝ) := by gcongr
    _ = (t : ℝ) ^ (2 * i) * (k.choose t : ℝ) := by rw [two_mul, pow_add]

/-- The pair bound over `α^{2n}`. -/
lemma s172_f_le {k t i : ℕ} (hi : i < t) (h2t : 2 * t ≤ k) :
    s172f k t i ≤ s172α t ^ (2 * (k - t)) / s172α t ^ (2 * t) *
      exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - i)) := by
  have hα := s172α_bounds t
  set α := s172α t
  set x := (1 / 2 : ℝ) ^ (2 * t - i)
  have hx0 : 0 ≤ x := by positivity
  have hβ : 1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) ≤ α ^ 2 := by
    have : α = 1 - (1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t) := rfl
    rw [this]; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t))]
  have hbase : 1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + x ≤ α ^ 2 * exp (2 * x) := by
    have h1 : 1 + 2 * x ≤ exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have h2 : (1 / 2 : ℝ) ≤ α ^ 2 := by nlinarith
    nlinarith
  have hb0 : 0 ≤ 1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + x := by
    have := s172f_nonneg k t i
    unfold s172f at this
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t - 1 / 2), pow_le_one₀ (n := t)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  unfold s172f
  simp only [hi.ne, ↓reduceIte]
  set m := k - (2 * t - i)
  have hm : m ≤ k := Nat.sub_le _ _
  have hm2 : k - t - t ≤ m := by omega
  have hαp : 0 < α := by linarith
  calc (1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + x) ^ m
      ≤ (α ^ 2 * exp (2 * x)) ^ m := pow_le_pow_left₀ hb0 hbase m
    _ = α ^ (2 * m) * exp (2 * x * m) := by
        rw [mul_pow, ← pow_mul, ← exp_natCast_mul]; ring_nf
    _ ≤ α ^ (2 * (k - t - t)) * exp (2 * k * x) := by
        have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
        refine mul_le_mul (pow_le_pow_of_le_one hαp.le hα.2 (by omega))
          (exp_le_exp.2 (by nlinarith)) (exp_pos _).le (by positivity)
    _ = α ^ (2 * (k - t)) / α ^ (2 * t) * exp (2 * k * x) := by
        congr 1
        rw [eq_div_iff (by positivity), ← pow_add]
        congr 1; omega

/-- **The ratio.** -/
theorem s172_ratio_le {k t : ℕ} (ht1 : 1 ≤ t) (h2t : 2 * t ≤ k) :
    s172R k t ≤ 1 / ((k.choose t : ℝ) * s172α t ^ (k - t)) +
      1 / s172α t ^ (2 * t) * ∑ i ∈ range t,
        ((t : ℝ) ^ 2 / (k - t : ℕ)) ^ i * exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - i)) := by
  have hα := s172α_bounds t
  set α := s172α t
  have hαp : 0 < α := by linarith
  have htk : t < k := by omega
  have hC : (0 : ℝ) < k.choose t := by exact_mod_cast Nat.choose_pos htk.le
  set ρ := (t : ℝ) ^ 2 / (k - t : ℕ)
  unfold s172R
  rw [sum_range_succ, add_div, add_comm]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    unfold s172f
    simp only [↓reduceIte]
    change (α ^ (k - t)) / ((k.choose t : ℝ) * α ^ (2 * (k - t))) = _
    rw [pow_mul', sq]
    field_simp
  · rw [sum_div, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    have hr := s172_choose_ratio hi'.le htk
    have hf := s172_f_le hi' h2t
    have hf0 := s172f_nonneg k t i
    have hE0 : 0 ≤ exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - i)) := (exp_pos _).le
    rw [div_le_iff₀ (by positivity)]
    calc (t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * s172f k t i
        ≤ (ρ ^ i * (k.choose t : ℝ)) * (α ^ (2 * (k - t)) / α ^ (2 * t) *
            exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - i))) := by
          gcongr
      _ = _ := by field_simp; rfl

end Modal
