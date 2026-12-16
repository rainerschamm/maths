import Maths.Random.S159Good
import Maths.Random.S159Pois

/-!
# S159, part 5: the first moments of the cases (C) and (D)

* `s159_D_term` (Theorem 159, section 2): the expected number of configurations of case (D)
  with sizes `(1, r, q, t)` is at most
  `e^{q 2^{-r} + (r+t) 2^{-q}} μ_q p_{u_r}(q) p_{μ_q}(r) p_{μ_q}(t) e^{-u_t}`, with
  `u_k = n 2^{-k}` and `μ_q = n 2^{-q-1}` (the "thinning").
* `s159_C_termA`, `s159_C_termB`: the expected number of configurations of case (C) with sizes
  `(k, r, q, t)`, `k = j + 2`, is at most `e² τ^{2k} (1 - 2^{-k})^K / n^j` when `u_r, u_q, u_t ≤ τ`
  and `r, q ≥ K` (case A: `q' ↛ y`, `t ↛ y`; case B: `r ↛ y`, `t ↛ y`). This replaces the
  book's appeal to section 6 of Theorem 90 in case (C) by a direct first-moment bound.
-/

namespace Modal.Random

open Real Finset
open scoped Nat

variable {n : ℕ}

/-! ## Elementary bounds -/

/-- `(1 - a)^N ≤ e^{-a(n - m)}` when `n - N ≤ m`. -/
lemma s159_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {N : ℕ} {x : ℝ} (hx : x ≤ N) :
    (1 - a) ^ N ≤ exp (-(a * x)) := by
  calc (1 - a) ^ N ≤ exp (-a) ^ N := pow_le_pow_left₀ (by linarith)
        (by have := add_one_le_exp (-a); linarith) N
    _ = exp (-(a * N)) := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ exp (-(a * x)) := exp_le_exp.2 (by nlinarith)

/-- `x^r/r! · x^t/t! ≤ 2^{r+t} e^{x}` (thinning by `1/2`). -/
lemma s159_thin (x : ℝ) (hx : 0 ≤ x) (r t : ℕ) :
    x ^ r / r ! * (x ^ t / t !) ≤ 2 ^ r * 2 ^ t * exp x := by
  have h1 := pow_div_factorial_le_exp (x / 2) (by positivity) r
  have h2 := pow_div_factorial_le_exp (x / 2) (by positivity) t
  have e1 : x ^ r / r ! = 2 ^ r * ((x / 2) ^ r / r !) := by rw [div_pow]; field_simp
  have e2 : x ^ t / t ! = 2 ^ t * ((x / 2) ^ t / t !) := by rw [div_pow]; field_simp
  rw [e1, e2]
  have : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add]; ring_nf
  rw [this]
  have h3 : 0 ≤ (x / 2) ^ r / r ! := by positivity
  have h4 : 0 ≤ (x / 2) ^ t / t ! := by positivity
  have h5 : (0 : ℝ) ≤ 2 ^ r := by positivity
  have h6 : (0 : ℝ) ≤ 2 ^ t := by positivity
  calc 2 ^ r * ((x / 2) ^ r / r !) * (2 ^ t * ((x / 2) ^ t / t !))
      = 2 ^ r * 2 ^ t * (((x / 2) ^ r / r !) * ((x / 2) ^ t / t !)) := by ring
    _ ≤ 2 ^ r * 2 ^ t * (exp (x / 2) * exp (x / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h4 (exp_pos _).le) (by positivity)

/-- `x^q e^{-x}/q! ≤ x/q` for `q ≥ 1`. -/
lemma s159_pq_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    x ^ q * exp (-x) / q ! ≤ x / q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have h := s159_p_le_one hx m
  unfold s159p at h
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_one hf] at h
  have hx' : 0 ≤ x * ((m : ℝ) + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hx']

/-! ## Case (D) -/

lemma s159_card_cfg_le (s : Fin 4 → ℕ) :
    ((s062Cfg n s).card : ℝ) ≤ ∏ a, (n : ℝ) ^ s a / (s a)! := by
  have h := s062_sum_cfg_le (n := n) s (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact h

/-- **The term of case (D)** (Theorem 159, section 2). -/
theorem s159_D_term (r q t : ℕ) :
    ((s062Cfg n (s159sz 1 r q t)).card : ℝ) * s159pi n r q t ≤
      exp (q * (1 / 2 : ℝ) ^ r + (r + t) * (1 / 2 : ℝ) ^ q) *
        ((n * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ r) q *
          s159p (n * (1 / 2 : ℝ) ^ (q + 1)) r * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) t *
          exp (-(n * (1 / 2 : ℝ) ^ t))) := by
  set A := (1 / 2 : ℝ) ^ r with hA
  set B := (1 / 2 : ℝ) ^ q with hB
  set C := (1 / 2 : ℝ) ^ t with hC
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB1 : B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hC1 : C ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcard := s159_card_cfg_le (n := n) (s159sz 1 r q t)
  simp only [Fin.prod_univ_four, s159sz, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hcard
  have hpi : s159pi n r q t ≤ (1 / 2 : ℝ) ^ (2 * r * q + t * q + r + q + t + 1) *
      (exp (-(A * ((n : ℝ) - q))) * exp (-(B * ((n : ℝ) - r - t))) * exp (-(C * n))) := by
    unfold s159pi
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := s159_one_sub_pow hA0 hA1 (N := n - q) (x := (n : ℝ) - q) (by
      have : ((n - q : ℕ) : ℝ) ≥ (n : ℝ) - q := by
        rcases le_total q n with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h]; push_cast; have : (n : ℝ) ≤ q := by exact_mod_cast h
          linarith
      linarith)
    have h2 := s159_one_sub_pow hB0 hB1 (N := n - r - t) (x := (n : ℝ) - r - t) (by
      have : ((n - r - t : ℕ) : ℝ) ≥ (n : ℝ) - r - t := by
        rw [Nat.sub_sub]
        rcases le_total (r + t) n with h | h
        · rw [Nat.cast_sub h]; push_cast; ring_nf; rfl
        · rw [Nat.sub_eq_zero_of_le h]; push_cast
          have : (n : ℝ) ≤ r + t := by exact_mod_cast h
          linarith
      linarith)
    have h3 := s159_one_sub_pow hC0 hC1 (N := n) (x := (n : ℝ)) le_rfl
    have p1 : 0 ≤ (1 - A) ^ (n - q) := pow_nonneg (by linarith) _
    have p2 : 0 ≤ (1 - B) ^ (n - r - t) := pow_nonneg (by linarith) _
    have p3 : 0 ≤ (1 - C) ^ n := pow_nonneg (by linarith) _
    calc (1 - A) ^ (n - q) * (1 - B) ^ (n - r - t) * (1 - C) ^ n
        ≤ exp (-(A * ((n : ℝ) - q))) * exp (-(B * ((n : ℝ) - r - t))) * (1 - C) ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 p2 (exp_pos _).le) p3
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hpi0 : 0 ≤ s159pi n r q t := by
    unfold s159pi
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - A) (n - q)
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - B) (n - r - t)
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - C) n
    positivity
  refine (mul_le_mul hcard hpi hpi0 (by positivity)).trans (le_of_eq ?_)
  -- the identity
  have e2 : (1 / 2 : ℝ) ^ (2 * r * q + t * q + r + q + t + 1) =
      A ^ q * ((1 / 2 : ℝ) ^ (q + 1)) ^ (r + t + 1) := by
    rw [hA, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have eB : (1 / 2 : ℝ) ^ (q + 1) = B / 2 := by rw [pow_succ, hB]; ring
  rw [e2, eB]
  unfold s159p
  have hexp : exp (q * A + (r + t) * B) * exp (-(n * A)) * exp (-(n * (B / 2))) *
      exp (-(n * (B / 2))) * exp (-(n * C)) =
      exp (-(A * ((n : ℝ) - q))) * exp (-(B * ((n : ℝ) - r - t))) * exp (-(C * n)) := by
    simp only [← exp_add]; congr 1; ring
  rw [← hexp]
  field_simp
  ring

/-! ## Case (C) -/

/-- The common part of both cases: `R` and `T` thinned by `1/2`, the requirements of the
outside points. With `x = n 2^{-q}`, `a = n 2^{-r}`:
`n^q A^q (1-A)^N/q! · n^r B^r/r! · n^t B^t/t! · (1-B)^N ≤ e² 2^{r+t} · (a/q or 1)`. -/
lemma s159_C_core {N r q t m : ℕ} (hq : 1 ≤ q) (hm : (n : ℝ) - m ≤ N)
    (hmA : (m : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1) (hmB : (m : ℝ) * (1 / 2 : ℝ) ^ q ≤ 1) :
    (n : ℝ) ^ q / q ! * ((1 / 2 : ℝ) ^ r) ^ q * (1 - (1 / 2 : ℝ) ^ r) ^ N *
      ((n : ℝ) ^ r / r ! * ((n : ℝ) ^ t / t !) * ((1 / 2 : ℝ) ^ q) ^ r * ((1 / 2 : ℝ) ^ q) ^ t) *
        (1 - (1 / 2 : ℝ) ^ q) ^ N ≤
      exp 2 * 2 ^ r * 2 ^ t * min 1 (n * (1 / 2 : ℝ) ^ r / q) := by
  set A := (1 / 2 : ℝ) ^ r with hA
  set B := (1 / 2 : ℝ) ^ q with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB1 : B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h1 := s159_one_sub_pow hA0 hA1 (N := N) (x := (n : ℝ) - m) hm
  have h2 := s159_one_sub_pow hB0 hB1 (N := N) (x := (n : ℝ) - m) hm
  -- the `q` factor
  have hQ : (n : ℝ) ^ q / q ! * A ^ q * (1 - A) ^ N ≤ exp 1 * min 1 (n * A / q) := by
    have e : (n : ℝ) ^ q / q ! * A ^ q = (n * A) ^ q / q ! := by rw [mul_pow]; ring
    rw [e]
    have hk : (n * A) ^ q / q ! * exp (-(A * ((n : ℝ) - m))) =
        (n * A) ^ q * exp (-(n * A)) / q ! * exp (m * A) := by
      rw [mul_div_right_comm, mul_assoc, ← exp_add]; ring_nf
    have hp1 : (n * A) ^ q * exp (-(n * A)) / q ! ≤ min 1 (n * A / q) := by
      refine le_min ?_ (s159_pq_le (by positivity) hq)
      have := s159_p_le_one (μ := n * A) (by positivity) q
      unfold s159p at this
      have e' : exp (-(n * A)) * (n * A) ^ q / q ! = (n * A) ^ q * exp (-(n * A)) / q ! := by
        ring
      linarith
    have hmA' : exp ((m : ℝ) * A) ≤ exp 1 := exp_le_exp.2 hmA
    calc (n * A) ^ q / q ! * (1 - A) ^ N ≤ (n * A) ^ q / q ! * exp (-(A * ((n : ℝ) - m))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n * A) ^ q * exp (-(n * A)) / q ! * exp (m * A) := hk
      _ ≤ min 1 (n * A / q) * exp 1 :=
          mul_le_mul hp1 hmA' (exp_pos _).le (le_trans (by positivity) hp1)
      _ = _ := by ring
  -- the `r`, `t` factors
  have hRT : (n : ℝ) ^ r / r ! * ((n : ℝ) ^ t / t !) * B ^ r * B ^ t * (1 - B) ^ N ≤
      exp 1 * 2 ^ r * 2 ^ t := by
    have e : (n : ℝ) ^ r / r ! * ((n : ℝ) ^ t / t !) * B ^ r * B ^ t =
        (n * B) ^ r / r ! * ((n * B) ^ t / t !) := by rw [mul_pow, mul_pow]; ring
    rw [e]
    have ht := s159_thin (n * B) (by positivity) r t
    have hmB' : exp (n * B) * exp (-(B * ((n : ℝ) - m))) ≤ exp 1 := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    calc (n * B) ^ r / r ! * ((n * B) ^ t / t !) * (1 - B) ^ N
        ≤ 2 ^ r * 2 ^ t * exp (n * B) * exp (-(B * ((n : ℝ) - m))) :=
          mul_le_mul ht h2 (pow_nonneg (by linarith) _) (by positivity)
      _ = 2 ^ r * 2 ^ t * (exp (n * B) * exp (-(B * ((n : ℝ) - m)))) := by ring
      _ ≤ 2 ^ r * 2 ^ t * exp 1 := mul_le_mul_of_nonneg_left hmB' (by positivity)
      _ = _ := by ring
  have hQ0 : 0 ≤ (n : ℝ) ^ q / q ! * A ^ q * (1 - A) ^ N := by
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - A) N
    positivity
  have hRT0 : 0 ≤ (n : ℝ) ^ r / r ! * ((n : ℝ) ^ t / t !) * B ^ r * B ^ t := by positivity
  calc (n : ℝ) ^ q / q ! * A ^ q * (1 - A) ^ N *
        ((n : ℝ) ^ r / r ! * ((n : ℝ) ^ t / t !) * B ^ r * B ^ t) * (1 - B) ^ N
      = ((n : ℝ) ^ q / q ! * A ^ q * (1 - A) ^ N) *
        ((n : ℝ) ^ r / r ! * ((n : ℝ) ^ t / t !) * B ^ r * B ^ t * (1 - B) ^ N) := by ring
    _ ≤ (exp 1 * min 1 (n * A / q)) * (exp 1 * 2 ^ r * 2 ^ t) :=
        mul_le_mul hQ hRT (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - B) N; positivity)
          (by have := exp_pos 1; have : 0 ≤ min 1 (n * A / q) := le_min zero_le_one
                (by positivity); positivity)
    _ = exp 2 * 2 ^ r * 2 ^ t * min 1 (n * A / q) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; ring

end Modal.Random

namespace Modal.Random

open Real Finset
open scoped Nat

variable {n : ℕ}

lemma s159g_nonneg (b : Bool) (k : ℕ) : 0 ≤ s159g b k := by
  unfold s159g
  split_ifs
  · have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · positivity

lemma s159g_le (b : Bool) {k : ℕ} (hk : 1 ≤ k) : s159g b k ≤ 1 - (1 / 2 : ℝ) ^ k := by
  unfold s159g
  split_ifs
  · exact le_rfl
  · have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 2 := by norm_num
    linarith

lemma s159g_false (k : ℕ) : s159g false k = (1 / 2 : ℝ) ^ k := by simp [s159g]

lemma s159g_le_one (b : Bool) {k : ℕ} (hk : 1 ≤ k) : s159g b k ≤ 1 := by
  have := s159g_le b hk
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

/-- The sum over the configurations of case (C) with given sizes. -/
lemma s159_sum_C_eq (β : Fin 4 → Bool) (k r q t : ℕ) :
    ∑ ω ∈ s062Cfg n (s159sz k r q t), pr (1 / 2 : ℝ) (s159C β ω) =
      ((s062Cfg n (s159sz k r q t)).card : ℝ) *
        ((1 / 2 : ℝ) ^ (2 * r * q + t * q) * (s159g (β 1) k ^ r * s159g (β 2) k ^ q *
          s159g (β 3) k ^ t) *
          ((1 - (1 / 2 : ℝ) ^ r) * (1 - (1 / 2 : ℝ) ^ q)) ^ (n - (k + r + q + t))) := by
  rw [Finset.sum_congr rfl fun ω hω => s159_pr_C β hω, Finset.sum_const, nsmul_eq_mul]

/-- The bound of the core: `#Cfg · Pr ≤ e² 2^{r+t} min(1, n 2^{-r}/q) · n^k/k! · g-factors`. -/
lemma s159_C_pre (β : Fin 4 → Bool) {k r q t : ℕ} (hq : 1 ≤ q)
    (hmA : ((k + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1)
    (hmB : ((k + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ q ≤ 1) :
    ∑ ω ∈ s062Cfg n (s159sz k r q t), pr (1 / 2 : ℝ) (s159C β ω) ≤
      (n : ℝ) ^ k / k ! * (s159g (β 1) k ^ r * s159g (β 2) k ^ q * s159g (β 3) k ^ t) *
        (exp 2 * 2 ^ r * 2 ^ t * min 1 (n * (1 / 2 : ℝ) ^ r / q)) := by
  rw [s159_sum_C_eq]
  have hcard := s159_card_cfg_le (n := n) (s159sz k r q t)
  simp only [Fin.prod_univ_four, s159sz, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue] at hcard
  set G := s159g (β 1) k ^ r * s159g (β 2) k ^ q * s159g (β 3) k ^ t with hG
  have hG0 : 0 ≤ G := by
    have := s159g_nonneg (β 1) k; have := s159g_nonneg (β 2) k; have := s159g_nonneg (β 3) k
    positivity
  set A := (1 / 2 : ℝ) ^ r
  set B := (1 / 2 : ℝ) ^ q
  set N := n - (k + r + q + t)
  have hA1 : A ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB1 : B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hN : (n : ℝ) - ((k + r + q + t : ℕ) : ℝ) ≤ N := by
    rcases le_total (k + r + q + t) n with h | h
    · simp only [N]; rw [Nat.cast_sub h]
    · simp only [N]; rw [Nat.sub_eq_zero_of_le h]
      have : (n : ℝ) ≤ ((k + r + q + t : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this ⊢; linarith
  have hcore := s159_C_core (n := n) (N := N) (r := r) (q := q) (t := t) hq hN hmA hmB
  have hP0 : 0 ≤ (1 / 2 : ℝ) ^ (2 * r * q + t * q) * G * ((1 - A) * (1 - B)) ^ N := by
    have : 0 ≤ (1 - A) * (1 - B) := mul_nonneg (by linarith) (by linarith)
    positivity
  have e2 : (1 / 2 : ℝ) ^ (2 * r * q + t * q) = A ^ q * B ^ r * B ^ t := by
    simp only [A, B, ← pow_mul, ← pow_add]; ring_nf
  calc ((s062Cfg n (s159sz k r q t)).card : ℝ) *
        ((1 / 2 : ℝ) ^ (2 * r * q + t * q) * G * ((1 - A) * (1 - B)) ^ N)
      ≤ ((n : ℝ) ^ k / k ! * ((n : ℝ) ^ r / r !) * ((n : ℝ) ^ q / q !) * ((n : ℝ) ^ t / t !)) *
        ((1 / 2 : ℝ) ^ (2 * r * q + t * q) * G * ((1 - A) * (1 - B)) ^ N) :=
        mul_le_mul_of_nonneg_right hcard hP0
    _ = (n : ℝ) ^ k / k ! * G * ((n : ℝ) ^ q / q ! * A ^ q * (1 - A) ^ N *
          ((n : ℝ) ^ r / r ! * ((n : ℝ) ^ t / t !) * B ^ r * B ^ t) * (1 - B) ^ N) := by
        rw [e2, mul_pow]; ring
    _ ≤ (n : ℝ) ^ k / k ! * G * (exp 2 * 2 ^ r * 2 ^ t * min 1 (n * A / q)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)

lemma s159_two_half (r : ℕ) : (2 : ℝ) ^ r * (1 / 2) ^ r = 1 := by
  rw [← mul_pow]; norm_num

lemma s159_pow_K {g : ℝ} (hg0 : 0 ≤ g) {k : ℕ} (hg1 : g ≤ 1 - (1 / 2 : ℝ) ^ k) {r K : ℕ}
    (hKr : K ≤ r) : g ^ r ≤ (1 - (1 / 2 : ℝ) ^ k) ^ K := by
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  calc g ^ r ≤ (1 - (1 / 2 : ℝ) ^ k) ^ r := pow_le_pow_left₀ hg0 hg1 r
    _ ≤ (1 - (1 / 2 : ℝ) ^ k) ^ K := pow_le_pow_of_le_one (by linarith) (by linarith) hKr

/-- **Case (C), A**: `q' ↛ y` and `t ↛ y`. -/
theorem s159_C_termA (β : Fin 4 → Bool) (hβ2 : β 2 = false) (hβ3 : β 3 = false)
    {j r q t K : ℕ} (hq : 1 ≤ q) (hKr : K ≤ r) {τ : ℝ} (hτ : 1 ≤ τ) (hn : 1 ≤ n)
    (huq : n * (1 / 2 : ℝ) ^ q ≤ τ) (hut : n * (1 / 2 : ℝ) ^ t ≤ τ)
    (hmA : ((j + 2 + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1)
    (hmB : ((j + 2 + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ q ≤ 1) :
    ∑ ω ∈ s062Cfg n (s159sz (j + 2) r q t), pr (1 / 2 : ℝ) (s159C β ω) ≤
      exp 2 * τ ^ (2 * (j + 2)) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K / (n : ℝ) ^ j := by
  refine (s159_C_pre β hq hmA hmB).trans ?_
  rw [hβ2, hβ3, s159g_false]
  set g := s159g (β 1) (j + 2)
  have hg0 : 0 ≤ g := s159g_nonneg _ _
  have hgK : g ^ r ≤ (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K :=
    s159_pow_K hg0 (s159g_le _ (by omega)) hKr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ 1 - (1 / 2) ^ (j + 2) := by
    have : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have eq1 : ((1 / 2 : ℝ) ^ (j + 2)) ^ q = ((1 / 2 : ℝ) ^ q) ^ (j + 2) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have eq2 : ((1 / 2 : ℝ) ^ (j + 2)) ^ t = ((1 / 2 : ℝ) ^ t) ^ (j + 2) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [eq1, eq2]
  set A := (1 / 2 : ℝ) ^ r
  set B := (1 / 2 : ℝ) ^ q
  set C := (1 / 2 : ℝ) ^ t
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ (n : ℝ) * B := by positivity
  have hC0 : 0 ≤ (n : ℝ) * C := by positivity
  have hmin : min 1 (n * A / q) ≤ n * A := by
    refine (min_le_right _ _).trans ?_
    have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_le_iff₀ (by linarith)]; nlinarith [(by positivity : (0 : ℝ) ≤ n * A)]
  have hkf : (1 : ℝ) ≤ (j + 2) ! := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2A : (2 : ℝ) ^ r * A = 1 := s159_two_half r
  have h2C : (2 : ℝ) ^ t * C = 1 := s159_two_half t
  have hτk : (n * B) ^ (j + 2) * (n * C) ^ (j + 1) ≤ τ ^ (2 * (j + 2)) := by
    calc (n * B) ^ (j + 2) * (n * C) ^ (j + 1) ≤ τ ^ (j + 2) * τ ^ (j + 1) :=
          mul_le_mul (pow_le_pow_left₀ hB0 huq _) (pow_le_pow_left₀ hC0 hut _) (by positivity)
            (by positivity)
      _ ≤ τ ^ (j + 2) * τ ^ (j + 2) := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hτ (by omega)) (by positivity)
      _ = τ ^ (2 * (j + 2)) := by rw [← pow_add]; ring_nf
  have e : (n : ℝ) ^ (j + 2) * (B ^ (j + 2) * C ^ (j + 2)) * (2 ^ r * 2 ^ t * (n * A)) =
      (n * B) ^ (j + 2) * (n * C) ^ (j + 1) / n ^ j * ((2 ^ r * A) * (2 ^ t * C)) := by
    field_simp; ring
  rw [h2A, h2C, mul_one, mul_one] at e
  calc (n : ℝ) ^ (j + 2) / (j + 2) ! * (g ^ r * B ^ (j + 2) * C ^ (j + 2)) *
        (exp 2 * 2 ^ r * 2 ^ t * min 1 (n * A / q))
      ≤ (n : ℝ) ^ (j + 2) / 1 * (g ^ r * B ^ (j + 2) * C ^ (j + 2)) *
        (exp 2 * 2 ^ r * 2 ^ t * (n * A)) := by
        gcongr
    _ = exp 2 * g ^ r * ((n : ℝ) ^ (j + 2) * (B ^ (j + 2) * C ^ (j + 2)) *
          (2 ^ r * 2 ^ t * (n * A))) := by ring
    _ = exp 2 * g ^ r * ((n * B) ^ (j + 2) * (n * C) ^ (j + 1) / n ^ j) := by rw [e]
    _ ≤ exp 2 * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K * (τ ^ (2 * (j + 2)) / n ^ j) := by
        gcongr
    _ = _ := by ring

/-- **Case (C), B**: `r ↛ y` and `t ↛ y`. -/
theorem s159_C_termB (β : Fin 4 → Bool) (hβ1 : β 1 = false) (hβ3 : β 3 = false)
    {j r q t K : ℕ} (hq : 1 ≤ q) (hKq : K ≤ q) {τ : ℝ} (hτ : 1 ≤ τ) (hn : 1 ≤ n)
    (hur : n * (1 / 2 : ℝ) ^ r ≤ τ) (hut : n * (1 / 2 : ℝ) ^ t ≤ τ)
    (hmA : ((j + 2 + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1)
    (hmB : ((j + 2 + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ q ≤ 1) :
    ∑ ω ∈ s062Cfg n (s159sz (j + 2) r q t), pr (1 / 2 : ℝ) (s159C β ω) ≤
      exp 2 * τ ^ (2 * (j + 2)) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K / (n : ℝ) ^ j := by
  refine (s159_C_pre β hq hmA hmB).trans ?_
  rw [hβ1, hβ3, s159g_false]
  set g := s159g (β 2) (j + 2)
  have hg0 : 0 ≤ g := s159g_nonneg _ _
  have hgK : g ^ q ≤ (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K :=
    s159_pow_K hg0 (s159g_le _ (by omega)) hKq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ 1 - (1 / 2) ^ (j + 2) := by
    have : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have eq1 : ((1 / 2 : ℝ) ^ (j + 2)) ^ r = ((1 / 2 : ℝ) ^ r) ^ (j + 2) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have eq2 : ((1 / 2 : ℝ) ^ (j + 2)) ^ t = ((1 / 2 : ℝ) ^ t) ^ (j + 2) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [eq1, eq2]
  set A := (1 / 2 : ℝ) ^ r
  set C := (1 / 2 : ℝ) ^ t
  have hA0 : 0 ≤ (n : ℝ) * A := by positivity
  have hC0 : 0 ≤ (n : ℝ) * C := by positivity
  have hmin : min 1 (n * A / q) ≤ 1 := min_le_left _ _
  have hkf : (1 : ℝ) ≤ (j + 2) ! := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2A : (2 : ℝ) ^ r * A = 1 := s159_two_half r
  have h2C : (2 : ℝ) ^ t * C = 1 := s159_two_half t
  have hτk : (n * A) ^ (j + 1) * (n * C) ^ (j + 1) ≤ τ ^ (2 * (j + 2)) := by
    calc (n * A) ^ (j + 1) * (n * C) ^ (j + 1) ≤ τ ^ (j + 1) * τ ^ (j + 1) :=
          mul_le_mul (pow_le_pow_left₀ hA0 hur _) (pow_le_pow_left₀ hC0 hut _) (by positivity)
            (by positivity)
      _ ≤ τ ^ (j + 2) * τ ^ (j + 2) := mul_le_mul (pow_le_pow_right₀ hτ (by omega))
          (pow_le_pow_right₀ hτ (by omega)) (by positivity) (by positivity)
      _ = τ ^ (2 * (j + 2)) := by rw [← pow_add]; ring_nf
  have e : (n : ℝ) ^ (j + 2) * (A ^ (j + 2) * C ^ (j + 2)) * (2 ^ r * 2 ^ t) =
      (n * A) ^ (j + 1) * (n * C) ^ (j + 1) / n ^ j * ((2 ^ r * A) * (2 ^ t * C)) := by
    field_simp; ring
  rw [h2A, h2C, mul_one, mul_one] at e
  calc (n : ℝ) ^ (j + 2) / (j + 2) ! * (A ^ (j + 2) * g ^ q * C ^ (j + 2)) *
        (exp 2 * 2 ^ r * 2 ^ t * min 1 (n * A / q))
      ≤ (n : ℝ) ^ (j + 2) / 1 * (A ^ (j + 2) * g ^ q * C ^ (j + 2)) *
        (exp 2 * 2 ^ r * 2 ^ t * 1) := by
        gcongr
    _ = exp 2 * g ^ q * ((n : ℝ) ^ (j + 2) * (A ^ (j + 2) * C ^ (j + 2)) * (2 ^ r * 2 ^ t)) := by
        ring
    _ = exp 2 * g ^ q * ((n * A) ^ (j + 1) * (n * C) ^ (j + 1) / n ^ j) := by rw [e]
    _ ≤ exp 2 * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K * (τ ^ (2 * (j + 2)) / n ^ j) := by
        gcongr
    _ = _ := by ring

end Modal.Random
