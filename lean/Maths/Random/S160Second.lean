import Maths.Random.S160Size

/-!
# S160, part 2: the second moment to the constant `1 + o(1)` (step 2 of Corollary 160)

For `q` with `S160Facts A δ q` (all large `q`, `s160_facts_ev`), `0 < δ ≤ 1` and every `n` with
`q 2^q ≤ n ≤ 3 q 2^q` (that is `q/2 ≤ μ ≤ 3q/2`; the book: `0.95 q ≤ μ ≤ 1.05 q`), with `W` the
number of configurations of Theorem 93 with `|T| ∈ I_A`:

* `s160_second_moment`: `E[W²] ≤ (1 + 2δ) E[W] + (1 + 17δ) E[W]²` (the book's (1));
* `s160_pi_ge`: `(1 - δ)² E[W] ≤ Pr(𝒢_n ↠ ℱ) ((1 + 2δ) + (1 + 17δ) E[W])` (the conclusion of the
  book's proof, at a fixed size, in terms of `E[W]`).

The combinatorial work is `s093_second_moment` (Theorem 93, proved for any window `I ⊆ [q, M]`);
here its error terms are shown to tend to `0` for the wide window, in particular the factor
`Φ = s093Phi` of the far pairs is `≤ 1 + 17δ`.
-/

namespace Modal.Random

open Real Filter Topology

section Facts

variable {A q n : ℕ} {δ : ℝ}

lemma s160_quarter (q : ℕ) : (1 / 4 : ℝ) ^ q = ((1 / 2 : ℝ) ^ q) ^ 2 := by
  have h : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  rw [h, ← pow_mul, ← pow_mul, mul_comm]

lemma s160_q_ge (F : S160Facts A δ q) : 62500 ≤ q :=
  (Nat.mul_le_mul_left 250 (Nat.le_add_left 250 (s160D A q))).trans F.d

lemma s160_M_le (F : S160Facts A δ q) : s160M A q ≤ q + q / 250 := by
  unfold s160M; have := F.d; omega

lemma s160_B_le (F : S160Facts A δ q) : 2 * q + 2 + s160M A q ≤ 5 * q := by
  have := s160_M_le F; have := s160_q_ge F; omega

lemma s160_q1 (F : S160Facts A δ q) : (62500 : ℝ) ≤ q := by exact_mod_cast s160_q_ge F

lemma s160_Mr_le (F : S160Facts A δ q) : (s160M A q : ℝ) ≤ 2 * q := by
  have : s160M A q ≤ 2 * q := by have := s160_M_le F; omega
  exact_mod_cast this

lemma s160_pow_le (F : S160Facts A δ q) {d : ℕ} (hd : d ≤ 4) :
    (q : ℝ) ^ d * (1 / 2 : ℝ) ^ q ≤ δ / 5000 := by
  have hq1 : (1 : ℝ) ≤ q := by have := s160_q1 F; linarith
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 hd) (by positivity)).trans F.u1

lemma s160_qu (F : S160Facts A δ q) : (q : ℝ) * (1 / 2 : ℝ) ^ q ≤ δ / 5000 := by
  have := s160_pow_le F (d := 1) (by norm_num); rwa [pow_one] at this

lemma s160_u_le (F : S160Facts A δ q) : (1 / 2 : ℝ) ^ q ≤ δ / 5000 := by
  have := s160_pow_le F (d := 0) (by norm_num); rwa [pow_zero, one_mul] at this

lemma s160_two_pow_ge (F : S160Facts A δ q) (hδ1 : δ ≤ 1) : 2500 * (q : ℝ) ≤ 2 ^ q := by
  have h := s160_qu F
  have h2 := s093_half_pow_mul q
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have h3 : (q : ℝ) * (1 / 2) ^ q * 2 ^ q ≤ δ / 5000 * 2 ^ q := mul_le_mul_of_nonneg_right h hp.le
  have e : (q : ℝ) * (1 / 2) ^ q * 2 ^ q = q := by
    rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ q), h2, mul_one]
  rw [e] at h3
  have h4 := mul_le_mul_of_nonneg_right hδ1 hp.le
  linarith

lemma s160_Nu (hn2 : n ≤ 3 * q * 2 ^ q) : (n : ℝ) * (1 / 2 : ℝ) ^ q ≤ 3 * q := by
  have h1 : (n : ℝ) ≤ 3 * q * 2 ^ q := by exact_mod_cast hn2
  have h2 := s093_half_pow_mul q
  have hu : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
  calc (n : ℝ) * (1 / 2 : ℝ) ^ q ≤ 3 * q * 2 ^ q * (1 / 2 : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right h1 hu
    _ = 3 * q * (2 ^ q * (1 / 2 : ℝ) ^ q) := by ring
    _ = 3 * q := by rw [h2, mul_one]

/-- `100 B² ≤ n`. -/
lemma s160_Bn (F : S160Facts A δ q) (hδ1 : δ ≤ 1) (hn1 : q * 2 ^ q ≤ n) :
    100 * ((2 * q + 2 + s160M A q : ℕ) : ℝ) ^ 2 ≤ n := by
  have hB : ((2 * q + 2 + s160M A q : ℕ) : ℝ) ≤ 5 * q := by exact_mod_cast s160_B_le F
  have h2 := s160_two_pow_ge F hδ1
  have hn : (q : ℝ) * 2 ^ q ≤ n := by exact_mod_cast hn1
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hB0 : (0 : ℝ) ≤ ((2 * q + 2 + s160M A q : ℕ) : ℝ) := by positivity
  have h3 : ((2 * q + 2 + s160M A q : ℕ) : ℝ) ^ 2 ≤ (5 * q) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  nlinarith [mul_le_mul_of_nonneg_left h2 hq0]

/-- The quantity `W_q` of the near and swapped pairs. -/
lemma s160_W (F : S160Facts A δ q) (hn2 : n ≤ 3 * q * 2 ^ q) :
    (n : ℝ) * (1 / 4 : ℝ) ^ q + ((s160M A q : ℝ) + 1) * (1 / 2 : ℝ) ^ q ≤
      6 * q * (1 / 2 : ℝ) ^ q := by
  rw [s160_quarter]
  have h1 := s160_Nu hn2
  have h2 := s160_Mr_le F
  have h3 := s160_q1 F
  set u := (1 / 2 : ℝ) ^ q
  have hu : 0 ≤ u := by positivity
  have h4 : (n : ℝ) * u ^ 2 ≤ 3 * q * u := by
    calc (n : ℝ) * u ^ 2 = (n * u) * u := by ring
      _ ≤ 3 * q * u := mul_le_mul_of_nonneg_right h1 hu
  have h5 : ((s160M A q : ℝ) + 1) * u ≤ 3 * q * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu
  linarith

lemma s160_Wq (F : S160Facts A δ q) (hδ1 : δ ≤ 1) (hn2 : n ≤ 3 * q * 2 ^ q) :
    (s160M A q : ℝ) * ((n : ℝ) * (1 / 4 : ℝ) ^ q + ((s160M A q : ℝ) + 1) * (1 / 2 : ℝ) ^ q) ≤
      1 / 2 := by
  have h1 := s160_W F hn2
  have h2 := s160_Mr_le F
  have h3 := s160_pow_le F (d := 2) (by norm_num)
  have hu : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hM0 : (0 : ℝ) ≤ s160M A q := by positivity
  calc (s160M A q : ℝ) * ((n : ℝ) * (1 / 4 : ℝ) ^ q + ((s160M A q : ℝ) + 1) * (1 / 2 : ℝ) ^ q)
      ≤ 2 * q * (6 * q * (1 / 2 : ℝ) ^ q) := mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 12 * ((q : ℝ) ^ 2 * (1 / 2 : ℝ) ^ q) := by ring
    _ ≤ 12 * (δ / 5000) := by gcongr
    _ ≤ 1 / 2 := by linarith

lemma s160_16 (F : S160Facts A δ q) :
    (16 : ℝ) ^ s160m1 A q * (q : ℝ) ^ 6 ≤ 64 * 2 ^ q := by
  have h1 : 4 * s160m1 A q + 6 * Nat.clog 2 q ≤ q + 6 := by
    have := F.d
    unfold s160m1 s160M
    unfold s160D at this ⊢
    generalize A * Nat.sqrt q = w at *
    omega
  have h2 : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by norm_num) q
  have h3 : 16 ^ s160m1 A q * q ^ 6 ≤ 2 ^ (q + 6) := by
    calc 16 ^ s160m1 A q * q ^ 6 ≤ 16 ^ s160m1 A q * (2 ^ Nat.clog 2 q) ^ 6 := by gcongr
      _ = 2 ^ (4 * s160m1 A q + 6 * Nat.clog 2 q) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1; ring
      _ ≤ 2 ^ (q + 6) := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : (16 : ℝ) ^ s160m1 A q * (q : ℝ) ^ 6 ≤ 2 ^ (q + 6) := by exact_mod_cast h3
  calc (16 : ℝ) ^ s160m1 A q * (q : ℝ) ^ 6 ≤ 2 ^ (q + 6) := h4
    _ = 64 * 2 ^ q := by rw [pow_add]; ring

lemma s160_Wr (F : S160Facts A δ q) (hn2 : n ≤ 3 * q * 2 ^ q) :
    (s160M A q : ℝ) * (16 ^ s160m1 A q * ((n : ℝ) * (1 / 4 : ℝ) ^ (q + 1) +
      ((s160M A q : ℝ) + 1) * (1 / 2 : ℝ) ^ (q + 1))) ≤ 1 / 2 := by
  have h1 := s160_Nu hn2
  have h2 := s160_Mr_le F
  have h3 := s160_q1 F
  have h16 := s160_16 F
  have hhp := s093_half_pow_mul q
  rw [pow_succ, pow_succ, s160_quarter]
  set u := (1 / 2 : ℝ) ^ q
  set X := (16 : ℝ) ^ s160m1 A q
  have hu : 0 ≤ u := by positivity
  have hX : 0 ≤ X := by positivity
  have hM0 : (0 : ℝ) ≤ s160M A q := by positivity
  have h4 : (n : ℝ) * (u ^ 2 * (1 / 4)) + ((s160M A q : ℝ) + 1) * (u * (1 / 2)) ≤ 3 * q * u := by
    have a : (n : ℝ) * u ^ 2 ≤ 3 * q * u := by
      calc (n : ℝ) * u ^ 2 = (n * u) * u := by ring
        _ ≤ 3 * q * u := mul_le_mul_of_nonneg_right h1 hu
    have b : ((s160M A q : ℝ) + 1) * u ≤ 3 * q * u :=
      mul_le_mul_of_nonneg_right (by linarith) hu
    have c : (0 : ℝ) ≤ q * u := by positivity
    have e : (n : ℝ) * (u ^ 2 * (1 / 4)) + ((s160M A q : ℝ) + 1) * (u * (1 / 2)) =
        (n * u ^ 2) / 4 + (((s160M A q : ℝ) + 1) * u) / 2 := by ring
    rw [e]; linarith
  -- `X u q⁶ ≤ 64`
  have h5 : X * u * (q : ℝ) ^ 6 ≤ 64 := by
    calc X * u * (q : ℝ) ^ 6 = (X * (q : ℝ) ^ 6) * u := by ring
      _ ≤ 64 * 2 ^ q * u := mul_le_mul_of_nonneg_right h16 hu
      _ = 64 * (2 ^ q * u) := by ring
      _ = 64 := by rw [hhp, mul_one]
  have h6 : 768 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 6 := by
    have : (768 : ℝ) ≤ (q : ℝ) ^ 4 := by
      calc (768 : ℝ) ≤ 62500 ^ 4 := by norm_num
        _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
    calc 768 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = (q : ℝ) ^ 6 := by ring
  have hXu : 0 ≤ X * u := mul_nonneg hX hu
  have h7 : 768 * (q : ℝ) ^ 2 * (X * u) ≤ 64 :=
    (mul_le_mul_of_nonneg_right h6 hXu).trans (by linarith)
  calc (s160M A q : ℝ) * (X * ((n : ℝ) * (u ^ 2 * (1 / 4)) +
        ((s160M A q : ℝ) + 1) * (u * (1 / 2))))
      ≤ 2 * q * (X * (3 * q * u)) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left h4 hX) (mul_nonneg hX (by positivity))
          (by positivity)
    _ = 6 * (q : ℝ) ^ 2 * (X * u) := by ring
    _ ≤ 1 / 2 := by linarith

/-- `h₀^k ≥ 1 - δ/50` for `k ≤ 30 q`. -/
lemma s160_h0 (F : S160Facts A δ q) (hδ0 : 0 ≤ δ) {k : ℕ} (hk : k ≤ 30 * q) :
    1 - δ / 50 ≤ ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ k := by
  have h := s160_qu F
  set u := (1 / 2 : ℝ) ^ q
  have hu : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB := one_add_mul_le_pow (a := -u) (by linarith) (3 * k)
  rw [← pow_mul]
  have e : 1 + -u = 1 - u := by ring
  rw [e] at hB
  refine le_trans ?_ hB
  have hk' : ((3 * k : ℕ) : ℝ) ≤ 90 * q := by
    have : 3 * k ≤ 90 * q := by omega
    exact_mod_cast this
  have : ((3 * k : ℕ) : ℝ) * u ≤ 90 * q * u := mul_le_mul_of_nonneg_right hk' hu
  nlinarith

lemma s160_half_odd (q : ℕ) : (1 / 2 : ℝ) ^ (2 * q + 1) = ((1 / 2 : ℝ) ^ q) ^ 2 / 2 := by
  rw [pow_succ, pow_mul']; ring

/-- The pairs with `R' = R`. -/
lemma s160_eps3 (F : S160Facts A δ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hn2 : n ≤ 3 * q * 2 ^ q) :
    (n : ℝ) * (1 / 2 : ℝ) ^ (2 * q + 1) / ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ (2 * q + 1) ≤ δ := by
  have hh := s160_h0 F hδ0 (k := 2 * q + 1) (by have := s160_q_ge F; omega)
  have h1 := s160_Nu hn2
  have h2 := s160_qu F
  rw [s160_half_odd]
  set u := (1 / 2 : ℝ) ^ q
  have hu : 0 ≤ u := by positivity
  have h4 : (n : ℝ) * u ^ 2 ≤ 3 * q * u := by
    calc (n : ℝ) * u ^ 2 = (n * u) * u := by ring
      _ ≤ 3 * q * u := mul_le_mul_of_nonneg_right h1 hu
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The near and swapped pairs. -/
lemma s160_epsd (F : S160Facts A δ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hn2 : n ≤ 3 * q * 2 ^ q) :
    2 * ((4 * (q : ℝ) + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
      ((2 * (s160M A q : ℝ) * (n * (1 / 4 : ℝ) ^ q + ((s160M A q : ℝ) + 1) * (1 / 2 : ℝ) ^ q)) *
        (2 * (s160M A q : ℝ)))) / ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ (4 * q + 2) ≤ δ := by
  have hh := s160_h0 F hδ0 (k := 4 * q + 2) (by have := s160_q_ge F; omega)
  have h1 := s160_Nu hn2
  have h2 := s160_qu F
  have hW := s160_W F hn2
  have hM := s160_Mr_le F
  have hq := s160_q1 F
  have h4 := s160_pow_le F (d := 4) le_rfl
  rw [s160_half_odd]
  set u := (1 / 2 : ℝ) ^ q
  set Wq := (n : ℝ) * (1 / 4 : ℝ) ^ q + ((s160M A q : ℝ) + 1) * u
  have hu : 0 ≤ u := by positivity
  have hM0 : (0 : ℝ) ≤ s160M A q := by positivity
  have hW0 : 0 ≤ Wq := by positivity
  have h5 : (n : ℝ) * (u ^ 2 / 2) ≤ 1 := by
    have : (n : ℝ) * u ^ 2 ≤ 3 * q * u := by
      calc (n : ℝ) * u ^ 2 = (n * u) * u := by ring
        _ ≤ 3 * q * u := mul_le_mul_of_nonneg_right h1 hu
    linarith
  have h6 : 4 * (q : ℝ) + 3 + n * (u ^ 2 / 2) ≤ 8 * q := by linarith
  have h7 : 2 * (s160M A q : ℝ) * Wq ≤ 4 * q * (6 * q * u) :=
    mul_le_mul (by linarith) hW hW0 (by positivity)
  have h8 : (2 * (s160M A q : ℝ) * Wq) * (2 * (s160M A q : ℝ)) ≤ 4 * q * (6 * q * u) * (4 * q) :=
    mul_le_mul h7 (by linarith) (by positivity) (by positivity)
  have h9 : (4 * (q : ℝ) + 3 + n * (u ^ 2 / 2)) *
      ((2 * (s160M A q : ℝ) * Wq) * (2 * (s160M A q : ℝ))) ≤
      8 * q * (4 * q * (6 * q * u) * (4 * q)) :=
    mul_le_mul h6 h8 (by positivity) (by positivity)
  have e : 8 * (q : ℝ) * (4 * q * (6 * q * u) * (4 * q)) = 768 * ((q : ℝ) ^ 4 * u) := by ring
  rw [e] at h9
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ## The factor of the far pairs -/

/-- `Rg ≤ 1 + 6x` when `y B² ≤ x n`, `x ≤ 1/6`. -/
lemma s160_Rg_le {n B : ℕ} {y x : ℝ} (hy : 1 ≤ y) (hB1 : 1 ≤ B) (hn : 0 < (n : ℝ))
    (hx : y * (B : ℝ) ^ 2 ≤ x * n) (hx6 : x ≤ 1 / 6) : s093Rg n B y ≤ 1 + 6 * x := by
  unfold s093Rg
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBB : (B : ℝ) ≤ B ^ 2 := by nlinarith
  have hB2 : (B : ℝ) ^ 2 ≤ y * (B : ℝ) ^ 2 := by nlinarith [sq_nonneg (B : ℝ)]
  have hx0 : 0 ≤ x := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (B : ℝ)]
  have hnB : 6 * (B : ℝ) ≤ n := by nlinarith
  have hnB0 : 0 < (n : ℝ) - B := by linarith
  have hbase : ((n : ℝ) + (y - 1) * B) / (n - B) ≤ 1 + 2 * y * B / n := by
    rw [div_le_iff₀ hnB0]
    have h1 : 2 * y * B / n * (n - B) = 2 * y * B - 2 * y * B * B / n := by
      field_simp
    have h2 : 2 * y * B * B / n ≤ y * B := by
      rw [div_le_iff₀ hn]
      have : 0 ≤ y * B := by positivity
      nlinarith
    nlinarith
  have hb0 : 0 ≤ ((n : ℝ) + (y - 1) * B) / (n - B) := by
    apply div_nonneg _ hnB0.le; nlinarith
  have hx' : 0 ≤ 2 * y * B / n := by positivity
  have h1 : (1 + 2 * y * B / n) ^ B ≤ exp (2 * y * B / n * B) := by
    calc (1 + 2 * y * B / n) ^ B ≤ exp (2 * y * B / n) ^ B :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * y * B / n)]) B
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : 2 * y * B / n * B ≤ 2 * x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]; nlinarith
  have h20 : 0 ≤ 2 * y * B / n * B := by positivity
  have h3 : exp (2 * y * B / n * B) ≤ 1 + 4 * x := by
    calc exp (2 * y * B / n * B) ≤ exp (2 * x) := exp_le_exp.2 h2
      _ ≤ 1 + 2 * (2 * x) := s073_exp_le (by linarith) (by linarith)
      _ = 1 + 4 * x := by ring
  have hden : 1 - x ≤ 1 - (B : ℝ) ^ 2 / n := by
    have : (B : ℝ) ^ 2 / n ≤ x := by rw [div_le_iff₀ hn]; linarith
    linarith
  have hden0 : 0 < 1 - (B : ℝ) ^ 2 / n := by linarith
  rw [div_le_iff₀ hden0]
  calc (((n : ℝ) + (y - 1) * B) / (n - B)) ^ B ≤ (1 + 2 * y * B / n) ^ B :=
        pow_le_pow_left₀ hb0 hbase B
    _ ≤ 1 + 4 * x := h1.trans h3
    _ ≤ (1 + 6 * x) * (1 - x) := by nlinarith
    _ ≤ (1 + 6 * x) * (1 - (B : ℝ) ^ 2 / n) := mul_le_mul_of_nonneg_left hden (by linarith)

set_option maxRecDepth 10000 in
/-- **`Φ ≤ 1 + 17δ`** (with `z = 2^{100}`). -/
lemma s160_Phi (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : q * 2 ^ q ≤ n)
    (hn2 : n ≤ 3 * q * 2 ^ q) : s093Phi n q (s160M A q) ((2 : ℝ) ^ 100) ≤ 1 + 17 * δ := by
  set M := s160M A q with hMdef
  set B := 2 * q + 2 + M with hBdef
  set A1 := (3 * M + 11) / 4 with hAdef
  set Mq := M * M / 8 with hMqdef
  set K := s160D A q + 207 with hKdef
  have hq := s160_q_ge F
  have hqr := s160_q1 F
  have hMle : M ≤ q + q / 250 := s160_M_le F
  have hBle : B ≤ 5 * q := s160_B_le F
  have hB1 : 1 ≤ B := by omega
  have hBr : 100 * (B : ℝ) ^ 2 ≤ n := s160_Bn F hδ1 hn1
  have hMD : M = q + s160D A q := rfl
  clear_value K Mq A1 B M
  have hBr5 : (B : ℝ) ≤ 5 * q := by exact_mod_cast hBle
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    nlinarith
  have hnr1 : (q : ℝ) * 2 ^ q ≤ n := by exact_mod_cast hn1
  have hNu := s160_Nu hn2
  have hu := s160_u_le F
  have hqu := s160_qu F
  have hhp := s093_half_pow_mul q
  have hu0 : (0 : ℝ) < (1 / 2) ^ q := by positivity
  -- `Kh`
  have hKh : ((((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹) ^ (2 * B) ≤ 1 + δ := by
    have h := s160_h0 F hδ0.le (k := 4 * B) (by omega)
    rw [inv_pow, ← pow_mul, show 2 * (2 * B) = 4 * B by ring]
    rw [inv_le_comm₀ (by linarith) (by linarith)]
    refine le_trans ?_ h
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  -- `D₀`
  have hD0 : exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) ≤ 1 + δ := by
    have e : (1 / 2 : ℝ) ^ (2 * q) = ((1 / 2 : ℝ) ^ q) ^ 2 := pow_mul' _ _ _
    have h2 : (1 / 2 : ℝ) ^ q * 2 ^ (q / 2) ≤ (1 / 2 : ℝ) ^ (q / 2) := by
      have a : (1 / 2 : ℝ) ^ q ≤ (1 / 2) ^ (q / 2 + q / 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have b := s093_half_pow_mul (q / 2)
      have c : (0 : ℝ) < 2 ^ (q / 2) := by positivity
      calc (1 / 2 : ℝ) ^ q * 2 ^ (q / 2) ≤ (1 / 2) ^ (q / 2 + q / 2) * 2 ^ (q / 2) :=
            mul_le_mul_of_nonneg_right a c.le
        _ = (1 / 2) ^ (q / 2) * (2 ^ (q / 2) * (1 / 2) ^ (q / 2)) := by rw [pow_add]; ring
        _ = (1 / 2) ^ (q / 2) := by rw [b, mul_one]
    have h1 : 18 * (n : ℝ) * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2) ≤ δ / 2 := by
      rw [e]
      have hF := F.u2
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q * 2 ^ (q / 2) := by positivity
      calc 18 * (n : ℝ) * ((1 / 2 : ℝ) ^ q) ^ 2 * 2 ^ (q / 2)
          = 18 * ((n : ℝ) * (1 / 2) ^ q) * ((1 / 2 : ℝ) ^ q * 2 ^ (q / 2)) := by ring
        _ ≤ 18 * (3 * q) * ((1 / 2 : ℝ) ^ (q / 2)) := by
            apply mul_le_mul _ h2 hp (by positivity)
            linarith
        _ = 54 * ((q : ℝ) * (1 / 2 : ℝ) ^ (q / 2)) := by ring
        _ ≤ 54 * (δ / 200) := by gcongr
        _ ≤ δ / 2 := by linarith
    have h0 : 0 ≤ 18 * (n : ℝ) * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2) := by positivity
    have := s073_exp_le h0 (by linarith)
    linarith
  -- `D₁ / z^q`
  have hD1 : exp (18 * n * (1 / 2 : ℝ) ^ q) / ((2 : ℝ) ^ 100) ^ q ≤ δ := by
    have hq1n : 1 ≤ q := by omega
    have h1 : exp (18 * n * (1 / 2 : ℝ) ^ q) ≤ ((2 : ℝ) ^ 80) ^ q := by
      calc exp (18 * n * (1 / 2 : ℝ) ^ q) ≤ exp ((q : ℕ) * 54) := exp_le_exp.2 (by
            have : 18 * (n : ℝ) * (1 / 2) ^ q = 18 * ((n : ℝ) * (1 / 2) ^ q) := by ring
            rw [this]; linarith)
        _ = exp 54 ^ q := Real.exp_natCast_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le s093_exp54 q
    have h2 : ((2 : ℝ) ^ 100) ^ q = ((2 : ℝ) ^ 80) ^ q * ((2 : ℝ) ^ 20) ^ q := by
      rw [← mul_pow, ← pow_add]
    have h3 : (2 : ℝ) ^ q ≤ ((2 : ℝ) ^ 20) ^ q :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) q
    rw [h2, div_le_iff₀ (by positivity)]
    have h80 : (0 : ℝ) < ((2 : ℝ) ^ 80) ^ q := by positivity
    have h5 : (1 : ℝ) ≤ δ / 5000 * 2 ^ q := by
      have := mul_le_mul_of_nonneg_right hu (show (0 : ℝ) ≤ 2 ^ q by positivity)
      rw [mul_comm, hhp] at this
      exact this
    generalize ((2 : ℝ) ^ 20) ^ q = T at h3 ⊢
    generalize ((2 : ℝ) ^ 80) ^ q = S at h1 h80 ⊢
    have h6 : (1 : ℝ) ≤ δ * T := by
      have h7 := mul_le_mul_of_nonneg_left h3 hδ0.le
      have h2q : (0 : ℝ) < 2 ^ q := by positivity
      have h8 : δ / 5000 * 2 ^ q ≤ δ * 2 ^ q := by
        have := mul_pos hδ0 h2q
        linarith
      exact h5.trans (h8.trans h7)
    calc exp (18 * n * (1 / 2 : ℝ) ^ q) ≤ S * 1 := by rw [mul_one]; exact h1
      _ ≤ S * (δ * T) := mul_le_mul_of_nonneg_left h6 h80.le
      _ = δ * (S * T) := by ring
  -- the two small ratios
  have hA1 : A1 + 200 + q / 8 ≤ q + 200 := by omega
  have hy8 : (2 : ℝ) ^ (A1 + 200) ≤ 2 ^ 200 * (2 ^ q * (1 / 2 : ℝ) ^ (q / 8)) := by
    have a : (2 : ℝ) ^ (A1 + 200 + q / 8) ≤ 2 ^ (q + 200) :=
      pow_le_pow_right₀ (by norm_num) hA1
    have b := s093_half_pow_mul (q / 8)
    have c : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (q / 8) := by positivity
    calc (2 : ℝ) ^ (A1 + 200) = 2 ^ (A1 + 200) * (2 ^ (q / 8) * (1 / 2 : ℝ) ^ (q / 8)) := by
          rw [b, mul_one]
      _ = 2 ^ (A1 + 200 + q / 8) * (1 / 2 : ℝ) ^ (q / 8) := by rw [pow_add _ (A1 + 200)]; ring
      _ ≤ 2 ^ (q + 200) * (1 / 2 : ℝ) ^ (q / 8) := mul_le_mul_of_nonneg_right a c
      _ = _ := by rw [pow_add]; ring
  have hsmall : ∀ y : ℝ, 1 ≤ y → y ≤ 2 ^ (A1 + 200) → s093Rg n B y ≤ 1 + δ := by
    intro y hy1 hy2
    have h8 := F.u8
    have hx : y * (B : ℝ) ^ 2 ≤ δ / 8 * n := by
      have hB2 : (B : ℝ) ^ 2 ≤ (5 * q) ^ 2 := pow_le_pow_left₀ hB0 hBr5 2
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have h2q : (0 : ℝ) < 2 ^ q := by positivity
      have h200 : (0 : ℝ) < 2 ^ 200 := by positivity
      have hy3 := hy2.trans hy8
      generalize (2 : ℝ) ^ 200 = Z at h8 h200 hy3
      have e200 : Z * ((q : ℝ) * (1 / 2 : ℝ) ^ (q / 8)) ≤ δ / 200 := by
        have := mul_le_mul_of_nonneg_left h8 h200.le
        refine this.trans (le_of_eq ?_)
        field_simp
      calc y * (B : ℝ) ^ 2 ≤ Z * (2 ^ q * (1 / 2 : ℝ) ^ (q / 8)) * (5 * q) ^ 2 :=
            mul_le_mul hy3 hB2 (by positivity) (by positivity)
        _ = 25 * (Z * ((q : ℝ) * (1 / 2 : ℝ) ^ (q / 8))) * (q * 2 ^ q) := by ring
        _ ≤ 25 * (δ / 200) * (q * 2 ^ q) := by gcongr
        _ = δ / 8 * (q * 2 ^ q) := by ring
        _ ≤ δ / 8 * n := mul_le_mul_of_nonneg_left hnr1 (by linarith)
    have := s160_Rg_le hy1 hB1 hn0 hx (by linarith)
    linarith
  have hR1 : s093Rg n B (2 ^ A1) ≤ 1 + δ :=
    hsmall _ (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hyz : (2 : ℝ) ^ A1 * ((2 : ℝ) ^ 100) ^ 2 = 2 ^ (A1 + 200) := by
    rw [← pow_mul, ← pow_add]
  have hR2 : s093Rg n B (2 ^ A1 * ((2 : ℝ) ^ 100) ^ 2) ≤ 1 + δ := by
    rw [hyz]; exact hsmall _ (one_le_pow₀ (by norm_num)) le_rfl
  -- the two big ratios
  have hK : ∀ y : ℝ, 1 ≤ y → y ≤ 2 ^ (M + 202) → 1 + 4 * y * B / n ≤ 2 ^ K := by
    intro y hy1 hy2
    have e1 : (2 : ℝ) ^ (M + 202) = 2 ^ q * 2 ^ (s160D A q + 202) := by
      rw [hMD, ← pow_add, add_assoc]
    have e2 : (2 : ℝ) ^ K = 32 * 2 ^ (s160D A q + 202) := by
      rw [hKdef, show s160D A q + 207 = (s160D A q + 202) + 5 by ring, pow_add]; ring
    have hP : (1 : ℝ) ≤ 2 ^ (s160D A q + 202) := one_le_pow₀ (by norm_num)
    have h4 : 4 * y * B / n ≤ 20 * 2 ^ (s160D A q + 202) := by
      rw [div_le_iff₀ hn0]
      have h2q : (0 : ℝ) < 2 ^ q := by positivity
      have hq0 : (0 : ℝ) ≤ q := by positivity
      calc 4 * y * B ≤ 4 * (2 ^ q * 2 ^ (s160D A q + 202)) * (5 * q) := by
            rw [← e1]; gcongr
        _ = 20 * 2 ^ (s160D A q + 202) * (q * 2 ^ q) := by ring
        _ ≤ 20 * 2 ^ (s160D A q + 202) * n := mul_le_mul_of_nonneg_left hnr1 (by positivity)
    rw [e2]; linarith
  have hKBn : K * B + q ≤ Mq := by
    have hd := F.d
    have h1 : K * B ≤ (s160D A q + 207) * (5 * q) := by
      rw [hKdef]; exact Nat.mul_le_mul le_rfl hBle
    have h2 : 8 * ((s160D A q + 207) * (5 * q) + q) ≤ q * q := by nlinarith
    have h3 : q * q ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    rw [hMqdef]
    generalize M * M = X at *
    generalize K * B = Y at *
    generalize (s160D A q + 207) * (5 * q) = Z at *
    generalize q * q = V at *
    omega
  have hKB : (2 : ℝ) ^ (K * B) * (100 / 99) / 2 ^ Mq ≤ δ := by
    have a : (2 : ℝ) ^ (K * B + q) ≤ 2 ^ Mq := pow_le_pow_right₀ (by norm_num) hKBn
    rw [div_le_iff₀ (by positivity)]
    have h2q : (0 : ℝ) < 2 ^ q := by positivity
    have hKB0 : (0 : ℝ) < 2 ^ (K * B) := by positivity
    have h5 : (1 : ℝ) ≤ δ / 5000 * 2 ^ q := by
      have := mul_le_mul_of_nonneg_right hu h2q.le
      rw [mul_comm, hhp] at this
      exact this
    calc (2 : ℝ) ^ (K * B) * (100 / 99) ≤ 2 ^ (K * B) * (δ * 2 ^ q) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hKB0.le
      _ = δ * 2 ^ (K * B + q) := by rw [pow_add]; ring
      _ ≤ δ * 2 ^ Mq := mul_le_mul_of_nonneg_left a hδ0.le
  have hR3 : s093Rg n B (2 ^ (M + 2)) / 2 ^ Mq ≤ δ := by
    have h := s093_Rg_big (one_le_pow₀ (by norm_num)) hBr hB1
      (hK _ (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_left (by norm_num : 2 ≤ 202) _)))
    exact (div_le_div_of_nonneg_right h (by positivity)).trans hKB
  have hR4 : s093Rg n B (2 ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2) / 2 ^ Mq ≤ δ := by
    have hy : (2 : ℝ) ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2 = 2 ^ (M + 202) := by
      rw [← pow_mul, ← pow_add]
    rw [hy]
    have h := s093_Rg_big (one_le_pow₀ (by norm_num)) hBr hB1
      (hK _ (one_le_pow₀ (by norm_num)) le_rfl)
    exact (div_le_div_of_nonneg_right h (by positivity)).trans hKB
  -- nonnegativity
  have hRg0 : ∀ y : ℝ, 1 ≤ y → 0 ≤ s093Rg n B y := fun y hy => s093_Rg_nonneg hy hBr hB1
  have h1 := hRg0 _ (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ A1)
  have h3 := div_nonneg (hRg0 (2 ^ (M + 2)) (one_le_pow₀ (by norm_num)))
    (show (0 : ℝ) ≤ 2 ^ Mq by positivity)
  have h2 := hRg0 (2 ^ A1 * ((2 : ℝ) ^ 100) ^ 2) (by rw [hyz]; exact one_le_pow₀ (by norm_num))
  have h4 := div_nonneg (hRg0 (2 ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2) (by
    rw [← pow_mul, ← pow_add]; exact one_le_pow₀ (by norm_num)))
    (show (0 : ℝ) ≤ 2 ^ Mq by positivity)
  have hE0 := (exp_pos (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2))).le
  have hE1 : 0 ≤ exp (18 * n * (1 / 2 : ℝ) ^ q) / ((2 : ℝ) ^ 100) ^ q := by positivity
  have hKh0 : 0 ≤ ((((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹) ^ (2 * B) := by
    apply pow_nonneg; apply inv_nonneg.2; positivity
  unfold s093Phi
  rw [← hBdef, ← hAdef, ← hMqdef]
  calc ((((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹) ^ (2 * B) *
        (exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) *
          (s093Rg n B (2 ^ A1) + s093Rg n B (2 ^ (M + 2)) / 2 ^ Mq) +
        exp (18 * n * (1 / 2 : ℝ) ^ q) / ((2 : ℝ) ^ 100) ^ q *
          (s093Rg n B (2 ^ A1 * ((2 : ℝ) ^ 100) ^ 2) +
            s093Rg n B (2 ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2) / 2 ^ Mq))
      ≤ (1 + δ) * ((1 + δ) * ((1 + δ) + δ) + δ * ((1 + δ) + δ)) := by
        gcongr
    _ ≤ 1 + 17 * δ := by nlinarith [mul_pos hδ0 hδ0, mul_pos (mul_pos hδ0 hδ0) hδ0]

/-- The failure event. -/
lemma s160_fail (F : S160Facts A δ q) (hn1 : q * 2 ^ q ≤ n) {t : ℕ} (ht : t ≤ s160M A q) :
    2 * ((n : ℝ) * (3 / 4 : ℝ) ^ (n - ((q + 1) + q + t + 1))) ≤ δ := by
  have hq := s160_q_ge F
  have hM := s160_M_le F
  have h10 : 10 * q ≤ n := by
    have : 10 ≤ 2 ^ q := by
      calc 10 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.mul_comm 10 q ▸ Nat.mul_le_mul_left q this).trans hn1
  set k := n / 2 with hk
  have hkq : q ≤ k := by omega
  have hsub : k ≤ n - ((q + 1) + q + t + 1) := by omega
  have h1 : (3 / 4 : ℝ) ^ (n - ((q + 1) + q + t + 1)) ≤ (3 / 4) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub
  have h2 : (n : ℝ) ≤ 2 * k + 1 := by
    have : n ≤ 2 * k + 1 := by omega
    exact_mod_cast this
  have h3 := F.fl k hkq
  have h0 : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
  calc 2 * ((n : ℝ) * (3 / 4 : ℝ) ^ (n - ((q + 1) + q + t + 1)))
      ≤ 2 * ((2 * k + 1) * (3 / 4 : ℝ) ^ k) := by gcongr
    _ ≤ 2 * (δ / 2) := by gcongr
    _ = δ := by ring

end Facts

/-! ## The second moment and the probability at a fixed size -/

section Main

variable {A q n : ℕ} {δ : ℝ}

lemma s160_EW_nonneg (β : Fin 4 → Bool) (q : ℕ) (I : Finset ℕ) :
    0 ≤ ex (1 / 2 : ℝ) (s093W (n := n) β q I) := by
  rw [s093_ex_W]
  exact Finset.sum_nonneg fun _ _ => pr_nonneg (by norm_num) (by norm_num) _

/-- **Step 2 of Corollary 160**: `E[W²] ≤ (1 + 2δ) E[W] + (1 + 17δ) E[W]²`. -/
theorem s160_second_moment (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) (β : Fin 4 → Bool) :
    ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q (s160I A q) x ^ 2) ≤
      (1 + 2 * δ) * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) +
        (1 + 17 * δ) * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ^ 2 := by
  have hq := s160_q_ge F
  have hL : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by norm_num) (by omega)
  have hI : ∀ t ∈ s160I A q, q ≤ t ∧ t ≤ s160M A q := fun t ht => by
    simp only [s160I, Finset.mem_Icc, s160t0] at ht
    omega
  have hqM : q + 1 ≤ s160M A q := by unfold s160M s160D; omega
  have hm₁ : ∀ c : ℕ, 3 * s160M A q < 4 * c → q + 1 - c ≤ s160m1 A q := fun c hc => by
    unfold s160m1
    omega
  have hBn : ((2 * q + 2 + s160M A q : ℕ) : ℝ) ^ 2 < n := by
    have h := s160_Bn F hδ1 hn1
    have h0 : (0 : ℝ) < ((2 * q + 2 + s160M A q : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((2 * q + 2 + s160M A q : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * q + 2 + s160M A q by omega)
      positivity
    linarith
  have h2 := s093_second_moment (n := n) β (by omega : 4 ≤ q) hI hqM hm₁ hBn
    (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 100) (s160_Wq F hδ1 hn2) (s160_Wr F hn2)
  have he3 := s160_eps3 F hδ0.le hδ1 hn2
  have hed := s160_epsd F hδ0.le hδ1 hn2
  have hΦ := s160_Phi F hδ0 hδ1 hn1 hn2
  have hE0 := s160_EW_nonneg (n := n) β q (s160I A q)
  set E := ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q))
  refine h2.trans ?_
  have k1 := mul_le_mul_of_nonneg_right hΦ (sq_nonneg E)
  have k2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1 : ℝ)) he3) hed) hE0
  exact (add_le_add k2 k1).trans (le_of_eq (by ring))

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **The probability of a partition at a fixed size, in terms of `E[W]`**:
`(1 - δ)² E[W] ≤ Pr(𝒢_n ↠ ℱ) ((1 + 2δ) + (1 + 17δ) E[W])`. -/
theorem s160_pi_ge (H : S093Hyp RF cx ch cy cr cq ct) {β : Fin 4 → Bool}
    (hβ0 : RF cy cy ↔ β 0 = true) (hβ1 : RF cr cy ↔ β 1 = true) (hβ2 : RF cq cy ↔ β 2 = true)
    (hβ3 : RF ct cy ↔ β 3 = true) (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) :
    (1 - δ) ^ 2 * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q)) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF) *
        ((1 + 2 * δ) + (1 + 17 * δ) * ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q))) := by
  have hq := s160_q_ge F
  have hI : ∀ t ∈ s160I A q, q ≤ t ∧ t ≤ s160M A q := fun t ht => by
    simp only [s160I, Finset.mem_Icc, s160t0] at ht
    omega
  have hP := s093_prob_ge H hβ0 hβ1 hβ2 hβ3 (q := q) (by omega) (I := s160I A q)
    (fun t ht => by have := (hI t ht).1; omega) (φ := δ) (n := n)
    (fun t ht => s160_fail F hn1 (hI t ht).2) hδ1
  have h2 := s160_second_moment (n := n) F hδ0 hδ1 hn1 hn2 β
  have hE0 := s160_EW_nonneg (n := n) β q (s160I A q)
  set E := ex (1 / 2 : ℝ) (s093W (n := n) β q (s160I A q))
  set E2 := ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q (s160I A q) x ^ 2)
  set pP := prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF)
  have hπ0 : 0 ≤ pP := prob_nonneg (by norm_num) (by norm_num) _
  rcases hE0.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [mul_zero, add_zero]
    exact mul_nonneg hπ0 (by linarith)
  · have hmain : (E * (1 - δ)) ^ 2 ≤ pP * ((1 + 2 * δ) * E + (1 + 17 * δ) * E ^ 2) :=
      hP.trans (mul_le_mul_of_nonneg_left h2 hπ0)
    have e1 : (E * (1 - δ)) ^ 2 = ((1 - δ) ^ 2 * E) * E := by ring
    have e2 : pP * ((1 + 2 * δ) * E + (1 + 17 * δ) * E ^ 2) =
        (pP * ((1 + 2 * δ) + (1 + 17 * δ) * E)) * E := by ring
    rw [e1, e2] at hmain
    exact le_of_mul_le_mul_right hmain h0

end Main

end Modal.Random
