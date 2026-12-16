import Maths.Random.S223Moment

/-!
# S223: the ratio `E[Y²]/E[Y]²` in a window `θ₁ k 2^k ≤ n ≤ θ₂ k 2^k`

With `t = 2^{-k}` the window is `θ₁ k ≤ n t ≤ θ₂ k`. The terms `T_i` of `Rr` are bounded in the
three ranges of the book:

* `Tm0_le`: `T_0 ≤ exp(4θ₂ k t) (1 + 2^{s+2} t/θ₁)^s` (`→ 1`);
* `Tm_mid_le`: for `1 ≤ i`, `i + L ≤ k` (`L = LL k`, `k² ≤ 2^L`):
  `T_i ≤ e^{4θ₂} 2^{s+1} (2^s · 4/(θ₁ k))^i` (the book's small overlaps);
* `Tm_top_le`: for `k < i + L`, with `l = k - i`:
  `T_i ≤ y^l (k+s)^s K^s n^{N₂} 2^{k²} e^{λ n t/pok²}/C(n,k)`, `y = (k+s) n 2^L t²`
  (the book's large overlaps; here `C(k+s, i) ≤ (k+s)^{l+s}`, and the roles with two blocks
  cost a factor `K n` each).
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-! ## Elementary bounds -/

lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : (1 + x) ^ m ≤ exp (m * x) := by
  calc (1 + x) ^ m ≤ exp x ^ m := pow_le_pow_left₀ (by linarith) (by
        have := Real.add_one_le_exp x; linarith) m
    _ = exp (m * x) := by rw [← Real.exp_nat_mul]

lemma one_add_pow_le_two {b : ℝ} (hb : 0 ≤ b) (s : ℕ) : (1 + b) ^ s ≤ 2 ^ s * (1 + b ^ s) := by
  rcases le_total b 1 with h | h
  · calc (1 + b) ^ s ≤ 2 ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
      _ ≤ 2 ^ s * (1 + b ^ s) := by
          have : 0 ≤ b ^ s := by positivity
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) s]
  · calc (1 + b) ^ s ≤ (2 * b) ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
      _ = 2 ^ s * b ^ s := mul_pow 2 b s
      _ ≤ 2 ^ s * (1 + b ^ s) := by
          have : (0 : ℝ) ≤ 2 ^ s := by positivity
          nlinarith

lemma q0_le_t : q0 d k ≤ (1 / 2) ^ k := by
  unfold q0
  have := lam_le_one (d := d)
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

lemma pok_sq_ge (hk : 1 ≤ k) : 1 / 4 ≤ pok d k ^ 2 := by
  have := pok_ge (d := d) hk; nlinarith

lemma t_mul_two_pow (k : ℕ) : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

/-- `1/N ≤ 2/n` when `2(k+s) ≤ n`. -/
lemma inv_N_le {n k s : ℕ} (h : 2 * (k + s) ≤ n) (hn : 0 < n) :
    1 / ((n - (k + s) : ℕ) : ℝ) ≤ 2 / n := by
  have h1 : (n : ℝ) ≤ 2 * ((n - (k + s) : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - (k + s)) := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) < ((n - (k + s) : ℕ) : ℝ) := by
    have : 0 < n - (k + s) := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ h0 (by exact_mod_cast hn)]
  linarith

/-! ## `T_0` -/

section window

variable {n k : ℕ} {θ₁ θ₂ : ℝ}

/-- The window. -/
structure Win (θ₁ θ₂ : ℝ) (n k : ℕ) : Prop where
  pos : 0 < θ₁
  k1 : 1 ≤ k
  ks : Fintype.card ι ≤ k
  big : 2 * (k + Fintype.card ι) ≤ n
  low : θ₁ * k ≤ n * (1 / 2 : ℝ) ^ k
  up : n * (1 / 2 : ℝ) ^ k ≤ θ₂ * k

variable (hw : Win (ι := ι) θ₁ θ₂ n k)
include hw

lemma Win.n_pos : 0 < n := by have := hw.big; have := hw.k1; omega

lemma Win.inv_N : 1 / ((n - (k + Fintype.card ι) : ℕ) : ℝ) ≤
    2 * (1 / 2) ^ k / (θ₁ * k) := by
  refine (inv_N_le hw.big hw.n_pos).trans ?_
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  rw [div_le_div_iff₀ (by exact_mod_cast hw.n_pos) (by have := hw.pos; positivity)]
  have := hw.low
  nlinarith

lemma Win.ks_le : ((k + Fintype.card ι : ℕ) : ℝ) ≤ 2 * k := by
  have := hw.ks; push_cast; have : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hw.ks
  linarith

/-- **`T_0`.** -/
lemma Tm0_le : Tm d n k 0 ≤
    exp (4 * θ₂ * k * (1 / 2) ^ k) * (1 + 2 ^ (Fintype.card ι + 2) * (1 / 2) ^ k / θ₁) ^
      Fintype.card ι := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hp := pok_pos (d := d) hw.k1
  have hp2 := pok_sq_ge (d := d) hw.k1
  have hq : q0 d k ≤ t := q0_le_t
  have hq0 := q0_nonneg (d := d) (k := k)
  unfold Tm
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_pow two_ne_zero,
    pow_zero, mul_one, mul_zero, zero_add]
  -- the binomial ratio
  have hA : ((n - (k + s)).choose k : ℝ) / n.choose k ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Nat.choose_pos (by have := hw.big; omega))]
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le _ _)
  -- the outside points
  have hW : (1 + q0 d k * t / pok d k ^ 2) ^ n ≤ exp (4 * θ₂ * k * t) := by
    refine (one_add_pow_le_exp (by positivity) n).trans (exp_le_exp.2 ?_)
    have h1 : q0 d k * t / pok d k ^ 2 ≤ 4 * t * t := by
      rw [div_le_iff₀ (by positivity)]
      have : q0 d k * t ≤ t * t := mul_le_mul_of_nonneg_right hq ht0.le
      nlinarith
    have h2 : (n : ℝ) * (4 * t * t) ≤ 4 * θ₂ * k * t := by nlinarith [hw.up]
    calc (n : ℝ) * (q0 d k * t / pok d k ^ 2) ≤ n * (4 * t * t) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ _ := h2
  -- the roles
  have hP : ∏ j : ι, (1 + ((k + s : ℕ) : ℝ) * 2 ^ s / ((n - (k + s) : ℕ) : ℝ)) ≤
      (1 + 2 ^ (s + 2) * t / θ₁) ^ s := by
    rw [prod_const, card_univ]
    refine pow_le_pow_left₀ (by positivity) ?_ s
    have h1 := hw.inv_N
    have h2 := hw.ks_le
    have e : ((k + s : ℕ) : ℝ) * 2 ^ s / ((n - (k + s) : ℕ) : ℝ) =
        ((k + s : ℕ) : ℝ) * 2 ^ s * (1 / ((n - (k + s) : ℕ) : ℝ)) := by ring
    rw [e]
    calc 1 + ((k + s : ℕ) : ℝ) * 2 ^ s * (1 / ((n - (k + s) : ℕ) : ℝ))
        ≤ 1 + (2 * k) * 2 ^ s * (2 * t / (θ₁ * k)) := by gcongr
      _ = 1 + 2 ^ (s + 2) * t / θ₁ := by rw [pow_add]; field_simp
  have hA0 : 0 ≤ ((n - (k + s)).choose k : ℝ) / n.choose k := by positivity
  have hW0 : 0 ≤ (1 + q0 d k * t / pok d k ^ 2) ^ n := by positivity
  calc ((n - (k + s)).choose k : ℝ) / n.choose k * (1 + q0 d k * t / pok d k ^ 2) ^ n *
        ∏ j : ι, (1 + ((k + s : ℕ) : ℝ) * 2 ^ s / ((n - (k + s) : ℕ) : ℝ))
      ≤ 1 * exp (4 * θ₂ * k * t) * (1 + 2 ^ (s + 2) * t / θ₁) ^ s := by
        gcongr
    _ = _ := by ring

/-- The binomial factor of the small overlaps. -/
lemma A_mid_le {i : ℕ} (hi : i ≤ k) (hL : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k) :
    ((k + Fintype.card ι).choose i : ℝ) * ((n - (k + Fintype.card ι)).choose (k - i) : ℝ) /
      n.choose k * 2 ^ (i ^ 2) ≤ (4 / (θ₁ * k)) ^ i := by
  set s := Fintype.card ι
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hkn : k ≤ n := by have := hw.big; omega
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by have := hw.big; have := hw.k1; omega
    exact_mod_cast this
  -- the three factors
  have h1 : ((k + s).choose i : ℝ) ≤ ((k + s : ℕ) : ℝ) ^ i := by
    exact_mod_cast Nat.choose_le_pow (k + s) i
  have h2 : ((n - (k + s)).choose (k - i) : ℝ) ≤ (n.choose (k - i) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (k - i) (Nat.sub_le _ _)
  have h3 : (n.choose (k - i) : ℝ) * ((n - k : ℕ) : ℝ) ^ i ≤ n.choose k * (k : ℝ) ^ i := by
    exact_mod_cast choose_shift hkn i hi
  have h4 : (n.choose (k - i) : ℝ) / n.choose k ≤ ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ i := by
    rw [div_pow, div_le_div_iff₀ hch (by positivity)]; linarith
  have hbase : ((k + s : ℕ) : ℝ) * ((k : ℝ) / ((n - k : ℕ) : ℝ)) * 2 ^ i ≤ 4 / (θ₁ * k) := by
    have hks : ((k + s : ℕ) : ℝ) ≤ 2 * k := hw.ks_le
    have hn2 : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - k) := by have := hw.big; omega
      exact_mod_cast this
    have hlow := hw.low
    have ht2 := t_mul_two_pow k
    rw [show ((k + s : ℕ) : ℝ) * ((k : ℝ) / ((n - k : ℕ) : ℝ)) * 2 ^ i =
      ((k + s : ℕ) : ℝ) * k * 2 ^ i / ((n - k : ℕ) : ℝ) by ring,
      div_le_div_iff₀ hnk (by positivity)]
    have e1 : ((k + s : ℕ) : ℝ) * k * 2 ^ i * (θ₁ * k) ≤ 2 * k * k * 2 ^ i * (θ₁ * k) := by
      gcongr
    have e2 : 2 * (k : ℝ) * k * 2 ^ i * (θ₁ * k) = 2 * θ₁ * k * (2 ^ i * k ^ 2) := by ring
    have e3 : 2 * θ₁ * k * (2 ^ i * k ^ 2) ≤ 2 * θ₁ * k * 2 ^ k := by gcongr
    have e4 : θ₁ * k * 2 ^ k ≤ n := by
      have := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rw [mul_assoc (n : ℝ), ht2, mul_one] at this; exact this
    nlinarith
  have hA0 : 0 ≤ ((k + s : ℕ) : ℝ) * ((k : ℝ) / ((n - k : ℕ) : ℝ)) * 2 ^ i := by positivity
  calc ((k + s).choose i : ℝ) * ((n - (k + s)).choose (k - i) : ℝ) / n.choose k * 2 ^ (i ^ 2)
      ≤ ((k + s : ℕ) : ℝ) ^ i * ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ i * ((2 : ℝ) ^ i) ^ i := by
        rw [mul_div_assoc, ← pow_mul, ← sq]
        gcongr
        exact (div_le_div_of_nonneg_right h2 hch.le).trans h4
    _ = (((k + s : ℕ) : ℝ) * ((k : ℝ) / ((n - k : ℕ) : ℝ)) * 2 ^ i) ^ i := by
        rw [mul_pow, mul_pow]
    _ ≤ (4 / (θ₁ * k)) ^ i := pow_le_pow_left₀ hA0 hbase i

omit hw in
lemma half_pow_sub {k i : ℕ} (hi : i ≤ k) : (1 / 2 : ℝ) ^ (k - i) = (1 / 2) ^ k * 2 ^ i := by
  have : (1 / 2 : ℝ) ^ (k - i) * (1 / 2) ^ i = (1 / 2) ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [← this, mul_assoc, ← mul_pow]; norm_num

/-- The outside points, small overlaps. -/
lemma W_mid_le {i : ℕ} (hi : i ≤ k) (hL : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k) :
    Wt d n k i ≤ exp (4 * θ₂) := by
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 < t := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hw.k1
  have hp2 := pok_sq_ge (d := d) hw.k1
  have hq : q0 d k ≤ t := q0_le_t
  have hq0 := q0_nonneg (d := d) (k := k)
  have ht2 : t * 2 ^ k = 1 := t_mul_two_pow k
  have hti : t * 2 ^ i * k ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL ht0.le
    rw [ht2] at this; linarith
  unfold Wt
  rw [half_pow_sub hi]
  refine (one_add_pow_le_exp (by positivity) n).trans (exp_le_exp.2 ?_)
  have h1 : q0 d k * (t * 2 ^ i) / pok d k ^ 2 ≤ 4 * t * (t * 2 ^ i) := by
    rw [div_le_iff₀ (by positivity)]
    have : q0 d k * (t * 2 ^ i) ≤ t * (t * 2 ^ i) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    nlinarith [show (0 : ℝ) ≤ t * (t * 2 ^ i) by positivity]
  have hup := hw.up
  have h2 : (n : ℝ) * t * (t * 2 ^ i) ≤ θ₂ := by
    have hθ2 : 0 ≤ θ₂ := by
      have := hw.low; have := hw.pos
      have : 0 ≤ (n : ℝ) * t := by positivity
      nlinarith
    calc (n : ℝ) * t * (t * 2 ^ i) ≤ θ₂ * k * (t * 2 ^ i) :=
          mul_le_mul_of_nonneg_right hup (by positivity)
      _ = θ₂ * (k * (t * 2 ^ i)) := by ring
      _ ≤ θ₂ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hθ2
          nlinarith
      _ = θ₂ := mul_one _
  calc (n : ℝ) * (q0 d k * (t * 2 ^ i) / pok d k ^ 2) ≤ n * (4 * t * (t * 2 ^ i)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = 4 * (n * t * (t * 2 ^ i)) := by ring
    _ ≤ 4 * θ₂ := by linarith

/-- The roles, small overlaps. -/
lemma P_mid_le {i : ℕ} (hL : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k)
    (hc : 2 ^ (Fintype.card ι + 2) ≤ θ₁ * k ^ 2) :
    ∏ j : ι, (1 + ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (d.cnt j * i + Fintype.card ι) /
      ((n - (k + Fintype.card ι) : ℕ) : ℝ)) ≤
      2 ^ (Fintype.card ι + 1) * ((2 : ℝ) ^ Fintype.card ι) ^ i := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have ht2 : t * 2 ^ k = 1 := t_mul_two_pow k
  have hti : t * 2 ^ i * k ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL ht0.le
    rw [ht2] at this; linarith
  have hN := hw.inv_N
  have hks : ((k + s : ℕ) : ℝ) ≤ 2 * k := hw.ks_le
  set b : ℝ := ((k + s : ℕ) : ℝ) * 2 ^ (2 * i + s) / ((n - (k + s) : ℕ) : ℝ)
  have hb0 : 0 ≤ b := by positivity
  have hfac : ∀ j, 1 + ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) /
      ((n - (k + s) : ℕ) : ℝ) ≤ 1 + b := by
    intro j
    have : (2 : ℝ) ^ (d.cnt j * i + s) ≤ 2 ^ (2 * i + s) :=
      pow_le_pow_right₀ (by norm_num) (by have := d.cnt_le j; nlinarith)
    have : ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) ≤ ((k + s : ℕ) : ℝ) * 2 ^ (2 * i + s) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have hN0 : (0 : ℝ) ≤ ((n - (k + s) : ℕ) : ℝ) := Nat.cast_nonneg _
    have := div_le_div_of_nonneg_right this hN0
    linarith
  have hb : b ≤ 2 ^ i := by
    have e : b = ((k + s : ℕ) : ℝ) * 2 ^ (2 * i + s) * (1 / ((n - (k + s) : ℕ) : ℝ)) := by
      simp only [b]; ring
    rw [e]
    calc ((k + s : ℕ) : ℝ) * 2 ^ (2 * i + s) * (1 / ((n - (k + s) : ℕ) : ℝ))
        ≤ (2 * k) * 2 ^ (2 * i + s) * (2 * t / (θ₁ * k)) := by gcongr
      _ = 2 ^ i * (2 ^ (s + 2) * (t * 2 ^ i) / θ₁) := by
          rw [pow_add, pow_mul', pow_add]; field_simp
      _ ≤ 2 ^ i * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hθ]
          calc (2 : ℝ) ^ (s + 2) * (t * 2 ^ i) ≤ θ₁ * k ^ 2 * (t * 2 ^ i) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = θ₁ * (t * 2 ^ i * k ^ 2) := by ring
            _ ≤ θ₁ * 1 := mul_le_mul_of_nonneg_left hti hθ.le
            _ = θ₁ := mul_one _
      _ = 2 ^ i := mul_one _
  calc ∏ j : ι, (1 + ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ))
      ≤ ∏ _j : ι, (1 + b) := Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hfac j
    _ = (1 + b) ^ s := by rw [prod_const, card_univ]
    _ ≤ 2 ^ s * (1 + b ^ s) := one_add_pow_le_two hb0 s
    _ ≤ 2 ^ s * (1 + ((2 : ℝ) ^ i) ^ s) := by gcongr
    _ ≤ 2 ^ s * (2 * ((2 : ℝ) ^ s) ^ i) := by
        rw [← pow_mul, ← pow_mul, mul_comm i s]
        have : (1 : ℝ) ≤ 2 ^ (s * i) := one_le_pow₀ (by norm_num)
        gcongr; linarith
    _ = 2 ^ (s + 1) * ((2 : ℝ) ^ s) ^ i := by ring

/-- **`T_i` for small overlaps.** -/
lemma Tm_mid_le {i : ℕ} (hi : i ≤ k) (hL : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k)
    (hc : 2 ^ (Fintype.card ι + 2) ≤ θ₁ * k ^ 2) :
    Tm d n k i ≤ exp (4 * θ₂) * 2 ^ (Fintype.card ι + 1) *
      (2 ^ Fintype.card ι * (4 / (θ₁ * k))) ^ i := by
  have hA := A_mid_le hw hi hL
  have hW := W_mid_le (d := d) hw hi hL
  have hP := P_mid_le (d := d) hw hL hc
  have hW0 := Wt_nonneg (d := d) n k i hw.k1
  unfold Tm
  simp only
  rw [show ∀ a b c : ℝ, a * b * c = a * (b * c) from fun a b c => by ring] at *
  have e : (1 + q0 d k * (1 / 2) ^ (k - i) / pok d k ^ 2) ^ n = Wt d n k i := rfl
  rw [e]
  have hA0 : 0 ≤ ((k + Fintype.card ι).choose i : ℝ) *
      ((n - (k + Fintype.card ι)).choose (k - i) : ℝ) / n.choose k * 2 ^ (i ^ 2) := by
    positivity
  calc ((k + Fintype.card ι).choose i : ℝ) * ((n - (k + Fintype.card ι)).choose (k - i) : ℝ) /
        n.choose k * 2 ^ (i ^ 2) * (Wt d n k i * ∏ j : ι, (1 + ((k + Fintype.card ι : ℕ) : ℝ) *
          2 ^ (d.cnt j * i + Fintype.card ι) / ((n - (k + Fintype.card ι) : ℕ) : ℝ)))
      ≤ (4 / (θ₁ * k)) ^ i * (exp (4 * θ₂) * (2 ^ (Fintype.card ι + 1) *
          ((2 : ℝ) ^ Fintype.card ι) ^ i)) := by
        have := hw.pos
        have : (0 : ℝ) ≤ (4 / (θ₁ * k)) ^ i := by positivity
        gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The constant of the roles in the large overlaps. -/
noncomputable def Kc (s : ℕ) (θ₁ : ℝ) : ℝ := 1 + 2 ^ (s + 2) / θ₁ + 2 ^ (s + 2) / θ₁ ^ 2

omit hw in
lemma two_pow_sq {i l k : ℕ} (h : i + l = k) :
    (2 : ℝ) ^ (i ^ 2) = 2 ^ (k ^ 2) * ((2 : ℝ) ^ l) ^ l * (((1 / 2 : ℝ) ^ k) ^ 2) ^ l := by
  have e : i ^ 2 + 2 * k * l = k ^ 2 + l * l := by subst h; ring
  have h2 : (2 : ℝ) ^ (i ^ 2) * 2 ^ (2 * k * l) = 2 ^ (k ^ 2) * 2 ^ (l * l) := by
    rw [← pow_add, ← pow_add, e]
  have h3 : (((1 / 2 : ℝ) ^ k) ^ 2) ^ l = (1 / 2) ^ (2 * k * l) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  have h4 : (2 : ℝ) ^ (2 * k * l) * (1 / 2) ^ (2 * k * l) = 1 := by rw [← mul_pow]; norm_num
  rw [h3, ← pow_mul]
  calc (2 : ℝ) ^ (i ^ 2) = 2 ^ (i ^ 2) * (2 ^ (2 * k * l) * (1 / 2) ^ (2 * k * l)) := by
        rw [h4, mul_one]
    _ = 2 ^ (i ^ 2) * 2 ^ (2 * k * l) * (1 / 2) ^ (2 * k * l) := by ring
    _ = _ := by rw [h2]

/-- The roles, large overlaps. -/
lemma P_top_le {i : ℕ} (hi : i ≤ k) :
    ∏ j : ι, (1 + ((k + Fintype.card ι : ℕ) : ℝ) * 2 ^ (d.cnt j * i + Fintype.card ι) /
      ((n - (k + Fintype.card ι) : ℕ) : ℝ)) ≤
      Kc (Fintype.card ι) θ₁ ^ Fintype.card ι * (n : ℝ) ^ d.N2 := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have ht2 : t * 2 ^ k = 1 := t_mul_two_pow k
  have hN := hw.inv_N
  have hks : ((k + s : ℕ) : ℝ) ≤ 2 * k := hw.ks_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hw.n_pos
  have h2k : (2 : ℝ) ^ k ≤ n / θ₁ := by
    rw [le_div_iff₀ hθ]
    have := mul_le_mul_of_nonneg_right hw.low (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [mul_assoc (n : ℝ), ht2, mul_one] at this
    nlinarith
  have hK1 : 1 + 2 ^ (s + 2) / θ₁ ≤ Kc s θ₁ := by
    unfold Kc
    have : 0 ≤ (2 : ℝ) ^ (s + 2) / θ₁ ^ 2 := by positivity
    linarith
  have hK0 : 0 ≤ Kc s θ₁ := by unfold Kc; positivity
  -- one factor
  have hbase : ∀ c : ℕ, c ≤ 2 → ((k + s : ℕ) : ℝ) * 2 ^ (c * i + s) /
      ((n - (k + s) : ℕ) : ℝ) ≤ 2 ^ (s + 2) / θ₁ * (2 ^ k) ^ (c - 1) := by
    intro c hc
    have hexp : (2 : ℝ) ^ (c * i + s) ≤ 2 ^ k * (2 ^ k) ^ (c - 1) * 2 ^ s := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      rcases Nat.lt_or_ge c 1 with h | h
      · interval_cases c; simp
      · have : c * i ≤ c * k := Nat.mul_le_mul_left c hi
        have : c * k = k + k * (c - 1) := by
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          simp; ring
        omega
    have e : ((k + s : ℕ) : ℝ) * 2 ^ (c * i + s) / ((n - (k + s) : ℕ) : ℝ) =
        ((k + s : ℕ) : ℝ) * 2 ^ (c * i + s) * (1 / ((n - (k + s) : ℕ) : ℝ)) := by ring
    rw [e]
    calc ((k + s : ℕ) : ℝ) * 2 ^ (c * i + s) * (1 / ((n - (k + s) : ℕ) : ℝ))
        ≤ (2 * k) * (2 ^ k * (2 ^ k) ^ (c - 1) * 2 ^ s) * (2 * t / (θ₁ * k)) := by gcongr
      _ = 2 ^ (s + 2) / θ₁ * (2 ^ k) ^ (c - 1) * (t * 2 ^ k) := by
          rw [pow_add]; field_simp
      _ = _ := by rw [ht2, mul_one]
  have hfac : ∀ j, 1 + ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ) ≤
      if d.cnt j = 2 then Kc s θ₁ * n else Kc s θ₁ := by
    intro j
    have hb := hbase (d.cnt j) (d.cnt_le j)
    split_ifs with h2
    · rw [h2] at hb
      simp only [show 2 - 1 = 1 from rfl, pow_one] at hb
      have : 2 ^ (s + 2) / θ₁ * 2 ^ k ≤ 2 ^ (s + 2) / θ₁ ^ 2 * n := by
        calc 2 ^ (s + 2) / θ₁ * 2 ^ k ≤ 2 ^ (s + 2) / θ₁ * (n / θ₁) := by gcongr
          _ = 2 ^ (s + 2) / θ₁ ^ 2 * n := by field_simp
      rw [h2]
      have hKn : 1 + 2 ^ (s + 2) / θ₁ ^ 2 * n ≤ Kc s θ₁ * n := by
        unfold Kc
        have : 0 ≤ (2 : ℝ) ^ (s + 2) / θ₁ := by positivity
        nlinarith
      linarith
    · have hc1 : d.cnt j - 1 = 0 := by have := d.cnt_le j; omega
      rw [hc1, pow_zero, mul_one] at hb
      linarith
  calc ∏ j : ι, (1 + ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ))
      ≤ ∏ j : ι, (if d.cnt j = 2 then Kc s θ₁ * n else Kc s θ₁) :=
        Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hfac j
    _ = Kc s θ₁ ^ s * (n : ℝ) ^ d.N2 := by
        rw [Finset.prod_ite, prod_const, prod_const, mul_pow]
        have hN2 : (univ.filter fun j => d.cnt j = 2).card = d.N2 := by
          unfold Dat.N2; congr 1; ext j; simp [Dat.cnt_eq_two]
        have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
          (fun j => d.cnt j = 2)
        rw [hN2, card_univ] at hsum
        rw [hN2, show s = d.N2 + _ from hsum.symm, pow_add]; ring

/-- The common factor of the large overlaps. -/
noncomputable def Rest (d : Dat ι) (θ₁ : ℝ) (n k : ℕ) : ℝ :=
  ((k + Fintype.card ι : ℕ) : ℝ) ^ Fintype.card ι * Kc (Fintype.card ι) θ₁ ^ Fintype.card ι *
    (n : ℝ) ^ d.N2 * 2 ^ (k ^ 2) * exp (d.lam * (n * (1 / 2) ^ k) / pok d k ^ 2) / n.choose k

/-- **`T_i` for large overlaps**, `l = k - i`. -/
lemma Tm_top_le {i : ℕ} (hi : i ≤ k) :
    Tm d n k i ≤ (((k + Fintype.card ι : ℕ) : ℝ) * n * ((1 / 2 : ℝ) ^ k) ^ 2 * 2 ^ (k - i)) ^
      (k - i) * Rest d θ₁ n k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  set l := k - i with hl
  have hil : i + l = k := by omega
  have hkn : k ≤ n := by have := hw.big; omega
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hp := pok_pos (d := d) hw.k1
  have hq0 := q0_nonneg (d := d) (k := k)
  -- binomials
  have h1 : ((k + s).choose i : ℝ) ≤ ((k + s : ℕ) : ℝ) ^ (l + s) := by
    rw [← Nat.choose_symm (by omega : i ≤ k + s)]
    have : k + s - i = l + s := by omega
    rw [this]; exact_mod_cast Nat.choose_le_pow (k + s) (l + s)
  have h2 : ((n - (k + s)).choose l : ℝ) ≤ (n : ℝ) ^ l := by
    have := Nat.choose_le_pow (n - (k + s)) l
    have h' : (n - (k + s)) ^ l ≤ n ^ l := Nat.pow_le_pow_left (Nat.sub_le _ _) l
    exact_mod_cast this.trans h'
  -- the outside points
  have hW : Wt d n k i ≤ exp (d.lam * (n * t) / pok d k ^ 2) := by
    unfold Wt
    refine (one_add_pow_le_exp (by positivity) n).trans (exp_le_exp.2 ?_)
    have : (1 / 2 : ℝ) ^ (k - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e : d.lam * (n * t) / pok d k ^ 2 = n * (q0 d k / pok d k ^ 2) := by
      unfold q0; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_div_right_comm]
    exact mul_le_of_le_one_right (by positivity) this
  have hP := P_top_le (d := d) hw hi
  have hW0 := Wt_nonneg (d := d) n k i hw.k1
  unfold Tm Rest
  simp only
  rw [two_pow_sq hil]
  have e : (1 + q0 d k * (1 / 2) ^ (k - i) / pok d k ^ 2) ^ n = Wt d n k i := rfl
  rw [e]
  have hK0 : 0 ≤ Kc s θ₁ := by unfold Kc; have := hw.pos; positivity
  calc ((k + s).choose i : ℝ) * ((n - (k + s)).choose l : ℝ) / n.choose k *
        (2 ^ (k ^ 2) * ((2 : ℝ) ^ l) ^ l * (t ^ 2) ^ l) * Wt d n k i *
        ∏ j : ι, (1 + ((k + s : ℕ) : ℝ) * 2 ^ (d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ))
      ≤ ((k + s : ℕ) : ℝ) ^ (l + s) * (n : ℝ) ^ l / n.choose k *
        (2 ^ (k ^ 2) * ((2 : ℝ) ^ l) ^ l * (t ^ 2) ^ l) * exp (d.lam * (n * t) / pok d k ^ 2) *
        (Kc s θ₁ ^ s * (n : ℝ) ^ d.N2) := by
        gcongr
    _ = _ := by rw [pow_add]; ring

omit hw in
lemma geom_le2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (m : ℕ) :
    ∑ i ∈ range m, x ^ i ≤ 2 := by
  refine (geom_le hx0 (by linarith) m).trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

omit hw in
lemma sum_union3_le (A B C U : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hU : U ⊆ A ∪ B ∪ C) : ∑ i ∈ U, f i ≤ ∑ i ∈ A, f i + ∑ i ∈ B, f i + ∑ i ∈ C, f i := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg hU fun i _ _ => hf i).trans ?_
  have h1 := Finset.sum_union_inter (s₁ := A ∪ B) (s₂ := C) (f := f)
  have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h3 : 0 ≤ ∑ i ∈ (A ∪ B) ∩ C, f i := Finset.sum_nonneg fun i _ => hf i
  have h4 : 0 ≤ ∑ i ∈ A ∩ B, f i := Finset.sum_nonneg fun i _ => hf i
  linarith

/-- **The sum of the terms.** -/
lemma sumTm_le (hc : 2 ^ (Fintype.card ι + 2) ≤ θ₁ * k ^ 2)
    (hx : 2 ^ Fintype.card ι * (4 / (θ₁ * k)) ≤ 1 / 2)
    (hy : ((k + Fintype.card ι : ℕ) : ℝ) * n * ((1 / 2 : ℝ) ^ k) ^ 2 * 2 ^ LL k ≤ 1 / 2) :
    ∑ i ∈ range (k + 1), Tm d n k i ≤
      exp (4 * θ₂ * k * (1 / 2) ^ k) * (1 + 2 ^ (Fintype.card ι + 2) * (1 / 2) ^ k / θ₁) ^
        Fintype.card ι +
      exp (4 * θ₂) * 2 ^ (Fintype.card ι + 1) * (2 * (2 ^ Fintype.card ι * (4 / (θ₁ * k)))) +
      2 * Rest d θ₁ n k := by
  classical
  set s := Fintype.card ι
  set L := LL k
  set x : ℝ := 2 ^ s * (4 / (θ₁ * k))
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hx0 : 0 ≤ x := by positivity
  have hT0 := Tm0_le (d := d) hw
  have hTnn : ∀ i, 0 ≤ Tm d n k i := fun i => Tm_nonneg n k i hw.k1
  have hR0 : 0 ≤ Rest d θ₁ n k := by
    unfold Rest
    have : 0 ≤ Kc s θ₁ := by unfold Kc; positivity
    have hkn : k ≤ n := by have := hw.big; omega
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
    positivity
  have hsplit := sum_union3_le {0} ((range (k + 1)).filter fun i => 1 ≤ i ∧ i + L ≤ k)
    ((range (k + 1)).filter fun i => k < i + L) (range (k + 1)) (Tm d n k) hTnn (by
      intro i hi
      simp only [mem_union, mem_singleton, mem_filter]
      by_cases h0 : i = 0
      · exact Or.inl (Or.inl h0)
      · by_cases hL : i + L ≤ k
        · exact Or.inl (Or.inr ⟨hi, by omega, hL⟩)
        · exact Or.inr ⟨hi, by omega⟩)
  refine hsplit.trans ?_
  rw [sum_singleton]
  refine add_le_add (add_le_add hT0 ?_) ?_
  · -- the small overlaps
    have hmid : ∀ i ∈ (range (k + 1)).filter (fun i => 1 ≤ i ∧ i + L ≤ k),
        Tm d n k i ≤ exp (4 * θ₂) * 2 ^ (s + 1) * (if 1 ≤ i then x ^ i else 0) := by
      intro i hi
      obtain ⟨hi1, hi2, hi3⟩ := mem_filter.1 hi
      rw [if_pos hi2]
      refine Tm_mid_le (d := d) hw (by rw [mem_range] at hi1; omega) ?_ hc
      have h1 : (k : ℝ) ^ 2 ≤ 2 ^ L := by exact_mod_cast LL_ge k
      have h2 : (2 : ℝ) ^ i * 2 ^ L ≤ 2 ^ k := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hi3
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) i]
    refine (Finset.sum_le_sum hmid).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i ∈ (range (k + 1)).filter (fun i => 1 ≤ i ∧ i + L ≤ k),
          (if 1 ≤ i then x ^ i else 0)
        ≤ ∑ i ∈ range (k + 1), (if 1 ≤ i then x ^ i else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by
            split_ifs <;> positivity
      _ = x * ∑ i ∈ range k, x ^ i := by
          rw [Finset.sum_range_succ', Finset.mul_sum]
          simp only [Nat.le_add_left, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq,
            not_true_eq_false, add_zero]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ x * 2 := mul_le_mul_of_nonneg_left (geom_le2 hx0 hx k) hx0
      _ = 2 * x := by ring
  · -- the large overlaps
    set y : ℝ := ((k + s : ℕ) : ℝ) * n * ((1 / 2 : ℝ) ^ k) ^ 2 * 2 ^ L
    have hy0 : 0 ≤ y := by positivity
    have htop : ∀ i ∈ (range (k + 1)).filter (fun i => k < i + L),
        Tm d n k i ≤ y ^ (k - i) * Rest d θ₁ n k := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
      have hik : i ≤ k := by rw [mem_range] at hi1; omega
      refine (Tm_top_le (d := d) hw hik).trans (mul_le_mul_of_nonneg_right ?_ hR0)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (2 : ℝ) ^ (k - i) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
      have h0 : (0 : ℝ) ≤ ((k + s : ℕ) : ℝ) * n * ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left this h0
    refine (Finset.sum_le_sum htop).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hR0
    calc ∑ i ∈ (range (k + 1)).filter (fun i => k < i + L), y ^ (k - i)
        ≤ ∑ i ∈ range (k + 1), y ^ (k - i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
      _ = ∑ i ∈ range (k + 1), y ^ i := Finset.sum_range_reflect (fun i => y ^ i) (k + 1)
      _ ≤ 2 := geom_le2 hy0 hy (k + 1)

end window

end Modal.S223
