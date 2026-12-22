import Maths.Random.S160Second
import Maths.Random.S160Pois

/-!
# S160, part 4: the expected number to the constant (step 1 of Corollary 160)

* `s160_term_ge` (one size of `T`, exact form of the book's lower bound): with
  `μ = n 2^{-(q+1)}`, `ν = n 2^{-t}`, `S = 2q + 2 + t`,
  `|Cfg_t| π_t ≥ (1 - S²/n)⁴ μ p_μ(q+1) p_μ(q) p_μ(t) exp(-ν - err)`.
* `s160n a q = ⌈2^{q+1} (q + a √q)⌉` (the book's `n_q`), `s160mu a q = n_q 2^{-(q+1)}`;
  `s160_mu_tendsto`: `(μ_q - q)/√q → a`; `s160_n_range`: `q 2^q ≤ n_q ≤ 3 q 2^q` for large `q`.
* `s160_EW_liminf` (the book's Claim 1, lower bound, in a slightly weaker form):
  for every `ε > 0`, for all large `q`,
  `E[W] ≥ φ(a)² (Φ(a) - 2 Φ(a - A)) - ε` at `n = n_q` (the book: `Φ(a) - Φ(a - A)`; the
  difference disappears as `A → ∞`).
-/

namespace Modal.Random

open Real Filter Topology

set_option maxHeartbeats 2000000 in
/-- **One size of `T`, from below, with the Poisson probabilities.** -/
theorem s160_term_ge {n q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hSn : (2 * q + 2 + t) ^ 2 < n) (hqt : q + 1 ≤ t) :
    (1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n) ^ 4 * ((n : ℝ) * (1 / 2) ^ (q + 1)) *
        (s159p ((n : ℝ) * (1 / 2) ^ (q + 1)) (q + 1) * s159p ((n : ℝ) * (1 / 2) ^ (q + 1)) q *
          s159p ((n : ℝ) * (1 / 2) ^ (q + 1)) t) *
        exp (-((n : ℝ) * (1 / 2) ^ t) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 -
          2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2) ≤
      ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
  set S := 2 * q + 2 + t with hS
  set μ := (n : ℝ) * (1 / 2) ^ (q + 1) with hμ
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hSn
    exact_mod_cast this
  have hn1 : 1 ≤ n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hSn
    omega
  have hμ0 : 0 < μ := by positivity
  have hSn' : S < n := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) S) hSn
  have hSr : (S : ℝ) ^ 2 < n := by exact_mod_cast hSn
  have hε : 0 ≤ 1 - (S : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one hn0]; exact hSr.le
  -- the number of configurations
  have hcfg := s062_card_cfg_ge (s093sz q t) hn1
  rw [Fin.prod_univ_four, Fin.sum_univ_four] at hcfg
  simp only [s093sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Nat.choose_one_right] at hcfg
  have hsum : ((1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + (q : ℝ) + (t : ℝ) = (S : ℝ) := by
    rw [hS]; push_cast; ring
  push_cast at hcfg hsum
  rw [show (1 : ℝ) + (q + 1) + q + t = (S : ℝ) by rw [hS]; push_cast; ring] at hcfg
  -- the binomial coefficients
  have c1 := s093_choose_ge (n := n) (k := q + 1) (S := S) (by omega) hSn'
  have c2 := s093_choose_ge (n := n) (k := q) (S := S) (by omega) hSn'
  have c3 := s093_choose_ge (n := n) (k := t) (S := S) (by omega) hSn'
  have hkS : ∀ k : ℕ, k ≤ S → 1 - (S : ℝ) ^ 2 / n ≤ 1 - (k : ℝ) * S / n := fun k hk => by
    have : (k : ℝ) * S ≤ (S : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    have := div_le_div_of_nonneg_right this hn0.le
    linarith
  -- the probability
  have hpi : (1 / 2 : ℝ) ^ ((q + 1) * S) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
      (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) ≤ s093pi n q t := by
    unfold s093pi
    have e : 2 * (q + 1) * q + t * q + (q + 1) + q + t + 1 = (q + 1) * S := by rw [hS]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h : ∀ k : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ k ∧ 1 - (1 / 2 : ℝ) ^ k ≤ 1 := fun k => by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      constructor <;> linarith
    refine mul_le_mul (mul_le_mul ?_ ?_ (pow_nonneg (h _).1 _) (pow_nonneg (h _).1 _)) le_rfl
      (pow_nonneg (h _).1 _) (mul_nonneg (pow_nonneg (h _).1 _) (pow_nonneg (h _).1 _))
    · exact pow_le_pow_of_le_one (h _).1 (h _).2 (Nat.sub_le _ _)
    · exact pow_le_pow_of_le_one (h _).1 (h _).2 (by omega)
  -- the three `(1 - x)^n`
  have hx : ∀ k : ℕ, 1 ≤ k → (1 / 2 : ℝ) ^ k ≤ 1 / 2 := fun k hk => by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have p1 := s093_one_sub_pow_ge (by positivity) (hx (q + 1) (by omega)) n
  have p2 := s093_one_sub_pow_ge (by positivity) (hx q hq) n
  have p3 := s093_one_sub_pow_ge (by positivity) (hx t ht) n
  -- `n^k 2^{-(q+1) k} = μ^k`
  have hμk : ∀ k : ℕ, (n : ℝ) ^ k * ((1 / 2 : ℝ) ^ (q + 1)) ^ k = μ ^ k := fun k => by
    rw [hμ, mul_pow]
  have hnq : (n : ℝ) * (1 / 2) ^ q = 2 * μ := by
    rw [hμ, pow_succ]; ring
  rw [hnq] at p2
  -- assemble
  set a := 1 - (S : ℝ) ^ 2 / n
  have ha1 : a ≤ 1 := by
    have : 0 ≤ (S : ℝ) ^ 2 / n := by positivity
    simp only [a]; linarith
  set P1 := μ ^ (q + 1) / ((q + 1).factorial : ℝ)
  set P2 := μ ^ q / (q.factorial : ℝ)
  set P3 := μ ^ t / (t.factorial : ℝ)
  have hlow : a ^ 4 * μ * (P1 * P2 * P3) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
      (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) ≤
      ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
    have hP : a ^ 4 * μ * (P1 * P2 * P3) ≤ (n * ((n.choose (q + 1) : ℝ) * (n.choose q) *
        (n.choose t)) * a) * (1 / 2 : ℝ) ^ ((q + 1) * S) := by
      have e1 : (1 / 2 : ℝ) ^ ((q + 1) * S) = (1 / 2) ^ (q + 1) *
          (((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1) * ((1 / 2 : ℝ) ^ (q + 1)) ^ q *
            ((1 / 2 : ℝ) ^ (q + 1)) ^ t) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, hS]; ring_nf
      have g1 : a * P1 ≤ (n.choose (q + 1) : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1) := by
        have := mul_le_mul_of_nonneg_right c1 (show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1)
          by positivity)
        refine le_trans ?_ this
        have hk := hkS (q + 1) (by omega)
        simp only [P1, ← hμk]
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (n : ℝ) ^ (q + 1) * ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk this]
      have g2 : a * P2 ≤ (n.choose q : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ q := by
        have := mul_le_mul_of_nonneg_right c2 (show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ q
          by positivity)
        refine le_trans ?_ this
        have hk := hkS q (by omega)
        simp only [P2, ← hμk]
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (n : ℝ) ^ q * ((1 / 2 : ℝ) ^ (q + 1)) ^ q := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk this]
      have g3 : a * P3 ≤ (n.choose t : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ t := by
        have := mul_le_mul_of_nonneg_right c3 (show (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ t
          by positivity)
        refine le_trans ?_ this
        have hk := hkS t (by omega)
        simp only [P3, ← hμk]
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (n : ℝ) ^ t * ((1 / 2 : ℝ) ^ (q + 1)) ^ t := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hk this]
      have hP1 : 0 ≤ P1 := by positivity
      have hP2 : 0 ≤ P2 := by positivity
      have hP3 : 0 ≤ P3 := by positivity
      have hg := mul_le_mul (mul_le_mul g1 g2 (by positivity) (by positivity)) g3
        (by positivity) (by positivity)
      rw [e1]
      calc a ^ 4 * μ * (P1 * P2 * P3) = a * μ * ((a * P1) * (a * P2) * (a * P3)) := by ring
        _ ≤ a * μ * (((n.choose (q + 1) : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ (q + 1)) *
            ((n.choose q : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ q) *
            ((n.choose t : ℝ) * ((1 / 2 : ℝ) ^ (q + 1)) ^ t)) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg hε hμ0.le)
        _ = _ := by rw [hμ]; ring
    have hX : 0 ≤ (1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n * (1 - (1 / 2 : ℝ) ^ q) ^ n *
        (1 - (1 / 2 : ℝ) ^ t) ^ n := by
      have h : ∀ k : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ k := fun k => by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      exact mul_nonneg (mul_nonneg (pow_nonneg (h _) _) (pow_nonneg (h _) _)) (pow_nonneg (h _) _)
    have hA : 0 ≤ (n : ℝ) * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a :=
      mul_nonneg (by positivity) hε
    calc a ^ 4 * μ * (P1 * P2 * P3) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
          (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n)
        ≤ ((n * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a) *
          (1 / 2 : ℝ) ^ ((q + 1) * S)) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
            (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) :=
          mul_le_mul_of_nonneg_right hP hX
      _ = (n * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a) *
          ((1 / 2 : ℝ) ^ ((q + 1) * S) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
            (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n)) := by ring
      _ ≤ _ := by
          refine mul_le_mul ?_ hpi (mul_nonneg (by positivity) hX) (by positivity)
          rw [show (n : ℝ) * ((n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t)) * a =
            n * (n.choose (q + 1) : ℝ) * (n.choose q) * (n.choose t) * a by ring]
          exact hcfg
  refine le_trans ?_ hlow
  have hpw : ∀ k : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ n := fun k => by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) _
  have hP1 : 0 ≤ P1 := div_nonneg (pow_nonneg hμ0.le _) (by positivity)
  have hP2 : 0 ≤ P2 := div_nonneg (pow_nonneg hμ0.le _) (by positivity)
  have hP3 : 0 ≤ P3 := div_nonneg (pow_nonneg hμ0.le _) (by positivity)
  have hE : s159p μ (q + 1) * s159p μ q * s159p μ t *
      exp (-((n : ℝ) * (1 / 2) ^ t) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 -
        2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2) =
      P1 * P2 * P3 * (exp (-(n * (1 / 2 : ℝ) ^ (q + 1)) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2) *
        exp (-(2 * μ) - 2 * n * ((1 / 2) ^ q) ^ 2) *
        exp (-(n * (1 / 2 : ℝ) ^ t) - 2 * n * ((1 / 2) ^ t) ^ 2)) := by
    have e : exp (-μ) * exp (-μ) * exp (-μ) *
        exp (-((n : ℝ) * (1 / 2) ^ t) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 -
          2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2) =
        exp (-(n * (1 / 2 : ℝ) ^ (q + 1)) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2) *
          exp (-(2 * μ) - 2 * n * ((1 / 2) ^ q) ^ 2) *
          exp (-(n * (1 / 2 : ℝ) ^ t) - 2 * n * ((1 / 2) ^ t) ^ 2) := by
      simp only [← exp_add]; congr 1; rw [hμ]; ring
    rw [← e]
    unfold s159p
    simp only [P1, P2, P3]
    ring
  have ha4 : 0 ≤ a ^ 4 * μ := mul_nonneg (by positivity) hμ0.le
  calc a ^ 4 * μ * (s159p μ (q + 1) * s159p μ q * s159p μ t) *
        exp (-((n : ℝ) * (1 / 2) ^ t) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 -
          2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2)
      = a ^ 4 * μ * (P1 * P2 * P3) *
        (exp (-(n * (1 / 2 : ℝ) ^ (q + 1)) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2) *
          exp (-(2 * μ) - 2 * n * ((1 / 2) ^ q) ^ 2) *
          exp (-(n * (1 / 2 : ℝ) ^ t) - 2 * n * ((1 / 2) ^ t) ^ 2)) := by
        rw [mul_assoc, hE]; ring
    _ ≤ a ^ 4 * μ * (P1 * P2 * P3) * ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ n *
          (1 - (1 / 2 : ℝ) ^ q) ^ n * (1 - (1 / 2 : ℝ) ^ t) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul p1 p2 (by positivity) (hpw _)) p3 (by positivity)
            (mul_nonneg (hpw _) (hpw _)))
          (mul_nonneg ha4 (mul_nonneg (mul_nonneg hP1 hP2) hP3))

/-! ## The sizes `n_q` -/

/-- The book's `n_q = ⌈2^{q+1} (q + a √q)⌉`. -/
noncomputable def s160n (a : ℝ) (q : ℕ) : ℕ := ⌈(2 : ℝ) ^ (q + 1) * (q + a * √(q : ℝ))⌉₊

/-- `μ = n_q 2^{-(q+1)}`. -/
noncomputable def s160mu (a : ℝ) (q : ℕ) : ℝ := (s160n a q : ℝ) * (1 / 2 : ℝ) ^ (q + 1)

lemma s160_sqrt_tendsto : Tendsto (fun q : ℕ => √(q : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- `q + a √q ≤ μ_q ≤ q + a √q + 2^{-(q+1)}` for large `q`. -/
lemma s160_mu_bounds (a : ℝ) : ∀ᶠ q : ℕ in atTop,
    (q : ℝ) + a * √(q : ℝ) ≤ s160mu a q ∧
      s160mu a q ≤ q + a * √(q : ℝ) + (1 / 2 : ℝ) ^ (q + 1) := by
  filter_upwards [s160_sqrt_tendsto.eventually (eventually_ge_atTop (-a))] with q h1
  have hs : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have hqq : (q : ℝ) = √(q : ℝ) * √(q : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
  have h0 : 0 ≤ (q : ℝ) + a * √(q : ℝ) := by nlinarith
  have hx0 : 0 ≤ (2 : ℝ) ^ (q + 1) * (q + a * √(q : ℝ)) := mul_nonneg (by positivity) h0
  have hp := s093_half_pow_mul (q + 1)
  have hu : (0 : ℝ) < (1 / 2) ^ (q + 1) := by positivity
  have c1 := Nat.le_ceil ((2 : ℝ) ^ (q + 1) * (q + a * √(q : ℝ)))
  have c2 := Nat.ceil_lt_add_one hx0
  have e : (2 : ℝ) ^ (q + 1) * (q + a * √(q : ℝ)) * (1 / 2 : ℝ) ^ (q + 1) =
      q + a * √(q : ℝ) := by
    rw [mul_comm ((2 : ℝ) ^ (q + 1)), mul_assoc, hp, mul_one]
  unfold s160mu s160n
  constructor
  · exact e.symm.le.trans (mul_le_mul_of_nonneg_right c1 hu.le)
  · have := mul_le_mul_of_nonneg_right c2.le hu.le
    rw [add_mul, e, one_mul] at this
    exact this

/-- `(μ_q - q)/√q → a`. -/
lemma s160_mu_tendsto (a : ℝ) :
    Tendsto (fun q : ℕ => (s160mu a q - q) / √(q : ℝ)) atTop (𝓝 a) := by
  have hup : Tendsto (fun q : ℕ => a + 1 / √(q : ℝ)) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop s160_sqrt_tendsto).const_add a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [s160_mu_bounds a, eventually_ge_atTop 1] with q h hq
    have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
    rw [le_div_iff₀ hs]; linarith [h.1]
  · filter_upwards [s160_mu_bounds a, eventually_ge_atTop 1] with q h hq
    have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
    rw [div_le_iff₀ hs, add_mul, one_div, inv_mul_cancel₀ hs.ne']
    have : (1 / 2 : ℝ) ^ (q + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [h.2]

/-- `q 2^q ≤ n_q ≤ 3 q 2^q` for large `q`. -/
lemma s160_n_range (a : ℝ) : ∀ᶠ q : ℕ in atTop,
    q * 2 ^ q ≤ s160n a q ∧ s160n a q ≤ 3 * q * 2 ^ q := by
  have hr := s160_ratio (k := fun q => q) (μ := s160mu a) tendsto_id (s160_mu_tendsto a) 0
  simp only [zero_mul, sub_zero] at hr
  filter_upwards [hr.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hr.eventually (gt_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num)), eventually_ge_atTop 1]
    with q h1 h2 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : (s160n a q : ℝ) = s160mu a q * 2 ^ (q + 1) := by
    unfold s160mu; rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ (q + 1)), s093_half_pow_mul, mul_one]
  rw [lt_div_iff₀ hq0] at h1
  rw [div_lt_iff₀ hq0] at h2
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  constructor
  · have : (q : ℝ) * 2 ^ q ≤ (s160n a q : ℝ) := by rw [hn, pow_succ]; nlinarith
    exact_mod_cast this
  · have : (s160n a q : ℝ) ≤ 3 * q * 2 ^ q := by rw [hn, pow_succ]; nlinarith
    exact_mod_cast this

/-! ## Two limits for the window -/

lemma s160_nsqrt_div : Tendsto (fun q : ℕ => (Nat.sqrt q : ℝ) / √(q : ℝ)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun q : ℕ => 1 - 1 / √(q : ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop s160_sqrt_tendsto).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
    rw [le_div_iff₀ hs, sub_mul, one_mul, one_div, inv_mul_cancel₀ hs.ne']
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := q)
    linarith
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
    rw [div_le_one hs]; exact Real.nat_sqrt_le_real_sqrt

lemma s160_clog_div : Tendsto (fun q : ℕ => (Nat.clog 2 q : ℝ) / √(q : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun q : ℕ => log (√(q : ℝ)) ^ 1 / (1 * √(q : ℝ) + 0)) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp s160_sqrt_tendsto
  have h2 : Tendsto (fun q : ℕ => 1 / √(q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop s160_sqrt_tendsto
  have hup : Tendsto (fun q : ℕ => 1 / √(q : ℝ) +
      4 * (log (√(q : ℝ)) ^ 1 / (1 * √(q : ℝ) + 0))) atTop (𝓝 0) := by
    simpa using h2.add (h1.const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun q => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hL : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by norm_num) hq
  have h1 : 2 ^ (Nat.clog 2 q - 1) < q := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (x := q) (by omega)
    simpa [Nat.pred_eq_sub_one] using this
  have h2 : ((Nat.clog 2 q : ℝ) - 1) * log 2 < log q := by
    have h3 : ((2 : ℝ) ^ (Nat.clog 2 q - 1)) < q := by exact_mod_cast h1
    have h4 := Real.log_lt_log (by positivity) h3
    rw [Real.log_pow, Nat.cast_sub hL] at h4
    simpa using h4
  have hlog2 := Real.log_two_gt_d9
  have hL1 : (0 : ℝ) ≤ (Nat.clog 2 q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Nat.clog 2 q : ℝ) := by exact_mod_cast hL
    linarith
  have hls : log (√(q : ℝ)) = log q / 2 := Real.log_sqrt hq0.le
  have h3 : (Nat.clog 2 q : ℝ) ≤ 1 + 2 * log q := by
    nlinarith [mul_nonneg hL1 (show (0 : ℝ) ≤ log 2 - 1 / 2 by linarith)]
  have e : 1 / √(q : ℝ) + 4 * (log (√(q : ℝ)) ^ 1 / (1 * √(q : ℝ) + 0)) =
      (1 + 2 * log q) / √(q : ℝ) := by
    rw [pow_one, one_mul, add_zero, hls]; field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right h3 hs.le

/-! ## The expected number -/

/-- A product of lower bounds. -/
lemma s160_prod_ge {X Y dx dy x y : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : X - dx ≤ x)
    (hy : Y - dy ≤ y) : X * Y - (dx + dy) ≤ x * y := by
  have hxy := mul_nonneg hx0 hy0
  by_cases h1 : X - dx < 0
  · have : X * Y ≤ X := by nlinarith
    linarith
  by_cases h2 : Y - dy < 0
  · have : X * Y ≤ Y := by nlinarith
    linarith
  push Not at h1 h2
  have h3 : (X - dx) * (Y - dy) ≤ x * y := mul_le_mul hx hy h2 hx0
  nlinarith [mul_nonneg hdx hdy, mul_nonneg hdx (sub_nonneg.2 hY1),
    mul_nonneg hdy (sub_nonneg.2 hX1)]

/-- The window as a difference of two tails. -/
lemma s160_window_eq (μ : ℝ) {t0 M : ℕ} (h1 : 1 ≤ t0) (h : t0 ≤ M + 1) :
    ∑ t ∈ Finset.Icc t0 M, s159p μ t =
      (1 - ∑ i ∈ Finset.range (t0 - 1 + 1), s159p μ i) -
        (1 - ∑ i ∈ Finset.range (M + 1), s159p μ i) := by
  have e : Finset.Icc t0 M = Finset.Ico t0 (M + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sub _ h, show t0 - 1 + 1 = t0 by omega]; ring

/-- One size of `T`: the factor in front of the Poisson probabilities is `≥ 1 - δ`. -/
lemma s160_term_lb {A q n t : ℕ} {δ : ℝ} (F : S160Facts A δ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) (hq12 : 12 ≤ δ * q)
    (ht : t ∈ s160I A q) :
    (1 - δ) * ((n : ℝ) * (1 / 2) ^ (q + 1) *
      (s159p ((n : ℝ) * (1 / 2) ^ (q + 1)) (q + 1) * s159p ((n : ℝ) * (1 / 2) ^ (q + 1)) q *
        s159p ((n : ℝ) * (1 / 2) ^ (q + 1)) t)) ≤
      ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
  have hq := s160_q_ge F
  have hqr := s160_q1 F
  simp only [s160I, Finset.mem_Icc, s160t0] at ht
  obtain ⟨ht1, ht2⟩ := ht
  have hL : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by norm_num) (by omega)
  have hBle := s160_B_le F
  have hSB : 2 * q + 2 + t ≤ 2 * q + 2 + s160M A q := by omega
  have hBn := s160_Bn F hδ1 hn1
  have hSn : (2 * q + 2 + t) ^ 2 < n := by
    have h1 : (2 * q + 2 + t) ^ 2 ≤ (2 * q + 2 + s160M A q) ^ 2 := Nat.pow_le_pow_left hSB 2
    have h2 : 100 * (2 * q + 2 + s160M A q) ^ 2 ≤ n := by exact_mod_cast hBn
    have h3 : 0 < (2 * q + 2 + s160M A q) ^ 2 := by positivity
    omega
  have hT := s160_term_ge (n := n) (q := q) (t := t) (by omega) (by omega) hSn (by omega)
  refine le_trans ?_ hT
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hSn
    exact_mod_cast this
  have hqu := s160_qu F
  have hNu := s160_Nu hn2
  have hhp := s093_half_pow_mul q
  have hu0 : (0 : ℝ) < (1 / 2) ^ q := by positivity
  have hq0 : (0 : ℝ) ≤ q := by positivity
  -- (a) `S²/n ≤ δ/200`
  have ha : ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n ≤ δ / 200 := by
    rw [div_le_iff₀ hn0]
    have h1 : ((2 * q + 2 + t : ℕ) : ℝ) ≤ 5 * q := by exact_mod_cast (hSB.trans hBle)
    have h2 : ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 ≤ (5 * q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (q : ℝ) * 2 ^ q ≤ n := by exact_mod_cast hn1
    have h4 : (q : ℝ) ≤ δ / 5000 * 2 ^ q := by
      have := mul_le_mul_of_nonneg_right hqu (show (0 : ℝ) ≤ 2 ^ q by positivity)
      rwa [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ q), hhp, mul_one] at this
    nlinarith [mul_le_mul_of_nonneg_left h4 hq0,
      mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ δ / 200 by positivity)]
  have ha0 : 0 ≤ ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n := by positivity
  have ha4 : 1 - δ / 50 ≤ (1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n) ^ 4 := by
    generalize ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n = x at ha ha0 ⊢
    have hB := one_add_mul_le_pow (a := -x) (by linarith) 4
    have e : (1 + -x) = 1 - x := by ring
    rw [e] at hB
    push_cast at hB
    linarith
  -- (b) the exponent
  have hL2 : (1 / 2 : ℝ) ^ (2 * Nat.clog 2 q) * (q : ℝ) ^ 2 ≤ 1 := by
    have h2 : (q : ℝ) ≤ 2 ^ Nat.clog 2 q := by exact_mod_cast Nat.le_pow_clog (by norm_num) q
    have h3 : (q : ℝ) ^ 2 ≤ (2 ^ Nat.clog 2 q) ^ 2 := pow_le_pow_left₀ hq0 h2 2
    calc (1 / 2 : ℝ) ^ (2 * Nat.clog 2 q) * (q : ℝ) ^ 2
        ≤ (1 / 2 : ℝ) ^ (2 * Nat.clog 2 q) * (2 ^ Nat.clog 2 q) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 := by
          rw [← pow_mul, mul_comm (Nat.clog 2 q) 2, mul_comm]
          exact s093_half_pow_mul _
  have hν : (n : ℝ) * (1 / 2) ^ t ≤ δ / 4 := by
    have h1 : (1 / 2 : ℝ) ^ t ≤ (1 / 2) ^ (q + 2 * Nat.clog 2 q) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1
    rw [pow_add] at h1
    set v := (1 / 2 : ℝ) ^ (2 * Nat.clog 2 q) with hv
    have hv0 : 0 ≤ v := by positivity
    have h2 : (n : ℝ) * (1 / 2) ^ t ≤ 3 * q * v := by
      calc (n : ℝ) * (1 / 2) ^ t ≤ n * ((1 / 2) ^ q * v) :=
            mul_le_mul_of_nonneg_left h1 hn0.le
        _ = (n * (1 / 2) ^ q) * v := by ring
        _ ≤ 3 * q * v := mul_le_mul_of_nonneg_right hNu hv0
    have hX0 : (0 : ℝ) ≤ (n : ℝ) * (1 / 2) ^ t := by positivity
    have h3 : (n : ℝ) * (1 / 2) ^ t * q ≤ 3 := by
      calc (n : ℝ) * (1 / 2) ^ t * q ≤ 3 * q * v * q := mul_le_mul_of_nonneg_right h2 hq0
        _ = 3 * (v * (q : ℝ) ^ 2) := by ring
        _ ≤ 3 * 1 := by gcongr
        _ = 3 := by ring
    generalize (n : ℝ) * (1 / 2) ^ t = Xν at h3 hX0 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h3 hδ0.le, mul_le_mul_of_nonneg_left hq12 hX0]
  have herr : 2 * (n : ℝ) * ((1 / 2) ^ (q + 1)) ^ 2 + 2 * n * ((1 / 2) ^ q) ^ 2 +
      2 * n * ((1 / 2) ^ t) ^ 2 ≤ δ / 4 := by
    have e1 : ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 ≤ ((1 / 2) ^ q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)) 2
    have e3 : ((1 / 2 : ℝ) ^ t) ^ 2 ≤ ((1 / 2) ^ q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)) 2
    have h4 : (n : ℝ) * ((1 / 2) ^ q) ^ 2 ≤ 3 * (δ / 5000) := by
      calc (n : ℝ) * ((1 / 2) ^ q) ^ 2 = (n * (1 / 2) ^ q) * (1 / 2) ^ q := by ring
        _ ≤ 3 * q * (1 / 2) ^ q := mul_le_mul_of_nonneg_right hNu hu0.le
        _ = 3 * (q * (1 / 2) ^ q) := by ring
        _ ≤ 3 * (δ / 5000) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left e1 hn0.le, mul_le_mul_of_nonneg_left e3 hn0.le]
  have hexp : 1 - δ / 2 ≤ exp (-((n : ℝ) * (1 / 2) ^ t) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 -
      2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2) := by
    have := Real.add_one_le_exp (-((n : ℝ) * (1 / 2) ^ t) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 -
      2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2)
    linarith
  set μ := (n : ℝ) * (1 / 2) ^ (q + 1) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set PP := s159p μ (q + 1) * s159p μ q * s159p μ t with hPP
  have hPP0 : 0 ≤ PP :=
    mul_nonneg (mul_nonneg (s159p_nonneg hμ0 _) (s159p_nonneg hμ0 _)) (s159p_nonneg hμ0 _)
  generalize (1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n) ^ 4 = a4 at ha4 ⊢
  generalize exp (-((n : ℝ) * (1 / 2) ^ t) - 2 * n * ((1 / 2) ^ (q + 1)) ^ 2 -
      2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2) = ex at hexp ⊢
  have hfac : 1 - δ ≤ a4 * ex := by
    have h1 : (1 - δ / 50) * (1 - δ / 2) ≤ a4 * ex :=
      mul_le_mul ha4 hexp (by linarith) (by linarith)
    nlinarith [mul_pos hδ0 hδ0]
  calc (1 - δ) * (μ * PP) ≤ (a4 * ex) * (μ * PP) :=
        mul_le_mul_of_nonneg_right hfac (mul_nonneg hμ0 hPP0)
    _ = a4 * μ * PP * ex := by ring

/-- The lower bound of step 1 for the window of width `A √q`. -/
noncomputable def s160lamA (a : ℝ) (A : ℕ) : ℝ :=
  exp (-a ^ 2) / (2 * π) * (s159Phi a - 2 * s159Phi (a - A))

/-- **Step 1 of Corollary 160**: `liminf E[W] ≥ φ(a)² (Φ(a) - 2Φ(a - A))` at `n = n_q`. -/
theorem s160_EW_liminf (a : ℝ) (A : ℕ) (β : Fin 4 → Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, s160lamA a A - ε ≤
      ex (1 / 2 : ℝ) (s093W (n := s160n a q) β q (s160I A q)) := by
  by_cases htriv : s160lamA a A - ε ≤ 0
  · exact Eventually.of_forall fun q => htriv.trans (s160_EW_nonneg β q _)
  push Not at htriv
  have hs2π := s159_sqrt2pi_pos
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = exp (-a ^ 2 / 2) / √(2 * π) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = s159Phi a - 2 * s159Phi (a - A) := ⟨_, rfl⟩
  have hφ0 : 0 < φ := by rw [hφ]; positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφ, div_le_one hs2π]
    have h1 : exp (-a ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
    have h2 : (1 : ℝ) ≤ √(2 * π) := by
      rw [Real.one_le_sqrt]; nlinarith [pi_gt_three]
    linarith
  have hφφ : φ * φ = exp (-a ^ 2) / (2 * π) := by
    rw [hφ, div_mul_div_comm, Real.mul_self_sqrt (by positivity), ← exp_add]; congr 2; ring
  have hlam : s160lamA a A = φ * φ * W := by rw [hφφ, hW]; rfl
  have hW1 : W ≤ 1 := by
    have := s159Phi_le_one a; have := s159Phi_nonneg (a - A); rw [hW]; linarith
  have hφφ0 : 0 < φ * φ := mul_pos hφ0 hφ0
  have hφφ1 : φ * φ ≤ 1 := by nlinarith
  have hW0 : 0 < W := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 6 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    have : φ * φ * W ≤ 1 := by nlinarith
    rw [hδ]; linarith
  -- the sequences
  have hμt := s160_mu_tendsto a
  have hk1 : Tendsto (fun q : ℕ => q + 1) atTop atTop := tendsto_add_atTop_nat 1
  have he1 : Tendsto (fun q : ℕ => ((1 : ℕ) : ℝ) / √(q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop s160_sqrt_tendsto
  have hd1 := s160_shift hμt (e := fun _ => 1) he1
  rw [sub_zero] at hd1
  have L1 := s160_local_limit (k := fun q => q) (μ := s160mu a) tendsto_id hμt hδ0
  have L2 := s160_local_limit (k := fun q => q + 1) (μ := s160mu a) hk1 hd1 hδ0
  have L3 := (s160_ratio (k := fun q => q + 1) (μ := s160mu a) hk1 hd1 0).eventually
    (lt_mem_nhds (show (1 : ℝ) - δ < 1 by linarith))
  have he2 : Tendsto (fun q : ℕ => ((2 * Nat.clog 2 q - 1 : ℕ) : ℝ) / √(q : ℝ)) atTop
      (𝓝 0) := by
    have hup : Tendsto (fun q : ℕ => 2 * ((Nat.clog 2 q : ℝ) / √(q : ℝ))) atTop (𝓝 0) := by
      simpa using s160_clog_div.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun q => by positivity) (fun q => ?_)
    show ((2 * Nat.clog 2 q - 1 : ℕ) : ℝ) / √(q : ℝ) ≤ 2 * ((Nat.clog 2 q : ℝ) / √(q : ℝ))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact_mod_cast Nat.sub_le _ _
  have hd2 := s160_shift hμt he2
  rw [sub_zero] at hd2
  have hkk2 : Tendsto (fun q : ℕ => q + (2 * Nat.clog 2 q - 1)) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_add_right q _) tendsto_id
  have T1 := s160_tail_liminf (μ := s160mu a) hkk2 hd2 (C := A) (Nat.cast_nonneg A) hδ0
  have he3 : Tendsto (fun q : ℕ => ((s160D A q : ℕ) : ℝ) / √(q : ℝ)) atTop (𝓝 A) := by
    have := (s160_clog_div.const_mul 2).add (s160_nsqrt_div.const_mul (A : ℝ))
    simp only [mul_zero, zero_add, mul_one] at this
    refine this.congr fun q => ?_
    unfold s160D; push_cast; ring
  have hd3 := s160_shift hμt he3
  have hkk3 : Tendsto (fun q : ℕ => q + s160D A q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_add_right q _) tendsto_id
  have T2 := s160_tail_limsup (μ := s160mu a) hkk3 hd3 hδ0
  have hq12 : ∀ᶠ q : ℕ in atTop, 12 ≤ δ * q := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12 / δ))]
      with q hq
    rw [div_le_iff₀ hδ0] at hq; linarith
  filter_upwards [s160_facts_ev A hδ0, s160_n_range a, hq12, L1, L2, L3, T1, T2]
    with q F hr h12 l1 l2 l3 t1 t2
  obtain ⟨hn1, hn2⟩ := hr
  have hq := s160_q_ge F
  have hL : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by norm_num) (by omega)
  rw [s093_ex_W_eq]
  have hμe : s160mu a q = (s160n a q : ℝ) * (1 / 2) ^ (q + 1) := rfl
  simp only [zero_mul, sub_zero] at l3
  rw [hμe] at l1 l2 l3 t1 t2
  rw [← hφ] at l1 l2
  generalize s160n a q = n at *
  set μ := (n : ℝ) * (1 / 2) ^ (q + 1) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hsq1 : 0 < √((q + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  -- the sum over the window
  have hwin0 : 0 ≤ ∑ t ∈ s160I A q, s159p μ t :=
    Finset.sum_nonneg fun t _ => s159p_nonneg hμ0 t
  have hwin : W - 2 * δ ≤ ∑ t ∈ s160I A q, s159p μ t := by
    unfold s160I
    rw [s160_window_eq μ (by unfold s160t0; omega) (by unfold s160t0 s160M s160D; omega)]
    have e1 : s160t0 q - 1 + 1 = q + (2 * Nat.clog 2 q - 1) + 1 := by unfold s160t0; omega
    have e2 : s160M A q + 1 = q + s160D A q + 1 := rfl
    rw [e1, e2, hW]; linarith
  have hsum : (1 - δ) * (μ * (s159p μ (q + 1) * s159p μ q * ∑ t ∈ s160I A q, s159p μ t)) ≤
      ∑ t ∈ s160I A q, ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => s160_term_lb F hδ0 hδ1 hn1 hn2 h12 ht
  refine le_trans ?_ hsum
  -- the factors
  obtain ⟨G1, hG1⟩ : ∃ G : ℝ, G = √(q : ℝ) * s159p μ q := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ, G = √((q + 1 : ℕ) : ℝ) * s159p μ (q + 1) := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G : ℝ, G = μ / (√(q : ℝ) * √((q + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  rw [← hG1] at l1
  rw [← hG2] at l2
  have hG10 : 0 ≤ G1 := by rw [hG1]; exact mul_nonneg hsq.le (s159p_nonneg hμ0 _)
  have hG20 : 0 ≤ G2 := by rw [hG2]; exact mul_nonneg hsq1.le (s159p_nonneg hμ0 _)
  have hG30 : 0 ≤ G3 := by rw [hG3]; positivity
  have hG3' : 1 - δ ≤ G3 := by
    refine l3.le.trans ?_
    rw [hG3]
    refine div_le_div_of_nonneg_left hμ0 (by positivity) ?_
    have h1 : √(q : ℝ) ≤ √((q + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc √(q : ℝ) * √((q + 1 : ℕ) : ℝ) ≤ √((q + 1 : ℕ) : ℝ) * √((q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hsq1.le
      _ = ((q + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  have hid : μ * (s159p μ (q + 1) * s159p μ q) = G3 * G1 * G2 := by
    rw [hG1, hG2, hG3]; field_simp
  have c1 := s160_prod_ge (X := 1) (Y := 1) (dx := δ) (dy := δ) (x := 1 - δ) (y := G3)
    zero_le_one le_rfl zero_le_one le_rfl hδ0.le hδ0.le (by linarith) hG30 le_rfl hG3'
  have c2 := s160_prod_ge (X := 1 * 1) (Y := φ) (dx := δ + δ) (dy := δ) (y := G1)
    (by norm_num) (by norm_num) hφ0.le hφ1 (by linarith) hδ0.le
    (mul_nonneg (by linarith) hG30) hG10 c1 l1
  have c3 := s160_prod_ge (X := 1 * 1 * φ) (Y := φ) (dx := δ + δ + δ) (dy := δ) (y := G2)
    (by simpa using hφ0.le) (by simpa using hφ1) hφ0.le hφ1 (by linarith) hδ0.le
    (mul_nonneg (mul_nonneg (by linarith) hG30) hG10) hG20 c2 l2
  have c4 := s160_prod_ge (X := 1 * 1 * φ * φ) (Y := W) (dx := δ + δ + δ + δ) (dy := 2 * δ)
    (y := ∑ t ∈ s160I A q, s159p μ t)
    (by simpa using hφφ0.le) (by simpa using hφφ1) hW0.le hW1 (by linarith) (by linarith)
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hG30) hG10) hG20) hwin0 c3 hwin
  rw [hlam]
  calc φ * φ * W - ε = 1 * 1 * φ * φ * W - (δ + δ + δ + δ + 2 * δ) := by rw [hδ]; ring
    _ ≤ (1 - δ) * G3 * G1 * G2 * ∑ t ∈ s160I A q, s159p μ t := c4
    _ = (1 - δ) * ((G3 * G1 * G2) * ∑ t ∈ s160I A q, s159p μ t) := by ring
    _ = (1 - δ) * (μ * (s159p μ (q + 1) * s159p μ q * ∑ t ∈ s160I A q, s159p μ t)) := by
        rw [← hid]; ring

end Modal.Random
