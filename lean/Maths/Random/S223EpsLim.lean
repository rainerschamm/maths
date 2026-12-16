import Maths.Random.S223Lim

/-!
# S223: the failure probabilities of Lemma 2 as functions of `k` alone

For `n` in the window (`θ₁ k ≤ n 2^{-k} ≤ θ₂ k`) and `k` large (`CondE`):

* `epsC_le`: `epsC ≤ gC k`, `gC → 0`;
* regime `θ₁ m_e > 1` (`γ = θ₁ m_e - 1`, `m = k + ⌊k/q⌋` with `q γ ≥ 4`):
  `epsL_le`: `epsL ≤ gL k → 0`;
* regime `θ₂ m_e < 1` (`γ' = 1 - θ₂ m_e`, `M = k`): `epsS_le`: `epsS ≤ gS k → 0`.

The tails `(1 - a)^m` are bounded by `e^{-ma} ≤ 2/(ma)²`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-- `(1 - a)^m ≤ 2/(m a)²`. -/
lemma tail_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) {X : ℝ} (hX : 0 < X)
    (hXm : X ≤ m * a) : (1 - a) ^ m ≤ 2 / X ^ 2 := by
  have h1 : (1 - a) ^ m ≤ exp (-(m * a)) := by
    calc (1 - a) ^ m ≤ exp (-a) ^ m :=
          pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-a); linarith) m
      _ = exp (-(m * a)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (m * a) ^ 2 / 2 ≤ exp (m * a) := by
    have := Real.pow_div_factorial_le_exp (x := m * a) (by positivity) 2
    simpa using this
  have hma : 0 < m * a := lt_of_lt_of_le hX hXm
  refine h1.trans ?_
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have : X ^ 2 ≤ (m * a) ^ 2 := pow_le_pow_left₀ hX.le hXm 2
  nlinarith

/-- The common part. -/
noncomputable def gC (s : ℕ) (θ₁ : ℝ) (k : ℕ) : ℝ :=
  128 * (1 / 2) ^ k / (θ₁ * k) + 8 * (4 ^ s + s) * 16 ^ s / (θ₁ * k) ^ 2 +
    32 * 16 ^ s / (θ₁ ^ 2 * k) + 128 * 16 ^ s / (θ₁ * k) + s * (1 / 2) ^ k

/-- The conditions on `k` for Lemma 2. -/
structure CondE (s : ℕ) (θ₁ : ℝ) (k : ℕ) : Prop where
  big : 4 * (2 * k + s) * (1 / 2 : ℝ) ^ k ≤ θ₁ * k
  t2 : (1 / 2 : ℝ) ^ k ≤ θ₁ / 4
  t1 : (1 / 2 : ℝ) ^ k ≤ 1 / 4

variable {n k : ℕ} {θ₁ θ₂ : ℝ}

lemma Win.N_ge (hw : Win (ι := ι) θ₁ θ₂ n k) :
    (n : ℝ) / 2 ≤ ((n - (k + Fintype.card ι) : ℕ) : ℝ) := by
  have : n ≤ 2 * (n - (k + Fintype.card ι)) := by have := hw.big; omega
  have : (n : ℝ) ≤ 2 * ((n - (k + Fintype.card ι) : ℕ) : ℝ) := by exact_mod_cast this
  linarith

lemma Win.n_ge (hw : Win (ι := ι) θ₁ θ₂ n k) : θ₁ * k ≤ n * (1 / 2) ^ k := hw.low

/-- **The common failures.** -/
lemma epsC_le (hw : Win (ι := ι) θ₁ θ₂ n k) (hc : CondE (Fintype.card ι) θ₁ k) :
    epsC (Fintype.card ι) n k ≤ gC (Fintype.card ι) θ₁ k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  set N := n - (k + s)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hNn : (n : ℝ) / 2 ≤ N := hw.N_ge
  have hlow : θ₁ * k ≤ n * t := hw.low
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hw.n_pos
  have hNt : θ₁ * k / 2 ≤ N * t := by nlinarith
  have hq0 : (0 : ℝ) < (1 / 4) ^ s := by positivity
  have hq1 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h16 : (1 / 4 : ℝ) ^ s * 16 ^ s = 4 ^ s := by rw [← mul_pow]; norm_num
  have h4 : (4 : ℝ) ^ s * (1 / 4) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hX16 : ((1 / 4 : ℝ) ^ s) ^ 2 * 16 ^ s = 1 := by
    rw [← pow_mul, mul_comm s 2, pow_mul, ← mul_pow]; norm_num
  -- the five terms
  have T1 : (n : ℝ) * (3 / 4) ^ N ≤ 128 * t / (θ₁ * k) := by
    have h := tail_le (a := 1 / 4) (by norm_num) (by norm_num) N (X := n / 8) (by positivity)
      (by nlinarith)
    have e : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [e] at h
    calc (n : ℝ) * (3 / 4) ^ N ≤ n * (2 / (n / 8) ^ 2) := mul_le_mul_of_nonneg_left h hn0.le
      _ = 128 / n := by field_simp; ring
      _ ≤ 128 * t / (θ₁ * k) := by
          rw [div_le_div_iff₀ hn0 (by positivity)]; nlinarith
  have hX1 : θ₁ * k / 2 * (1 / 4) ^ s ≤ N * (t * (1 / 4) ^ s) := by nlinarith
  have T2 : (1 - t * (1 / 4) ^ s) ^ N ≤ 8 * 16 ^ s / (θ₁ * k) ^ 2 := by
    refine (tail_le (by positivity) (by nlinarith) N (by positivity) hX1).trans (le_of_eq ?_)
    field_simp
    linear_combination (-8 : ℝ) * hX16
  have hX2 : θ₁ * k / 4 * (1 / 4) ^ s ≤ N * (t * (1 / 4) ^ s / 2) := by nlinarith
  have T3 : (k : ℝ) * (1 - t * (1 / 4) ^ s / 2) ^ N ≤ 32 * 16 ^ s / (θ₁ ^ 2 * k) := by
    have h := tail_le (a := t * (1 / 4) ^ s / 2) (by positivity) (by nlinarith) N
      (by positivity) hX2
    calc (k : ℝ) * (1 - t * (1 / 4) ^ s / 2) ^ N ≤ k * (2 / (θ₁ * k / 4 * (1 / 4) ^ s) ^ 2) :=
          mul_le_mul_of_nonneg_left h hk.le
      _ = 32 * 16 ^ s / (θ₁ ^ 2 * k) := by
          field_simp; linear_combination (-32 : ℝ) * hX16
  have T4 : (N : ℝ) * (2 * t * (1 - t * (1 / 4) ^ s / 2) ^ (N - 1)) ≤
      128 * 16 ^ s / (θ₁ * k) := by
    have hN2 : (2 : ℝ) ≤ N := by
      have h4n : (4 : ℝ) * (2 * k + s) ≤ n := by
        have h := hc.big.trans hlow
        exact le_of_mul_le_mul_right h ht0
      have : (k : ℝ) ≥ 1 := by exact_mod_cast hw.k1
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      linarith
    have hN1 : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
      have : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
      rw [Nat.cast_sub this]; push_cast; linarith
    have hX3 : N * t * (1 / 4) ^ s / 4 ≤ ((N - 1 : ℕ) : ℝ) * (t * (1 / 4) ^ s / 2) := by
      calc (N : ℝ) * t * (1 / 4) ^ s / 4 = (N / 2) * (t * (1 / 4) ^ s / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hN1 (by positivity)
    have h := tail_le (a := t * (1 / 4) ^ s / 2) (by positivity) (by nlinarith) (N - 1)
      (by have : (0 : ℝ) < N := by linarith
          positivity) hX3
    have hNt0 : 0 < (N : ℝ) * t := by nlinarith
    calc (N : ℝ) * (2 * t * (1 - t * (1 / 4) ^ s / 2) ^ (N - 1))
        ≤ N * (2 * t * (2 / (N * t * (1 / 4) ^ s / 4) ^ 2)) := by gcongr
      _ = 64 * 16 ^ s / (N * t) := by
          field_simp; linear_combination (-64 : ℝ) * hX16
      _ ≤ 128 * 16 ^ s / (θ₁ * k) := by
          rw [div_le_div_iff₀ hNt0 (by positivity)]
          have : (0 : ℝ) ≤ 16 ^ s := by positivity
          nlinarith
  unfold epsC gC
  simp only
  have e : ((4 : ℝ) ^ s + s) * (8 * 16 ^ s / (θ₁ * k) ^ 2) =
      8 * (4 ^ s + s) * 16 ^ s / (θ₁ * k) ^ 2 := by ring
  have T2' : (4 : ℝ) ^ s * (1 - t * (1 / 4) ^ s) ^ N + s * (1 - t * (1 / 4) ^ s) ^ N ≤
      8 * (4 ^ s + s) * 16 ^ s / (θ₁ * k) ^ 2 := by
    rw [← e, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left T2 (by positivity))
      (mul_le_mul_of_nonneg_left T2 (by positivity))
  linarith

/-! ## The mean of `|E|` -/

lemma muE_bounds (hw : Win (ι := ι) θ₁ θ₂ n k) (hc : CondE (Fintype.card ι) θ₁ k) :
    (θ₁ - 2 * (1 / 2) ^ k) * k * d.me ≤ muE d n k ∧
      muE d n k ≤ θ₂ * k * d.me * (1 + 2 * (1 / 2) ^ k) := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 < t := by positivity
  have ht4 : t ≤ 1 / 4 := hc.t1
  have hme := me_nonneg (d := d)
  have hpok := pok_pos (d := d) hw.k1
  have hpok1 : pok d k ≤ 1 := pok_le_one
  have hpokt : 1 - t ≤ pok d k := by
    have := mul_le_of_le_one_right ht0.le (lam_le_one (d := d))
    unfold pok; linarith
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hks : ((k + s : ℕ) : ℝ) ≤ 2 * k := hw.ks_le
  have hNle : ((n - (k + s) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (k + s)
  have hNge : (n : ℝ) - 2 * k ≤ ((n - (k + s) : ℕ) : ℝ) := by
    have : k + s ≤ n := by have := hw.big; omega
    rw [Nat.cast_sub this]; push_cast at hks ⊢; linarith
  unfold muE
  constructor
  · have h1 : (θ₁ - 2 * t) * k ≤ ((n - (k + s) : ℕ) : ℝ) * t := by
      have := hw.low
      nlinarith
    have h2 : t * d.me ≤ t * d.me / pok d k := by
      rw [le_div_iff₀ hpok]
      exact mul_le_of_le_one_right (by positivity) hpok1
    calc (θ₁ - 2 * t) * k * d.me ≤ ((n - (k + s) : ℕ) : ℝ) * t * d.me :=
          mul_le_mul_of_nonneg_right h1 hme
      _ = ((n - (k + s) : ℕ) : ℝ) * (t * d.me) := by ring
      _ ≤ ((n - (k + s) : ℕ) : ℝ) * (t * d.me / pok d k) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  · have h1 : 1 / pok d k ≤ 1 + 2 * t := by
      rw [div_le_iff₀ hpok]; nlinarith
    have hup := hw.up
    calc ((n - (k + s) : ℕ) : ℝ) * (t * d.me / pok d k)
        = ((n - (k + s) : ℕ) : ℝ) * t * d.me * (1 / pok d k) := by ring
      _ ≤ n * t * d.me * (1 + 2 * t) := by gcongr
      _ ≤ θ₂ * k * d.me * (1 + 2 * t) := by gcongr

/-! ## The regime `θ₁ m_e > 1` -/

/-- The majorant in the regime `θ₁ m_e > 1`; `γ = θ₁ m_e - 1`, `m = k + ⌊k/q⌋`. -/
noncomputable def gL (s : ℕ) (θ₁ θ₂ me γ : ℝ) (q k : ℕ) : ℝ :=
  gC s θ₁ k + 32 * 4 ^ s * 16 ^ s * ((1 / 2) ^ k) ^ 2 / (θ₁ * k) ^ 2 +
    8 * θ₂ * me / (γ ^ 2 * k) + 2 * θ₂ * (k * (1 / 2) ^ (k / q))

lemma epsL_le (hw : Win (ι := ι) θ₁ θ₂ n k) (hc : CondE (Fintype.card ι) θ₁ k)
    {q : ℕ} (hq : 1 ≤ q) (hγ : 0 < d.me * θ₁ - 1) (hqγ : 4 ≤ q * (d.me * θ₁ - 1))
    (htγ : 2 * (1 / 2) ^ k * d.me ≤ (d.me * θ₁ - 1) / 4) :
    (k + k / q : ℕ) < muE d n k ∧
    epsL d n k (k + k / q) ≤ gL (Fintype.card ι) θ₁ θ₂ d.me (d.me * θ₁ - 1) q k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  set γ := d.me * θ₁ - 1
  set N := n - (k + s)
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hme := me_nonneg (d := d)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hw.n_pos
  have hlow : θ₁ * k ≤ n * t := hw.low
  have hup : n * t ≤ θ₂ * k := hw.up
  have hμ1 : (θ₁ - 2 * t) * k * d.me ≤ muE d n k := (muE_bounds (d := d) hw hc).1
  have hμ2 : muE d n k ≤ θ₂ * k * d.me * (1 + 2 * t) := (muE_bounds (d := d) hw hc).2
  have hqr : ((k / q : ℕ) : ℝ) ≤ k / q := Nat.cast_div_le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkq : (k : ℝ) / q ≤ k * γ / 4 := by
    rw [div_le_iff₀ hq0]; nlinarith
  have hm : (((k + k / q : ℕ) : ℝ)) ≤ k + k * γ / 4 := by push_cast; linarith
  have hμm : k * γ / 2 ≤ muE d n k - (k + k / q : ℕ) := by
    have : (θ₁ - 2 * t) * k * d.me = k * (γ + 1) - 2 * t * d.me * k := by
      simp only [γ]; ring
    nlinarith
  have hγ2 : 0 < k * γ / 2 := by positivity
  refine ⟨by linarith, ?_⟩
  have hC := epsC_le hw hc
  have hNn : (n : ℝ) / 2 ≤ N := hw.N_ge
  -- the bulk patterns
  have hB : (4 : ℝ) ^ s * (1 - 1 / 2 * (1 / 4) ^ s) ^ N ≤
      32 * 4 ^ s * 16 ^ s * t ^ 2 / (θ₁ * k) ^ 2 := by
    have hq4 : (0 : ℝ) < (1 / 4) ^ s := by positivity
    have hq41 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hX : (n : ℝ) * (1 / 4) ^ s / 4 ≤ (N : ℝ) * (1 / 2 * (1 / 4) ^ s) := by nlinarith
    have h := tail_le (a := 1 / 2 * (1 / 4) ^ s) (by positivity) (by nlinarith) N
      (by positivity) hX
    have hX16 : ((1 / 4 : ℝ) ^ s) ^ 2 * 16 ^ s = 1 := by
      rw [← pow_mul, mul_comm s 2, pow_mul, ← mul_pow]; norm_num
    calc (4 : ℝ) ^ s * (1 - 1 / 2 * (1 / 4) ^ s) ^ N ≤
          4 ^ s * (2 / ((n : ℝ) * (1 / 4) ^ s / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 32 * 4 ^ s * 16 ^ s / (n : ℝ) ^ 2 := by
          field_simp; linear_combination (-32 : ℝ) * hX16
      _ ≤ 32 * 4 ^ s * 16 ^ s * t ^ 2 / (θ₁ * k) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (θ₁ * k) ^ 2 ≤ (n * t) ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
          have h0 : (0 : ℝ) ≤ 32 * 4 ^ s * 16 ^ s := by positivity
          nlinarith
  -- Chebyshev
  have hCh : muE d n k / (muE d n k - (k + k / q : ℕ)) ^ 2 ≤ 8 * θ₂ * d.me / (γ ^ 2 * k) := by
    have hμ2' : muE d n k ≤ 2 * θ₂ * k * d.me := by
      have : 1 + 2 * t ≤ 2 := by have := hc.t1; linarith
      have h0 : 0 ≤ θ₂ * k * d.me := by
        have : 0 ≤ θ₂ := by
          have : 0 ≤ θ₁ * k := by positivity
          nlinarith
        positivity
      nlinarith
    have hsq : (k * γ / 2) ^ 2 ≤ (muE d n k - (k + k / q : ℕ)) ^ 2 :=
      pow_le_pow_left₀ hγ2.le hμm 2
    have hμ0 : 0 ≤ muE d n k := by linarith
    calc muE d n k / (muE d n k - (k + k / q : ℕ)) ^ 2 ≤ muE d n k / (k * γ / 2) ^ 2 :=
          div_le_div_of_nonneg_left hμ0 (by positivity) hsq
      _ ≤ 2 * θ₂ * k * d.me / (k * γ / 2) ^ 2 := by gcongr
      _ = 8 * θ₂ * d.me / (γ ^ 2 * k) := by field_simp; ring
  -- the bulk points missing `E`
  have hM : (N : ℝ) * (2 * (1 / 2) ^ (k + k / q)) ≤ 2 * θ₂ * (k * (1 / 2) ^ (k / q)) := by
    have hNle : (N : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (k + s)
    rw [pow_add]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ (k / q) := by positivity
    calc (N : ℝ) * (2 * (t * (1 / 2) ^ (k / q))) ≤ n * (2 * (t * (1 / 2) ^ (k / q))) := by
          gcongr
      _ = 2 * (n * t) * (1 / 2) ^ (k / q) := by ring
      _ ≤ 2 * (θ₂ * k) * (1 / 2) ^ (k / q) := by gcongr
      _ = _ := by ring
  unfold epsL gL
  simp only
  linarith

/-! ## The regime `θ₂ m_e < 1` -/

/-- The majorant in the regime `θ₂ m_e < 1`; `γ' = 1 - θ₂ m_e`, `M = k`. -/
noncomputable def gS (s : ℕ) (θ₁ θ₂ me γ' : ℝ) (k : ℕ) : ℝ :=
  gC s θ₁ k + 2 / (θ₁ * me * k) + 8 * θ₂ * me / (γ' ^ 2 * k) +
    4 ^ s * (128 * 16 ^ s / (θ₁ * k) ^ 2 + 512 * 16 ^ s * ((1 / 2) ^ k) ^ 2 / (θ₁ * k) ^ 2)

lemma epsS_le (hw : Win (ι := ι) θ₁ θ₂ n k) (hc : CondE (Fintype.card ι) θ₁ k)
    (hme : 0 < d.me) (hγ : 0 < 1 - θ₂ * d.me)
    (htγ : 2 * (1 / 2) ^ k * θ₂ * d.me ≤ (1 - θ₂ * d.me) / 2) :
    0 < muE d n k ∧ muE d n k < k + 1 ∧
    epsS d n k k ≤ gS (Fintype.card ι) θ₁ θ₂ d.me (1 - θ₂ * d.me) k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  set γ := 1 - θ₂ * d.me
  set N := n - (k + s)
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hw.n_pos
  have hlow : θ₁ * k ≤ n * t := hw.low
  have hμ1 : (θ₁ - 2 * t) * k * d.me ≤ muE d n k := (muE_bounds (d := d) hw hc).1
  have hμ2 : muE d n k ≤ θ₂ * k * d.me * (1 + 2 * t) := (muE_bounds (d := d) hw hc).2
  have ht2 : t ≤ θ₁ / 4 := hc.t2
  have hμlow : θ₁ * k * d.me / 2 ≤ muE d n k := by
    have h0 : θ₁ / 2 ≤ θ₁ - 2 * t := by linarith
    have := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ k * d.me)
    nlinarith
  have hμ0 : 0 < muE d n k := lt_of_lt_of_le (by positivity) hμlow
  have hMμ : k * γ / 2 ≤ (k + 1 : ℝ) - muE d n k := by
    have : θ₂ * k * d.me * (1 + 2 * t) = k * (1 - γ) + 2 * t * θ₂ * d.me * k := by
      simp only [γ]; ring
    nlinarith
  have hγ2 : 0 < k * γ / 2 := by positivity
  refine ⟨hμ0, by linarith, ?_⟩
  have hC := epsC_le hw hc
  have hNn : (n : ℝ) / 2 ≤ N := hw.N_ge
  have h4n : (4 : ℝ) * (2 * k + s) ≤ n := le_of_mul_le_mul_right (hc.big.trans hlow) ht0
  have hNk : (n : ℝ) / 4 ≤ ((N - k : ℕ) : ℝ) := by
    have : k ≤ N := by
      have : (k : ℝ) ≤ N := by
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    rw [Nat.cast_sub this]
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    linarith
  have hq4 : (0 : ℝ) < (1 / 4) ^ s := by positivity
  have hq41 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hX16 : ((1 / 4 : ℝ) ^ s) ^ 2 * 16 ^ s = 1 := by
    rw [← pow_mul, mul_comm s 2, pow_mul, ← mul_pow]; norm_num
  -- `1/μ`
  have h1 : 1 / muE d n k ≤ 2 / (θ₁ * d.me * k) := by
    rw [div_le_div_iff₀ hμ0 (by positivity)]; nlinarith
  -- Chebyshev
  have h2 : muE d n k / ((k + 1 : ℝ) - muE d n k) ^ 2 ≤ 8 * θ₂ * d.me / (γ ^ 2 * k) := by
    have ht1 := hc.t1
    have hθ₂ : 0 ≤ θ₂ := by
      have := hw.up
      have : 0 ≤ θ₁ * k := by positivity
      nlinarith
    have hμ2' : muE d n k ≤ 2 * θ₂ * k * d.me := by
      have : 1 + 2 * t ≤ 2 := by linarith
      have h0 : 0 ≤ θ₂ * k * d.me := by positivity
      nlinarith
    have hsq : (k * γ / 2) ^ 2 ≤ ((k + 1 : ℝ) - muE d n k) ^ 2 :=
      pow_le_pow_left₀ hγ2.le hMμ 2
    calc muE d n k / ((k + 1 : ℝ) - muE d n k) ^ 2 ≤ muE d n k / (k * γ / 2) ^ 2 :=
          div_le_div_of_nonneg_left hμ0.le (by positivity) hsq
      _ ≤ 2 * θ₂ * k * d.me / (k * γ / 2) ^ 2 := by gcongr
      _ = 8 * θ₂ * d.me / (γ ^ 2 * k) := by field_simp; ring
  -- the two tails
  have h3 : (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ (N - k) ≤ 128 * 16 ^ s / (θ₁ * k) ^ 2 := by
    have hX : θ₁ * k * (1 / 4) ^ s / 8 ≤ ((N - k : ℕ) : ℝ) * (t * (1 / 4) ^ s / 2) := by
      have e1 := mul_le_mul_of_nonneg_right hNk (by positivity : (0 : ℝ) ≤ t * (1 / 4) ^ s / 2)
      have e2 := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ (1 / 4) ^ s / 8)
      nlinarith
    have ht1' : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ha1 : (1 / 2 : ℝ) ^ k * (1 / 4) ^ s / 2 ≤ 1 := by
      have := mul_le_mul ht1' hq41 hq4.le (by norm_num)
      linarith
    refine (tail_le (by positivity) ha1 _ (by positivity) hX).trans (le_of_eq ?_)
    field_simp; linear_combination (-128 : ℝ) * hX16
  have h4 : (1 - 1 / 2 * (1 / 4) ^ s / 2) ^ (N - k) ≤ 512 * 16 ^ s * t ^ 2 / (θ₁ * k) ^ 2 := by
    have hX : (n : ℝ) * (1 / 4) ^ s / 16 ≤ ((N - k : ℕ) : ℝ) * (1 / 2 * (1 / 4) ^ s / 2) := by
      have e1 := mul_le_mul_of_nonneg_right hNk (by positivity : (0 : ℝ) ≤ 1 / 2 * (1 / 4) ^ s / 2)
      nlinarith
    refine (tail_le (by positivity) (by nlinarith) _ (by positivity) hX).trans ?_
    calc 2 / ((n : ℝ) * (1 / 4) ^ s / 16) ^ 2 = 512 * 16 ^ s / (n : ℝ) ^ 2 := by
          field_simp; linear_combination (-512 : ℝ) * hX16
      _ ≤ 512 * 16 ^ s * t ^ 2 / (θ₁ * k) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (θ₁ * k) ^ 2 ≤ (n * t) ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
          have h0 : (0 : ℝ) ≤ 512 * 16 ^ s := by positivity
          nlinarith
  unfold epsS gS
  simp only
  have : (4 : ℝ) ^ s * ((1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ (N - k) +
      (1 - 1 / 2 * (1 / 4) ^ s / 2) ^ (N - k)) ≤
      4 ^ s * (128 * 16 ^ s / (θ₁ * k) ^ 2 + 512 * 16 ^ s * t ^ 2 / (θ₁ * k) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
  have e : ((k : ℕ) : ℝ) + 1 = (k + 1 : ℝ) := rfl
  linarith

/-! ## The limits -/

lemma tendsto_inv_sq_k (c : ℝ) : Tendsto (fun k : ℕ => c / (k : ℝ) ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_inv_k 1).pow 2
  have := h.const_mul c
  rw [zero_pow two_ne_zero, mul_zero] at this
  exact this.congr fun k => by ring

lemma gC_tendsto (s : ℕ) (θ₁ : ℝ) : Tendsto (gC s θ₁) atTop (𝓝 0) := by
  have ht := tendsto_t
  have h1 := (ht.mul (tendsto_inv_k 1)).const_mul (128 / θ₁)
  have h2 := tendsto_inv_sq_k (8 * (4 ^ s + s) * 16 ^ s / θ₁ ^ 2)
  have h3 := tendsto_inv_k (32 * 16 ^ s / θ₁ ^ 2)
  have h4 := tendsto_inv_k (128 * 16 ^ s / θ₁)
  have h5 := ht.const_mul (s : ℝ)
  simp only [mul_zero] at h1 h5
  have := (((h1.add h2).add h3).add h4).add h5
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  unfold gC; ring

lemma tendsto_k_half_div {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun k : ℕ => (k : ℝ) * (1 / 2) ^ (k / q)) atTop (𝓝 0) := by
  have hj : Tendsto (fun k : ℕ => k / q) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * q, fun k hk => (Nat.le_div_iff_mul_le (by omega)).2 hk⟩
  have hg : Tendsto (fun j : ℕ => (q : ℝ) * (((j : ℝ) + 1) * (1 / 2) ^ j)) atTop (𝓝 0) := by
    have a := tendsto_kt 1
    simp only [pow_one] at a
    have := (a.add tendsto_t).const_mul (q : ℝ)
    rw [add_zero, mul_zero] at this
    exact this.congr fun j => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg.comp hj)
    (fun k => by positivity) (fun k => ?_)
  simp only [Function.comp]
  have hk : (k : ℝ) ≤ q * ((k / q : ℕ) + 1) := by
    have := Nat.lt_div_mul_add (a := k) (b := q) (by omega)
    have : (k : ℝ) ≤ (k / q : ℕ) * q + q := by exact_mod_cast this.le
    linarith
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ (k / q) := by positivity
  calc (k : ℝ) * (1 / 2) ^ (k / q) ≤ q * ((k / q : ℕ) + 1) * (1 / 2) ^ (k / q) :=
        mul_le_mul_of_nonneg_right hk h0
    _ = _ := by ring

lemma gL_tendsto (s : ℕ) (θ₁ θ₂ me γ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (gL s θ₁ θ₂ me γ q) atTop (𝓝 0) := by
  have ht := tendsto_t
  have h2 := ((ht.pow 2).mul (tendsto_inv_sq_k 1)).const_mul (32 * 4 ^ s * 16 ^ s / θ₁ ^ 2)
  have h3 := tendsto_inv_k (8 * θ₂ * me / γ ^ 2)
  have h4 := (tendsto_k_half_div hq).const_mul (2 * θ₂)
  simp only [zero_pow two_ne_zero, mul_zero, zero_mul] at h2 h4
  have := (((gC_tendsto s θ₁).add h2).add h3).add h4
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  unfold gL; ring

lemma gS_tendsto (s : ℕ) (θ₁ θ₂ me γ : ℝ) : Tendsto (gS s θ₁ θ₂ me γ) atTop (𝓝 0) := by
  have ht := tendsto_t
  have h1 := tendsto_inv_k (2 / (θ₁ * me))
  have h2 := tendsto_inv_k (8 * θ₂ * me / γ ^ 2)
  have h3 := tendsto_inv_sq_k (4 ^ s * 128 * 16 ^ s / θ₁ ^ 2)
  have h4 := ((ht.pow 2).mul (tendsto_inv_sq_k 1)).const_mul (4 ^ s * 512 * 16 ^ s / θ₁ ^ 2)
  simp only [zero_pow two_ne_zero, mul_zero, zero_mul] at h4
  have := ((((gC_tendsto s θ₁).add h1).add h2).add h3).add h4
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  unfold gS; ring

lemma condE_eventually (s : ℕ) {θ₁ : ℝ} (hθ₁ : 0 < θ₁) :
    ∀ᶠ k in atTop, CondE s θ₁ k := by
  have ht := tendsto_t
  have h1 := tendsto_kt 1
  simp only [pow_one] at h1
  have e1 : ∀ᶠ k : ℕ in atTop, 8 * ((k : ℝ) * (1 / 2) ^ k) + 4 * s * (1 / 2 : ℝ) ^ k ≤ θ₁ := by
    have := (h1.const_mul 8).add (ht.const_mul (4 * (s : ℝ)))
    rw [mul_zero, mul_zero, add_zero] at this
    exact this.eventually (ge_mem_nhds hθ₁)
  have e2 : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k ≤ min (θ₁ / 4) (1 / 4) :=
    ht.eventually (ge_mem_nhds (by positivity))
  have e3 : ∀ᶠ k : ℕ in atTop, (1 : ℕ) ≤ k := eventually_ge_atTop 1
  filter_upwards [e1, e2, e3] with k hk1 hk2 hk3
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk3
  refine ⟨?_, le_trans hk2 (min_le_left _ _), le_trans hk2 (min_le_right _ _)⟩
  have : θ₁ ≤ θ₁ * k := le_mul_of_one_le_right hθ₁.le hk
  linarith

end Modal.S223
