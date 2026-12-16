import Mathlib

/-!
# S14: the first-moment sum for frames without loops and two-way arrows tends to zero

Monograph Theorem 4.14 (S14, `thm:cycle-frames`), the analytic half. For `0 < r < 1` (in the
application `r = √q`, `q = 1 - p`) and `c ≥ 1` let

  `T(n, s) = C(n, s) c^s r^{s²} (1 - r^{2⌊s/3⌋})^{n-s}`   (`s014Term c r n s`).

We prove `∑_{s=0}^{n} T(n, s) → 0` (`s014_sum_tendsto`).

## Proof (as in the book's sketch, with `L` replaced by explicit thresholds)

Let `λ = -log r` and `z = 2 c n^{5/4}`.
* If `z r^s ≤ 1`, then `s ≥ 1` and `c n r^s ≤ n^{-1/4}/2 =: x`, so `T ≤ (c n r^s)^s ≤ x^s ≤
  2x 2^{-s}`.
* Otherwise `s < S₀ = log z / λ` and `r^{2⌊s/3⌋} ≥ (r^s)^{2/3} ≥ z^{-2/3} = κ n^{-5/6}` with
  `κ = (2c)^{-2/3}`, so `T ≤ (cn)^s e^{-(n-s) κ n^{-5/6}} ≤ e^{S₀ log(cn) - (n - S₀) κ n^{-5/6}}`.
* So the sum is at most `4x + (n+1) e^{S₀ log(cn) + S₀ κ - κ n^{1/6}}`, and `S₀ = O(log n)`, so
  the exponent is `O(log² n) - κ n^{1/6} → -∞`.
-/

namespace Modal.Random

open Finset Filter Real Topology

/-- The term of the first-moment sum of S14. -/
noncomputable def s014Term (c r : ℝ) (n s : ℕ) : ℝ :=
  (n.choose s : ℝ) * c ^ s * r ^ (s ^ 2) * (1 - r ^ (2 * (s / 3))) ^ (n - s)

section

variable {c r : ℝ}

lemma s014_term_nonneg (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (n s : ℕ) :
    0 ≤ s014Term c r n s := by
  unfold s014Term
  have : r ^ (2 * (s / 3)) ≤ 1 := pow_le_one₀ hr0 hr1
  have h1 : 0 ≤ 1 - r ^ (2 * (s / 3)) := by linarith
  positivity

/-- `T ≤ (c n r^s)^s`. -/
lemma s014_term_le_pow (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (n s : ℕ) :
    s014Term c r n s ≤ (c * n * r ^ s) ^ s := by
  unfold s014Term
  have h0 : r ^ (2 * (s / 3)) ≤ 1 := pow_le_one₀ hr0 hr1
  have h1 : 0 ≤ 1 - r ^ (2 * (s / 3)) := by linarith
  have h2 : (1 - r ^ (2 * (s / 3))) ^ (n - s) ≤ 1 :=
    pow_le_one₀ h1 (by linarith [pow_nonneg hr0 (2 * (s / 3))])
  have h3 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
  have hrs : r ^ (s ^ 2) = (r ^ s) ^ s := by rw [sq, pow_mul]
  rw [hrs, mul_pow, mul_pow]
  have hA : 0 ≤ c ^ s * (r ^ s) ^ s := by positivity
  calc (n.choose s : ℝ) * c ^ s * (r ^ s) ^ s * (1 - r ^ (2 * (s / 3))) ^ (n - s)
      ≤ (n.choose s : ℝ) * c ^ s * (r ^ s) ^ s * 1 := by
        apply mul_le_mul_of_nonneg_left h2; positivity
    _ = (n.choose s : ℝ) * (c ^ s * (r ^ s) ^ s) := by ring
    _ ≤ (n : ℝ) ^ s * (c ^ s * (r ^ s) ^ s) := mul_le_mul_of_nonneg_right h3 hA
    _ = c ^ s * (n : ℝ) ^ s * (r ^ s) ^ s := by ring

/-- `T ≤ (c n)^s e^{-(n-s) r^{2⌊s/3⌋}}`. -/
lemma s014_term_le_exp (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 ≤ c) {n s : ℕ} (hs : s ≤ n) :
    s014Term c r n s ≤ (c * n) ^ s * exp (-((n : ℝ) - s) * r ^ (2 * (s / 3))) := by
  unfold s014Term
  set y := r ^ (2 * (s / 3))
  have hy0 : 0 ≤ y := pow_nonneg hr0 _
  have h0 : y ≤ 1 := pow_le_one₀ hr0 hr1
  have h1 : 0 ≤ 1 - y := by linarith
  have h3 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
  have h4 : r ^ (s ^ 2) ≤ 1 := pow_le_one₀ hr0 hr1
  have h5 : (1 - y) ^ (n - s) ≤ exp (-((n : ℝ) - s) * y) := by
    calc (1 - y) ^ (n - s) ≤ (exp (-y)) ^ (n - s) :=
          pow_le_pow_left₀ h1 (one_sub_le_exp_neg y) _
      _ = exp (((n - s : ℕ) : ℝ) * (-y)) := (exp_natCast_mul _ _).symm
      _ = exp (-((n : ℝ) - s) * y) := by rw [Nat.cast_sub hs]; ring_nf
  have hE : 0 ≤ (1 - y) ^ (n - s) := pow_nonneg h1 _
  calc (n.choose s : ℝ) * c ^ s * r ^ (s ^ 2) * (1 - y) ^ (n - s)
      ≤ (n : ℝ) ^ s * c ^ s * 1 * exp (-((n : ℝ) - s) * y) := by
        apply mul_le_mul _ h5 hE (by positivity)
        apply mul_le_mul _ h4 (pow_nonneg hr0 _) (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hc _)
    _ = (c * n) ^ s * exp (-((n : ℝ) - s) * y) := by rw [mul_pow]; ring

end

/-- The parameters of the split. -/
noncomputable def s014x (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)) / 2

noncomputable def s014z (c : ℝ) (n : ℕ) : ℝ := 2 * c * (n : ℝ) ^ (5 / 4 : ℝ)

noncomputable def s014S0 (c r : ℝ) (n : ℕ) : ℝ := log (s014z c n) / (-log r)

noncomputable def s014B (c r : ℝ) (n : ℕ) : ℝ :=
  s014S0 c r n * log (c * n) - ((n : ℝ) - s014S0 c r n) * s014z c n ^ (-(2 / 3) : ℝ)

section

variable {c r : ℝ}

/-- The bound for one term. -/
lemma s014_term_le (hr0 : 0 < r) (hr1 : r < 1) (hc : 1 ≤ c) {n s : ℕ} (hn : 1 ≤ n)
    (hs : s ≤ n) :
    s014Term c r n s ≤ 2 * s014x n * (1 / 2) ^ s + exp (s014B c r n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hT0 := s014_term_nonneg hr0.le hr1.le (by linarith) n s
  have hx0 : 0 ≤ s014x n := by unfold s014x; positivity
  have hn54 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hz : 0 < s014z c n := by unfold s014z; positivity
  by_cases hA : s014z c n * r ^ s ≤ 1
  · -- the large sets
    have hs1 : 1 ≤ s := by
      by_contra h0
      have : s = 0 := by omega
      subst this
      simp only [pow_zero, mul_one, s014z] at hA
      nlinarith
    have hxn : c * n * r ^ s ≤ s014x n := by
      have hkey : (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (5 / 4 : ℝ) = n := by
        rw [← Real.rpow_add hn0]; norm_num
      have hpos : 0 < 2 * (n : ℝ) ^ (5 / 4 : ℝ) := by positivity
      have : c * n * r ^ s * (2 * (n : ℝ) ^ (5 / 4 : ℝ)) ≤
          s014x n * (2 * (n : ℝ) ^ (5 / 4 : ℝ)) := by
        unfold s014x
        have e1 : c * n * r ^ s * (2 * (n : ℝ) ^ (5 / 4 : ℝ)) = s014z c n * r ^ s * n := by
          unfold s014z; ring
        have e2 : (n : ℝ) ^ (-(1 / 4 : ℝ)) / 2 * (2 * (n : ℝ) ^ (5 / 4 : ℝ)) = n := by
          rw [show (n : ℝ) ^ (-(1 / 4 : ℝ)) / 2 * (2 * (n : ℝ) ^ (5 / 4 : ℝ)) =
            (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (5 / 4 : ℝ) by ring, hkey]
        rw [e1, e2]
        nlinarith
      exact le_of_mul_le_mul_right this hpos
    have hxhalf : s014x n ≤ 1 / 2 := by
      unfold s014x
      have : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
      linarith
    have hcnr : 0 ≤ c * n * r ^ s := by positivity
    calc s014Term c r n s ≤ (c * n * r ^ s) ^ s := s014_term_le_pow hr0.le hr1.le (by linarith) n s
      _ ≤ s014x n ^ s := pow_le_pow_left₀ hcnr hxn s
      _ = s014x n * s014x n ^ (s - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ s014x n * (1 / 2) ^ (s - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxhalf _) hx0
      _ = 2 * s014x n * (1 / 2) ^ s := by
          obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]; ring
      _ ≤ _ := le_add_of_nonneg_right (exp_pos _).le
  · -- the small sets
    push Not at hA
    set z := s014z c n with hzdef
    have hlr : 0 < -log r := by have := Real.log_neg hr0 hr1; linarith
    have hrs : 1 / z < r ^ s := by
      rw [div_lt_iff₀ hz]; linarith
    -- `s < S₀`
    have hsS : (s : ℝ) ≤ s014S0 c r n := by
      unfold s014S0
      rw [le_div_iff₀ hlr]
      have h1 := Real.log_lt_log (by positivity) hrs
      rw [Real.log_pow, one_div, Real.log_inv] at h1
      rw [← hzdef]
      linarith
    -- `r^{2⌊s/3⌋} ≥ z^{-2/3}`
    have hy : z ^ (-(2 / 3) : ℝ) ≤ r ^ (2 * (s / 3)) := by
      have e1 : z ^ (-(2 / 3) : ℝ) = (1 / z) ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_neg hz.le, one_div, Real.inv_rpow hz.le]
      have h2 : (1 / z) ^ (2 / 3 : ℝ) ≤ (r ^ s) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hrs.le (by norm_num)
      have e3 : (r ^ s) ^ (2 / 3 : ℝ) = r ^ ((s : ℝ) * (2 / 3)) := by
        rw [Real.rpow_mul hr0.le, Real.rpow_natCast]
      have h4 : r ^ ((s : ℝ) * (2 / 3)) ≤ r ^ (((2 * (s / 3) : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
        have : (3 : ℝ) * ((s / 3 : ℕ) : ℝ) ≤ s := by
          exact_mod_cast (by omega : 3 * (s / 3) ≤ s)
        push_cast
        linarith
      rw [e1, ← Real.rpow_natCast r (2 * (s / 3))]
      linarith
    have hlogcn : 0 ≤ log (c * n) := Real.log_nonneg (by nlinarith)
    have hz0 : 0 ≤ z ^ (-(2 / 3) : ℝ) := by positivity
    have hns : (0 : ℝ) ≤ (n : ℝ) - s := by
      have : (s : ℝ) ≤ n := by exact_mod_cast hs
      linarith
    calc s014Term c r n s
        ≤ (c * n) ^ s * exp (-((n : ℝ) - s) * r ^ (2 * (s / 3))) :=
          s014_term_le_exp hr0.le hr1.le (by linarith) hs
      _ ≤ exp (s * log (c * n)) * exp (-((n : ℝ) - s) * z ^ (-(2 / 3) : ℝ)) := by
          have e : (c * n) ^ s = exp (s * log (c * n)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by nlinarith)]; ring_nf
          rw [e]
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          apply Real.exp_le_exp.2
          nlinarith
      _ = exp (s * log (c * n) - ((n : ℝ) - s) * z ^ (-(2 / 3) : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ exp (s014B c r n) := by
          apply Real.exp_le_exp.2
          unfold s014B
          rw [← hzdef]
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The bound for the sum. -/
lemma s014_sum_le (hr0 : 0 < r) (hr1 : r < 1) (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    ∑ s ∈ range (n + 1), s014Term c r n s ≤ 4 * s014x n + (n + 1) * exp (s014B c r n) := by
  have hx0 : 0 ≤ s014x n := by unfold s014x; positivity
  calc ∑ s ∈ range (n + 1), s014Term c r n s
      ≤ ∑ s ∈ range (n + 1), (2 * s014x n * (1 / 2) ^ s + exp (s014B c r n)) :=
        Finset.sum_le_sum fun s hs =>
          s014_term_le hr0 hr1 hc hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
    _ = 2 * s014x n * ∑ s ∈ range (n + 1), (1 / 2 : ℝ) ^ s + (n + 1) * exp (s014B c r n) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ 2 * s014x n * 2 + (n + 1) * exp (s014B c r n) := by
        gcongr
        exact sum_geometric_two_le _
    _ = _ := by ring

end


section limit

variable {c r : ℝ}

/-- `z^{-2/3} = κ n^{-5/6}` and `n z^{-2/3} = κ n^{1/6}`. -/
lemma s014_z_rpow (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    s014z c n ^ (-(2 / 3) : ℝ) = (2 * c) ^ (-(2 / 3) : ℝ) * (n : ℝ) ^ (-(5 / 6) : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  unfold s014z
  rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hn0]
  norm_num

lemma s014_n_mul {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (n : ℝ) ^ (-(5 / 6) : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (n : ℝ) * (n : ℝ) ^ (-(5 / 6) : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(5 / 6) : ℝ) by
    rw [Real.rpow_one], ← Real.rpow_add hn0]
  norm_num

lemma s014_S0_eq (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    s014S0 c r n = (log (2 * c) + (5 / 4) * log n) / (-log r) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s014S0 s014z
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn0]

/-- The pure inequality behind the limit. -/
lemma s014_ineq {ℓ S0 a lam κ D δ N6 N12 l1 lcn y : ℝ} (hℓ : 0 ≤ ℓ) (ha : 0 ≤ a)
    (hlam : 0 < lam) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hD : D = 1 + (a + 2) ^ 2 / lam + (a + 2) / lam) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδD : D * δ ≤ 3 / 4 * κ) (hN : N6 = N12 ^ 2) (_hN12 : 0 ≤ N12)
    (hS0 : S0 = (a + 5 / 4 * ℓ) / lam) (hl1 : l1 ≤ 1 + ℓ) (hlcn : lcn ≤ a + ℓ) (_hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hmain : 1 + ℓ ≤ δ * N12) :
    l1 + (S0 * lcn + S0 * κ * y - κ * N6) ≤ -(κ / 4) * N6 := by
  have hS0nn : 0 ≤ S0 := by rw [hS0]; positivity
  have hS0le : S0 ≤ (a + 2) * (1 + ℓ) / lam := by
    rw [hS0]; apply div_le_div_of_nonneg_right _ hlam.le; nlinarith
  have hA : 0 ≤ a + 2 := by linarith
  have h1 : S0 * lcn ≤ (a + 2) ^ 2 / lam * (1 + ℓ) ^ 2 := by
    calc S0 * lcn ≤ S0 * ((a + 2) * (1 + ℓ)) := by
          apply mul_le_mul_of_nonneg_left _ hS0nn; nlinarith
      _ ≤ (a + 2) * (1 + ℓ) / lam * ((a + 2) * (1 + ℓ)) :=
          mul_le_mul_of_nonneg_right hS0le (by positivity)
      _ = _ := by ring
  have h2 : S0 * κ * y ≤ (a + 2) / lam * (1 + ℓ) ^ 2 := by
    have : κ * y ≤ 1 := by nlinarith
    calc S0 * κ * y = S0 * (κ * y) := by ring
      _ ≤ S0 * 1 := mul_le_mul_of_nonneg_left this hS0nn
      _ ≤ (a + 2) * (1 + ℓ) / lam := by linarith
      _ ≤ (a + 2) / lam * (1 + ℓ) ^ 2 := by
          rw [mul_div_right_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
  have h3 : l1 ≤ 1 * (1 + ℓ) ^ 2 := by nlinarith
  have h4 : D * (1 + ℓ) ^ 2 ≤ 3 / 4 * κ * N6 := by
    have hDnn : 0 ≤ D := by rw [hD]; positivity
    have : (1 + ℓ) ^ 2 ≤ δ * N6 := by
      rw [hN]
      calc (1 + ℓ) ^ 2 ≤ (δ * N12) ^ 2 := pow_le_pow_left₀ (by linarith) hmain 2
        _ = δ * δ * N12 ^ 2 := by ring
        _ ≤ δ * 1 * N12 ^ 2 := by gcongr
        _ = δ * N12 ^ 2 := by ring
    have hN6 : 0 ≤ N6 := by rw [hN]; positivity
    calc D * (1 + ℓ) ^ 2 ≤ D * (δ * N6) := mul_le_mul_of_nonneg_left this hDnn
      _ = D * δ * N6 := by ring
      _ ≤ 3 / 4 * κ * N6 := mul_le_mul_of_nonneg_right hδD hN6
  have h5 : l1 + S0 * lcn + S0 * κ * y ≤ D * (1 + ℓ) ^ 2 := by
    rw [hD]; nlinarith
  linarith

/-- `(n + 1) e^{B(n)} → 0`. -/
lemma s014_second_tendsto (hr0 : 0 < r) (hr1 : r < 1) (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * exp (s014B c r n)) atTop (𝓝 0) := by
  set a := log (2 * c) with ha_def
  set lam := -log r with hlam_def
  set κ := (2 * c) ^ (-(2 / 3) : ℝ) with hκ_def
  set D := 1 + (a + 2) ^ 2 / lam + (a + 2) / lam with hD_def
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  have hlam : 0 < lam := by have := Real.log_neg hr0 hr1; linarith
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hD0 : 0 < D := by positivity
  set δ := min 1 (3 / 4 * κ / D) with hδ_def
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : D * δ ≤ 3 / 4 * κ := by
    have : δ ≤ 3 / 4 * κ / D := min_le_right _ _
    rw [le_div_iff₀ hD0] at this; linarith
  -- eventually `1 + log x ≤ δ x^{1/12}`
  have hev : ∀ᶠ x : ℝ in atTop, 1 + log x ≤ δ * x ^ (1 / 12 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (r := 1 / 12) (by norm_num)).bound
      (c := δ / 2) (by positivity)
    have h2 : Tendsto (fun x : ℝ => x ^ (1 / 12 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h3 := h2.eventually_ge_atTop (2 / δ)
    filter_upwards [h1, h3, eventually_ge_atTop (1 : ℝ)] with x hx1 hx3 hx4
    have hlog : 0 ≤ log x := Real.log_nonneg hx4
    have hxr : 0 ≤ x ^ (1 / 12 : ℝ) := by positivity
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hxr] at hx1
    have : 1 ≤ δ / 2 * x ^ (1 / 12 : ℝ) := by
      rw [div_le_iff₀ hδ0] at hx3; nlinarith
    linarith
  have hevn : ∀ᶠ n : ℕ in atTop, 1 + log n ≤ δ * (n : ℝ) ^ (1 / 12 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hev
  -- the bound
  have hbound : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * exp (s014B c r n) ≤
      exp (-(κ / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    filter_upwards [hevn, eventually_ge_atTop 1] with n hmain hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hB : s014B c r n = s014S0 c r n * log (c * n) + s014S0 c r n * κ *
        (n : ℝ) ^ (-(5 / 6) : ℝ) - κ * (n : ℝ) ^ (1 / 6 : ℝ) := by
      unfold s014B
      rw [s014_z_rpow hc hn, ← s014_n_mul hn]; ring
    rw [show ((n : ℝ) + 1) * exp (s014B c r n) = exp (log ((n : ℝ) + 1) + s014B c r n) by
      rw [Real.exp_add, Real.exp_log (by positivity)]]
    apply Real.exp_le_exp.2
    rw [hB]
    have hl1 : log ((n : ℝ) + 1) ≤ 1 + log n := by
      have : log ((n : ℝ) + 1) ≤ log (2 * n) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) hn0.ne'] at this
      have : log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have hlcn : log (c * n) ≤ a + log n := by
      rw [Real.log_mul (by linarith) hn0.ne', ha_def]
      have : log c ≤ log (2 * c) := Real.log_le_log (by linarith) (by linarith)
      linarith
    have hN : (n : ℝ) ^ (1 / 6 : ℝ) = ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    exact s014_ineq (Real.log_nonneg hnR) ha hlam hκ0 hκ1 rfl hδ0.le hδ1 hδD hN
      (by positivity) (s014_S0_eq hc hn) hl1 hlcn (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)) hmain
  have hlim : Tendsto (fun n : ℕ => exp (-(κ / 4) * (n : ℝ) ^ (1 / 6 : ℝ))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply Tendsto.const_mul_atTop_of_neg (by linarith)
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) hbound

/-- **The analytic half of S14**: `∑_{s=0}^{n} C(n,s) c^s r^{s²}(1 - r^{2⌊s/3⌋})^{n-s} → 0`. -/
theorem s014_sum_tendsto (hr0 : 0 < r) (hr1 : r < 1) (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ => ∑ s ∈ range (n + 1), s014Term c r n s) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => 4 * s014x n) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).div_const 2 |>.const_mul 4
    simpa [s014x, Function.comp_def] using this
  have h := hx.add (s014_second_tendsto hr0 hr1 hc)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => Finset.sum_nonneg fun s _ =>
      s014_term_nonneg hr0.le hr1.le (by linarith) n s) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact s014_sum_le hr0 hr1 hc hn

end limit

end Modal.Random
