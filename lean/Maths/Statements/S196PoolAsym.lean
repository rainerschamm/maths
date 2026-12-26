import Maths.Statements.S196PoolEst

/-!
# S196, stage 2: Lemma S, the asymptotic part (monograph Theorem 10.25,
`thm:axiom-share-upper`, `lem:196-pools`)

Notation of `S196PoolEst.lean`. For `N` points put `h = log₂ N`, `q = 2^{-t}`, `ω = N q`.

**Theorem** (`s196_lemmaS`, the statement `s196LemmaS` of `S196Plan.lean`). For `0 < ε ≤ 1/2`
and `θ > 0` there is `N₀` such that for every `N ≥ N₀` and every `t` with
`ε h²/2 < ω ≤ ε h²` there is `d` with `4t < d ≤ N^{1.51 ε}`, `h ≤ μ(d) ≤ 2h` and
`R(N, d, t) ≤ 1 + θ`. (The book: `4t < d ≤ k'^{1.51ε}`, `h ≤ μ(d) ≤ 2h`, `E[X²]/E[X]² ≤ 1 + o(1)`.)

**Proof.** `s196HypH ε θ h` collects ten inequalities in the real variable `h` that hold for
large `h` (`s196_ev_hyp`, from `x^n e^{-ax} → 0`). Given them (`s196_lemmaS_core`):
`q ≤ h²/N ≤ 1/100`, `t ≤ h`, `t ln 2 ≥ h ln 2 - 2 ln h`, `t ≥ 20`, `tq ≤ θ/200`; then
`W = β(N-t) ≥ 0.98 ω` and `c = N q²/α² ≤ θ/200`, and the four parts of `s196_R_explicit`
(with `L = h`) are at most `θ/4`, `(1 + θ/50)(1 + θ/100)`, `θ/10` and `θ/10`. For `d`:
`s196_choose_d` with `d₀ = 4t` (`μ(4t) ≤ 2^{4t} e^{-W} < 1`) and `d₁ = t ⌈M⌉`, `M = N^{1.5ε}`
(`ln μ(d₁) ≥ t ln(M/2) - 1.02 ω ≥ ε h² (1.5 ln 2 - 1.02) - h ln 2 - 3 ε h ln h ≥ ln h`, the book's
`log μ(d₁) ≥ 0.04 ε h² - 3εh log h`, with `C(d,t) ≥ ((d+1-t)/t)^t` instead of `(d/t)^t`);
`d₁ ≤ 2hM ≤ N^{1.51 ε}`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Filter

/-! ## Eventual inequalities in `h` -/

/-- `x^n e^{-ax} ≤ b` for large `x`. -/
lemma s196_ev_pe (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, x ^ n * exp (-(a * x)) ≤ b := by
  have h1 : Tendsto (fun x : ℝ => (a * x) ^ n * exp (-(a * x))) atTop (nhds 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun x : ℝ => x ^ n * exp (-(a * x))) atTop (nhds 0) := by
    have := h1.const_mul ((a ^ n)⁻¹)
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    have : a ^ n ≠ 0 := pow_ne_zero _ ha.ne'
    rw [mul_pow]; field_simp
  exact (h2.eventually (Iio_mem_nhds hb)).mono fun x hx => hx.le

/-- `log x ≤ c x` for large `x`. -/
lemma s196_ev_log {c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, log x ≤ c * x := by
  filter_upwards [s196_ev_pe 1 hc one_pos, eventually_gt_atTop 0] with x hx hx0
  rw [pow_one] at hx
  have h1 : x ≤ exp (c * x) := by
    have := mul_le_mul_of_nonneg_right hx (exp_pos (c * x)).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, one_mul] at this
  calc log x ≤ log (exp (c * x)) := log_le_log hx0 h1
    _ = c * x := log_exp _

/-- The inequalities in `h` used by Lemma S. -/
def s196HypH (ε θ h : ℝ) : Prop :=
  (1 ≤ h ∧ 4 / θ ≤ h ∧ 2 ≤ ε * h ^ 2 ∧ 1 ≤ 1.5 * ε * h) ∧
  h ^ 2 * exp (-(log 2 * h)) ≤ 1 / 2 ^ 20 ∧
  h ^ 3 * exp (-(log 2 * h)) ≤ θ / 200 ∧
  h ^ 4 * exp (-(log 2 * h)) ≤ θ / 200 ∧
  h ^ 2 * exp (-(0.49 * ε * h)) ≤ θ / 60 ∧
  h * exp (h * log (2 * exp 1 * h) - ε * h ^ 2 / 5) ≤ θ / 10 ∧
  h * log 16 < 0.49 * ε * h ^ 2 ∧
  3 * ε * h * log h + h * log 2 + log h ≤ 0.019 * ε * h ^ 2 ∧
  2 * h ≤ exp (0.01 * ε * h * log 2)

/-- The inequalities hold for large `h`. -/
theorem s196_ev_hyp {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∀ᶠ h : ℝ in atTop, s196HypH ε θ h := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h2e : 0 < log (2 * exp 1) := log_pos (by
    have := add_one_le_exp (1 : ℝ); nlinarith)
  have hP6 : ∀ᶠ h : ℝ in atTop, h * exp (h * log (2 * exp 1 * h) - ε * h ^ 2 / 5) ≤ θ / 10 := by
    filter_upwards [s196_ev_log (c := ε / 20) (by positivity),
      eventually_ge_atTop (20 * log (2 * exp 1) / ε), eventually_ge_atTop 1,
      s196_ev_pe 1 (a := ε / 10) (b := θ / 10) (by positivity) (by positivity)]
      with h hlog hbig h1 hpe
    rw [pow_one] at hpe
    have hh0 : 0 < h := by linarith
    have hsplit : log (2 * exp 1 * h) = log (2 * exp 1) + log h :=
      log_mul (by positivity) hh0.ne'
    have hA : log (2 * exp 1) ≤ ε / 20 * h := by
      rw [div_le_iff₀ hε] at hbig; nlinarith
    have hexp : h * log (2 * exp 1 * h) - ε * h ^ 2 / 5 ≤ -(ε / 10 * h) := by
      rw [hsplit]
      have : h * (log (2 * exp 1) + log h) ≤ h * (ε / 20 * h + ε / 20 * h) :=
        mul_le_mul_of_nonneg_left (by linarith) hh0.le
      nlinarith
    calc h * exp (h * log (2 * exp 1 * h) - ε * h ^ 2 / 5) ≤ h * exp (-(ε / 10 * h)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) hh0.le
      _ ≤ θ / 10 := hpe
  have hP8 : ∀ᶠ h : ℝ in atTop, 3 * ε * h * log h + h * log 2 + log h ≤ 0.019 * ε * h ^ 2 := by
    filter_upwards [s196_ev_log (c := 0.0095 * ε / (3 * ε + 1)) (by positivity),
      eventually_ge_atTop (log 2 / (0.0095 * ε)), eventually_ge_atTop 1] with h hlog hbig h1
    have hh0 : 0 < h := by linarith
    have hlog0 : 0 ≤ log h := log_nonneg h1
    have hB : h * log 2 ≤ 0.0095 * ε * h ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hbig; nlinarith
    have hC : (3 * ε * h + 1) * log h ≤ 0.0095 * ε * h ^ 2 := by
      have h3 : 0 < 3 * ε + 1 := by positivity
      have e1 : (3 * ε * h + 1) * log h ≤ (3 * ε * h + 1) * (0.0095 * ε / (3 * ε + 1) * h) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have e2 : (3 * ε * h + 1) * (0.0095 * ε / (3 * ε + 1) * h) ≤
          (3 * ε * h + h) * (0.0095 * ε / (3 * ε + 1) * h) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e3 : (3 * ε * h + h) * (0.0095 * ε / (3 * ε + 1) * h) = 0.0095 * ε * h ^ 2 := by
        field_simp
      linarith
    nlinarith
  have hP9 : ∀ᶠ h : ℝ in atTop, 2 * h ≤ exp (0.01 * ε * h * log 2) := by
    filter_upwards [s196_ev_pe 1 (a := 0.01 * ε * log 2) (b := 1 / 2) (by positivity)
      (by norm_num)] with h hpe
    rw [pow_one] at hpe
    have := mul_le_mul_of_nonneg_right hpe (exp_pos (0.01 * ε * log 2 * h)).le
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
    have e : 0.01 * ε * h * log 2 = 0.01 * ε * log 2 * h := by ring
    rw [e]; linarith
  have hP7 : ∀ᶠ h : ℝ in atTop, h * log 16 < 0.49 * ε * h ^ 2 := by
    filter_upwards [eventually_gt_atTop (log 16 / (0.49 * ε)), eventually_gt_atTop 0]
      with h hbig h0
    rw [div_lt_iff₀ (by positivity)] at hbig
    nlinarith
  have hP0 : ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ 4 / θ ≤ h ∧ 2 ≤ ε * h ^ 2 ∧ 1 ≤ 1.5 * ε * h := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 / θ),
      eventually_ge_atTop (2 / ε), eventually_ge_atTop (1 / (1.5 * ε))] with h h1 h2 h3 h4
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [div_le_iff₀ hε] at h3; nlinarith
    · rw [div_le_iff₀ (by positivity)] at h4; linarith
  filter_upwards [hP0, s196_ev_pe 2 hl2 (by positivity : (0 : ℝ) < 1 / 2 ^ 20),
    s196_ev_pe 3 hl2 (by positivity : 0 < θ / 200), s196_ev_pe 4 hl2 (by positivity : 0 < θ / 200),
    s196_ev_pe 2 (by positivity : 0 < 0.49 * ε) (by positivity : 0 < θ / 60),
    hP6, hP7, hP8, hP9] with h a0 a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩

/-! ## The core: from the inequalities in `h` -/

lemma s196_two_pow_eq (t : ℕ) : (2 : ℝ) ^ t = exp (log 2 * t) := by
  rw [← rpow_natCast, rpow_def_of_pos two_pos]

lemma s196_half_pow_eq (t : ℕ) : (1 / 2 : ℝ) ^ t = exp (-(log 2 * t)) := by
  rw [one_div, inv_pow, s196_two_pow_eq, exp_neg]

/-- The basic facts about `t` and `q = 2^{-t}`. -/
lemma s196_core_t {ε θ h : ℝ} (hε2 : ε ≤ 1 / 2) (hθ1 : θ ≤ 1) (H : s196HypH ε θ h) {N t : ℕ}
    (hN : (N : ℝ) = exp (log 2 * h)) (hω1 : ε * h ^ 2 / 2 < N * (1 / 2 : ℝ) ^ t)
    (hω2 : N * (1 / 2 : ℝ) ^ t ≤ ε * h ^ 2) :
    (1 / 2 : ℝ) ^ t ≤ 1 / 100 ∧ (t : ℝ) ≤ h ∧ 20 ≤ t ∧
      h * log 2 - 2 * log h ≤ t * log 2 ∧ t * (1 / 2 : ℝ) ^ t ≤ θ / 200 ∧
      (t : ℝ) ≤ N / 200 ∧ N * ((1 / 2 : ℝ) ^ t) ^ 2 ≤ θ / 400 := by
  obtain ⟨⟨h1, -, hεh, -⟩, P1, P2, P3, -⟩ := H
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact exp_pos _
  have hE : exp (-(log 2 * h)) = 1 / N := by rw [hN, exp_neg, one_div]
  rw [hE] at P1 P2 P3
  set q := (1 / 2 : ℝ) ^ t with hqdef
  have hq0 : 0 < q := by positivity
  have hqN : q * N ≤ h ^ 2 := by nlinarith
  have hq : q ≤ h ^ 2 * (1 / N) := by
    rw [mul_one_div, le_div_iff₀ hNpos]; exact hqN
  have hq20 : q ≤ 1 / 2 ^ 20 := hq.trans P1
  have hq1 : q ≤ 1 / 100 := hq20.trans (by norm_num)
  -- `t ≤ h`
  have hth : (t : ℝ) ≤ h := by
    have h1' : 1 < N * q := by linarith
    rw [hqdef, s196_half_pow_eq, hN, ← exp_add] at h1'
    have := Real.one_lt_exp_iff.1 h1'
    nlinarith
  -- `t ≥ 20`
  have ht20 : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : (1 / 2 : ℝ) ^ 19 ≤ q := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have : (1 / 2 : ℝ) ^ 19 ≤ 1 / 2 ^ 20 := this.trans hq20
    norm_num at this
  -- `t log 2 ≥ h log 2 - 2 log h`
  have hlog : h * log 2 - 2 * log h ≤ t * log 2 := by
    have hh0 : 0 < h := by linarith
    have e1 : log q = -(log 2 * t) := by rw [hqdef, s196_half_pow_eq, log_exp]
    have e2 : log (h ^ 2 * (1 / N)) = 2 * log h - log 2 * h := by
      rw [log_mul (by positivity) (by positivity), log_pow, one_div, log_inv, hN, log_exp]
      push_cast; ring
    have := log_le_log hq0 hq
    rw [e1, e2] at this
    linarith
  have hhN : h * (1 / N) ≤ 1 / 200 := by
    have : h * (1 / N) ≤ h ^ 3 * (1 / N) := by
      have : h ≤ h ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  refine ⟨hq1, hth, ht20, hlog, ?_, ?_, ?_⟩
  · calc (t : ℝ) * q ≤ h * (h ^ 2 * (1 / N)) :=
          mul_le_mul hth hq hq0.le (by linarith)
      _ = h ^ 3 * (1 / N) := by ring
      _ ≤ θ / 200 := P2
  · have : (t : ℝ) * (1 / N) ≤ 1 / 200 := (mul_le_mul_of_nonneg_right hth (by positivity)).trans hhN
    rw [mul_one_div, div_le_iff₀ hNpos] at this
    linarith
  · have hεh2 : ε * h ^ 2 ≤ h ^ 2 / 2 := by nlinarith
    calc (N : ℝ) * q ^ 2 = (N * q) * q := by ring
      _ ≤ (h ^ 2 / 2) * (h ^ 2 * (1 / N)) :=
          mul_le_mul (hω2.trans hεh2) hq hq0.le (by positivity)
      _ = h ^ 4 * (1 / N) / 2 := by ring
      _ ≤ θ / 400 := by linarith

/-- `W = β (N - t)` against `ω = N q`, and `α ≥ 0.99`. -/
lemma s196_core_W {N t : ℕ} (hq1 : (1 / 2 : ℝ) ^ t ≤ 1 / 100) (htN : (t : ℝ) ≤ N / 200) :
    0.98 * (N * (1 / 2 : ℝ) ^ t) ≤
        (1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t) * ((N - t : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t) * ((N - t : ℕ) : ℝ) ≤ N * (1 / 2 : ℝ) ^ t ∧
      0.99 ≤ s172α t ∧ s172α t ≤ 1 := by
  have htN' : t ≤ N := by
    have : (t : ℝ) ≤ N := by
      have : (0 : ℝ) ≤ N := by positivity
      linarith
    exact_mod_cast this
  have hc : ((N - t : ℕ) : ℝ) = N - t := by push_cast [Nat.cast_sub htN']; ring
  rw [hc]
  set q := (1 / 2 : ℝ) ^ t
  have hq0 : 0 < q := by positivity
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hα : s172α t = 1 - q * (1 - q) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (N : ℝ) - t ≥ 0.995 * N := by linarith
    have h2 : 1 - q ≥ 0.99 := by linarith
    have : q * (1 - q) * (N - t) ≥ q * 0.99 * (0.995 * N) := by
      have := mul_le_mul h2 h1 (by positivity) (by linarith)
      nlinarith
    nlinarith
  · have : q * (1 - q) * (N - t) ≤ q * 1 * N := by
      have h1 : (0 : ℝ) ≤ N - t := by linarith
      have h2 : 1 - q ≤ 1 := by linarith
      have := mul_le_mul h2 (by linarith : (N : ℝ) - t ≤ N) h1 (by norm_num)
      nlinarith
    linarith
  · rw [hα]; nlinarith
  · rw [hα]; nlinarith

/-- `C(tm, t) ≥ (M/2)^t` for `M ≥ 2`, `m ≥ M`. -/
lemma s196_choose_lower {t m : ℕ} {M : ℝ} (ht : 1 ≤ t) (hM : 2 ≤ M) (hm : M ≤ m) :
    (M / 2) ^ t ≤ ((t * m).choose t : ℝ) := by
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  have hpc := Nat.pow_le_choose (α := ℝ) t (t * m)
  have hfac : (t.factorial : ℝ) ≤ (t : ℝ) ^ t := by exact_mod_cast Nat.factorial_le_pow t
  have hf0 : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have hnum : (t : ℝ) * (M / 2) ≤ ((t * m + 1 - t : ℕ) : ℝ) := by
    have hcast : ((t * m + 1 - t : ℕ) : ℝ) = t * m + 1 - t := by
      have : t ≤ t * m + 1 := by nlinarith
      push_cast [Nat.cast_sub this]; ring
    rw [hcast]
    have : (t : ℝ) * (M / 2) ≤ t * (m - 1) := mul_le_mul_of_nonneg_left (by linarith) htp.le
    linarith
  have hC : (t : ℝ) ^ t * (M / 2) ^ t ≤ (t : ℝ) ^ t * ((t * m).choose t : ℝ) := by
    calc (t : ℝ) ^ t * (M / 2) ^ t = ((t : ℝ) * (M / 2)) ^ t := by rw [mul_pow]
      _ ≤ ((t * m + 1 - t : ℕ) : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hnum _
      _ = ((t * m + 1 - t : ℕ) : ℝ) ^ t / t.factorial * t.factorial := by field_simp
      _ ≤ ((t * m).choose t : ℝ) * (t : ℝ) ^ t :=
          mul_le_mul hpc hfac hf0.le (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hC (by positivity)

/-- The exponent of `μ(d₁)`. -/
lemma s196_key_real {ε h t l2 lh Wa : ℝ} (hε : 0 < ε) (hh : 0 < h) (hl2 : 0.6931471803 < l2)
    (hlh : 0 ≤ lh) (hlog : h * l2 - 2 * lh ≤ t * l2) (h15 : 1 ≤ 1.5 * ε * h)
    (hWa : Wa ≤ 1.02 * (ε * h ^ 2)) (P8 : 3 * ε * h * lh + h * l2 + lh ≤ 0.019 * ε * h ^ 2) :
    lh ≤ t * (1.5 * ε * h * l2 - l2) - Wa := by
  have e2 : (h * l2 - 2 * lh) * (1.5 * ε * h - 1) ≤ (t * l2) * (1.5 * ε * h - 1) :=
    mul_le_mul_of_nonneg_right hlog (by linarith)
  have hA : 0.6931471803 * (ε * h ^ 2) ≤ l2 * (ε * h ^ 2) :=
    mul_le_mul_of_nonneg_right hl2.le (by positivity)
  have e3 : t * (1.5 * ε * h * l2 - l2) = (t * l2) * (1.5 * ε * h - 1) := by ring
  have e4 : (h * l2 - 2 * lh) * (1.5 * ε * h - 1) =
      1.5 * (l2 * (ε * h ^ 2)) - h * l2 - 3 * ε * h * lh + 2 * lh := by ring
  rw [e3]
  have hεh : 0 ≤ ε * h ^ 2 := by positivity
  nlinarith [e2, hA, hWa, P8, hεh, hlh]

/-- **The choice of `d`** in Lemma S. -/
lemma s196_core_d {ε θ h : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hθ1 : θ ≤ 1) (H : s196HypH ε θ h)
    {N t : ℕ} (hN : (N : ℝ) = exp (log 2 * h)) (hω1 : ε * h ^ 2 / 2 < N * (1 / 2 : ℝ) ^ t)
    (hω2 : N * (1 / 2 : ℝ) ^ t ≤ ε * h ^ 2) :
    ∃ d, 4 * t < d ∧ (d : ℝ) ≤ exp (1.51 * ε * h * log 2) ∧ h ≤ s196μ N d t ∧
      s196μ N d t < 2 * h := by
  obtain ⟨hq1, hth, ht20, hlog, -, htN, -⟩ := s196_core_t hε2 hθ1 H hN hω1 hω2
  obtain ⟨hW1, hW2, hα1, hα2⟩ := s196_core_W hq1 htN
  obtain ⟨⟨h1, -, -, h15⟩, -, -, -, -, -, P7, P8, P9⟩ := H
  have hl2 : 0.6931471803 < log 2 := log_two_gt_d9
  have hh0 : 0 < h := by linarith
  set q := (1 / 2 : ℝ) ^ t with hqdef
  set α := s172α t with hαdef
  set W := q * (1 - q) * ((N - t : ℕ) : ℝ) with hWdef
  have hq0 : 0 < q := by positivity
  have hαp : 0 < α := by linarith
  -- `α^{N-t} ≤ e^{-W}` and `α^{N-t} ≥ e^{-W/α}`
  have hβ : α = 1 - q * (1 - q) := rfl
  have hup : α ^ (N - t) ≤ exp (-W) := by
    have : α ≤ exp (-(q * (1 - q))) := by rw [hβ]; linarith [add_one_le_exp (-(q * (1 - q)))]
    calc α ^ (N - t) ≤ exp (-(q * (1 - q))) ^ (N - t) := pow_le_pow_left₀ hαp.le this _
      _ = exp (-W) := by rw [← exp_natCast_mul]; congr 1; rw [hWdef]; ring
  have hlo : exp (-(W / α)) ≤ α ^ (N - t) := by
    have hl := one_sub_inv_le_log_of_pos hαp
    have : 1 - α⁻¹ = -(q * (1 - q)) / α := by
      rw [eq_div_iff hαp.ne', sub_mul, inv_mul_cancel₀ hαp.ne', hβ]; ring
    rw [this] at hl
    have : exp (-(q * (1 - q)) / α) ≤ α := by
      calc exp (-(q * (1 - q)) / α) ≤ exp (log α) := exp_le_exp.2 hl
        _ = α := exp_log hαp
    calc exp (-(W / α)) = exp (-(q * (1 - q)) / α) ^ (N - t) := by
          rw [← exp_natCast_mul]; congr 1; rw [hWdef]; ring
      _ ≤ α ^ (N - t) := pow_le_pow_left₀ (exp_pos _).le this _
  -- `μ(4t) < h`
  have hmu0 : s196μ N (4 * t) t < h := by
    have hC : ((4 * t).choose t : ℝ) ≤ 2 ^ (4 * t) := by exact_mod_cast Nat.choose_le_two_pow _ _
    have h16 : (2 : ℝ) ^ (4 * t) ≤ exp (h * log 16) := by
      rw [s196_two_pow_eq]
      refine exp_le_exp.2 ?_
      have : log (16 : ℝ) = 4 * log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
      rw [this]; push_cast; nlinarith
    calc s196μ N (4 * t) t = ((4 * t).choose t : ℝ) * α ^ (N - t) := rfl
      _ ≤ exp (h * log 16) * exp (-W) := mul_le_mul (hC.trans h16) hup (by positivity)
          (exp_pos _).le
      _ = exp (h * log 16 - W) := by rw [← exp_add]; ring_nf
      _ < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
      _ ≤ h := h1
  -- `d₁ = t ⌈M⌉`
  set M := exp (1.5 * ε * h * log 2) with hMdef
  have hM2 : 2 ≤ M := by
    have : log 2 ≤ 1.5 * ε * h * log 2 := by nlinarith
    calc (2 : ℝ) = exp (log 2) := (exp_log two_pos).symm
      _ ≤ M := exp_le_exp.2 this
  set m := ⌈M⌉₊ with hmdef
  have hm1 : M ≤ m := Nat.le_ceil M
  have hm2 : (m : ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm1' : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  have ht1 : 1 ≤ t := by omega
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hC' : (M / 2) ^ t ≤ ((t * m).choose t : ℝ) := s196_choose_lower ht1 hM2 hm1
  have hMt : (M / 2) ^ t = exp (t * (1.5 * ε * h * log 2 - log 2)) := by
    rw [hMdef, ← exp_log two_pos, ← exp_sub, ← exp_natCast_mul, exp_log two_pos]
  have hWα : W / α ≤ 1.02 * (ε * h ^ 2) := by
    rw [div_le_iff₀ hαp]
    have : W ≤ ε * h ^ 2 := hW2.trans hω2
    nlinarith
  have hkey : log h ≤ t * (1.5 * ε * h * log 2 - log 2) - W / α :=
    s196_key_real hε hh0 hl2 (log_nonneg h1) hlog h15 hWα P8
  have hmu1 : h ≤ s196μ N (t * m) t := by
    calc h = exp (log h) := (exp_log hh0).symm
      _ ≤ exp (t * (1.5 * ε * h * log 2 - log 2) - W / α) := exp_le_exp.2 hkey
      _ = (M / 2) ^ t * exp (-(W / α)) := by rw [hMt, ← exp_add]; ring_nf
      _ ≤ ((t * m).choose t : ℝ) * α ^ (N - t) :=
          mul_le_mul hC' hlo (exp_pos _).le (by positivity)
      _ = s196μ N (t * m) t := rfl
  obtain ⟨d, hd0, hd1, hdlo, hdhi⟩ := s196_choose_d (N := N) (t := t) (d₀ := 4 * t)
    (d₁ := t * m) (by omega) hmu0 hmu1
  refine ⟨d, hd0, ?_, hdlo, hdhi⟩
  have hd1' : (d : ℝ) ≤ t * m := by exact_mod_cast hd1
  calc (d : ℝ) ≤ t * m := hd1'
    _ ≤ h * (M + 1) := mul_le_mul hth hm2.le (by positivity) hh0.le
    _ ≤ 2 * h * M := by nlinarith
    _ ≤ exp (0.01 * ε * h * log 2) * M := mul_le_mul_of_nonneg_right P9 (by positivity)
    _ = exp (1.51 * ε * h * log 2) := by rw [hMdef, ← exp_add]; ring_nf

/-- The third part of the explicit bound. -/
lemma s196_part3 {ε θ h c W ω : ℝ} {t : ℕ} (hε : 0 < ε) (ht20 : 20 ≤ t) (hth : (t : ℝ) ≤ h)
    (hc : c ≤ 1 / 200) (hW1 : 0.98 * ω ≤ W) (hω1 : ε * h ^ 2 / 2 < ω)
    (P5 : h ^ 2 * exp (-(0.49 * ε * h)) ≤ θ / 60) :
    ((t - 1 : ℕ) : ℝ) * (2 * exp 1 * t * exp (-(W / t)) * exp (2 * c)) ≤ θ / 10 := by
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht20' : (20 : ℝ) ≤ t := by exact_mod_cast ht20
  have hcast : ((t - 1 : ℕ) : ℝ) = t - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ t)]; ring
  rw [hcast]
  have he : exp 1 < 2.7182818286 := exp_one_lt_d9
  have hec : exp (2 * c) ≤ 1.02 := by
    have := s172_exp_le_inv (x := 2 * c) (by linarith)
    have h2 : 1 / (1 - 2 * c) ≤ 1.02 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hWt : 0.49 * ε * h ≤ W / t := by
    rw [le_div_iff₀ htp]
    have : 0.49 * ε * h * t ≤ 0.49 * ε * h * h :=
      mul_le_mul_of_nonneg_left hth (by nlinarith)
    nlinarith
  have hex : exp (-(W / t)) ≤ exp (-(0.49 * ε * h)) := exp_le_exp.2 (by linarith)
  have htt : ((t : ℝ) - 1) * t ≤ h ^ 2 := by nlinarith
  have h6 : 2 * exp 1 * exp (2 * c) ≤ 6 := by
    have := mul_le_mul he.le hec (exp_pos _).le (by norm_num)
    nlinarith [exp_pos 1, exp_pos (2 * c)]
  have hA : 0 ≤ ((t : ℝ) - 1) * t := by nlinarith
  calc ((t : ℝ) - 1) * (2 * exp 1 * t * exp (-(W / t)) * exp (2 * c))
      = (2 * exp 1 * exp (2 * c)) * (((t : ℝ) - 1) * t) * exp (-(W / t)) := by ring
    _ ≤ 6 * h ^ 2 * exp (-(0.49 * ε * h)) :=
        mul_le_mul (mul_le_mul h6 htt hA (by norm_num)) hex (exp_pos _).le (by positivity)
    _ ≤ θ / 10 := by linarith

/-- The fourth part of the explicit bound. -/
lemma s196_part4 {ε θ h c2 W ω : ℝ} {t : ℕ} (h1 : 1 ≤ h) (ht20 : 20 ≤ t)
    (hth : (t : ℝ) ≤ h) (hc2 : c2 ≤ 0.52 * ω) (hW1 : 0.98 * ω ≤ W) (hW2 : W ≤ ω)
    (hω1 : ε * h ^ 2 / 2 < ω)
    (P6 : h * exp (h * log (2 * exp 1 * h) - ε * h ^ 2 / 5) ≤ θ / 10) :
    ((t - 1 : ℕ) : ℝ) * ((2 * exp 1 * t) ^ (t - 1) * exp (-(W * (t - 1 : ℕ) / t) + c2)) ≤
      θ / 10 := by
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht20' : (20 : ℝ) ≤ t := by exact_mod_cast ht20
  have hcast : ((t - 1 : ℕ) : ℝ) = t - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ t)]; ring
  rw [hcast]
  have he1 : 1 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h2eh : 1 ≤ 2 * exp 1 * h := by nlinarith
  have hlg : 0 ≤ log (2 * exp 1 * h) := log_nonneg h2eh
  have hpow : (2 * exp 1 * t) ^ (t - 1) ≤ exp (h * log (2 * exp 1 * h)) := by
    calc (2 * exp 1 * t) ^ (t - 1) ≤ (2 * exp 1 * h) ^ (t - 1) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [exp_pos 1]) _
      _ = exp ((t - 1 : ℕ) * log (2 * exp 1 * h)) := by
          rw [← log_pow, exp_log (by positivity)]
      _ ≤ exp (h * log (2 * exp 1 * h)) := by
          refine exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hlg)
          rw [hcast]; linarith
  have hexp : -(W * ((t : ℝ) - 1) / t) + c2 ≤ -(ε * h ^ 2 / 5) := by
    have e : W * ((t : ℝ) - 1) / t = W - W / t := by field_simp
    have hWt : W / t ≤ ω / 20 := by
      rw [div_le_iff₀ htp]
      have : 0 ≤ ω := by nlinarith [sq_nonneg h]
      nlinarith
    rw [e]
    nlinarith
  calc ((t : ℝ) - 1) * ((2 * exp 1 * t) ^ (t - 1) * exp (-(W * ((t : ℝ) - 1) / t) + c2))
      ≤ h * (exp (h * log (2 * exp 1 * h)) * exp (-(ε * h ^ 2 / 5))) := by
        refine mul_le_mul (by linarith) (mul_le_mul hpow (exp_le_exp.2 hexp) (exp_pos _).le
          (exp_pos _).le) (by positivity) (by linarith)
    _ = h * exp (h * log (2 * exp 1 * h) - ε * h ^ 2 / 5) := by
        rw [← exp_add]; ring_nf
    _ ≤ θ / 10 := P6

/-- `1/α^{2t} ≤ 1 + θ/50`. -/
lemma s196_partB {q α θ : ℝ} {t : ℕ} (hq1 : q ≤ 1 / 100) (hb1 : 1 - q ≤ α)
    (htq : t * q ≤ θ / 200) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : 1 / α ^ (2 * t) ≤ 1 + θ / 50 := by
  have hb2 : 1 + (2 * t : ℕ) * (-q) ≤ (1 - q) ^ (2 * t) := by
    have := one_add_mul_le_pow (a := -q) (by linarith) (2 * t)
    rwa [← sub_eq_add_neg] at this
  have hb3 : (1 - q) ^ (2 * t) ≤ α ^ (2 * t) := pow_le_pow_left₀ (by linarith) hb1 _
  have hb4 : 1 - θ / 100 ≤ α ^ (2 * t) := by push_cast at hb2; linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `e^c ≤ 1 + θ/100` for `0 ≤ c ≤ θ/392`. -/
lemma s196_partC {c θ : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ θ / 392) (hθ1 : θ ≤ 1) :
    exp c ≤ 1 + θ / 100 := by
  have := s172_exp_le_inv (x := c) (by linarith)
  have h2 : 1 / (1 - c) ≤ 1 + θ / 100 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The final sum. -/
lemma s196_partSum {A B C n X Y θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : A ≤ θ / 4)
    (hB0 : 0 ≤ B) (hB : B ≤ 1 + θ / 50) (hC : C ≤ 1 + θ / 100) (hX : n * X ≤ θ / 10)
    (hY : n * Y ≤ θ / 10) : A + B * (C + n * (X + Y)) ≤ 1 + θ := by
  have hsum : C + n * (X + Y) ≤ 1 + θ / 100 + θ / 5 := by rw [mul_add]; linarith
  have h1 : B * (C + n * (X + Y)) ≤ (1 + θ / 50) * (1 + θ / 100 + θ / 5) := by
    rcases le_total 0 (C + n * (X + Y)) with h | h
    · exact mul_le_mul hB hsum h (by positivity)
    · have : B * (C + n * (X + Y)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB0 h
      have : 0 ≤ (1 + θ / 50) * (1 + θ / 100 + θ / 5) := by positivity
      linarith
  nlinarith

/-- **The ratio** in Lemma S, from the inequalities in `h`. -/
lemma s196_core_R {ε θ h : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (H : s196HypH ε θ h) {N t d : ℕ} (hN : (N : ℝ) = exp (log 2 * h))
    (hω1 : ε * h ^ 2 / 2 < N * (1 / 2 : ℝ) ^ t) (hω2 : N * (1 / 2 : ℝ) ^ t ≤ ε * h ^ 2)
    (hd : 4 * t < d) (hμ : h ≤ s196μ N d t) : s196R N d t ≤ 1 + θ := by
  obtain ⟨hq1, hth, ht20, -, htq, htN, hNq2⟩ := s196_core_t hε2 hθ1 H hN hω1 hω2
  obtain ⟨hW1, hW2, hα1, hα2⟩ := s196_core_W hq1 htN
  obtain ⟨⟨h1, hθh, -, -⟩, -, -, -, P5, P6, -⟩ := H
  have h2t : 2 * t ≤ N := by
    have : (2 * t : ℝ) ≤ N := by
      have : (20 : ℝ) ≤ t := by exact_mod_cast ht20
      linarith
    exact_mod_cast this
  have hR := s196_R_explicit (L := h) (by omega : 2 ≤ t) h2t (by omega : 2 * t ≤ d) h1 hμ
  have hq2 : (1 / 2 : ℝ) ^ (2 * t) = ((1 / 2 : ℝ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
  have hq2t : (1 / 2 : ℝ) ^ t * 2 ^ (t - 1) = 1 / 2 := by
    have e : (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
    have e2 : (2 : ℝ) ^ t = 2 ^ (t - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [e2] at e
    linarith
  have hb1 : 1 - (1 / 2 : ℝ) ^ t ≤ s172α t := by
    unfold s172α; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t]
  rw [hq2] at hR
  generalize (1 / 2 : ℝ) ^ t = q at *
  generalize s172α t = α at *
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) ≤ N := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  have hαp : 0 < α := by linarith
  have hα2 : 0.98 ≤ α ^ 2 := by nlinarith
  have hc : (N : ℝ) * q ^ 2 / α ^ 2 ≤ θ / 392 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc0 : 0 ≤ (N : ℝ) * q ^ 2 / α ^ 2 := by positivity
  have hc2 : (N : ℝ) * q ^ 2 / α ^ 2 * 2 ^ (t - 1) ≤ 0.52 * (N * q) := by
    have e : (N : ℝ) * q ^ 2 / α ^ 2 * 2 ^ (t - 1) = N * q * (q * 2 ^ (t - 1)) / α ^ 2 := by ring
    rw [e, hq2t, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ N * q := by positivity
    nlinarith
  generalize (N : ℝ) * q ^ 2 / α ^ 2 = c at *
  generalize q * (1 - q) * ((N - t : ℕ) : ℝ) = W at *
  have p3 := s196_part3 (θ := θ) (c := c) (W := W) hε ht20 hth (by linarith) hW1 hω1 P5
  have p4 := s196_part4 (θ := θ) (W := W) h1 ht20 hth hc2 hW1 hW2 hω1 P6
  have hB := s196_partB hq1 hb1 htq hθ hθ1
  have hC := s196_partC hc0 hc hθ1
  have hA : 1 / h ≤ θ / 4 := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hθ] at hθh
    linarith
  exact hR.trans (s196_partSum hθ hθ1 hA (by positivity) hB hC p3 p4)

/-- **Lemma S** (`s196LemmaS` of `S196Plan.lean`). -/
theorem s196_lemmaS : s196LemmaS := by
  intro ε hε hε2 θ hθ
  set θ' := min θ 1
  have hθ' : 0 < θ' := lt_min hθ one_pos
  have hev := s196_ev_hyp hε hθ'
  have htend : Tendsto (fun N : ℕ => logb 2 (N : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (htend.eventually hev)
  refine ⟨max N₀ 1, fun N hN t hω1 hω2 => ?_⟩
  have hH := hN₀ N (le_of_max_le_left hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set h := logb 2 (N : ℝ) with hhdef
  have hlogN : log 2 * h = log N := by
    rw [hhdef, logb]; field_simp
  have hNe : (N : ℝ) = exp (log 2 * h) := by rw [hlogN, exp_log hNpos]
  obtain ⟨d, hd0, hd1, hdlo, hdhi⟩ :=
    s196_core_d hε hε2 (min_le_right θ 1) hH hNe hω1 hω2
  refine ⟨d, hd0, ?_, hdlo, hdhi.le, ?_⟩
  · rw [rpow_def_of_pos hNpos, ← hlogN]
    refine hd1.trans (le_of_eq ?_)
    congr 1; ring
  · have := s196_core_R hε hε2 hθ' (min_le_right θ 1) hH hNe hω1 hω2 hd0 hdlo
    have : θ' ≤ θ := min_le_left θ 1
    linarith

end Modal
