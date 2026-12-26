import Maths.Statements.S196AsmEta
import Maths.Statements.S196AsmT

/-!
# S196, stage 6e: real-number estimates for the parameters (monograph Theorem 10.25,
`thm:axiom-share-upper`, (P1), the end of Claim 2, "The sum" and the conclusion of (a))

Helpers for `s196_at_k` (`S196AsmAtK.lean`), each at a fixed size with explicit hypotheses:

* `s196_upow`, `s196_one_sub`: `k^{(δ/20)c} = (k^{δ/20})^c`, `k^{1-a} = k/k^a`;
* `s196_window`: if `N = 2^h`, `ε h² ≥ 2` and `ε h²/2 < N 2^{-t}`, then `2^t ≤ N`, `t ≤ h`,
  `t ≤ N`;
* `s196_rho` (Claim 2's `ϱ`): if `A 2^{-t} ≤ u^{-4}`, `A ≤ 3k/u⁵`, `k ≤ u^{4(r-1)}`,
  `384 · 2^{r²} ≤ u`, `1 ≤ r ≤ t`, then `A 2^{-t} + A^r 2^{-(r-1)(t-r)} ≤ 1/64` (the second
  term is `A (A 2^{-t})^{r-1} 2^{(r-1)r} ≤ 3 · 2^{r²}/u⁵`);
* `s196_half_pow_le`: `2^{-c} ≤ N^{-6}` for `c ≥ 6h`, `N = 2^h`;
* `s196_bases`: for `N ≥ 4`, `2^t ≤ N`, `t ≤ N`, `k ≤ 2N`, `0 ≤ m ≤ N`, `g/2 ≥ 1` and
  `2^{-g/2} ≤ N^{-6}`, the three bases `2^t 2^{-g}`, `k 2^t t 2^{-(g/2-1)}`, `m t² 2^t 2^{-g/2}`
  of `c₃, c₄, c₅` are at most `N^{-2}`;
* `s196_final_exp`: if `b ≤ 48 m₀ + 5`, `k/u^{14} ≤ b`, `u^{20} ≤ k` and `10⁴ ≤ u`, then
  `130 · 2^{-m₀} ≤ exp(-k/u^{20})`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

/-- `k^{(δ/20) c} = u^c`. -/
lemma s196_upow {kr δ : ℝ} (hk : 0 < kr) (c : ℕ) :
    kr ^ (δ / 20 * c) = (kr ^ (δ / 20)) ^ c := by
  rw [rpow_mul hk.le, rpow_natCast]

/-- `k^{1-a} = k / k^a`. -/
lemma s196_one_sub {kr a : ℝ} (hk : 0 < kr) : kr ^ (1 - a) = kr / kr ^ a := by
  rw [rpow_sub hk, rpow_one]

/-- Consequences of the window for `t`. -/
lemma s196_window {N t : ℕ} {h ε : ℝ} (hN : (N : ℝ) = 2 ^ h) (h2 : 2 ≤ ε * h ^ 2)
    (hwl : ε * h ^ 2 / 2 < N * (1 / 2 : ℝ) ^ t) :
    (2 : ℝ) ^ t ≤ N ∧ (t : ℝ) ≤ h ∧ (t : ℝ) ≤ N := by
  have hp : (0 : ℝ) < 2 ^ t := by positivity
  have hx : (1 / 2 : ℝ) ^ t = 1 / 2 ^ t := by rw [one_div_pow]
  rw [hx, mul_one_div, lt_div_iff₀ hp] at hwl
  have h1 : (2 : ℝ) ^ t ≤ N := by nlinarith
  refine ⟨h1, ?_, ?_⟩
  · have : (2 : ℝ) ^ (t : ℝ) ≤ 2 ^ h := by rw [rpow_natCast, ← hN]; exact h1
    exact (rpow_le_rpow_left_iff (by norm_num)).1 this
  · have : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith

/-- The bound for `ϱ`. -/
lemma s196_rho {A x kr u : ℝ} {r t : ℕ} (hA0 : 0 ≤ A) (hx0 : 0 ≤ x) (hx : x = (1 / 2 : ℝ) ^ t)
    (hr1 : 1 ≤ r) (hrt : r ≤ t) (hAx : A * x ≤ 1 / u ^ 4) (hA : A ≤ 3 * kr / u ^ 5)
    (hku : kr ≤ u ^ (4 * (r - 1))) (hk : 0 < kr) (hu : 384 * (2 : ℝ) ^ (r * r) ≤ u) :
    A * x + A ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) ≤ 1 / 64 := by
  have h2r : (1 : ℝ) ≤ 2 ^ (r * r) := one_le_pow₀ (by norm_num)
  have hu1 : 384 ≤ u := by nlinarith
  have hu0 : 0 < u := by linarith
  have hu4 : (128 : ℝ) ≤ u ^ 4 := by
    calc (128 : ℝ) ≤ 384 ^ 4 := by norm_num
      _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu1 4
  have hfirst : A * x ≤ 1 / 128 := hAx.trans (one_div_le_one_div_of_le (by norm_num) hu4)
  have hsplit : (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) = x ^ (r - 1) * 2 ^ ((r - 1) * r) := by
    have hn : (r - 1) * t = (r - 1) * (t - r) + (r - 1) * r := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hrt]
    have : x ^ (r - 1) = (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) * (1 / 2) ^ ((r - 1) * r) := by
      rw [hx, ← pow_mul, ← pow_add, mul_comm t, hn]
    rw [this, mul_assoc, ← mul_pow]; norm_num
  have hAr : A ^ r = A * A ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr1]
  have hpow : (A * x) ^ (r - 1) ≤ 1 / kr := by
    calc (A * x) ^ (r - 1) ≤ (1 / u ^ 4) ^ (r - 1) := pow_le_pow_left₀ (by positivity) hAx _
      _ = 1 / u ^ (4 * (r - 1)) := by rw [one_div_pow, pow_mul]
      _ ≤ 1 / kr := one_div_le_one_div_of_le hk hku
  have h2 : (2 : ℝ) ^ ((r - 1) * r) ≤ 2 ^ (r * r) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hsecond : A ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) ≤ 1 / 128 := by
    rw [hsplit, hAr]
    have e1 : A * A ^ (r - 1) * (x ^ (r - 1) * 2 ^ ((r - 1) * r)) =
        A * (A * x) ^ (r - 1) * 2 ^ ((r - 1) * r) := by rw [mul_pow]; ring
    rw [e1]
    calc A * (A * x) ^ (r - 1) * 2 ^ ((r - 1) * r) ≤ (3 * kr / u ^ 5) * (1 / kr) * 2 ^ (r * r) :=
          mul_le_mul (mul_le_mul hA hpow (by positivity) (by positivity)) h2 (by positivity)
            (by positivity)
      _ = 3 * 2 ^ (r * r) / u ^ 5 := by field_simp
      _ ≤ 1 / 128 := by
          rw [div_le_iff₀ (by positivity)]
          have hu5 : u ≤ u ^ 5 := by
            calc u = u ^ 1 := (pow_one u).symm
              _ ≤ u ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith
  linarith

/-- `2^{-c} ≤ N^{-6}` when `c ≥ 6h` and `N = 2^h`. -/
lemma s196_half_pow_le {N : ℝ} {h : ℝ} {c : ℕ} (hN : N = 2 ^ h) (hc : 6 * h ≤ c) :
    (1 / 2 : ℝ) ^ c ≤ 1 / N ^ 6 := by
  rw [s196_half_pow_rpow, hN, ← rpow_natCast (2 ^ h), ← rpow_mul (by norm_num), one_div,
    ← rpow_neg (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)

/-- The bases of `c₃, c₄, c₅` are at most `N^{-2}`. -/
lemma s196_bases {N kr m : ℝ} {t g : ℕ} (hN4 : 4 ≤ N) (h2t : (2 : ℝ) ^ t ≤ N) (ht : (t : ℝ) ≤ N)
    (hk : kr ≤ 2 * N) (hm0 : 0 ≤ m) (hm : m ≤ N) (hk0 : 0 ≤ kr) (hg1 : 1 ≤ g / 2)
    (hc : (1 / 2 : ℝ) ^ (g / 2) ≤ 1 / N ^ 6) :
    (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ g ≤ 1 / N ^ 2 ∧
      kr * 2 ^ t * t * (1 / 2 : ℝ) ^ (g / 2 - 1) ≤ 1 / N ^ 2 ∧
      m * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2) ≤ 1 / N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (g / 2) := by positivity
  have hgg : (1 / 2 : ℝ) ^ g ≤ (1 / 2 : ℝ) ^ (g / 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self _ _)
  have hg2 : (1 / 2 : ℝ) ^ (g / 2 - 1) = 2 * (1 / 2 : ℝ) ^ (g / 2) := by
    rw [show g / 2 = g / 2 - 1 + 1 by omega, pow_succ]
    rw [show g / 2 - 1 + 1 - 1 = g / 2 - 1 by omega]
    ring
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hN6 : (0 : ℝ) < N ^ 6 := by positivity
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ N ^ 4 → a * (1 / N ^ 6) ≤ 1 / N ^ 2 := by
    intro a ha0 ha
    rw [mul_one_div, div_le_div_iff₀ hN6 (by positivity)]
    nlinarith [pow_pos hN0 2]
  refine ⟨?_, ?_, ?_⟩
  · have := key (2 ^ t) (by positivity)
      (h2t.trans (le_self_pow₀ (by linarith : (1 : ℝ) ≤ N) (by norm_num : 4 ≠ 0)))
    calc (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ g ≤ 2 ^ t * (1 / N ^ 6) :=
          mul_le_mul_of_nonneg_left (hgg.trans hc) (by positivity)
      _ ≤ _ := this
  · rw [hg2]
    have hb : kr * 2 ^ t * t * 2 ≤ N ^ 4 := by
      have a1 : kr * 2 ^ t * t ≤ (2 * N) * N * N :=
        mul_le_mul (mul_le_mul hk h2t (by positivity) (by positivity)) ht ht0 (by positivity)
      have a2 : (2 * N) * N * N * 2 ≤ N ^ 4 := by nlinarith [pow_pos hN0 2, pow_pos hN0 3]
      nlinarith
    calc kr * 2 ^ t * t * (2 * (1 / 2 : ℝ) ^ (g / 2)) = (kr * 2 ^ t * t * 2) *
          (1 / 2 : ℝ) ^ (g / 2) := by ring
      _ ≤ (kr * 2 ^ t * t * 2) * (1 / N ^ 6) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ _ := key _ (by positivity) hb
  · have hb : m * t * t * 2 ^ t ≤ N ^ 4 := by
      have : m * t * t * 2 ^ t ≤ N * N * N * N :=
        mul_le_mul (mul_le_mul (mul_le_mul hm ht ht0 hN0.le) ht ht0 (by positivity)) h2t
          (by positivity) (by positivity)
      nlinarith
    calc m * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2) ≤ (m * t * t * 2 ^ t) * (1 / N ^ 6) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ _ := key _ (by positivity) hb

/-- The conclusion: `130 · 2^{-m₀} ≤ exp(-k/u^{20})` when `b ≤ 48 m₀ + 5`, `k/u^{14} ≤ b`,
`u^{20} ≤ k` and `10⁴ ≤ u`. -/
lemma s196_final_exp {kr u : ℝ} {b m₀ : ℕ} (hb : b ≤ 48 * m₀ + 5) (hbk : kr / u ^ 14 ≤ b)
    (hku : u ^ 20 ≤ kr) (hu : 10 ^ 4 ≤ u) :
    130 * (1 / 2 : ℝ) ^ m₀ ≤ exp (-(kr / u ^ 20)) := by
  have hu0 : 0 < u := by linarith
  set X := kr / u ^ 14 with hX
  have hu6 : (10 : ℝ) ^ 24 ≤ u ^ 6 := by
    calc (10 : ℝ) ^ 24 = (10 ^ 4) ^ 6 := by norm_num
      _ ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
  have hXu : u ^ 6 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity), ← pow_add]; exact hku
  have hk20 : kr / u ^ 20 = X / u ^ 6 := by
    rw [hX, div_div, ← pow_add]
  have hXk : X / u ^ 6 ≤ X / 140 := div_le_div_of_nonneg_left (by linarith) (by norm_num)
    (by linarith)
  have hm₀ : X - 5 ≤ 48 * m₀ := by
    have : (b : ℝ) ≤ 48 * m₀ + 5 := by exact_mod_cast hb
    linarith
  have hl2 : 0.69 < log 2 := by linarith [log_two_gt_d9]
  have h130 : log 130 < 5 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have : exp 5 = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
    rw [this]
    calc (130 : ℝ) < 2.7 ^ 5 := by norm_num
      _ ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
  have hhalf : (1 / 2 : ℝ) ^ m₀ = exp (-(m₀ * log 2)) := by
    rw [exp_neg, ← log_pow, exp_log (by positivity), one_div_pow, one_div]
  rw [hhalf, show (130 : ℝ) = exp (log 130) by rw [exp_log (by norm_num)], ← exp_add, hk20]
  apply exp_le_exp.2
  have hm0 : (0 : ℝ) ≤ m₀ := by positivity
  have : (X - 5) / 48 * 0.69 ≤ m₀ * log 2 := by
    have h1 : (X - 5) / 48 ≤ m₀ := by linarith
    by_cases hX5 : X - 5 ≤ 0
    · nlinarith
    · push Not at hX5
      calc (X - 5) / 48 * 0.69 ≤ m₀ * 0.69 := by nlinarith
        _ ≤ m₀ * log 2 := mul_le_mul_of_nonneg_left hl2.le hm0
  nlinarith

end Modal
