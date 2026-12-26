import Maths.Statements.S195Prob

/-!
# S195(b), the parameters (monograph Theorem 10.33(b))

The book's parameters, with `ℓ = ⌈log₂ k⌉` (`s195L`, `Nat.clog 2 k`) for `⌈log k⌉`:
`K₀ = ℓ + 14` (`s195K0`), `h = ⌈log₂ K₀⌉` (`s195H`), `s = K₀ + h` (`s195S`); exactly the
book's. The threshold for the number of points of each `C_j` is `m₀ = 2ℓ + 3` (the book:
`|C_j| ≥ μ/2 ≥ 3 log k`).

* `s195_poly`: `610016 (2ℓ+26)(3ℓ+5) + 10000 (3ℓ+45) ≤ 10000 · 2^{ℓ-1}` for `ℓ ≥ 19` (by
  induction); `610016 = 88 · 6932`, and `0.6932 > ln 2`.
* `s195_params`: for `k ≥ 2^18`: `18 ≤ ℓ`, `k ≤ 2^ℓ`, `1 ≤ h`, `K₀ ≤ 2^h ≤ 2ℓ + 26`,
  `h ≤ 2ℓ + 25`, and `610016 (2ℓ+26)(3ℓ+5) + 10000 (3ℓ+45) ≤ 10000 k` (for `ℓ = 18`, that is
  `k = 2^18`, directly).
* `s195_delta`: the error of `s195_count` is at most `1/2`:
  `s 2^{m₀} e^{-n₀/(88·2^h)} ≤ 1/4` (as `n₀/(88 · 2^h) ≥ 0.6932 (3ℓ+5) ≥ (3ℓ+5) ln 2` and
  `s ≤ 2^ℓ`), `s k 2^{-m₀} ≤ 1/8`, `1/31`, `k 2^{-(k-h-6)} ≤ 1/16`.
* `s195_C1`, `s195_C2`: the hypotheses of the union bound over the witnesses.
* `s195_exponent`: `2^{k² - 7.82k} ≤ (1/2) 2^{k²} 2^{-(6k+6s)} (41/128)^{n₀}` when `n₀ ≤ k`
  and `100 (6s + 1) ≤ 15k`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real

/-- `ℓ = ⌈log₂ k⌉`. -/
def s195L (k : ℕ) : ℕ := Nat.clog 2 k

/-- `K₀ = ℓ + 14`. -/
def s195K0 (k : ℕ) : ℕ := s195L k + 14

/-- `h = ⌈log₂ K₀⌉`. -/
def s195H (k : ℕ) : ℕ := Nat.clog 2 (s195K0 k)

/-- `s = K₀ + h`. -/
def s195S (k : ℕ) : ℕ := s195K0 k + s195H k

lemma s195_poly {l : ℕ} (hl : 19 ≤ l) :
    610016 * (2 * l + 26) * (3 * l + 5) + 10000 * (3 * l + 45) ≤ 10000 * 2 ^ (l - 1) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [show l + 1 - 1 = (l - 1) + 1 by omega, pow_succ]
    nlinarith

/-- **The parameters.** -/
lemma s195_params {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    18 ≤ s195L k ∧ k ≤ 2 ^ s195L k ∧ 1 ≤ s195H k ∧ s195K0 k ≤ 2 ^ s195H k ∧
    2 ^ s195H k ≤ 2 * s195L k + 26 ∧ s195H k ≤ 2 * s195L k + 25 ∧
    610016 * (2 * s195L k + 26) * (3 * s195L k + 5) + 10000 * (3 * s195L k + 45) ≤
      10000 * k := by
  set l := s195L k with hl
  have hl18 : 18 ≤ l := by
    have := Nat.clog_mono_right 2 hk
    rwa [Nat.clog_pow 2 18 (by norm_num)] at this
  have hlow : 2 ^ (l - 1) < k := by
    have := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k)
    rw [Nat.pred_eq_sub_one] at this
    exact this
  have hup : k ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) k
  set K0 := s195K0 k with hK0
  have hK0l : K0 = l + 14 := rfl
  set c := s195H k with hc
  have hcdef : c = Nat.clog 2 K0 := rfl
  have hc1 : K0 ≤ 2 ^ c := by rw [hcdef]; exact Nat.le_pow_clog (by norm_num) _
  have hc2 : 2 ^ (c - 1) < K0 := by
    have := Nat.pow_pred_clog_lt_self 2 (show 1 < K0 by omega)
    rw [Nat.pred_eq_sub_one] at this
    rw [hcdef]; exact this
  have hcpos : 1 ≤ c := by
    by_contra h0
    push Not at h0
    have : c = 0 := by omega
    rw [this] at hc1; omega
  have h2c : 2 ^ c ≤ 2 * l + 26 := by
    rw [show c = (c - 1) + 1 by omega, pow_succ]; omega
  have hclt : c < 2 ^ c := Nat.lt_two_pow_self
  refine ⟨hl18, hup, hcpos, hc1, h2c, by omega, ?_⟩
  rcases Nat.lt_or_ge l 19 with h19 | h19
  · have h18 : l = 18 := by omega
    have hk' : 262144 ≤ k := by norm_num at hk; exact hk
    rw [h18]
    norm_num
    omega
  · have h1 := s195_poly h19
    have h2 : 10000 * 2 ^ (l - 1) ≤ 10000 * k := Nat.mul_le_mul_left _ hlow.le
    exact h1.trans h2

/-- Linear consequences: `k ≥ 4000 ℓ + 45`, so `s + 6 ≤ k` and `100 (6s + 1) ≤ 15 k`. -/
lemma s195_lin {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    4000 * s195L k + 45 ≤ k ∧ s195S k ≤ 3 * s195L k + 39 ∧ s195H k ≤ 2 * s195L k + 25 := by
  obtain ⟨hl18, hup, hh1, hK, h2h, hhl, hA⟩ := s195_params hk
  have hS : s195S k = s195L k + 14 + s195H k := rfl
  refine ⟨?_, by omega, hhl⟩
  have : 610016 * 26 * 5 * 1 + 610016 * 78 * s195L k ≤
      610016 * (2 * s195L k + 26) * (3 * s195L k + 5) := by nlinarith
  omega

/-- **The error is at most `1/2`.** -/
lemma s195_delta {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    (s195S k * 2 ^ (2 * s195L k + 3) *
        exp (-((k - (s195S k + 6) : ℕ) : ℝ) / (88 * 2 ^ s195H k)) +
      (s195S k * k : ℝ) * (1 / 2 : ℝ) ^ (2 * s195L k + 3) + 1 / 31 +
      (k : ℝ) * (1 / 2 : ℝ) ^ (k - (s195H k + 6))) ≤ 1 / 2 := by
  obtain ⟨hl18, hup, hh1, hK, h2h, hhl, hA⟩ := s195_params hk
  set l := s195L k
  set h := s195H k
  have hS : s195S k = l + 14 + h := rfl
  set s := s195S k
  -- `s ≤ 2^ℓ` and `k ≥ 3ℓ + 45`
  have hk45 : 3 * l + 45 ≤ k := by nlinarith
  have hsl : s ≤ 2 ^ l := by
    have : 3 * l + 39 ≤ k := by omega
    omega
  have hs1 : (s : ℝ) ≤ 2 ^ l := by exact_mod_cast hsl
  have hk1 : (k : ℝ) ≤ 2 ^ l := by exact_mod_cast hup
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  -- the tail term
  have hT1 : (s : ℝ) * 2 ^ (2 * l + 3) *
      exp (-((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h)) ≤ 1 / 4 := by
    have hn : ((k - (s + 6) : ℕ) : ℝ) = (k : ℝ) - (s + 6) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hAr : (610016 : ℝ) * (2 * l + 26) * (3 * l + 5) + 10000 * (3 * l + 45) ≤
        10000 * k := by exact_mod_cast hA
    have h2hr : (2 : ℝ) ^ h ≤ 2 * l + 26 := by exact_mod_cast h2h
    have hsr : (s : ℝ) ≤ 3 * l + 39 := by
      have : s ≤ 3 * l + 39 := by omega
      exact_mod_cast this
    have hx : (3 * l + 5 : ℝ) * log 2 ≤ ((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h) := by
      rw [hn, le_div_iff₀ (by positivity)]
      have hlog := Real.log_two_lt_d9
      have hlog0 : 0 < log 2 := log_pos (by norm_num)
      have h2hp : (0 : ℝ) < 2 ^ h := by positivity
      have hlr : (18 : ℝ) ≤ l := by exact_mod_cast hl18
      -- `(3ℓ+5) ln 2 · 88 · 2^h ≤ (3ℓ+5) · 0.6932 · 88 (2ℓ+26) ≤ k - s - 6`
      have e1 : (3 * l + 5 : ℝ) * log 2 * (88 * 2 ^ h) ≤
          (3 * l + 5) * 0.6932 * (88 * (2 * l + 26)) := by
        have : (3 * l + 5 : ℝ) * log 2 ≤ (3 * l + 5) * 0.6932 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (3 * l + 5 : ℝ) * log 2 * (88 * 2 ^ h)
            ≤ (3 * l + 5) * 0.6932 * (88 * 2 ^ h) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hexp : exp (-((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h)) ≤ (1 / 2 : ℝ) ^ (3 * l + 5) := by
      rw [neg_div]
      calc exp (-(((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h))) ≤ exp (-((3 * l + 5 : ℝ) * log 2)) :=
            exp_le_exp.2 (neg_le_neg hx)
        _ = (1 / 2 : ℝ) ^ (3 * l + 5) := by
          rw [show -((3 * l + 5 : ℝ) * log 2) = log ((1 / 2 : ℝ) ^ (3 * l + 5)) by
            rw [log_pow, one_div, log_inv]; push_cast; ring, exp_log (by positivity)]
    calc (s : ℝ) * 2 ^ (2 * l + 3) * exp (-((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h))
        ≤ (s : ℝ) * 2 ^ (2 * l + 3) * (1 / 2 : ℝ) ^ (3 * l + 5) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (s : ℝ) * (1 / 2 : ℝ) ^ l * (1 / 4) := by
          have : (2 : ℝ) ^ (2 * l + 3) * (1 / 2 : ℝ) ^ (3 * l + 5) = (1 / 2 : ℝ) ^ l * (1 / 4) := by
            rw [show 3 * l + 5 = (2 * l + 3) + (l + 2) by ring, pow_add (1 / 2 : ℝ) (2 * l + 3),
              ← mul_assoc, ← mul_pow, pow_add (1 / 2 : ℝ) l 2]
            norm_num
          rw [mul_assoc, this, ← mul_assoc]
      _ ≤ 1 / 4 := by
          have : (s : ℝ) * (1 / 2 : ℝ) ^ l ≤ 1 := by
            rw [one_div_pow, ← div_eq_mul_one_div, div_le_one h2l]; exact hs1
          linarith
  have hT2 : (s * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 3) ≤ 1 / 8 := by
    have h1 : (s : ℝ) * (1 / 2 : ℝ) ^ l ≤ 1 := by
      rw [one_div_pow, ← div_eq_mul_one_div, div_le_one h2l]; exact hs1
    have h2 : (k : ℝ) * (1 / 2 : ℝ) ^ l ≤ 1 := by
      rw [one_div_pow, ← div_eq_mul_one_div, div_le_one h2l]; exact hk1
    have h3 : (0 : ℝ) ≤ s * (1 / 2 : ℝ) ^ l := by positivity
    have h4 : (0 : ℝ) ≤ k * (1 / 2 : ℝ) ^ l := by positivity
    have e : (s * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 3) =
        (s * (1 / 2 : ℝ) ^ l) * (k * (1 / 2 : ℝ) ^ l) * (1 / 8) := by
      rw [show 2 * l + 3 = l + l + 3 by ring, pow_add, pow_add]; ring
    rw [e]
    have : (s * (1 / 2 : ℝ) ^ l) * (k * (1 / 2 : ℝ) ^ l) ≤ 1 := by nlinarith
    linarith
  have hT4 : (k : ℝ) * (1 / 2 : ℝ) ^ (k - (h + 6)) ≤ 1 / 16 := by
    have hkh : l + 4 ≤ k - (h + 6) := by omega
    calc (k : ℝ) * (1 / 2 : ℝ) ^ (k - (h + 6)) ≤ 2 ^ l * (1 / 2 : ℝ) ^ (l + 4) :=
          mul_le_mul hk1 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkh) (by positivity)
            (by positivity)
      _ = 1 / 16 := by rw [pow_add, one_div_pow, one_div_pow]; field_simp; norm_num
  linarith

/-- The first hypothesis of the union bound over the witnesses. -/
lemma s195_C1 {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ (s195H k + 6) * 4 ^ u ≤ 2 ^ k := by
  obtain ⟨hl18, hup, hh1, hK, h2h, hhl, hA⟩ := s195_params hk
  set l := s195L k
  set h := s195H k
  intro u hu
  have hk1 : k + 1 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
  have h4 : 4 ^ u = 2 ^ (2 * u) := by rw [pow_mul]; norm_num
  have hb : 32 * k * (k + 1) * 2 ^ (h + 6) * 4 ^ u ≤
      2 ^ 5 * 2 ^ l * 2 ^ (l + 1) * 2 ^ (h + 6) * 2 ^ (2 * u) := by
    rw [h4]
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 32) hup) hk1
    gcongr
    · norm_num
  refine hb.trans ?_
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  nlinarith

/-- The second hypothesis of the union bound over the witnesses. -/
lemma s195_C2 {k : ℕ} (hk : 2 ^ 18 ≤ k) : 2 ^ 13 * (k + 1) ≤ 2 ^ (s195S k - s195H k) := by
  obtain ⟨hl18, hup, -⟩ := s195_params hk
  have : s195S k - s195H k = s195L k + 14 := by simp [s195S, s195K0]
  rw [this, pow_add]
  have : k + 1 ≤ 2 * 2 ^ s195L k := by
    have : 1 ≤ 2 ^ s195L k := Nat.one_le_two_pow
    omega
  calc 2 ^ 13 * (k + 1) ≤ 2 ^ 13 * (2 * 2 ^ s195L k) := Nat.mul_le_mul_left _ this
    _ = 2 ^ s195L k * 2 ^ 14 := by ring

/-- `2^{-5/3} ≤ 41/128`. -/
lemma s195_41 : (2 : ℝ) ^ (-(5 / 3 : ℝ)) ≤ 41 / 128 := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(5 / 3 : ℝ)) := by positivity
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0), ← rpow_natCast,
    ← rpow_mul (by norm_num)]
  norm_num

/-- **The exponent.** -/
lemma s195_exponent {k s n₀ : ℕ} (hn : n₀ ≤ k) (hs : 100 * (6 * s + 1) ≤ 15 * k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤
      1 / 2 * (2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s) * (41 / 128 : ℝ) ^ n₀)) := by
  have h41 : (2 : ℝ) ^ (-(5 / 3 : ℝ) * k) ≤ (41 / 128 : ℝ) ^ n₀ := by
    calc (2 : ℝ) ^ (-(5 / 3 : ℝ) * k) ≤ (2 : ℝ) ^ (-(5 / 3 : ℝ) * n₀) := by
          refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : (n₀ : ℝ) ≤ k := by exact_mod_cast hn
          linarith
      _ = ((2 : ℝ) ^ (-(5 / 3 : ℝ))) ^ n₀ := by rw [rpow_mul (by norm_num), rpow_natCast]
      _ ≤ (41 / 128 : ℝ) ^ n₀ := pow_le_pow_left₀ (by positivity) s195_41 n₀
  have e1 : (2 : ℝ) ^ (k * k) = (2 : ℝ) ^ ((k : ℝ) ^ 2) := by
    rw [← rpow_natCast]; push_cast; ring_nf
  have e2 : (1 / 2 : ℝ) ^ (6 * k + 6 * s) = (2 : ℝ) ^ (-((6 * k + 6 * s : ℕ) : ℝ)) := by
    rw [rpow_neg (by norm_num), rpow_natCast, one_div_pow, one_div]
  have e3 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [rpow_neg_one]; norm_num
  calc (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k)
      ≤ (2 : ℝ) ^ (-(1 : ℝ) + ((k : ℝ) ^ 2 + (-((6 * k + 6 * s : ℕ) : ℝ) +
          -(5 / 3 : ℝ) * k))) := by
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (100 * (6 * s + 1) : ℝ) ≤ 15 * k := by exact_mod_cast hs
        push_cast
        linarith
    _ = 1 / 2 * (2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s) *
          (2 : ℝ) ^ (-(5 / 3 : ℝ) * k))) := by
        rw [e1, e2, e3, rpow_add (by norm_num), rpow_add (by norm_num), rpow_add (by norm_num)]
    _ ≤ _ := by gcongr

end Modal
