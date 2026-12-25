import Maths.Statements.S200Prob
import Maths.Statements.S199c

/-!
# S200 (monograph Theorem 10.49, `thm:non-simple-count`)

**Theorem 200.** For every `k ≥ 2^38` there are at least `2^{k² - (log₂ 3 + 1)k - k/(4 log₂ k)}`
labelled frames with `k` non-central points that are rigid and not simple; they are axiom frames
for every `0 < p < 1` (Theorem 197(a)).

* `s200B_ne`: the second-layer patterns of `Maths/Statements/S199cParams.lean` differ from
  `a_t = (0, 1, …, 1)` (as `K₀ - 1 < 2^{h-2}`).
* `S200`: `2^{k² - k log₂ 3 - k - k/(4 log₂ k)} ≤ s200R k` for `k ≥ 2^38`, where `s200R k` counts
  the labelled frames `e : Fin k × Fin k → Bool` such that `s198Frame e` is rigid (`s197Rigid`),
  not simple, and an axiom frame for every `0 < p < 1`.
* `S197c_count`: the count of Theorem 197(c), `2^{k² - 9.82k} ≤ s200R k`, for `k ≥ 2^38` (the
  book states it for `k ≥ 2^18 + 1`, by a different construction).

**Proof.** `s200_count` with the parameters of Theorem 199(c) and `m₀ = 2ℓ + 3`, `κ₀ = 2^30`:
the constant is at least `1/2` (`δ ≤ 1/16 + 1/16`, `s k 2^{-m₀} ≤ 1/8`, `1/10 + 2^{-2^30}`,
`1/31`), and `2^{-k} · (the bound of Theorem 199(c))` is the stated bound (`s199c_exponent`).
The book's count has `τ^{n₀ - 1}`; here `pr(Ω ∧ T) = 2^{-k} τ^{-1} pr(Ω)` is bounded below by
`2^{-k} pr(Ω)`, which drops the factor `1/τ` (the bound is still the stated one).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random Modal.S225

/-- The second-layer patterns differ from `a_t`. -/
lemma s200B_ne {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    ∀ i ∈ Ico (s199cH k + 1) (s199cS k), s199cB k i ≠ s200a (s199cH k) := by
  obtain ⟨hl38, -, -, hh2, -, hK, -, -, -⟩ := s199c_params hk
  intro i hi heq
  have hi1 := mem_Ico.1 hi
  set H := s199cH k
  have hS : s199cS k = H + s199cK0 k := rfl
  have hl : 1 ≤ s199cL k := by omega
  have hK1 : s199cK0 k ≤ 2 ^ (H - 2) := le_trans (Nat.le_mul_of_pos_right _ hl) hK
  have ha : i - H - 1 < 2 ^ (H - 2) - 1 := by
    have : s199cK0 k = s199cL k + 14 := rfl
    omega
  have hbits : ∀ j, Nat.testBit (i - H - 1) j = Nat.testBit (2 ^ (H - 2) - 1) j := by
    intro j
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hj : j < H - 2
    · have := congr_fun heq ⟨j + 2, by omega⟩
      simp only [s199cB, s200a] at this
      rw [decide_eq_true hj]
      simpa [show ¬ (j + 2 = 1) by omega] using this
    · push Not at hj
      rw [decide_eq_false (by omega)]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _))
        (Nat.pow_le_pow_right (by norm_num) hj))
  have := Nat.eq_of_testBit_eq hbits
  omega

/-- The final inequality: with `ℓ ≥ 38`, `k ≤ 2^ℓ`, `64 ℓ s ≤ 7k`, a constant `c ≥ 1/2` and
`τ ≥ (2/3)(1 - 3/(32ℓ))`, `τ ≤ 1`:
`2^{k² - k log₂ 3 - k - k/(4 log₂ k)} ≤ c 2^{k²} 2^{-k} 2^{-k} 2^{-(s-1)} τ^{k-s}`. -/
lemma s200_final {k S l : ℕ} {c τ : ℝ} (hl : 38 ≤ l) (hk1 : 1 < k) (hup : k ≤ 2 ^ l)
    (hS1 : 1 ≤ S) (hks : 64 * l * S ≤ 7 * k) (hc : 1 / 2 ≤ c)
    (hτ : 2 / 3 * (1 - 3 / (32 * (l : ℝ))) ≤ τ) (hτ1 : τ ≤ 1) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k - k / (4 * logb 2 k)) ≤
      c * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k *
        ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) * τ ^ (k - S))) := by
  have hexp := s199c_exponent hl hk1 hup hS1 hks
  have hlr : (38 : ℝ) ≤ l := by exact_mod_cast hl
  set y : ℝ := 3 / (32 * (l : ℝ)) with hy
  have hy1 : y ≤ 3 / 1216 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hτpos : 0 < 2 / 3 * (1 - y) := by nlinarith
  have hτk : (2 / 3 * (1 - y)) ^ k ≤ τ ^ (k - S) := by
    calc (2 / 3 * (1 - y)) ^ k ≤ τ ^ k := pow_le_pow_left₀ hτpos.le hτ k
      _ ≤ τ ^ (k - S) := pow_le_pow_of_le_one (by linarith) hτ1 (Nat.sub_le k S)
  have hk2 : (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k - k / (4 * logb 2 k)) =
      (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k)) := by
    rw [show (k : ℝ) ^ 2 - k * logb 2 3 - k - k / (4 * logb 2 k) =
      ((k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k)) - k by ring,
      rpow_sub (by norm_num), rpow_natCast, one_div_pow]
    ring
  rw [hk2]
  calc (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k))
      ≤ (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k *
          (1 / 2 : ℝ) ^ (S - 1) * (2 / 3 * (1 - y)) ^ k)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 / 2 : ℝ) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k *
          ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) * (2 / 3 * (1 - y)) ^ k)) := by ring
    _ ≤ c * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k *
          ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) * τ ^ (k - S))) := by
        refine mul_le_mul hc ?_ (by positivity) (by linarith)
        have : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) * (2 / 3 * (1 - y)) ^ k ≤
            (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S - 1) * τ ^ (k - S) :=
          mul_le_mul_of_nonneg_left hτk (by positivity)
        exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **Theorem 200** with the threshold of Lemma 201(b): for every `k ≥ 2^38` at least
`2^{k² - k log₂ 3 - k - k/(4 log₂ k)}` labelled frames with `k` non-central points are rigid,
not simple, and axiom frames for every `0 < p < 1`. -/
theorem S200 {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k - k / (4 * logb 2 k)) ≤ (s200R k : ℝ) := by
  obtain ⟨hl38, hlow, hup, hh2, hhl, hK, h4h, hS3, hSk⟩ := s199c_params hk
  set l := s199cL k with hl
  set H := s199cH k with hH
  set K0 := s199cK0 k with hK0
  set S := s199cS k with hS
  have hK0l : K0 = l + 14 := rfl
  have hSHK : S = H + K0 := rfl
  have hm := s199c_master hl38
  have hl1 : 2 ^ 37 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpoly : 192 * l ^ 2 + 100 * l + 100 ≤ 2 ^ (l - 1) := by
    have hX : 1 ≤ (l + 14) ^ 2 * (3 * l + 22) := by
      have : 0 < (l + 14) ^ 2 * (3 * l + 22) := by positivity
      omega
    have h1 : 180 * l ^ 2 * 14 ≤ 180 * (l + 14) ^ 2 * l ^ 2 * (3 * l + 22) := by
      have : 14 ≤ (l + 14) ^ 2 * (3 * l + 22) := by nlinarith
      calc 180 * l ^ 2 * 14 ≤ 180 * l ^ 2 * ((l + 14) ^ 2 * (3 * l + 22)) :=
            Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have h2 : 192 * l ^ 2 + 100 * l + 50 ≤ 180 * l ^ 2 * 14 := by nlinarith
    omega
  have hkH : H ≤ k := by omega
  have hHS : H < S := by rw [hSHK, hK0l]; omega
  have hsk : S < k := by omega
  have hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ H * 4 ^ u ≤ 2 ^ k := by
    intro u hu
    have h1 : k + 1 ≤ 2 ^ (l + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : 2 ^ H ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hhl.le
    have h3 : (4 : ℕ) ^ u = 2 ^ (2 * u) := by rw [pow_mul]; norm_num
    calc 32 * k * (k + 1) * 2 ^ H * 4 ^ u ≤ 2 ^ 5 * 2 ^ l * 2 ^ (l + 1) * 2 ^ l * 2 ^ (2 * u) := by
          rw [h3]
          gcongr
          norm_num
      _ = 2 ^ (5 + l + (l + 1) + l + 2 * u) := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (S - H) := by
    rw [show S - H = l + 14 by rw [hSHK, hK0l]; omega]
    have : k + 1 ≤ 2 ^ (l + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    calc 2 ^ 13 * (k + 1) ≤ 2 ^ 13 * 2 ^ (l + 1) := Nat.mul_le_mul_left _ this
      _ = 2 ^ (l + 14) := by rw [← pow_add]; ring_nf
  -- the constant
  set n : ℝ := ((k - S : ℕ) : ℝ) with hn
  have hnK : 180 * K0 ^ 2 * l ^ 2 * (3 * l + 22) ≤ k - S := by rw [hK0l]; omega
  have hn36 : (2 : ℝ) ^ 36 ≤ n := by
    have : 2 ^ 36 ≤ k - S := by
      have : 2 ^ 37 = 2 * 2 ^ 36 := by norm_num
      omega
    rw [hn]; exact_mod_cast this
  have hδ1 : (2 : ℝ) ^ H * 2 ^ (2 * l + 3 + 1) * exp (-n / (4 * 4 ^ H)) ≤ 1 / 16 := by
    have h64 : (4 : ℝ) ^ H ≤ 64 * ((K0 : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
      have : ((4 ^ H : ℕ) : ℝ) ≤ ((64 * K0 ^ 2 * l ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4h.le
      push_cast at this; linarith
    have hnr : 180 * ((K0 : ℝ) ^ 2 * (l : ℝ) ^ 2) * (3 * l + 22) ≤ n := by
      have : ((180 * K0 ^ 2 * l ^ 2 * (3 * l + 22) : ℕ) : ℝ) ≤ n := by
        rw [hn]; exact_mod_cast hnK
      push_cast at this; linarith
    have hKl : (0 : ℝ) < (K0 : ℝ) ^ 2 * (l : ℝ) ^ 2 := by
      have : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have : (0 : ℝ) < K0 := by exact_mod_cast (show 0 < K0 by omega)
      positivity
    have hx := s199c_aux1 (by positivity) hKl (Nat.cast_nonneg l) h64 hnr
    have hE : (2 : ℝ) ^ (3 * l + 8) ≤ exp (n / (4 * 4 ^ H)) :=
      s199c_two_pow_le_exp _ (by push_cast; linarith)
    have hHl : (2 : ℝ) ^ H * 2 ^ (2 * l + 3 + 1) ≤ 2 ^ (3 * l + 4) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    calc (2 : ℝ) ^ H * 2 ^ (2 * l + 3 + 1) ≤ 2 ^ (3 * l + 4) := hHl
      _ = 1 / 16 * 2 ^ (3 * l + 8) := by rw [pow_add, pow_add]; ring
      _ ≤ 1 / 16 * exp (n / (4 * 4 ^ H)) := by gcongr
  have hcount := s200_count (cvB := s199cB k) hkH hSk hHS hh2 hsk (s199cB_zero k hh2)
    (s199cB_one k hh2) (s199cB_inj hk) (s200B_ne hk) (m₀ := 2 * l + 3) (κ₀ := 2 ^ 30)
    (by omega) le_rfl hC1 hC2
  generalize hN : (2 ^ 30 : ℕ) = N at hcount
  have hN30 : 30 ≤ N := by rw [← hN]; norm_num
  have hδ2 : (2 : ℝ) ^ (N + 1) * exp (-n / 32) ≤ 1 / 16 := by
    refine s199c_aux2 (N + 1) ?_
    rw [← hN]
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hε4 : (1 / 2 : ℝ) ^ N ≤ 1 / 1000 := by
    calc (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ 30 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN30
      _ ≤ 1 / 1000 := by norm_num
  have hε3 : (S * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 3) ≤ 1 / 8 := by
    have h1 : (S : ℝ) ≤ 2 ^ l := by
      have : S ≤ 2 ^ l := by omega
      exact_mod_cast this
    have h2 : (k : ℝ) ≤ 2 ^ l := by exact_mod_cast hup
    have hh : (1 / 2 : ℝ) ^ l * 2 ^ l = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ (2 * l + 3) * (2 ^ l * 2 ^ l) = 1 / 8 := by
      calc (1 / 2 : ℝ) ^ (2 * l + 3) * (2 ^ l * 2 ^ l) =
            (1 / 2) ^ 3 * ((1 / 2) ^ l * 2 ^ l) * ((1 / 2) ^ l * 2 ^ l) := by
            rw [show 2 * l + 3 = l + l + 3 by ring, pow_add, pow_add]; ring
        _ = 1 / 8 := by rw [hh]; norm_num
    calc (S * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 3) ≤ (2 ^ l * 2 ^ l) * (1 / 2 : ℝ) ^ (2 * l + 3) := by
          gcongr
      _ = 1 / 8 := by rw [mul_comm]; exact h3
  have hpos0 : (1 / 2 : ℝ) ≤ 1 - (2 ^ H * 2 ^ (2 * l + 3 + 1) * exp (-n / (4 * 4 ^ H)) +
      2 ^ (N + 1) * exp (-n / 32)) - (S * k : ℝ) * (1 / 2 : ℝ) ^ (2 * l + 3) -
      (1 / 10 + (1 / 2 : ℝ) ^ N) - 1 / 31 := by
    linarith
  have hcount' := hcount (by linarith)
  -- `τ ≥ 2/3 - 1/(16ℓ)`
  have hτ := s199c_τ_ge (s := S) (cvB := s199cB k) hHS hh2 (s199cB_zero k hh2) (s199cB_one k hh2)
  have hlr : (38 : ℝ) ≤ l := by exact_mod_cast hl38
  have hτ0 : 2 / 3 * (1 - 3 / (32 * (l : ℝ))) ≤ s199cτ S H (s199cB k) := by
    have e1 : 2 / 3 * (1 - 3 / (32 * (l : ℝ))) = 2 / 3 - 1 / (16 * (l : ℝ)) := by
      field_simp; ring
    rw [e1]
    refine le_trans ?_ hτ
    have hKr : ((S - H - 1 : ℕ) : ℝ) ≤ K0 := by
      have : S - H - 1 ≤ K0 := by omega
      exact_mod_cast this
    have h2H : 16 * (K0 : ℝ) * l ≤ 2 ^ (H + 2) := by
      have : 16 * (K0 * l) ≤ 2 ^ (H + 2) := by
        rw [show H + 2 = (H - 2) + 4 by omega, pow_add]; norm_num; omega
      exact_mod_cast (by rw [← mul_assoc] at this; exact this)
    have hK0r : (0 : ℝ) < K0 := by exact_mod_cast (show 0 < K0 by omega)
    have : ((S - H - 1 : ℕ) : ℝ) / 2 ^ (H + 2) ≤ 1 / (16 * l) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hks : 64 * l * S ≤ 7 * k := by
    have : 64 * l * S ≤ 192 * l ^ 2 := by
      calc 64 * l * S ≤ 64 * l * (3 * l) := Nat.mul_le_mul_left _ hS3
        _ = 192 * l ^ 2 := by ring
    omega
  exact le_trans (s200_final hl38 (by omega) hup (by omega) hks hpos0 hτ0 s199c_τ_le) hcount'

/-- **The count of Theorem 197(c)**, `2^{k² - 9.82k} ≤ s200R k`, for `k ≥ 2^38`. -/
theorem S197c_count {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - 9.82 * k) ≤ (s200R k : ℝ) := by
  refine le_trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (S200 hk)
  have hk1 : (1 : ℝ) < k := by
    have : 1 < k := by omega
    exact_mod_cast this
  have hkr : (0 : ℝ) ≤ k := by positivity
  have hL : 1 ≤ logb 2 k := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith), rpow_one]
    have : 2 ≤ k := by omega
    exact_mod_cast this
  have h3 : logb 2 3 ≤ 8 / 5 := by
    have h1 : logb 2 ((3 : ℝ) ^ 5) ≤ logb 2 ((2 : ℝ) ^ 8) :=
      logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at h1
    push_cast at h1
    linarith
  have h4 : (k : ℝ) / (4 * logb 2 k) ≤ k := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

end Modal
