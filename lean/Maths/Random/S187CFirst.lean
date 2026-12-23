import Maths.Random.S187CProb
import Maths.Random.S184Glue

/-!
# S187C, part 6: the first moment with the tiny cluster

Compared with the configurations of the scheme (Theorem 184), the configurations with `P_t` have
`C(n - t, j)` times as many choices (`s187c_card_cfg_ge`), `j k_Y` more forbidden arrows
(`P_t × P_Y`) and `j²` more if `t` has no loop, and the same `e₀`. So
`E_low⁺ ≥ E_low · C(n - t, j) 2^{-j k_Y - j²}` (`s187c_Elow_ge`), and since
`n 2^{-k_Y} ≥ 1/2` this factor is at least `2^{-2j²}` (`s187c_X_ge`) for `8j ≤ 2^j`. This is the
book's "the number of configurations gains `C(n, j)`, and (R1) for `(t, Y)` costs
`2^{-j k_Y} = (β_Y L/n)^j`", "`2^{-j²}` if `t` has no loop": here bounded below crudely by
`2^{-2j²} = e^{-O(log² L)}` (the book's Poisson factor `(β_Y L)^j/j!` is not needed).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n k : ℕ}
variable {RF : Option (Fin k) → Option (Fin k) → Prop} [DecidableRel RF]
variable {RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop} [DecidableRel RP]
variable {sc : S184Scheme k}

lemma s187c_sum_S (j : ℕ) (kk : Fin k → ℕ) : ∑ a, s187cS j kk a = ∑ c, kk c + j := by
  rw [Fin.sum_univ_castSucc]; simp

/-- **`E_low⁺ ≥ E_low · C(n - t, j) 2^{-j k_Y - j²}`.** -/
theorem s187c_Elow_ge (j : ℕ) (kk : Fin k → ℕ) (α α' : ℕ) (Y : Fin k)
    (hα : α' ≤ α + j * kk Y + j * j) {ι : ℝ} (hι : 0 ≤ ι) :
    s062Elow (1 / 2) (s184D RF sc n kk) α ι * (((n - ∑ c, kk c).choose j : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (j * kk Y + j * j) ≤
      s062Elow (1 / 2) (s187cD RP sc n (s187cS j kk)) α' ι := by
  unfold s062Elow
  simp only [s184D, s187cD]
  rw [s187c_e0, s187c_sum_S]
  set e0 := s062e0 (1 - 1 / 2) kk (s184rq sc) with he0
  have he00 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq] at *
  have h1 := s187c_card_cfg_ge (n := n) j kk
  have h2 : (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (j * kk Y + j * j) ≤ (1 / 2 : ℝ) ^ α' := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : e0 ^ (n - ∑ c, kk c) ≤ e0 ^ (n - (∑ c, kk c + j)) :=
    pow_le_pow_of_le_one he00 he01 (by omega)
  have hC0 : (0 : ℝ) ≤ ((s062Cfg n kk).card : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (((n - ∑ c, kk c).choose j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j * kk Y + j * j) := by positivity
  have hpa : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
  have he1 : 0 ≤ e0 ^ (n - ∑ c, kk c) := pow_nonneg he00 _
  calc (s062Cfg n kk).card * ((1 / 2 : ℝ) ^ α * ι * e0 ^ (n - ∑ c, kk c)) *
        (((n - ∑ c, kk c).choose j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j * kk Y + j * j)
      = ((s062Cfg n kk).card * (((n - ∑ c, kk c).choose j : ℕ) : ℝ)) *
        (((1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (j * kk Y + j * j)) * ι * e0 ^ (n - ∑ c, kk c)) := by
        ring
    _ ≤ ((s062Cfg n (s187cS j kk)).card : ℝ) *
        ((1 / 2 : ℝ) ^ α' * ι * e0 ^ (n - (∑ c, kk c + j))) := by
        refine mul_le_mul h1 ?_ (by positivity) (Nat.cast_nonneg _)
        refine mul_le_mul (mul_le_mul_of_nonneg_right h2 hι) h3 he1 (by positivity)

/-- **The factor is at least `2^{-2j²}`**: `C(N, j) 2^{-j k_Y - j²} ≥ 2^{-2j²}` when `N ≥ n/2`,
`4j ≤ n`, `n 2^{-k_Y} ≥ 1/2` and `8j ≤ 2^j`. -/
theorem s187c_X_ge {N j kY : ℕ} (hN : (n : ℝ) / 2 ≤ N) (hj : 4 * (j : ℝ) ≤ n)
    (hY : 1 / 2 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ kY) (h8 : 8 * j ≤ 2 ^ j) (hj1 : 1 ≤ j) :
    (1 / 2 : ℝ) ^ (2 * (j * j)) ≤ ((N.choose j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j * kY + j * j) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  -- `C(N, j) ≥ (n/4)^j / j^j`
  have hNj : (n : ℝ) / 4 ≤ ((N + 1 - j : ℕ) : ℝ) := by
    have : (j : ℝ) ≤ N := by linarith
    have hjN : j ≤ N := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hch := Nat.pow_le_choose (α := ℝ) j N
  have hfac : ((j.factorial : ℕ) : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  have hfac0 : (0 : ℝ) < (j.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos j
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hC : ((n : ℝ) / 4) ^ j / (j : ℝ) ^ j ≤ ((N.choose j : ℕ) : ℝ) := by
    refine le_trans ?_ hch
    calc ((n : ℝ) / 4) ^ j / (j : ℝ) ^ j ≤ ((N + 1 - j : ℕ) : ℝ) ^ j / (j : ℝ) ^ j :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hNj j) (by positivity)
      _ ≤ ((N + 1 - j : ℕ) : ℝ) ^ j / (j.factorial : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) hfac0 hfac
  -- the product
  set y := (1 / 2 : ℝ) ^ kY with hy
  have hy0 : 0 ≤ y := by positivity
  have h8' : 8 * (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast h8
  have hkey : ((1 / 2 : ℝ) ^ j) ^ j ≤ ((n : ℝ) / 4) ^ j / (j : ℝ) ^ j * y ^ j := by
    rw [div_mul_eq_mul_div, ← mul_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [le_div_iff₀ hj0]
    have h2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ j * (8 * j) ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      nlinarith
    nlinarith
  have hy' : (1 / 2 : ℝ) ^ (j * kY) = y ^ j := by rw [hy, ← pow_mul, mul_comm]
  have hjj : (1 / 2 : ℝ) ^ (j * j) = ((1 / 2 : ℝ) ^ j) ^ j := by rw [← pow_mul]
  calc (1 / 2 : ℝ) ^ (2 * (j * j)) = ((1 / 2 : ℝ) ^ j) ^ j * (1 / 2 : ℝ) ^ (j * j) := by
        rw [← hjj, ← pow_add]; ring_nf
    _ ≤ ((n : ℝ) / 4) ^ j / (j : ℝ) ^ j * y ^ j * (1 / 2 : ℝ) ^ (j * j) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ ≤ ((N.choose j : ℕ) : ℝ) * y ^ j * (1 / 2 : ℝ) ^ (j * j) := by
        gcongr
    _ = _ := by rw [pow_add, hy']; ring

end Modal.Random
