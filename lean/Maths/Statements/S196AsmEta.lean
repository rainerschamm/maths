import Maths.Statements.S196AsmCond

/-!
# S196, stage 6d: the local `η` of Claim 1 is small (monograph Theorem 10.25,
`thm:axiom-share-upper`, Claim 1, the bounds (i) and (ii))

Notation of `S196Plan.lean`: `η(N, q, t, j, g, r) = 2^t (t 2^{2jg} (1 - 2^{-t}/4)^q +
C(N-t, j+1-r) (2 · 2^{-t} 2^{-j})^{j+1-r})` (`s196ηloc`).

* `s196_eta_le` (**`η ≤ 1/1024`**): let `N = 2^h` (`h` real), `0 < ε ≤ 1`, `2d ≤ N`,
  `ε h²/2 < N 2^{-t} ≤ ε h²`, `2^t ≤ N`, `ε h/600 - 1 < j ≤ ε h/600`, `r ≤ j`,
  `r ≤ ε h/1200`, `g ≤ 12h + 2`, `4 ≤ h`, `300 ≤ ε h`, `1.728 · 10⁷ ≤ ε² h` and
  `4h² ≤ N^{ε/1200}`. Then `η(N, N-d, t, j, g, r) ≤ 1/1024`.

**Proof.** The first term is at most `N² 2^{2jg} e^{-(N-d) 2^{-t}/4} ≤
exp(1.4h + 0.7 εh²/24 - εh²/16) ≤ e^{-8} ≤ 1/2048`, as `2jg ≤ εh²/24`. In the second,
`C(N-t, s) ≤ N^s`, so it is at most `N (2 ω 2^{-j})^s` with `ω = N 2^{-t} ≤ εh²`, and
`2 ω 2^{-j} ≤ 4h² N^{-ε/600} ≤ N^{-ε/1200}`; with `s = j+1-r ≥ εh/1200` this gives
`N^{1 - ε²h/1440000} ≤ N^{-11} ≤ 1/2048`.

**Comparison with the book.** The book's (i) uses Chernoff for `|C_a ∩ Ξ_s ∩ Q| ≥ ω/5`; stage 3
(`s196ηloc`) replaced it by `2^{2jg}(1 - 2^{-t}/4)^q`, which needs `2jg` well below `ω/4`; here
`j = ⌊εh/600⌋` (the book: `j = ⌊ω/(10g)⌋ ≥ εh/202`) with `g ≤ 12h + 2`. The book's (ii)
exponent `ε²h²/163216` becomes `ε²h²/1440000` here.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real

/-- `(1/2)^n = 2^{-n}` as a real power. -/
lemma s196_half_pow_rpow (n : ℕ) : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [rpow_neg (by norm_num), rpow_natCast, one_div, inv_pow]

/-- `e^{-8} ≤ 1/2048`. -/
lemma s196_exp_neg8 : exp (-8) ≤ 1 / 2048 := by
  have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h2 : (2048 : ℝ) ≤ exp 8 := by
    have : exp 8 = exp 1 ^ 8 := by rw [← exp_natCast_mul]; norm_num
    rw [this]
    calc (2048 : ℝ) ≤ 2.7 ^ 8 := by norm_num
      _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h2

/-- The first term of `η`. -/
lemma s196_etaA {N d t j g : ℕ} {h ε x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hN : (N : ℝ) = (2 : ℝ) ^ h) (hd : 2 * d ≤ N)
    (hwl : ε * h ^ 2 / 2 < N * x) (h2t : (2 : ℝ) ^ t ≤ N) (hj2 : (j : ℝ) ≤ ε * h / 600)
    (hg : (g : ℝ) ≤ 12 * h + 2) (hh4 : 4 ≤ h) (hεh : 300 ≤ ε * h) :
    (2 : ℝ) ^ t * (t * 2 ^ (2 * j * g) * (1 - x / 4) ^ (N - d)) ≤ 1 / 2048 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl2' : log 2 < 0.7 := by linarith [log_two_lt_d9]
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]; exact one_le_rpow (by norm_num) (by linarith)
  have hNexp : (N : ℝ) = exp (log 2 * h) := by rw [hN, rpow_def_of_pos (by norm_num)]
  have ht : (t : ℝ) ≤ N := by
    have : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hq : (N : ℝ) / 2 ≤ ((N - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * d : ℝ) ≤ N := by exact_mod_cast hd
    linarith
  have e1 : (1 - x / 4) ^ (N - d) ≤ exp (-(ε * h ^ 2 / 16)) := by
    calc (1 - x / 4) ^ (N - d) ≤ exp (-(x / 4)) ^ (N - d) :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) _
      _ = exp (-(((N - d : ℕ) : ℝ) * x / 4)) := by rw [← exp_natCast_mul]; ring_nf
      _ ≤ exp (-(ε * h ^ 2 / 16)) := by
          apply exp_le_exp.2
          have : (N : ℝ) / 2 * x ≤ ((N - d : ℕ) : ℝ) * x := mul_le_mul_of_nonneg_right hq hx0
          nlinarith
  have hjg : (2 * j * g : ℝ) ≤ ε * h ^ 2 / 24 := by
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hg0 : (0 : ℝ) ≤ g := by positivity
    have h1 : (2 * j * g : ℝ) ≤ 2 * (ε * h / 600) * (12 * h + 2) :=
      mul_le_mul (by linarith) hg hg0 (by positivity)
    nlinarith
  have e2 : (2 : ℝ) ^ (2 * j * g) ≤ exp (0.7 * (ε * h ^ 2 / 24)) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]
    apply exp_le_exp.2
    push_cast
    have : (0 : ℝ) ≤ 2 * j * g := by positivity
    nlinarith
  have e3 : (2 : ℝ) ^ t * t ≤ exp (1.4 * h) := by
    calc (2 : ℝ) ^ t * t ≤ N * N := mul_le_mul h2t ht (by positivity) hNpos.le
      _ = exp (log 2 * h + log 2 * h) := by rw [exp_add, ← hNexp]
      _ ≤ exp (1.4 * h) := exp_le_exp.2 (by nlinarith)
  calc (2 : ℝ) ^ t * (t * 2 ^ (2 * j * g) * (1 - x / 4) ^ (N - d))
      = ((2 : ℝ) ^ t * t) * 2 ^ (2 * j * g) * (1 - x / 4) ^ (N - d) := by ring
    _ ≤ exp (1.4 * h) * exp (0.7 * (ε * h ^ 2 / 24)) * exp (-(ε * h ^ 2 / 16)) := by
        have h0 : (0 : ℝ) ≤ (1 - x / 4) ^ (N - d) := pow_nonneg (by linarith) _
        gcongr
    _ = exp (1.4 * h + 0.7 * (ε * h ^ 2 / 24) - ε * h ^ 2 / 16) := by
        rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (-8) := exp_le_exp.2 (by nlinarith)
    _ ≤ 1 / 2048 := s196_exp_neg8

/-- The second term of `η`. -/
lemma s196_etaB {N t j s : ℕ} {h ε x : ℝ} (hx0 : 0 ≤ x) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hN : (N : ℝ) = (2 : ℝ) ^ h) (hwu : (N : ℝ) * x ≤ ε * h ^ 2)
    (h2t : (2 : ℝ) ^ t ≤ N) (hj1 : ε * h / 600 - 1 < j) (hsh : ε * h / 1200 ≤ s) (hh4 : 4 ≤ h)
    (hε2h : 17280000 ≤ ε ^ 2 * h) (hz : 4 * h ^ 2 ≤ (N : ℝ) ^ (ε / 1200)) :
    (2 : ℝ) ^ t * (((N - t).choose s : ℕ) * (2 * x * (1 / 2 : ℝ) ^ j) ^ s) ≤ 1 / 2048 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl2' : log 2 < 0.7 := by linarith [log_two_lt_d9]
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]; exact one_le_rpow (by norm_num) (by linarith)
  have hNexp : (N : ℝ) = exp (log 2 * h) := by rw [hN, rpow_def_of_pos (by norm_num)]
  have hc : (((N - t).choose s : ℕ) : ℝ) ≤ (N : ℝ) ^ s := by
    have h1 : (N - t).choose s ≤ (N - t) ^ s := Nat.choose_le_pow _ _
    have h2 : (N - t) ^ s ≤ N ^ s := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    exact_mod_cast h1.trans h2
  have hj : (1 / 2 : ℝ) ^ j ≤ 2 * (N : ℝ) ^ (-(ε / 600)) := by
    rw [s196_half_pow_rpow, hN, ← rpow_mul (by norm_num),
      show (2 : ℝ) * 2 ^ (h * -(ε / 600)) = 2 ^ (1 + h * -(ε / 600)) by
        rw [rpow_add (by norm_num), rpow_one]]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hzb : 2 * (N * x) * (1 / 2 : ℝ) ^ j ≤ (N : ℝ) ^ (-(ε / 1200)) := by
    have hNe : (N : ℝ) ^ (-(ε / 1200)) = (N : ℝ) ^ (ε / 1200) * (N : ℝ) ^ (-(ε / 600)) := by
      rw [← rpow_add hNpos]; ring_nf
    have hpos : 0 ≤ (N : ℝ) ^ (-(ε / 600)) := by positivity
    have hεh : ε * h ^ 2 ≤ h ^ 2 := by nlinarith
    have a1 : 2 * (N * x) ≤ 2 * (ε * h ^ 2) := by linarith only [hwu]
    have a0 : (0 : ℝ) ≤ 2 * (ε * h ^ 2) := by positivity
    have a2 : 2 * (ε * h ^ 2) * (2 * (N : ℝ) ^ (-(ε / 600))) ≤
        4 * h ^ 2 * (N : ℝ) ^ (-(ε / 600)) := by
      have := mul_le_mul_of_nonneg_right hεh hpos
      linarith only [this]
    calc 2 * (N * x) * (1 / 2 : ℝ) ^ j ≤ 2 * (ε * h ^ 2) * (2 * (N : ℝ) ^ (-(ε / 600))) :=
          mul_le_mul a1 hj (by positivity) a0
      _ ≤ 4 * h ^ 2 * (N : ℝ) ^ (-(ε / 600)) := a2
      _ ≤ (N : ℝ) ^ (ε / 1200) * (N : ℝ) ^ (-(ε / 600)) :=
          mul_le_mul_of_nonneg_right hz hpos
      _ = _ := hNe.symm
  have hz0 : 0 ≤ 2 * (N * x) * (1 / 2 : ℝ) ^ j := by positivity
  have hpow : (2 * (N * x) * (1 / 2 : ℝ) ^ j) ^ s ≤ (N : ℝ) ^ (-(ε ^ 2 * h / 1440000)) := by
    calc (2 * (N * x) * (1 / 2 : ℝ) ^ j) ^ s ≤ ((N : ℝ) ^ (-(ε / 1200))) ^ s :=
          pow_le_pow_left₀ hz0 hzb s
      _ = (N : ℝ) ^ (-(ε / 1200) * s) := by rw [← rpow_natCast, ← rpow_mul hNpos.le]
      _ ≤ (N : ℝ) ^ (-(ε ^ 2 * h / 1440000)) := by
          apply rpow_le_rpow_of_exponent_le hN1
          nlinarith
  have hN11 : (N : ℝ) ^ (1 - ε ^ 2 * h / 1440000) ≤ 1 / 2048 := by
    have h16 : (16 : ℝ) ≤ N := by
      rw [hN]
      calc (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
        _ ≤ 2 ^ h := rpow_le_rpow_of_exponent_le (by norm_num) hh4
    calc (N : ℝ) ^ (1 - ε ^ 2 * h / 1440000) ≤ (N : ℝ) ^ (-11 : ℝ) :=
          rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = 1 / (N : ℝ) ^ 11 := by
          rw [show (-11 : ℝ) = -((11 : ℕ) : ℝ) by norm_num, rpow_neg hNpos.le, rpow_natCast,
            one_div]
      _ ≤ 1 / 2048 := by
          apply one_div_le_one_div_of_le (by norm_num)
          calc (2048 : ℝ) ≤ 16 ^ 11 := by norm_num
            _ ≤ (N : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) h16 11
  calc (2 : ℝ) ^ t * (((N - t).choose s : ℕ) * (2 * x * (1 / 2 : ℝ) ^ j) ^ s)
      ≤ N * ((N : ℝ) ^ s * (2 * x * (1 / 2 : ℝ) ^ j) ^ s) := by
        gcongr
    _ = N * (2 * (N * x) * (1 / 2 : ℝ) ^ j) ^ s := by rw [← mul_pow]; ring_nf
    _ ≤ N * (N : ℝ) ^ (-(ε ^ 2 * h / 1440000)) := mul_le_mul_of_nonneg_left hpow hNpos.le
    _ = (N : ℝ) ^ (1 - ε ^ 2 * h / 1440000) := by
        rw [sub_eq_add_neg, rpow_add hNpos, rpow_one]
    _ ≤ 1 / 2048 := hN11

/-- **`η ≤ 1/1024`.** -/
theorem s196_eta_le {N d t j g r : ℕ} {h ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hN : (N : ℝ) = (2 : ℝ) ^ h) (hd : 2 * d ≤ N)
    (hwl : ε * h ^ 2 / 2 < N * (1 / 2 : ℝ) ^ t) (hwu : (N : ℝ) * (1 / 2 : ℝ) ^ t ≤ ε * h ^ 2)
    (h2t : (2 : ℝ) ^ t ≤ N) (hj1 : ε * h / 600 - 1 < j) (hj2 : (j : ℝ) ≤ ε * h / 600)
    (hrj : r ≤ j) (hrh : (r : ℝ) ≤ ε * h / 1200) (hg : (g : ℝ) ≤ 12 * h + 2) (hh4 : 4 ≤ h)
    (hεh : 300 ≤ ε * h) (hε2h : 17280000 ≤ ε ^ 2 * h)
    (hz : 4 * h ^ 2 ≤ (N : ℝ) ^ (ε / 1200)) :
    s196ηloc N (N - d) t j g r ≤ 1 / 1024 := by
  unfold s196ηloc
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
  have hx1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA := s196_etaA (d := d) (j := j) (g := g) hx0 hx1 hε0 hε1 hN hd hwl h2t hj2 hg hh4 hεh
  have hsr : ((j + 1 - r : ℕ) : ℝ) = j + 1 - r := by
    rw [Nat.cast_sub (by omega : r ≤ j + 1)]; push_cast; ring
  have hsh : ε * h / 1200 ≤ ((j + 1 - r : ℕ) : ℝ) := by rw [hsr]; linarith
  have hB := s196_etaB (s := j + 1 - r) hx0 hε0 hε1 hN hwu h2t hj1 hsh hh4 hε2h hz
  have hsplit : ∀ a b c : ℝ, a * (b + c) = a * b + a * c := fun a b c => by ring
  rw [hsplit]
  linarith

end Modal
