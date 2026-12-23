import Maths.Random.S158YFirst
import Maths.Random.S158YPhi

/-!
# S158, stage 2 (Lemma 157 of the book, statement 157): completions inside a core

`s158_stage2`: there is `ε(n) → 0` such that for all large `n` and every core `(S, C, R)`
of pairwise disjoint sets with `|S| = k = y - 1`, `|C| = c`, `|R| = s`, the event `Q` of
`S158Spec` (some completion `τ = (T, B, V)`, `T ⊆ R`, `|T| = y`, `B, V ⊆ O` with `|B| = a`,
`|V| = m`, satisfies `H⁻_τ ∧ K_τ`) has probability at least `1 - ε(n)` at `p = 1/2`.
This is Lemma 157 ((a) the first moment, (b) the second moment) together with the treatment
of `K_τ` that the book gives in stage 2 of Theorem 158.

Verified here (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):

* `S158YPair`: the probabilities of one completion and of a pair (`Pr(Core) = π₀` exactly,
  `Pr(H_τ) ≥ π₀ (1 - η)`, `Pr(H_τ ∧ H_τ') ≤ π₀² 2^{…} e^{nΔ/e₂²} / e₂^{2(y+a+m)}`).
* `S158YSum`: the number of completions and the sum over the far pairs.
* `S158YMoment`: `s158y_fixed`, Paley–Zygmund at a fixed `n`.
* `S158YFirst`: the sizes and the first moment `E_low ≥ e^{L/100 - 40(1 + ln L)}`.
* `S158YPhi`: `Φ ≤ e^{9/L} + e^{-L}`.
* this file: the remaining limits and the assembly; `ε(n) = 1 - (1 - 1/L)²/U(L)` with
  `U(L) = e^{-L/200} + (e^{9/L} + e^{-L})/(1 - 1/L)³`, `L = log₂ n`.

Deviations from the book (none changes the statement):

* `s = ⌈8L/5⌉` instead of `⌈3L/2⌉` (fixed in `S158Spec`), because the binomial `C(s, y)` is
  bounded here by `s077b_choose_ge` instead of Stirling with `H(3/2)`.
* The core probability is computed exactly (`π₀`), not bounded through `π₂`.
* The overlap term `δ_v` is bounded uniformly over the 16 pairs of requirements by `Δ`
  (`s158yΔ`), with the cells `|T∩T'|, |B∩B'|, |B∩V'|, |V∩B'|, |V∩V'|`.
* The far pairs (`|T \ T'| ≥ D`, `D = ⌊log₂ m²⌋ + 1`) are summed with per-point weights
  (elementary symmetric bound) instead of over the cells; they are split at `b ≤ b₀ = ⌊m/2⌋`
  and `b > b₀`, the second part damped by `λ^{b - b₀ - 1}` with `λ = m` (the book splits at
  `b ≤ L/2` and finds `e^{-L ln L}` for the second part).
* The close pairs (`|T \ T'| < D`) are bounded by `(D sᴰ)² Pr(H_τ)` through the injection
  `T' ↦ (T \ T', T' \ T)` and the fact that `T` determines the completion on `H_τ`.
* `K_τ` (arrows from `C`) is independent of `H_τ`; `Pr(K_τ) ≥ 1 - c(2^{-a} + 2^{-m})` by a
  union bound, and Paley–Zygmund is applied to `Y_K = Σ_τ 1[H_τ ∧ K_τ] ≤ Y`.

No step of the book was found wrong.
-/

namespace Modal.Random

open Finset Filter Topology

/-- `D = ⌊log₂ m²⌋ + 1`, so that `m² < 2^D`. -/
noncomputable def s158yD (n : ℕ) : ℕ := Nat.log 2 (s158m n ^ 2) + 1

lemma s158y_card_O {S C R : Finset (Fin n)} (hSC : Disjoint S C) (hSR : Disjoint S R)
    (hCR : Disjoint C R) : (s158O S C R).card = n - (S.card + C.card + R.card) := by
  unfold s158O
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_union_of_disjoint (disjoint_union_left.2 ⟨hSR, hCR⟩), card_union_of_disjoint hSC]

lemma s158y_pi_ge (C O : Finset (Fin n)) {y a m : ℕ} (hy : 1 ≤ y) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ (a * y + a * m) * s158yE2 y a m ^ n ≤ s158yπ C O y a m := by
  obtain ⟨h0, h1, h2⟩ := s158y_E_pos hy ha hm
  have hE1 : 0 < s158yE1 y a m := lt_of_lt_of_le h0 h1
  unfold s158yπ
  have hG : s158yE2 y a m ^ n ≤ ∏ v, s158yG C O y a m v := by
    have : ∏ _v : Fin n, s158yE2 y a m = s158yE2 y a m ^ n := by simp
    rw [← this]
    refine Finset.prod_le_prod₀ (fun _ _ => h0.le) (fun v _ => ?_)
    unfold s158yG; split_ifs <;> linarith
  have hd0 : 0 < s158yE1 y a m ^ y * s158yE2 y a m ^ (a + m) := by positivity
  have hd1 : s158yE1 y a m ^ y * s158yE2 y a m ^ (a + m) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hE1.le h2) (pow_le_one₀ h0.le (h1.trans h2)) (by positivity)
      zero_le_one).trans (by norm_num)
  rw [le_div_iff₀ hd0]
  calc (1 / 2 : ℝ) ^ (a * y + a * m) * s158yE2 y a m ^ n *
        (s158yE1 y a m ^ y * s158yE2 y a m ^ (a + m))
      ≤ (1 / 2 : ℝ) ^ (a * y + a * m) * s158yE2 y a m ^ n * 1 :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ (a * y + a * m) * ∏ v, s158yG C O y a m v := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hG (by positivity)

/-- `n 2^{-m} ≤ 1` and `2^m ≤ 2n`. -/
lemma s158y_ev_m : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * (1 / 2 : ℝ) ^ s158m n ≤ 1 ∧ (2 : ℝ) ^ s158m n ≤ 2 * n := by
  filter_upwards [s158y_sizes] with n hs
  obtain ⟨hL, hn, -, -, -, -, -, -, hm1, hm2, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have h1 := s062_half_pow_le (i := s158m n) (x := s059L n) hm1
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    have h2 : (n : ℝ) * (2 : ℝ) ^ (-s059L n) = 1 := by
      rw [← s062_inv_n hn]; field_simp
    calc (n : ℝ) * (1 / 2) ^ s158m n ≤ n * (2 : ℝ) ^ (-s059L n) :=
          mul_le_mul_of_nonneg_left h1 hn0.le
      _ = 1 := h2
  · rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (s158m n : ℝ) ≤ (2 : ℝ) ^ (s059L n + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm2.le
      _ = 2 * n := by
          rw [Real.rpow_add (by norm_num), s059_two_pow_L hn, Real.rpow_one]; ring

/-- The facts about `D`. -/
lemma s158y_ev_D : ∀ᶠ n : ℕ in atTop,
    ((s158m n : ℝ)) ^ 2 ≤ 2 ^ s158yD n ∧ 1 ≤ s158yD n ∧ s158yD n ≤ s158y n ∧
      (s158yD n : ℝ) ≤ 4 * (1 + Real.log (s059L n)) := by
  filter_upwards [s158y_sizes] with n hs
  obtain ⟨hL, hn, hnL, hy3, hy1, -, -, c5, hm1, hm2, -⟩ := hs
  set L := s059L n
  set m := s158m n
  set y := s158y n
  have hL0 : 0 < L := by linarith
  have hm0 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm2ne : m ^ 2 ≠ 0 := by positivity
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  refine ⟨?_, by unfold s158yD; omega, ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m ^ 2)
    have : ((m ^ 2 : ℕ) : ℝ) ≤ ((2 ^ s158yD n : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at this; exact this
  · -- `2 m² < 2^y`
    have hq2 : (2 : ℝ) ^ y * (1 / 2) ^ y = 1 := by rw [← mul_pow]; norm_num
    have h2y : (n : ℝ) ≤ √2 * L * 2 ^ y := by
      have : (n : ℝ) * (1 / 2) ^ y * 2 ^ y ≤ √2 * L * 2 ^ y :=
        mul_le_mul_of_nonneg_right c5 (by positivity)
      calc (n : ℝ) = n * ((2 : ℝ) ^ y * (1 / 2) ^ y) := by rw [hq2, mul_one]
        _ = n * (1 / 2) ^ y * 2 ^ y := by ring
        _ ≤ _ := this
    have hmm : ((m : ℝ)) ^ 2 ≤ (L + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hm2.le 2
    have hlt : 2 * ((m : ℝ)) ^ 2 < 2 ^ y := by
      have h3 : 2 * (L + 1) ^ 2 * (√2 * L) < n := by nlinarith
      have hp : 0 < √2 * L := by positivity
      by_contra hc
      rw [not_lt] at hc
      have : √2 * L * 2 ^ y ≤ √2 * L * (2 * (L + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      nlinarith
    have hy1' : 1 ≤ y := by omega
    have hlt' : m ^ 2 < 2 ^ (y - 1) := by
      have e : (2 : ℝ) ^ y = 2 * 2 ^ (y - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : ((m ^ 2 : ℕ) : ℝ) < ((2 ^ (y - 1) : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have := Nat.log_lt_of_lt_pow hm2ne hlt'
    change Nat.log 2 (m ^ 2) + 1 ≤ y; omega
  · have h1 := Nat.pow_log_le_self 2 hm2ne
    have h2 : (2 : ℝ) ^ Nat.log 2 (m ^ 2) ≤ (L + 1) ^ 2 := by
      have : ((2 ^ Nat.log 2 (m ^ 2) : ℕ) : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      exact this.trans (pow_le_pow_left₀ (by positivity) hm2.le 2)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at h3
    have hl : Real.log (L + 1) ≤ Real.log 2 + Real.log L := by
      rw [← Real.log_mul (by norm_num) hL0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have hl2 := Real.log_two_gt_d9
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hk : (Nat.log 2 (m ^ 2) : ℝ) ≤ 3 * (1 + Real.log L) := by
      by_contra hc
      rw [not_le] at hc
      push_cast at h3
      nlinarith
    change ((Nat.log 2 (m ^ 2) + 1 : ℕ) : ℝ) ≤ _; push_cast; linarith

/-- `κ, η ≤ 1/L`, `e₂^{2(y+a+m)} ≥ 1 - 1/L`, `e₂^{-2} ≤ 2`. -/
lemma s158y_ev_small : ∀ᶠ n : ℕ in atTop,
    0 ≤ s158yκ n ∧ s158yκ n ≤ 1 / s059L n ∧ s158yη n ≤ 1 / s059L n ∧
    1 - 1 / s059L n ≤
      s158yE2 (s158y n) (s158a n) (s158m n) ^ (2 * (s158y n + s158a n + s158m n)) ∧
    (s158yE2 (s158y n) (s158a n) (s158m n) ^ 2)⁻¹ ≤ 2 := by
  filter_upwards [s158y_sizes, s158y_ev_m] with n hs hmq
  obtain ⟨hL, hn, hnL, hy3, hy1, -, c4, c5, hm1, hm2, hc, -⟩ := hs
  obtain ⟨hqm, -⟩ := hmq
  set L := s059L n
  set y := s158y n
  set a := s158a n
  set m := s158m n
  set q : ℝ := 1 / 2
  set ν : ℝ := n * q ^ y
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (a : ℝ) = y + 1 := by simp only [a]; unfold s158a; push_cast; ring
  have hqa : q ^ a = q ^ y / 2 := by
    simp only [a]; unfold s158a; rw [pow_succ]; simp only [q]; ring
  have hq0 : 0 ≤ q ^ y := by positivity
  have hqm0 : 0 ≤ q ^ m := by positivity
  have hL3 : 64 * L ^ 3 ≤ n := hnL
  -- `n q^y ≤ √2 L`, `n q^m ≤ 1`
  have hsum : (y : ℝ) + a + m ≤ 3 * L := by linarith
  have hκ : 0 ≤ s158yκ n := by unfold s158yκ; positivity
  set t : ℝ := q ^ y + 2 * q ^ a + q ^ m
  have hE := s158y_E2_ge y a m
  have ht0 : 0 ≤ t := by positivity
  have hnt : (n : ℝ) * t ≤ 3 * L := by
    have : (n : ℝ) * t = ν + 2 * (n * q ^ a) + n * q ^ m := by simp only [t, ν]; ring
    rw [this, show (n : ℝ) * q ^ a = ν / 2 by rw [hqa]; simp only [ν]; ring]
    nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hL3' : L ≤ L ^ 3 := by nlinarith
  have hLn : 12 * L ≤ n := by linarith
  have ht1 : t ≤ 1 / 4 := by
    have : (n : ℝ) * t ≤ n * (1 / 4) := by linarith
    exact le_of_mul_le_mul_left this hn0
  have hcube : L ^ 3 = L * L * L := by ring
  refine ⟨hκ, ?_, ?_, ?_, ?_⟩
  · unfold s158yκ
    rw [le_div_iff₀ hL0]
    set X := q ^ a + q ^ m
    have h1 : (n : ℝ) * X ≤ L := by
      have : (n : ℝ) * X = ν / 2 + n * q ^ m := by simp only [X, ν]; rw [hqa]; ring
      rw [this]; nlinarith
    have h2 : (s158c n : ℝ) * X * L * n ≤ L * L * L := by
      calc (s158c n : ℝ) * X * L * n = ((s158c n : ℝ) * L) * (n * X) := by ring
        _ ≤ (L * L) * L := mul_le_mul (mul_le_mul_of_nonneg_right hc hL0.le) h1
            (by positivity) (by positivity)
    have h3 : (s158c n : ℝ) * X * L * n ≤ 1 * n := by nlinarith
    exact le_of_mul_le_mul_right h3 hn0
  · unfold s158yη
    rw [le_div_iff₀ hL0]
    have h1 : 4 * ((y : ℝ) + a + m) * q ^ y * L * n ≤ 12 * L * L * (√2 * L) := by
      have : 4 * ((y : ℝ) + a + m) * L ≤ 12 * L * L := by nlinarith
      calc 4 * ((y : ℝ) + a + m) * q ^ y * L * n = 4 * ((y : ℝ) + a + m) * L * ν := by
            simp only [ν]; ring
        _ ≤ 12 * L * L * (√2 * L) := mul_le_mul this c5 (by positivity) (by positivity)
    have h2 : 12 * L * L * (√2 * L) ≤ 17 * (L * L * L) := by
      have : 0 ≤ L * L := by positivity
      nlinarith
    have h3 : 4 * ((y : ℝ) + a + m) * q ^ y * L * n ≤ 1 * n := by nlinarith
    exact le_of_mul_le_mul_right h3 hn0
  · have hNt : (2 * ((y + a + m : ℕ) : ℝ)) * t ≤ 1 / L := by
      rw [le_div_iff₀ hL0]
      push_cast
      have hA : 2 * ((y : ℝ) + a + m) ≤ 6 * L := by linarith
      have hB : 2 * ((y : ℝ) + a + m) * t * L ≤ 6 * L * t * L := by
        have := mul_le_mul_of_nonneg_right hA ht0
        exact mul_le_mul_of_nonneg_right this hL0.le
      have hC : 6 * L * t * L * n ≤ 18 * (L * L * L) := by
        calc 6 * L * t * L * n = 6 * (L * L) * (n * t) := by ring
          _ ≤ 6 * (L * L) * (3 * L) := mul_le_mul_of_nonneg_left hnt (by positivity)
          _ = 18 * (L * L * L) := by ring
      have hD : 6 * L * t * L * n ≤ 1 * n := by nlinarith
      exact hB.trans (le_of_mul_le_mul_right hD hn0)
    have hb := one_add_mul_le_pow (a := -t) (by linarith) (2 * (y + a + m))
    have hmono : (1 - t) ^ (2 * (y + a + m)) ≤
        s158yE2 y a m ^ (2 * (y + a + m)) := pow_le_pow_left₀ (by linarith) hE _
    push_cast at hb hNt
    have : (1 : ℝ) + 2 * ((y : ℝ) + a + m) * -t = 1 - 2 * ((y : ℝ) + a + m) * t := by ring
    rw [this, show (1 : ℝ) + -t = 1 - t by ring] at hb
    linarith
  · have h0 : (3 / 4 : ℝ) ≤ s158yE2 y a m := by linarith
    have h1 : (1 / 2 : ℝ) ≤ s158yE2 y a m ^ 2 := by
      have := mul_le_mul h0 h0 (by norm_num) (by linarith)
      rw [sq]; linarith
    calc (s158yE2 y a m ^ 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num

lemma s158y_ev_log : ∀ᶠ n : ℕ in atTop,
    40 ≤ Real.log (s059L n) ∧ 11200 * (1 + Real.log (s059L n)) ^ 2 ≤ s059L n := by
  have hg : Tendsto (fun L : ℝ => (1 + Real.log L) ^ 2 / L) atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have := (h0.add (h1.const_mul 2)).add h2
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun L => ?_)
    simp only [one_mul, pow_zero, pow_one]
    ring
  have hL := s059_tendsto_L
  filter_upwards [(Real.tendsto_log_atTop.comp hL).eventually_ge_atTop 40,
    (hg.comp hL).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 11200)),
    hL.eventually_gt_atTop 0] with n h1 h2 h3
  refine ⟨h1, ?_⟩
  simp only [Function.comp_apply] at h2
  rw [div_le_iff₀ h3] at h2
  linarith

lemma s158y_ev_M : ∀ᶠ n : ℕ in atTop, 0 < s158yElow n ∧
    (((s158yD n * s158s n ^ s158yD n) ^ 2 : ℕ) : ℝ) / s158yElow n ≤
      Real.exp (-(s059L n / 200)) := by
  filter_upwards [s158y_sizes, s158y_ev_D, s158y_Elow, s158y_ev_log] with n hs hD hE hl
  obtain ⟨hL, -, -, -, -, -, -, -, -, -, -, hs1, hs2⟩ := hs
  obtain ⟨-, hD1, -, hD4⟩ := hD
  obtain ⟨hl40, hl⟩ := hl
  set L := s059L n
  set D := s158yD n
  set s := s158s n
  set ℓ := 1 + Real.log L
  have hL0 : 0 < L := by linarith
  have hE0 : 0 < s158yElow n := lt_of_lt_of_le (Real.exp_pos _) hE
  refine ⟨hE0, ?_⟩
  have hs0 : (0 : ℝ) < s := by linarith
  have hsl : Real.log s ≤ ℓ := by
    have : Real.log s ≤ Real.log (2 * L) := Real.log_le_log hs0 (by linarith)
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have := Real.log_two_lt_d9
    simp only [ℓ]; linarith
  have hsl0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ ℓ := by simp only [ℓ]; linarith
  have hDs : (D : ℝ) * (s : ℝ) ^ D ≤ Real.exp (8 * ℓ ^ 2) := by
    have h1 : (D : ℝ) ≤ Real.exp D := by linarith [Real.add_one_le_exp (D : ℝ)]
    have h2 : (s : ℝ) ^ D = Real.exp (D * Real.log s) := by
      rw [Real.exp_natCast_mul, Real.exp_log hs0]
    rw [h2]
    calc (D : ℝ) * Real.exp (D * Real.log s) ≤ Real.exp D * Real.exp (D * Real.log s) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp (D * (1 + Real.log s)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (8 * ℓ ^ 2) := by
          refine Real.exp_le_exp.2 ?_
          have : 1 + Real.log s ≤ 2 * ℓ := by linarith
          have hD0 : (0 : ℝ) ≤ D := by positivity
          calc (D : ℝ) * (1 + Real.log s) ≤ (4 * ℓ) * (2 * ℓ) :=
                mul_le_mul hD4 this (by linarith) (by linarith)
            _ = 8 * ℓ ^ 2 := by ring
  have hM : ((((D * s ^ D) ^ 2 : ℕ) : ℝ)) ≤ Real.exp (16 * ℓ ^ 2) := by
    push_cast
    calc ((D : ℝ) * (s : ℝ) ^ D) ^ 2 ≤ Real.exp (8 * ℓ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hDs 2
      _ = Real.exp (16 * ℓ ^ 2) := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [div_le_iff₀ hE0]
  calc ((((D * s ^ D) ^ 2 : ℕ) : ℝ)) ≤ Real.exp (16 * ℓ ^ 2) := hM
    _ ≤ Real.exp (-(L / 200) + (L / 100 - 40 * ℓ)) := Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-(L / 200)) * Real.exp (L / 100 - 40 * ℓ) := Real.exp_add _ _
    _ ≤ Real.exp (-(L / 200)) * s158yElow n := mul_le_mul_of_nonneg_left hE (by positivity)

lemma s158y_ev_big : ∀ᶠ n : ℕ in atTop,
    10 ^ 4 * (s059L n + 1) ^ 3 * (2 : ℝ) ^ (s158m n / 2) ≤ n := by
  filter_upwards [s158y_sizes, s158y_ev_m, s062_ev_small 6 one_pos (4 * 10 ^ 8) one_pos]
    with n hs hm h6
  obtain ⟨hL, hn, -⟩ := hs
  obtain ⟨-, h2m⟩ := hm
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_mul, Real.rpow_neg (by norm_num), s059_two_pow_L hn] at h6
  have h6' : 4 * 10 ^ 8 * L ^ 6 ≤ n := by
    rw [← inv_mul_cancel_right₀ hn0.ne' (4 * 10 ^ 8 * L ^ 6)]
    have : 4 * 10 ^ 8 * L ^ 6 * (n : ℝ)⁻¹ ≤ 1 := by
      calc 4 * 10 ^ 8 * L ^ 6 * (n : ℝ)⁻¹ = 4 * 10 ^ 8 * (L ^ 6 * (n : ℝ)⁻¹) := by ring
        _ ≤ 1 := h6
    calc 4 * 10 ^ 8 * L ^ 6 * (n : ℝ)⁻¹ * n ≤ 1 * n := mul_le_mul_of_nonneg_right this hn0.le
      _ = n := one_mul _
  set m := s158m n
  set w : ℝ := (2 : ℝ) ^ (m / 2)
  have hw2 : w ^ 2 ≤ 2 * n := by
    have : w ^ 2 ≤ (2 : ℝ) ^ m := by
      simp only [w]; rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hL6 : (L + 1) ^ 6 ≤ 2 * L ^ 6 := by
    have h1 : L + 1 ≤ 1.01 * L := by linarith
    have h2 : (L + 1) ^ 6 ≤ (1.01 * L) ^ 6 := pow_le_pow_left₀ (by linarith) h1 6
    rw [mul_pow] at h2
    have : (0 : ℝ) ≤ L ^ 6 := by positivity
    nlinarith
  have hw0 : 0 ≤ w := by positivity
  have hsq : (10 ^ 4 * (L + 1) ^ 3 * w) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have e : (10 ^ 4 * (L + 1) ^ 3 * w) ^ 2 = 10 ^ 8 * (L + 1) ^ 6 * w ^ 2 := by ring
    rw [e]
    calc 10 ^ 8 * (L + 1) ^ 6 * w ^ 2 ≤ 10 ^ 8 * (2 * L ^ 6) * (2 * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL6 (by norm_num)) hw2 (by positivity)
            (by positivity)
      _ = (4 * 10 ^ 8 * L ^ 6) * n := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_right h6' hn0.le
      _ = (n : ℝ) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) hn0.le (by norm_num)).1 hsq

/-! ## The limit -/

/-- The upper bound for the denominator of `s158y_fixed`. -/
noncomputable def s158yU (L : ℝ) : ℝ :=
  Real.exp (-(L / 200)) + (Real.exp (9 / L) + Real.exp (-L)) / ((1 - 1 / L) * (1 - 1 / L) ^ 2)

/-- `ε` as a function of `L = log₂ n`. -/
noncomputable def s158yε (L : ℝ) : ℝ := 1 - (1 - 1 / L) ^ 2 / s158yU L

lemma s158y_tendsto_ε : Tendsto s158yε atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hA : Tendsto (fun L : ℝ => Real.exp (-(L / 200))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have hB : Tendsto (fun L : ℝ => Real.exp (9 / L)) atTop (𝓝 1) := by
    have h9 := h1.const_mul 9
    rw [mul_zero] at h9
    have := (Real.continuous_exp.tendsto 0).comp h9
    rw [Real.exp_zero] at this
    refine this.congr (fun L => ?_)
    simp only [Function.comp_apply, mul_one_div]
  have hC : Tendsto (fun L : ℝ => Real.exp (-L)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hD : Tendsto (fun L : ℝ => 1 - 1 / L) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rwa [sub_zero] at this
  have hU : Tendsto s158yU atTop (𝓝 1) := by
    have := hA.add ((hB.add hC).div (hD.mul (hD.pow 2)) (by norm_num))
    convert this using 2
    all_goals (try rfl)
    norm_num
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hD.pow 2).div hU one_ne_zero)
  convert this using 2
  all_goals (try rfl)
  norm_num

lemma s158y_Phi_nonneg {n nO y a m D b0 : ℕ} {K lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ s158yΦ n nO y a m D b0 K lam := by
  unfold s158yΦ s158yA1 s158yA2 s158yβ
  positivity

set_option maxHeartbeats 1600000 in
-- many nonlinear real-arithmetic steps (nlinarith, positivity) in one proof
/-- **Lemma 157 / stage 2 of Theorem 158.** -/
theorem s158_stage2 : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ S C R : Finset (Fin n), Disjoint S C → Disjoint S R →
      Disjoint C R → S.card = s158k n → C.card = s158c n → R.card = s158s n →
        1 - ε n ≤ pr (1 / 2) (s158Q S C R (s158y n) (s158a n) (s158m n)) := by
  refine ⟨fun n => s158yε (s059L n), s158y_tendsto_ε.comp s059_tendsto_L, ?_⟩
  filter_upwards [s158y_sizes, s158y_nO, s158y_ev_m, s158y_ev_D, s158y_ev_small, s158y_ev_M,
    s158y_ev_log, s158y_ev_big] with n hs hO hmq hD hsm hM hl hbig
  intro S C R hSC hSR hCR hS hC hR
  obtain ⟨hL, hn, hnL, hy3, hy1, -, c4, c5, hm1, hm2, -, hs1, -⟩ := hs
  obtain ⟨-, -, hamO, -, hO4⟩ := hO
  obtain ⟨hqm, -⟩ := hmq
  obtain ⟨hDm, hD1, hDy, -⟩ := hD
  obtain ⟨hκ0, hκ, hη, hE2N, hK⟩ := hsm
  obtain ⟨hE0, hME⟩ := hM
  obtain ⟨hl40, -⟩ := hl
  set L := s059L n
  have hcard : (s158O S C R).card = s158yO n := by
    rw [s158y_card_O hSC hSR hCR, hS, hC, hR]; rfl
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hya : s158y n ≤ s158a n := by unfold s158a; omega
  have ham : s158a n ≤ s158m n := by
    have : ((s158a n : ℕ) : ℝ) ≤ s158m n := by unfold s158a; push_cast; linarith
    exact_mod_cast this
  have hm1' : (1 : ℝ) ≤ s158m n := by linarith
  have hs1' : 1 ≤ s158s n := by
    have : (1 : ℝ) ≤ s158s n := by linarith
    exact_mod_cast this
  have hL1 : 1 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hηlt : s158yη n < 1 := by linarith
  have hκ1 : s158yκ n ≤ 1 := by linarith
  have hηdef : 4 * ((s158y n : ℝ) + s158a n + s158m n) * (1 / 2 : ℝ) ^ s158y n = s158yη n :=
    rfl
  have hκdef : (s158c n : ℝ) * ((1 / 2 : ℝ) ^ s158a n + (1 / 2 : ℝ) ^ s158m n) = s158yκ n := rfl
  -- the first moment
  have hEle : s158yElow n ≤ (s158Comp R (s158O S C R) (s158y n) (s158a n) (s158m n)).card *
      s158yπ C (s158O S C R) (s158y n) (s158a n) (s158m n) *
      (1 - 4 * ((s158y n : ℝ) + s158a n + s158m n) * (1 / 2 : ℝ) ^ s158y n) := by
    rw [s158y_card_comp, hR, hcard, hηdef]
    unfold s158yElow
    have hpi := s158y_pi_ge C (s158O S C R) (y := s158y n) (a := s158a n) (m := s158m n)
      (by omega) (by omega) (by omega)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpi (by positivity)
  have key := s158y_fixed (S := S) (C := C) (R := R) (D := s158yD n) (b0 := s158m n / 2)
    (lam := (s158m n : ℝ)) (Elow := s158yElow n) hCR hy3 hya ham hm1' (by rw [hcard]; exact hamO)
    (by rw [hR]; exact hs1') hD1 (by rw [hηdef]; exact hηlt)
    (by rw [hC, hκdef]; exact hκ1) hE0 hEle
  rw [hcard, hC, hR, hκdef, hηdef] at key
  -- `Φ`
  have hO1 : (n : ℝ) / 2 ≤ ((s158yO n - s158a n - s158m n : ℕ) : ℝ) := by
    have : 14 * L ≤ n := by
      have h2 : 1 ≤ L ^ 2 := by nlinarith
      have : L ≤ L ^ 3 := by nlinarith
      linarith
    linarith
  have hO3 : (s158yO n : ℝ) ≤ n := by
    have : s158yO n ≤ n := by unfold s158yO; omega
    exact_mod_cast this
  have hE2 := s158y_E_pos (y := s158y n) (a := s158a n) (m := s158m n) (by omega) (by omega)
    (by omega)
  have hΦ := s158y_Phi_le (n := n) (nO := s158yO n) (K := (s158yE2 (s158y n) (s158a n)
    (s158m n) ^ 2)⁻¹) (L := L) (by positivity) hK hL rfl hy1 hm1 hm2 c4 c5 hqm hDm hDy rfl
    hO1 hO3 hbig hl40
  have hΦ0 := s158y_Phi_nonneg (n := n) (nO := s158yO n) (y := s158y n) (a := s158a n)
    (m := s158m n) (D := s158yD n) (b0 := s158m n / 2)
    (K := (s158yE2 (s158y n) (s158a n) (s158m n) ^ 2)⁻¹) (by positivity : (0 : ℝ) ≤ s158m n)
  have heq : 1 - s158yε L = (1 - 1 / L) ^ 2 / s158yU L := by unfold s158yε; ring
  change 1 - s158yε L ≤ _
  rw [heq]
  refine le_trans ?_ key
  have h1L : 0 ≤ 1 - 1 / L := by linarith
  have hη1 : 1 - 1 / L ≤ 1 - s158yη n := by linarith
  have hM0 : 0 < ((((s158yD n * s158s n ^ s158yD n) ^ 2 : ℕ) : ℝ)) := by
    have : 0 < s158s n ^ s158yD n := by positivity
    have : 0 < s158yD n := by omega
    positivity
  have hden : (1 - 1 / L) * (1 - 1 / L) ^ 2 ≤
      s158yE2 (s158y n) (s158a n) (s158m n) ^ (2 * (s158y n + s158a n + s158m n)) *
        (1 - s158yη n) ^ 2 :=
    mul_le_mul hE2N (pow_le_pow_left₀ h1L hη1 2) (sq_nonneg _) (pow_nonneg hE2.1.le _)
  have hden0 : 0 < (1 - 1 / L) * (1 - 1 / L) ^ 2 := by
    have : 0 < 1 - 1 / L := by linarith
    positivity
  refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h1L (by linarith) 2) ?_ ?_
  · have : 0 < (((((s158yD n * s158s n ^ s158yD n) ^ 2 : ℕ) : ℝ))) / s158yElow n :=
      div_pos hM0 hE0
    have : 0 ≤ s158yΦ n (s158yO n) (s158y n) (s158a n) (s158m n) (s158yD n) (s158m n / 2)
        (s158yE2 (s158y n) (s158a n) (s158m n) ^ 2)⁻¹ (s158m n) /
        (s158yE2 (s158y n) (s158a n) (s158m n) ^ (2 * (s158y n + s158a n + s158m n)) *
          (1 - s158yη n) ^ 2) :=
      div_nonneg hΦ0 (mul_nonneg (pow_nonneg hE2.1.le _) (sq_nonneg _))
    linarith
  · unfold s158yU
    exact add_le_add hME (div_le_div₀ (by positivity) hΦ hden0 hden)

end Modal.Random
