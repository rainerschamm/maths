import Maths.Random.S179BFar

/-!
# S179B, part 6: the sizes and the first moment from below

`L = log₂ n`. **Our sizes** (we choose them; the book has `λ = n 2^{-b}/L ∈ (0.8, 1.6]` and
`μ = n 2^{-c} ∈ (z/√2, √2 z]`):
* `k = c = s077bK n` (`s184kc (1/2)`): `U = n 2^{-k} ∈ (√2 L, 2√2 L]`, so `μ = n 2^{-c} = U`;
* `b = s179bB n = s184kc (-1/2) n`: `λ = n 2^{-b} ∈ (L/√2, √2 L]`;
* `w = |P_w| = ⌈L⌉ + 1` (`n 2^{-w} ≤ 1/2`), `d = ⌈L⌉`, `|D| = 2d` (`n 2^{-d} ≤ 1`);
* `z = b + w ∈ [2L - log₂ L + 1/2, 2L + 2]`;
* `i₁ = ⌊L/50⌋` (far pairs), `m₀ = ⌈2 log₂ L⌉` (near choices), as in `S077BSize.lean`.
`S179BFacts n` collects the facts (those of `S077BFacts n` and the window of `b`);
`s179b_facts`: they hold for large `n`.

The first moment, at a fixed `n` with `S179BFacts n` (natural logarithms, per `L`):
* `s179b_E1` (the eligible seeds, the book's `𝓔`):
  `[C(n,k) 2^{-k²}]² C(n,z) 2^{-kz} e^{-2U} ≥ e^{1.1 L}` (exponent `2Φ₁(γ) - 2 ln 2 ≥ 1.1137`,
  `Φ₁ = 2(1 + ln γ) - γ ≥ 1.25`, `s077b_phi1`);
* `s179b_E2`: `C(n,2d) 2^{-2bd} e^{-(2λ + n2^{-w} + 2 n2^{-d})} ≥ e^{-1.53 L}`
  (`2(1 + ln β - β) - 2 ln 2 ≥ -1.522` for `β = λ/L`);
* `s179b_E3`: `C(z, b) ≥ e^{0.85 L}`;
* `s179b_e0n`: `e₀^n ≥ e^{-(2U + 2λ + n2^{-w} + 2n2^{-d}) - 1}`;
* `s179b_NP0`: `N Π₀ ≥ 0.999 C(z,b) e^{-0.43 L - 1}` (the book: `E[W]/C(z,b) ≥ n^{-0.78}`; here
  `e^{-0.43 L} = n^{-0.62}`).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

noncomputable def s179bB (n : ℕ) : ℕ := s184kc (-1 / 2) n
noncomputable def s179bWn (n : ℕ) : ℕ := s077bD n + 1

/-- The facts about the sizes at one `n`. -/
structure S179BFacts (n : ℕ) : Prop where
  F : S077BFacts n
  b1 : 1 ≤ s179bB n
  bL : (s179bB n : ℝ) ≤ s059L n
  bD : s059L n - Real.logb 2 (s059L n) - 1 / 2 ≤ s179bB n
  la1 : s059L n / √2 < n * (1 / 2 : ℝ) ^ s179bB n
  la2 : (n : ℝ) * (1 / 2 : ℝ) ^ s179bB n ≤ √2 * s059L n

/-- **The sizes for large `n`.** -/
theorem s179b_facts : ∀ᶠ n : ℕ in atTop, S179BFacts n := by
  filter_upwards [s077b_facts, s184_window (-1 / 2)] with n F ⟨_, b1, bL, bD, la1, la2⟩
  rw [show s184kc (-1 / 2) n = s179bB n from rfl] at b1 bL bD la1 la2
  refine ⟨F, b1, bL, by linarith, ?_, ?_⟩
  · have e : (2 : ℝ) ^ (-1 / 2 : ℝ) = 1 / √2 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
        s077b_two_rpow_half, one_div]
    rw [e] at la1
    calc s059L n / √2 = 1 / √2 * s059L n := by ring
      _ < _ := la1
  · have e : (2 : ℝ) ^ (-1 / 2 + 1 : ℝ) = √2 := by
      rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, s077b_two_rpow_half]
    rw [e] at la2; exact la2

/-! ## Real-number lemmas -/

/-- `1 + ln β - β ≥ -0.0677` on `(1/√2, √2]`. -/
lemma s179b_g {β : ℝ} (h1 : 1 / √2 < β) (h2 : β ≤ √2) : -0.0677 ≤ 1 + Real.log β - β := by
  obtain ⟨s1, s2⟩ := s077b_sqrt2
  obtain ⟨l1, l2⟩ := s077b_l2
  have hs : 0 < √2 := by linarith
  set y := √2 * β with hy
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hy1 : 1 ≤ y := by
    rw [div_lt_iff₀ hs] at h1; simp only [hy]; nlinarith
  have hy2 : y ≤ 2 := by simp only [hy]; nlinarith
  have hβ : β = y / √2 := by rw [hy]; field_simp
  have hlog : Real.log β = Real.log y - Real.log 2 / 2 := by
    rw [hβ, Real.log_div (by linarith) hs.ne', Real.log_sqrt (by norm_num)]
  have hc := s077b_log_chord hy1 hy2
  have hyb : y / √2 ≤ y * 0.707108 := by
    rw [div_le_iff₀ hs]; nlinarith
  rw [hlog, hβ]
  nlinarith

/-- `ln(2 e x) ≤ ln 2 + 1 + ln 3 + log₂ L ≤ 3 + log₂ L` for `1 ≤ x ≤ 3L`. -/
lemma s179b_log2e {L x : ℝ} (hL : 1 ≤ L) (hx1 : 1 ≤ x) (hx : x ≤ 3 * L) :
    Real.log (2 * Real.exp 1 * x) ≤ 3 + Real.logb 2 L := by
  rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp]
  have h1 : Real.log x ≤ Real.log (3 * L) := Real.log_le_log (by linarith) hx
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hl2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  have hl3 : Real.log 3 ≤ 1.12 := by
    have h15 : Real.log 1.5 ≤ 0.42 :=
      s077b_log_le_of_exp (by norm_num) (by norm_num) (by norm_num)
    have e : Real.log 3 = Real.log 2 + Real.log 1.5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlL : Real.log L ≤ Real.logb 2 L := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith
  linarith

/-- `C(n, s) x^s ≥ e^{s (1 + ln(n x / s)) - ln(2 e s)}` when `2 s² ≤ n`. -/
lemma s179b_choose_exp {n s : ℕ} {x : ℝ} (hx : 0 < (n : ℝ) * x) (hs : 1 ≤ s)
    (hsn : 2 * s ^ 2 ≤ n) :
    Real.exp (s * (1 + Real.log (n * x / s)) - Real.log (2 * Real.exp 1 * s)) ≤
      (n.choose s : ℝ) * x ^ s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hx0 : 0 ≤ x := by
    by_contra h; push Not at h; nlinarith
  refine le_trans (le_of_eq ?_) (s062_choose_pow_ge hx0 hs hsn)
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  congr 1
  rw [Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by positivity)]
  congr 1; ring

/-- The arithmetic of `s179b_E1`. -/
lemma s179b_E1_core {L γ U z l A1 A2 lz : ℝ} (hL : 4096 ≤ L) (hγ1 : √2 < γ)
    (hγ2 : γ ≤ 2 * √2) (hUγ : U = γ * L) (hz0 : 0 < z) (hzge : 2 * L - l ≤ z) (hl0 : 0 ≤ l)
    (hlg : l + 1 ≤ L / 10000) (hlz : Real.log γ - Real.log 2 - 1 / L ≤ lz)
    (hA1 : A1 ≤ 3 + l) (hA2 : A2 ≤ 3 + l) :
    1.1 * L ≤ (L * (1 + Real.log γ) - (l + 3 / 2) * 3 - A1) +
      (L * (1 + Real.log γ) - (l + 3 / 2) * 3 - A1) + (z * (1 + lz) - A2) + -(2 * U) := by
  obtain ⟨s1, s2⟩ := s077b_sqrt2
  obtain ⟨l1, l2⟩ := s077b_l2
  have hΦ1 := s077b_phi1 hγ1 hγ2
  have hγ0 : 0 < γ := by linarith
  have hlγ1 : Real.log 2 / 2 < Real.log γ := by
    rw [← Real.log_sqrt (by norm_num)]; exact Real.log_lt_log (by positivity) hγ1
  have hlγ2 : Real.log γ ≤ γ - 1 := Real.log_le_sub_one_of_pos hγ0
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : 1 / L ≤ 0.001 := by rw [div_le_iff₀ hL0]; linarith
  have hL10 : 0 ≤ 1 / L := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + Real.log γ - Real.log 2 - 1 / L := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; linarith
  have hQ2 : Q ≤ 2.83 := by rw [hQ]; linarith
  have hzQ : (2 * L - l) * Q ≤ z * (1 + lz) := by
    have h1 : (2 * L - l) * Q ≤ z * Q := mul_le_mul_of_nonneg_right hzge hQ0
    have h2 : z * Q ≤ z * (1 + lz) := mul_le_mul_of_nonneg_left (by rw [hQ] at *; linarith)
      hz0.le
    linarith
  have hlQ : l * Q ≤ 2.83 * l := by nlinarith
  have e2LQ : 2 * L * Q = 2 * L * (1 + Real.log γ - Real.log 2) - 2 := by
    rw [hQ]; field_simp
  have hP1 := mul_le_mul_of_nonneg_left hΦ1 hL0.le
  have hL2 : L * Real.log 2 ≤ L * 0.6931471808 := mul_le_mul_of_nonneg_left l2.le hL0.le
  rw [hUγ]
  nlinarith

/-- The arithmetic of `s179b_E2`. -/
lemma s179b_E2_core {L β D X l A pw ν : ℝ} (hL : 4096 ≤ L)
    (hg : -0.0677 ≤ 1 + Real.log β - β) (hX0 : -1 ≤ X)
    (hX1 : 1 + Real.log β - Real.log 2 - 1 / L ≤ X) (hDge : 2 * L ≤ D) (hDle : D ≤ 2 * L + 2)
    (hl0 : 0 ≤ l) (hlg : l + 1 ≤ L / 10000) (hA : A ≤ 3 + l) (hpw : pw ≤ 1 / 2) (hν : ν ≤ 1) :
    -1.53 * L ≤ D * X - A + -(2 * (β * L) + pw + 2 * ν) := by
  obtain ⟨l1, l2⟩ := s077b_l2
  have hL0 : (0 : ℝ) < L := by linarith
  have h1 : (D - 2 * L) * (-1) ≤ (D - 2 * L) * X := mul_le_mul_of_nonneg_left hX0 (by linarith)
  have h2 : 2 * L * (1 + Real.log β - Real.log 2 - 1 / L) ≤ 2 * L * X :=
    mul_le_mul_of_nonneg_left hX1 (by linarith)
  have e : 2 * L * (1 + Real.log β - Real.log 2 - 1 / L) =
      2 * L * (1 + Real.log β - Real.log 2) - 2 := by field_simp
  have hP := mul_le_mul_of_nonneg_left hg hL0.le
  have hL2 : L * Real.log 2 ≤ L * 0.6931471808 := mul_le_mul_of_nonneg_left l2.le hL0.le
  nlinarith

/-! ## The first moment at our sizes -/

/-- `t = 2k + b + w + 2d`. -/
noncomputable def s179bT (n : ℕ) : ℕ :=
  s179bt (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n)

variable {n : ℕ}

section facts

variable (G : S179BFacts n)
include G

lemma s179b_L0 : 4096 ≤ s059L n := G.F.L1

lemma s179b_w_ge : s059L n + 1 ≤ (s179bWn n : ℝ) := by
  simp only [s179bWn]; push_cast; linarith [G.F.d1]

lemma s179b_w_le : (s179bWn n : ℝ) < s059L n + 2 := by
  simp only [s179bWn]; push_cast; linarith [G.F.d2]

lemma s179b_z_ge : 2 * s059L n - Real.logb 2 (s059L n) + 1 / 2 ≤
    ((s179bB n + s179bWn n : ℕ) : ℝ) := by
  push_cast; linarith [G.bD, s179b_w_ge G]

lemma s179b_z_le : ((s179bB n + s179bWn n : ℕ) : ℝ) ≤ 2 * s059L n + 2 := by
  push_cast; linarith [G.bL, s179b_w_le G]

lemma s179b_nqw : (n : ℝ) * (1 / 2 : ℝ) ^ s179bWn n ≤ 1 / 2 := by
  have := s077b_nx_le G.F (s077bD n) G.F.d1
  simp only [s179bWn, pow_succ]
  nlinarith

lemma s179b_t_le : ((s179bT n : ℕ) : ℝ) ≤ 7 * s059L n := by
  have := G.F.L1
  simp only [s179bT, s179bt]; push_cast
  linarith [G.F.kL, G.bL, s179b_w_le G, G.F.d2]

lemma s179b_2sq (j : ℕ) (hj : (j : ℝ) ≤ 3 * s059L n) : 2 * j ^ 2 ≤ n := by
  have hL : 4096 ≤ s059L n := G.F.L1
  have hc := G.F.cube
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : (j : ℝ) ^ 2 ≤ 9 * s059L n ^ 2 := by nlinarith
  have h2 : 18 * s059L n ^ 2 ≤ 10 ^ 6 * s059L n ^ 3 := by nlinarith
  have : (2 * j ^ 2 : ℝ) ≤ n := by nlinarith
  exact_mod_cast this

/-- **The eligible seeds**: `[C(n,k) 2^{-k²}]² C(n,z) 2^{-kz} e^{-2U} ≥ e^{1.1 L}`. -/
theorem s179b_E1 : Real.exp (1.1 * s059L n) ≤
    ((n.choose (s077bK n) : ℝ) * ((1 / 2 : ℝ) ^ s077bK n) ^ s077bK n) ^ 2 *
      ((n.choose (s179bB n + s179bWn n) : ℝ) *
        ((1 / 2 : ℝ) ^ s077bK n) ^ (s179bB n + s179bWn n)) *
      Real.exp (-(2 * (n * (1 / 2 : ℝ) ^ s077bK n))) := by
  have hL : 4096 ≤ s059L n := G.F.L1
  have hU0 : 0 < (n : ℝ) * (1 / 2 : ℝ) ^ s077bK n := by
    have := G.F.U1; have : 0 < √2 * s059L n := by positivity
    linarith
  have hz1 : 1 ≤ s179bB n + s179bWn n := by have := G.b1; omega
  have hzge := s179b_z_ge G
  have hzle := s179b_z_le G
  have hS := s077b_GS G.F
  have hZ := s179b_choose_exp (n := n) (s := s179bB n + s179bWn n)
    (x := (1 / 2 : ℝ) ^ s077bK n) hU0 hz1 (s179b_2sq G _ (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity)
    hS 2) hZ (by positivity) (by positivity)) (Real.exp_pos _).le)
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set L := s059L n with hLdef
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s077bK n with hU
  set z : ℝ := ((s179bB n + s179bWn n : ℕ) : ℝ) with hz
  have hz0 : 0 < z := by rw [hz]; exact_mod_cast hz1
  have hγ1 : √2 < U / L := by rw [lt_div_iff₀ (by linarith)]; exact G.F.U1
  have hγ2 : U / L ≤ 2 * √2 := by rw [div_le_iff₀ (by linarith)]; exact G.F.U2
  have hUγ : U = U / L * L := by field_simp
  have hγ0 : 0 < U / L := by positivity
  have hlz : Real.log (U / L) - Real.log 2 - 1 / L ≤ Real.log (U / z) := by
    have e : Real.log (U / z) = Real.log (U / L) - Real.log (z / L) := by
      rw [Real.log_div hU0.ne' hz0.ne', Real.log_div hU0.ne' (by linarith),
        Real.log_div hz0.ne' (by linarith)]; ring
    have h1 : Real.log (z / L) ≤ Real.log 2 + 1 / L := by
      have h2 : z / L ≤ 2 * (1 + 1 / L) := by
        rw [div_le_iff₀ (by linarith)]; field_simp; linarith
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by norm_num) (by positivity)] at h3
      have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / L by positivity)
      linarith
    linarith
  have hlg := s077b_lgle G.F
  have hlg0 := G.F.lgL
  have he1 := s077b_log2e G.F L (by linarith) (by linarith)
  have he2 := s179b_log2e (L := L) (x := z) (by linarith) (by rw [hz]; exact_mod_cast hz1)
    (by linarith)
  have core := s179b_E1_core (L := L) (γ := U / L) (U := U) (z := z) (l := Real.logb 2 L)
    (A1 := Real.log (2 * Real.exp 1 * L)) (A2 := Real.log (2 * Real.exp 1 * z))
    (lz := Real.log (U / z)) hL hγ1 hγ2 hUγ hz0 (by linarith) hlg0 hlg hlz he1 he2
  linarith

/-- **`D` with its requirements**: `C(n,2d) 2^{-2bd} e^{-(2λ + n2^{-w} + 2 n2^{-d})} ≥
e^{-1.53 L}`. -/
theorem s179b_E2 : Real.exp (-1.53 * s059L n) ≤
    (n.choose (2 * s077bD n) : ℝ) * ((1 / 2 : ℝ) ^ s179bB n) ^ (2 * s077bD n) *
      Real.exp (-(2 * (n * (1 / 2 : ℝ) ^ s179bB n) + n * (1 / 2 : ℝ) ^ s179bWn n +
        2 * (n * (1 / 2 : ℝ) ^ s077bD n))) := by
  have hL : 4096 ≤ s059L n := G.F.L1
  have hla0 : 0 < (n : ℝ) * (1 / 2 : ℝ) ^ s179bB n := by
    have := G.la1; have : 0 < s059L n / √2 := by positivity
    linarith
  have hD1 : 1 ≤ 2 * s077bD n := by
    have := G.F.d1; have : (1 : ℝ) ≤ s077bD n := by linarith
    have : 1 ≤ s077bD n := by exact_mod_cast this
    omega
  have hDge : 2 * s059L n ≤ ((2 * s077bD n : ℕ) : ℝ) := by push_cast; linarith [G.F.d1]
  have hDle : ((2 * s077bD n : ℕ) : ℝ) ≤ 2 * s059L n + 2 := by push_cast; linarith [G.F.d2]
  have hC := s179b_choose_exp (n := n) (s := 2 * s077bD n) (x := (1 / 2 : ℝ) ^ s179bB n) hla0
    hD1 (s179b_2sq G _ (by linarith))
  have hw := s179b_nqw G
  have hν := s077b_nx_le G.F (s077bD n) G.F.d1
  have hlg := s077b_lgle G.F
  have hlg0 := G.F.lgL
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set L := s059L n with hLdef
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ s179bB n with hla
  set D : ℝ := ((2 * s077bD n : ℕ) : ℝ) with hD
  have hD0 : (0 : ℝ) < D := by linarith
  set β := la / L with hβ
  have hβ1 : 1 / √2 < β := by
    rw [hβ, lt_div_iff₀ (by linarith)]
    calc 1 / √2 * L = L / √2 := by ring
      _ < la := G.la1
  have hβ2 : β ≤ √2 := by rw [hβ, div_le_iff₀ (by linarith)]; exact G.la2
  have hg := s179b_g hβ1 hβ2
  have hlaβ : la = β * L := by rw [hβ]; field_simp
  have hβ0 : 0 < β := by
    have : (0 : ℝ) < 1 / √2 := by positivity
    linarith
  have hlD : Real.log (la / D) = Real.log β - Real.log (D / L) := by
    rw [hlaβ, Real.log_div (by positivity) hD0.ne', Real.log_mul hβ0.ne' (by linarith),
      Real.log_div hD0.ne' (by linarith)]; ring
  have hDL1 : Real.log 2 ≤ Real.log (D / L) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ (by linarith)]; linarith
  have hDL2 : Real.log (D / L) ≤ Real.log 2 + 1 / L := by
    have h2 : D / L ≤ 2 * (1 + 1 / L) := by
      rw [div_le_iff₀ (by linarith)]; field_simp; linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / L by positivity)
    linarith
  have hL1 : 1 / L ≤ 0.001 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hlβ : 1 - β⁻¹ ≤ Real.log β := Real.one_sub_inv_le_log_of_pos hβ0
  have hβinv : β⁻¹ < √2 := by
    rw [inv_lt_comm₀ hβ0 (by positivity)]
    calc (√2)⁻¹ = 1 / √2 := by ring
      _ < β := hβ1
  obtain ⟨s1, s2⟩ := s077b_sqrt2
  obtain ⟨l1, l2⟩ := s077b_l2
  have hX0 : -1 ≤ 1 + Real.log (la / D) := by rw [hlD]; linarith
  have hX1 : 1 + Real.log β - Real.log 2 - 1 / L ≤ 1 + Real.log (la / D) := by
    rw [hlD]; linarith
  have he := s179b_log2e (L := L) (x := D) (by linarith) (by rw [hD]; exact_mod_cast hD1)
    (by linarith)
  have core := s179b_E2_core (L := L) (β := β) (D := D) (X := 1 + Real.log (la / D))
    (l := Real.logb 2 L) (A := Real.log (2 * Real.exp 1 * D))
    (pw := (n : ℝ) * (1 / 2 : ℝ) ^ s179bWn n) (ν := (n : ℝ) * (1 / 2 : ℝ) ^ s077bD n)
    hL hg hX0 hX1 hDge hDle hlg0 hlg he hw hν
  linarith [hlaβ]

/-- **The choices**: `C(z, b) ≥ e^{0.85 L}`. -/
theorem s179b_E3 : Real.exp (0.85 * s059L n) ≤
    ((s179bB n + s179bWn n).choose (s179bB n) : ℝ) := by
  set L := s059L n with hLdef
  have hL : 4096 ≤ L := G.F.L1
  set b := s179bB n
  set w := s179bWn n
  have hw1 : 1 ≤ w := by simp only [w, s179bWn]; omega
  have h := s077b_choose_ge (b := b + w) (m := b) (by omega) (by omega)
  rw [show b + w - b = w by omega] at h
  refine le_trans ?_ h
  refine Real.exp_le_exp.2 ?_
  set l := Real.logb 2 L
  have hlg := s077b_lgle G.F
  have hlg0 : 0 ≤ l := G.F.lgL
  have hwge := s179b_w_ge G
  have hwle := s179b_w_le G
  have hb := G.bD
  have hw0 : (0 : ℝ) < w := by linarith
  have hρ : 0.9 ≤ ((b : ℝ) + 1) / w := by
    rw [le_div_iff₀ hw0]; nlinarith
  have hlog : -1 / 9 ≤ Real.log (((b : ℝ) + 1) / w) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((b : ℝ) + 1) / w by linarith)
    have h2 : (((b : ℝ) + 1) / w)⁻¹ ≤ 10 / 9 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hlr : Real.log √(w : ℝ) ≤ 1 + l := by
    rw [Real.log_sqrt hw0.le]
    have h1 : Real.log w ≤ Real.log (3 * L) := Real.log_le_log hw0 (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have hl3 : Real.log 3 ≤ 1.12 := by
      have h15 : Real.log 1.5 ≤ 0.42 :=
        s077b_log_le_of_exp (by norm_num) (by norm_num) (by norm_num)
      have e : Real.log 3 = Real.log 2 + Real.log 1.5 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have := s077b_l2.2
      linarith
    have := s077b_logL G.F
    have : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    linarith
  have hmain : (8 / 9) * (L + 1) ≤ w * (1 + Real.log (((b : ℝ) + 1) / w)) := by
    have h1 : (8 / 9) * (L + 1) ≤ (8 / 9) * w := by linarith
    have h2 : (8 / 9) * (w : ℝ) ≤ w * (1 + Real.log (((b : ℝ) + 1) / w)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hw0.le
    linarith
  linarith

/-- `e₀^n ≥ e^{-(2U + 2λ + n2^{-w} + 2 n2^{-d}) - 1}`. -/
theorem s179b_e0n : Real.exp (-(2 * (n * (1 / 2 : ℝ) ^ s077bK n) +
    2 * (n * (1 / 2 : ℝ) ^ s179bB n) + n * (1 / 2 : ℝ) ^ s179bWn n +
    2 * (n * (1 / 2 : ℝ) ^ s077bD n)) - 1) ≤
    s179bE (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n) ^ n := by
  have hL : 4096 ≤ s059L n := G.F.L1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast G.F.n1
  have hx : ∀ j : ℕ, 1 ≤ j → (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 3 * s059L n →
      Real.exp (-(n * (1 / 2 : ℝ) ^ j) - 9 * s059L n ^ 2 * 2 / n) ≤ (1 - (1 / 2 : ℝ) ^ j) ^ n := by
    intro j hj hjL
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    have h1 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hj
      simpa using this
    refine le_trans (Real.exp_le_exp.2 ?_) (s062_one_sub_pow_ge' h0 h1 n)
    have hsq : (n : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 9 * s059L n ^ 2 / n := by
      rw [le_div_iff₀ hn0]
      have : ((n : ℝ) * (1 / 2 : ℝ) ^ j) ^ 2 ≤ (3 * s059L n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hjL 2
      nlinarith
    have : 9 * s059L n ^ 2 * 2 / n = 2 * (9 * s059L n ^ 2 / n) := by ring
    rw [this]
    nlinarith
  have hU := hx _ G.F.k1 (by have := G.F.U2; have := s077b_sqrt2.2; nlinarith)
  have hB := hx _ G.b1 (by have := G.la2; have := s077b_sqrt2.2; nlinarith)
  have hW := hx (s179bWn n) (by simp only [s179bWn]; omega)
    (by have := s179b_nqw G; linarith)
  have hd1 : 1 ≤ s077bD n := by
    have := G.F.d1
    have : (1 : ℝ) ≤ s077bD n := by linarith
    exact_mod_cast this
  have hD := hx _ hd1 (by have := s077b_nx_le G.F (s077bD n) G.F.d1; linarith)
  have hsm : 7 * (9 * s059L n ^ 2 * 2 / n) ≤ 1 := by
    have := G.F.cube
    have : 126 * s059L n ^ 2 ≤ 10 ^ 6 * s059L n ^ 3 := by nlinarith
    rw [show 7 * (9 * s059L n ^ 2 * 2 / (n : ℝ)) = 126 * s059L n ^ 2 / n by ring,
      div_le_one hn0]
    linarith
  unfold s179bE
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp only [mul_pow]
  set E := 9 * s059L n ^ 2 * 2 / (n : ℝ)
  calc Real.exp (-(2 * (n * (1 / 2 : ℝ) ^ s077bK n) + 2 * (n * (1 / 2 : ℝ) ^ s179bB n) +
        n * (1 / 2 : ℝ) ^ s179bWn n + 2 * (n * (1 / 2 : ℝ) ^ s077bD n)) - 1)
      ≤ Real.exp (-(n * (1 / 2 : ℝ) ^ s077bK n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bK n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s179bB n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s179bWn n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s179bB n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bD n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bD n) - E) := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := by
        have p1 : ∀ j : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ j) ^ n := fun j => by
          have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact pow_nonneg (by linarith) _
        gcongr
        all_goals (repeat' apply mul_nonneg) <;> exact p1 _

lemma s179b_t2 : ((s179bT n : ℕ) : ℝ) ^ 2 / n ≤ 1 / 1000 := by
  have hL := G.F.L1
  have hn : (0 : ℝ) < n := by exact_mod_cast G.F.n1
  have ht := s179b_t_le G
  have hc := G.F.cube
  have ht0 : (0 : ℝ) ≤ ((s179bT n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hn]
  have h1 : ((s179bT n : ℕ) : ℝ) ^ 2 ≤ (7 * s059L n) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have h2 : s059L n ^ 2 ≤ s059L n ^ 3 := by nlinarith
  nlinarith

/-- **The number of configurations.** -/
lemma s179b_N_ge : (1 - ((s179bT n : ℕ) : ℝ) ^ 2 / n) *
    ((n.choose (s077bK n) : ℝ) * (n.choose (s077bK n) : ℝ) *
      (n.choose (s179bB n + s179bWn n) : ℝ) *
      ((s179bB n + s179bWn n).choose (s179bB n) : ℝ) * (n.choose (2 * s077bD n) : ℝ)) ≤
    ((s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n))).card :
      ℝ) := by
  have h := s062_card_cfg_ge (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n))
    G.F.n1
  rw [s179b_sum_sz_real, Fin.prod_univ_five] at h
  simp only [s179bsz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four] at h
  refine le_trans ?_ h
  have hpos : 0 ≤ 1 - ((s179bT n : ℕ) : ℝ) ^ 2 / n := by have := s179b_t2 G; linarith
  rw [mul_comm]
  have hT : ((s179bT n : ℕ) : ℝ) =
      ((s077bK n + s077bK n + s179bB n + s179bWn n + 2 * s077bD n : ℕ) : ℝ) := rfl
  rw [hT]
  refine mul_le_mul_of_nonneg_right ?_ hpos
  have hs := s077b_choose_split (n := n) (m := s179bB n) (b := s179bB n + s179bWn n)
    (by omega)
  rw [show s179bB n + s179bWn n - s179bB n = s179bWn n by omega] at hs
  have h0 : ∀ a b : ℕ, (0 : ℝ) ≤ (a.choose b : ℝ) := fun a b => Nat.cast_nonneg _
  calc (n.choose (s077bK n) : ℝ) * (n.choose (s077bK n) : ℝ) *
        (n.choose (s179bB n + s179bWn n) : ℝ) *
        ((s179bB n + s179bWn n).choose (s179bB n) : ℝ) * (n.choose (2 * s077bD n) : ℝ)
      = (n.choose (s077bK n) : ℝ) * (n.choose (s077bK n) : ℝ) *
        ((n.choose (s179bB n + s179bWn n) : ℝ) *
          ((s179bB n + s179bWn n).choose (s179bB n) : ℝ)) *
        (n.choose (2 * s077bD n) : ℝ) := by ring
    _ ≤ (n.choose (s077bK n) : ℝ) * (n.choose (s077bK n) : ℝ) *
        ((n.choose (s179bB n) : ℝ) * (n.choose (s179bWn n) : ℝ)) *
        (n.choose (2 * s077bD n) : ℝ) := by gcongr
    _ = _ := by ring

/-- **The first moment from below**: `N Π₀ ≥ 0.999 C(z,b) e^{-0.43 L - 1}`. -/
lemma s179b_NP0 : 0.999 * (((s179bB n + s179bWn n).choose (s179bB n) : ℝ) *
    Real.exp (-0.43 * s059L n - 1)) ≤
    ((s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n))).card : ℝ) *
      s179bPi0 n (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n) := by
  set k := s077bK n; set b := s179bB n; set w := s179bWn n; set d := s077bD n
  have hN := s179b_N_ge G
  have hE1 := s179b_E1 G
  have hE2 := s179b_E2 G
  have he := s179b_e0n G
  have ht := s179b_t2 G
  have hpos : 0 ≤ 1 - ((s179bT n : ℕ) : ℝ) ^ 2 / n := by linarith
  have he0 : 0 ≤ s179bE k k b w d := s179b_e0_nonneg
  have he1 : s179bE k k b w d ≤ 1 := s179b_e0_le_one
  have hnt : s179bE k k b w d ^ n ≤ s179bE k k b w d ^ (n - s179bt k k b w d) :=
    pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ b
  set pw := (n : ℝ) * (1 / 2 : ℝ) ^ w
  set ν := (n : ℝ) * (1 / 2 : ℝ) ^ d
  set X1 := ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k) ^ 2 *
    ((n.choose (b + w) : ℝ) * ((1 / 2 : ℝ) ^ k) ^ (b + w))
  set X2 := (n.choose (2 * d) : ℝ) * ((1 / 2 : ℝ) ^ b) ^ (2 * d)
  set Cz := ((b + w).choose b : ℝ)
  have hP0 : (n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) * Cz *
      (n.choose (2 * d) : ℝ) * s179bPi0 n k k b w d = X1 * Cz * X2 *
        s179bE k k b w d ^ (n - s179bt k k b w d) := by
    simp only [s179bPi0, X1, X2, s179bα]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, pow_add, pow_add, pow_add, pow_mul, pow_mul,
      pow_mul, pow_mul]
    ring
  have hX : Real.exp (1.1 * s059L n) * Cz * Real.exp (-1.53 * s059L n) * Real.exp (-1) ≤
      X1 * Cz * X2 * s179bE k k b w d ^ (n - s179bt k k b w d) := by
    have hX10 : 0 ≤ X1 := by positivity
    have h1 := mul_le_mul hE1 hE2 (by positivity) (by positivity)
    have hexp : Real.exp (-(2 * U)) * Real.exp (-(2 * la + pw + 2 * ν)) * Real.exp (-1) =
        Real.exp (-(2 * U + 2 * la + pw + 2 * ν) - 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hC : (0 : ℝ) ≤ Cz := Nat.cast_nonneg _
    calc Real.exp (1.1 * s059L n) * Cz * Real.exp (-1.53 * s059L n) * Real.exp (-1)
        = (Real.exp (1.1 * s059L n) * Real.exp (-1.53 * s059L n)) * Cz * Real.exp (-1) := by
          ring
      _ ≤ (X1 * Real.exp (-(2 * U)) * (X2 * Real.exp (-(2 * la + pw + 2 * ν)))) * Cz *
          Real.exp (-1) := by gcongr
      _ = X1 * Cz * X2 * (Real.exp (-(2 * U)) * Real.exp (-(2 * la + pw + 2 * ν)) *
          Real.exp (-1)) := by ring
      _ ≤ X1 * Cz * X2 * s179bE k k b w d ^ (n - s179bt k k b w d) := by
          rw [hexp]
          have : 0 ≤ X2 := by positivity
          exact mul_le_mul_of_nonneg_left (he.trans hnt) (by positivity)
  have hP0' : 0 ≤ s179bPi0 n k k b w d := by
    simp only [s179bPi0]; exact mul_nonneg (by positivity) (pow_nonneg he0 _)
  have e : Real.exp (1.1 * s059L n) * Cz * Real.exp (-1.53 * s059L n) * Real.exp (-1) =
      Cz * Real.exp (-0.43 * s059L n - 1) := by
    rw [mul_comm (Real.exp _), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hmain : (1 - ((s179bT n : ℕ) : ℝ) ^ 2 / n) * (Cz * Real.exp (-0.43 * s059L n - 1)) ≤
      ((s062Cfg n (s179bsz k k b w d)).card : ℝ) * s179bPi0 n k k b w d := by
    rw [← e]
    calc (1 - ((s179bT n : ℕ) : ℝ) ^ 2 / n) * (Real.exp (1.1 * s059L n) * Cz *
          Real.exp (-1.53 * s059L n) * Real.exp (-1))
        ≤ (1 - ((s179bT n : ℕ) : ℝ) ^ 2 / n) * (X1 * Cz * X2 *
            s179bE k k b w d ^ (n - s179bt k k b w d)) := mul_le_mul_of_nonneg_left hX hpos
      _ = (1 - ((s179bT n : ℕ) : ℝ) ^ 2 / n) * ((n.choose k : ℝ) * (n.choose k : ℝ) *
            (n.choose (b + w) : ℝ) * Cz * (n.choose (2 * d) : ℝ)) * s179bPi0 n k k b w d := by
          rw [← hP0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN hP0'
  have h0 : 0 ≤ Cz * Real.exp (-0.43 * s059L n - 1) := by positivity
  nlinarith

end facts

end Modal.GenSM
