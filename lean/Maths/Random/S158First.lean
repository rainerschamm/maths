import Maths.Random.S158Prob
import Maths.Random.S138Elow

/-!
# S158, part 4: the sizes and the first moment of the cores

* `s158_sizes`: the size facts; in particular `y = c` or `y + 1 = c` (from the two windows
  `√2L/2 ≤ n 2^{-y} ≤ √2L` and `L/2 ≤ n 2^{-c} ≤ L`).
* `s158_main`: with `β = n 2^{-c}/L` and `γ = n 2^{-k}/L` (so `γ = 2β`, `β ∈ [1/√2, 1]` if
  `y = c`, and `γ = 4β`, `β ∈ [1/2, 1/√2]` if `y + 1 = c`), the exponent per `L`,
  `2(1 + ln γ) - γ - 2β + (8/5)(1 + ln β - ln(8/5))`, is at least `1/20` (the book's
  computation, with `s = 8L/5`; numerically the minimum is about `0.125`).
* `s158_E1`: `E_low` (with `ι = 1`) is at least `e^{L/20 - 45(1 + ln L)}`: the factors
  `C(n,k) 2^{-k·k}`, `C(n,c) 2^{-k·c}` (`n 2^{-k} = γL`), `C(n,s) 2^{-c·s}` (`n 2^{-c} = βL`),
  each by `s062_T_ge`, and `e₀ⁿ ≥ e^{-γL - 2βL - 1}`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## Sizes -/

/-- `t = k + c + s`. -/
noncomputable def s158t (n : ℕ) : ℕ := s158k n + s158c n + s158s n

/-- `|A| = k·k + k·c + c·s`. -/
noncomputable def s158α (n : ℕ) : ℕ := s158k n * s158k n + s158k n * s158c n + s158c n * s158s n

lemma s158_sizes : ∀ᶠ n : ℕ in atTop,
    128 ≤ s059L n ∧ 1 ≤ n ∧ 64 * s059L n ^ 3 ≤ n ∧
    2 ≤ s158y n ∧ (s158y n : ℝ) + 1 ≤ s059L n ∧
    s059L n - 2 * (1 + Real.log (s059L n)) ≤ s158y n ∧
    √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s158y n ∧ (n : ℝ) * (1 / 2 : ℝ) ^ s158y n ≤ √2 * s059L n ∧
    1 ≤ s158c n ∧ (s158c n : ℝ) ≤ s059L n ∧
    s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s158c n ∧ (n : ℝ) * (1 / 2 : ℝ) ^ s158c n ≤ s059L n ∧
    (s158y n = s158c n ∨ s158y n + 1 = s158c n) ∧
    8 / 5 * s059L n ≤ s158s n ∧ (s158s n : ℝ) < 8 / 5 * s059L n + 1 ∧
    s059L n ≤ s158m n ∧ (s158m n : ℝ) < s059L n + 1 := by
  have hw : ∀ᶠ n : ℕ in atTop, 2 ≤ s059L n ∧
      Real.log (s059L n) ≤ 0 + 1 * Real.log (s059L n) := by
    filter_upwards [s059_tendsto_L.eventually_ge_atTop 2] with n hL
    exact ⟨hL, by linarith⟩
  filter_upwards [s138_sizes, s062_cw_facts (fun n => s059L n) 0 1 hw] with n hs hc
  obtain ⟨hL, hn, hnL, hr2, hr1L, hr3, c4, c5, -, -, -, -, -, -, -, -, -⟩ := hs
  obtain ⟨hc1, hcL, -, hc4, hc5⟩ := hc
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  change 2 ≤ s158y n at hr2
  change (s158y n : ℝ) + 1 ≤ s059L n at hr1L
  change s059L n - 2 * (1 + Real.log (s059L n)) ≤ s158y n at hr3
  change √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s158y n at c4
  change (n : ℝ) * (1 / 2 : ℝ) ^ s158y n ≤ √2 * s059L n at c5
  change s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s158c n at hc4
  change (n : ℝ) * (1 / 2 : ℝ) ^ s158c n ≤ s059L n at hc5
  have hL0 : 0 < s059L n := by linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hrel : s158y n = s158c n ∨ s158y n + 1 = s158c n := by
    rcases lt_trichotomy (s158y n) (s158c n) with h | h | h
    · by_contra hno
      have h2 : s158y n + 2 ≤ s158c n := by omega
      have hp : (1 / 2 : ℝ) ^ s158c n ≤ (1 / 2 : ℝ) ^ (s158y n + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
      rw [pow_add] at hp
      have := mul_le_mul_of_nonneg_left hp hn0
      nlinarith
    · exact Or.inl h
    · have h2 : s158c n + 1 ≤ s158y n := h
      have hp : (1 / 2 : ℝ) ^ s158y n ≤ (1 / 2 : ℝ) ^ (s158c n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
      rw [pow_add] at hp
      have := mul_le_mul_of_nonneg_left hp hn0
      nlinarith
  refine ⟨hL, hn, hnL, hr2, hr1L, hr3, c4, c5, hc1, hcL, hc4, hc5, hrel,
    Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity), Nat.le_ceil _,
    Nat.ceil_lt_add_one (by positivity)⟩

/-! ## The exponent -/

lemma s158_log85 : Real.log (8 / 5) ≤ Real.log 2 - 1 / 5 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
  rw [show (8 / 5 : ℝ) = 2 * (4 / 5) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

/-- **The exponent per `L`.** -/
lemma s158_main {β γ : ℝ}
    (h : (γ = 2 * β ∧ √2 / 2 ≤ β ∧ β ≤ 1) ∨ (γ = 4 * β ∧ 1 / 2 ≤ β ∧ β ≤ √2 / 2)) :
    1 / 20 ≤ 2 * (1 + Real.log γ) - γ - 2 * β + 8 / 5 * (1 + Real.log β - Real.log (8 / 5)) := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have h85 := s158_log85
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have hβ : 0 < β := by linarith
    rw [Real.log_mul (by norm_num) hβ.ne']
    have hm := s062_g_min (a := 10 / 9) (by norm_num) (by positivity) h1 h2
    rw [e1, Real.log_one] at hm
    have hmin : min (1 + -(Real.log 2 / 2) - 10 / 9 * (√2 / 2)) (1 + 0 - 10 / 9 * 1) =
        1 + -(Real.log 2 / 2) - 10 / 9 * (√2 / 2) := min_eq_left (by linarith)
    rw [hmin] at hm
    linarith
  · have hβ : 0 < β := by linarith
    rw [Real.log_mul (by norm_num) hβ.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have hm := s062_g_min (a := 5 / 3) (by norm_num) (by norm_num) h1 h2
    rw [e1, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hm
    have hmin : min (1 + -Real.log 2 - 5 / 3 * 2⁻¹) (1 + -(Real.log 2 / 2) - 5 / 3 * (√2 / 2)) =
        1 + -Real.log 2 - 5 / 3 * 2⁻¹ := min_eq_left (by linarith)
    rw [hmin] at hm
    push_cast
    linarith

/-! ## The first moment -/

lemma s158_e0 (n : ℕ) : s062e0 (1 - 1 / 2) (s158D n (s158k n) (s158c n) (s158s n) (s158y n)
    (s158a n) (s158m n)).s (s158D n (s158k n) (s158c n) (s158s n) (s158y n) (s158a n)
    (s158m n)).rq = (1 - (1 / 2 : ℝ) ^ s158k n) * (1 - (1 / 2 : ℝ) ^ s158c n) *
      (1 - (1 / 2 : ℝ) ^ s158c n) := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp [s062e0, s158D, s158rq, Fin.prod_univ_three]

lemma s158_tsum (n : ℕ) : ∑ a, (s158D n (s158k n) (s158c n) (s158s n) (s158y n)
    (s158a n) (s158m n)).s a = s158t n := by
  simp [s158D, s158t, Fin.sum_univ_three]

/-- `|A| = α`. -/
lemma s158_card_A {n k c s y a m : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s158D n k c s y a m).s) :
    (s120Forb s156P ω).card = k * k + k * c + c * s := by
  have hc := (s062_mem_cfg.1 hω).1
  have hd := (s062_mem_cfg.1 hω).2
  unfold s120Forb
  rw [card_biUnion]
  · rw [Fin.sum_univ_three]
    simp only [card_product, hc]
    simp [s156P, s158D]
    ring
  · intro e _ e' _ hne
    simp only [Function.onFun]
    rw [disjoint_product]
    have h3 : s156P e ≠ s156P e' := fun h => hne (s156P_inj h)
    by_cases h4 : (s156P e).1 = (s156P e').1
    · exact Or.inr (hd _ _ fun h => h3 (Prod.ext h4 h))
    · exact Or.inl (hd _ _ h4)

set_option maxHeartbeats 8000000 in
/-- **The first moment** (with `ι = 1`). -/
theorem s158_E1 : ∀ᶠ n : ℕ in atTop,
    Real.exp (1 / 20 * s059L n - 45 * (1 + Real.log (s059L n))) ≤
      s062Elow (1 / 2) (s158D n (s158k n) (s158c n) (s158s n) (s158y n) (s158a n) (s158m n))
        (s158α n) 1 := by
  filter_upwards [s158_sizes] with n hs
  obtain ⟨hL, hn, hnL, hy2, hy1L, hy3, c4, c5, hc1, hcL, hc4, hc5, hrel, hs1, hs2, -, -⟩ := hs
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  set L := s059L n
  set ℓ := Real.log L
  set k := s158k n
  set c := s158c n
  set s := s158s n
  set y := s158y n
  have hky : k + 1 = y := by simp only [k, s158k]; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hℓL : ℓ ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hk1 : 1 ≤ k := by omega
  have hkR : (k : ℝ) + 1 = y := by exact_mod_cast hky
  have hkL : (k : ℝ) ≤ L := by linarith
  have hk3 : L - 3 * (1 + ℓ) ≤ k := by linarith
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hs0 : (1 : ℝ) ≤ s := by linarith
  have hs1' : 1 ≤ s := by exact_mod_cast hs0
  set xk : ℝ := (1 / 2 : ℝ) ^ k with hxk
  set xc : ℝ := (1 / 2 : ℝ) ^ c with hxc
  set xy : ℝ := (1 / 2 : ℝ) ^ y with hxy
  have hxky : xk = 2 * xy := by
    rw [hxk, hxy, ← hky, pow_succ]; ring
  set β : ℝ := n * xc / L with hβ
  set γ : ℝ := n * xk / L with hγ
  have hnc : (n : ℝ) * xc = β * L := by rw [hβ]; field_simp
  have hnk : (n : ℝ) * xk = γ * L := by rw [hγ]; field_simp
  -- the relation
  have hcase : (γ = 2 * β ∧ √2 / 2 ≤ β ∧ β ≤ 1) ∨ (γ = 4 * β ∧ 1 / 2 ≤ β ∧ β ≤ √2 / 2) := by
    rcases hrel with e | e
    · have exy : xy = xc := by rw [hxy, hxc, e]
      left
      refine ⟨?_, ?_, ?_⟩
      · have : γ * L = 2 * β * L := by rw [← hnk, mul_assoc, ← hnc, hxky, exy]; ring
        exact mul_right_cancel₀ hL0.ne' this
      · rw [hβ, le_div_iff₀ hL0, ← exy]; linarith
      · rw [hβ, div_le_iff₀ hL0]; linarith
    · have exy : xy = 2 * xc := by rw [hxy, hxc, ← e, pow_succ]; ring
      right
      refine ⟨?_, ?_, ?_⟩
      · have : γ * L = 4 * β * L := by rw [← hnk, mul_assoc, ← hnc, hxky, exy]; ring
        exact mul_right_cancel₀ hL0.ne' this
      · rw [hβ, le_div_iff₀ hL0]; linarith
      · rw [hβ, div_le_iff₀ hL0]
        have : (n : ℝ) * xy ≤ √2 * L := c5
        rw [exy] at this; linarith
  have hmain := s158_main hcase
  have hβ1 : 1 / 2 ≤ β := by rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith
  have hβ2 : β ≤ 1 := by rcases hcase with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> linarith
  have hγ1 : √2 ≤ γ := by rcases hcase with ⟨e, h, -⟩ | ⟨e, h, -⟩ <;> rw [e] <;> linarith
  have hγ2 : γ ≤ 2 * √2 := by rcases hcase with ⟨e, -, h⟩ | ⟨e, -, h⟩ <;> rw [e] <;> linarith
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := by linarith
  have hlγ1 : 0 ≤ Real.log γ := Real.log_nonneg (by linarith)
  have hlγ2 : Real.log γ ≤ 2 := by
    have := Real.log_le_sub_one_of_pos hγ0; linarith
  have hlβ1 : -Real.log 2 ≤ Real.log β := by
    rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
  have hlβ2 : Real.log β ≤ 0 := Real.log_nonpos hβ0.le hβ2
  have h85 := s158_log85
  have h85' : 0 ≤ Real.log (8 / 5) := Real.log_nonneg (by norm_num)
  -- sizes for the binomials
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ 2 * L → 2 * s ^ 2 ≤ n := fun s hs => by
    have : (2 * s ^ 2 : ℝ) ≤ n := by
      have h1 : (s : ℝ) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      have h2 : L ^ 2 ≤ L ^ 3 := by nlinarith
      nlinarith
    exact_mod_cast this
  have hs2L : (s : ℝ) ≤ 2 * L := by linarith
  have F1 := s062_T_ge (n := n) (s := k) (x := xk) (ρ := γ) (L := L) (by positivity) hk1
    (hsn k (by linarith)) hγ0 hnk hkL
  have F2 := s062_T_ge (n := n) (s := c) (x := xk) (ρ := γ) (L := L) (by positivity) hc1
    (hsn c (by linarith)) hγ0 hnk hcL
  have hsR0 : (0 : ℝ) < s := by linarith
  have F3 := s062_T_ge (n := n) (s := s) (x := xc) (ρ := β * L / s) (L := s) (by positivity)
    hs1' (hsn s hs2L) (by positivity) (by rw [hnc]; field_simp) le_rfl
  -- the factor of `R`
  set X := 1 + Real.log β - Real.log (8 / 5)
  have hR : 8 / 5 * L * X - 3 ≤ s * (1 + Real.log (β * L / s)) := by
    have e : Real.log (β * L / s) = Real.log β - Real.log (8 / 5) -
        Real.log ((s : ℝ) / (8 / 5 * L)) := by
      rw [Real.log_div (by positivity) hsR0.ne', Real.log_mul hβ0.ne' hL0.ne',
        Real.log_div hsR0.ne' (by positivity), Real.log_mul (by norm_num) hL0.ne']
      ring
    have hz := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / (8 / 5 * L) by positivity)
    have hz' : (s : ℝ) / (8 / 5 * L) - 1 ≤ 5 / (8 * L) := by
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hX1 : -1 ≤ X := by simp only [X]; linarith
    have h5 : (s : ℝ) * (5 / (8 * L)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    rw [e]
    have hlz : Real.log ((s : ℝ) / (8 / 5 * L)) ≤ 5 / (8 * L) := hz.trans hz'
    have hd : 0 ≤ (s : ℝ) - 8 / 5 * L := by linarith
    have hd1 : (s : ℝ) - 8 / 5 * L ≤ 1 := by linarith
    have : (s : ℝ) * Real.log ((s : ℝ) / (8 / 5 * L)) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hlz hsR0.le).trans h5
    have hsX : 8 / 5 * L * X - 1 ≤ s * X := by
      nlinarith [mul_nonneg hd (by linarith : 0 ≤ X + 1)]
    have e2 : (s : ℝ) * (1 + (Real.log β - Real.log (8 / 5) -
        Real.log ((s : ℝ) / (8 / 5 * L)))) = s * X - s * Real.log ((s : ℝ) / (8 / 5 * L)) := by
      simp only [X]; ring
    rw [e2]; linarith
  -- `e₀ⁿ`
  have hL3 : 6 * L ≤ 64 * L ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hL0.le hL0.le) (by linarith : (0 : ℝ) ≤ L - 1)]
  have hγL : γ * L ≤ 3 * L := by nlinarith
  have hβL : β * L ≤ L := by nlinarith
  have hxk2 : xk ≤ 1 / 2 := by
    have : (n : ℝ) * xk ≤ n * (1 / 2) := by rw [hnk]; linarith
    exact le_of_mul_le_mul_left this hn0
  have hxc2 : xc ≤ 1 / 2 := by
    have : (n : ℝ) * xc ≤ n * (1 / 2) := by rw [hnc]; linarith
    exact le_of_mul_le_mul_left this hn0
  have ek := s062_one_sub_pow_ge' (x := xk) (by positivity) hxk2 n
  have ec := s062_one_sub_pow_ge' (x := xc) (by positivity) hxc2 n
  have hsq : (n : ℝ) * (2 * xk ^ 2) + 2 * (n * (2 * xc ^ 2)) ≤ 1 := by
    have a1 : (n : ℝ) * ((n : ℝ) * xk ^ 2) = (γ * L) ^ 2 := by rw [← hnk]; ring
    have a2 : (n : ℝ) * ((n : ℝ) * xc ^ 2) = (β * L) ^ 2 := by rw [← hnc]; ring
    have b1 : (γ * L) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hγL 2
    have b2 : (β * L) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hβL 2
    have hL2 : 180 * L ^ 2 ≤ 64 * L ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hL0.le hL0.le) (by linarith : (0 : ℝ) ≤ 64 * L - 180)]
    have c1 : (n : ℝ) * ((n : ℝ) * xk ^ 2 * 20) ≤ n * 1 := by
      rw [show (n : ℝ) * ((n : ℝ) * xk ^ 2 * 20) = 20 * ((n : ℝ) * ((n : ℝ) * xk ^ 2)) by ring,
        a1]
      linarith
    have c2 : (n : ℝ) * ((n : ℝ) * xc ^ 2 * 20) ≤ n * 1 := by
      rw [show (n : ℝ) * ((n : ℝ) * xc ^ 2 * 20) = 20 * ((n : ℝ) * ((n : ℝ) * xc ^ 2)) by ring,
        a2]
      linarith
    have d1 := le_of_mul_le_mul_left c1 hn0
    have d2 := le_of_mul_le_mul_left c2 hn0
    linarith
  have he0n : Real.exp (-(γ * L) - 2 * (β * L) - 1) ≤
      ((1 - xk) * (1 - xc) * (1 - xc)) ^ n := by
    simp only [mul_pow]
    calc Real.exp (-(γ * L) - 2 * (β * L) - 1)
        ≤ Real.exp (-(n * (xk + 2 * xk ^ 2))) * Real.exp (-(n * (xc + 2 * xc ^ 2))) *
            Real.exp (-(n * (xc + 2 * xc ^ 2))) := by
          simp only [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) * (xk + 2 * xk ^ 2) = γ * L + n * (2 * xk ^ 2) := by rw [← hnk]; ring
          have : (n : ℝ) * (xc + 2 * xc ^ 2) = β * L + n * (2 * xc ^ 2) := by rw [← hnc]; ring
          linarith
      _ ≤ _ := by
          have h1 : 0 ≤ 1 - xk := by linarith
          have h2 : 0 ≤ 1 - xc := by linarith
          gcongr
  -- assembling
  set D := s158D n k c s y (s158a n) (s158m n)
  have hE0 : s062e0 (1 - 1 / 2) D.s D.rq = (1 - xk) * (1 - xc) * (1 - xc) := s158_e0 n
  have hsum : ∑ a, D.s a = s158t n := s158_tsum n
  have hcfg := s062_card_cfg_ge D.s hn
  have hsumR : ∑ a, (D.s a : ℝ) = ((s158t n : ℕ) : ℝ) := by
    rw [← hsum]; push_cast; rfl
  have htL : ((s158t n : ℕ) : ℝ) ≤ 5 * L := by
    simp only [s158t]; push_cast; linarith
  have hfr : 1 / 2 ≤ 1 - (∑ a, (D.s a : ℝ)) ^ 2 / n := by
    rw [hsumR]
    have h0 : (0 : ℝ) ≤ ((s158t n : ℕ) : ℝ) := by positivity
    have h1 : ((s158t n : ℕ) : ℝ) ^ 2 ≤ (5 * L) ^ 2 := pow_le_pow_left₀ h0 htL 2
    have h2 : (5 * L) ^ 2 * 2 ≤ 64 * L ^ 3 := by nlinarith
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  have hPc : ∏ a, (n.choose (D.s a) : ℝ) = (n.choose k : ℝ) * n.choose c * n.choose s := by
    simp [D, s158D, Fin.prod_univ_three]
  have hprod : (∏ a, (n.choose (D.s a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s158α n =
      ((n.choose k : ℝ) * xk ^ k) * ((n.choose c : ℝ) * xk ^ c) * ((n.choose s : ℝ) * xc ^ s) := by
    have e2 : (1 - 1 / 2 : ℝ) ^ s158α n = xk ^ k * xk ^ c * xc ^ s := by
      rw [hxk, hxc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      rfl
    rw [hPc, e2]; ring
  have hιe : (1 - 1 / 2 : ℝ) ^ s158α n * 1 * s062e0 (1 - 1 / 2) D.s D.rq ^ n ≤
      (1 - 1 / 2 : ℝ) ^ s158α n * 1 * s062e0 (1 - 1 / 2) D.s D.rq ^ (n - ∑ a, D.s a) := by
    have h0 := s062e0_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) D.s D.rq
    have h1 := s062e0_le_one (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) D.s D.rq
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (Nat.sub_le _ _))
      (by positivity)
  -- the exponent
  have hlg1 := s121_lg (s := (k : ℝ)) (L := L) (by exact_mod_cast hk1) (by linarith) hkL
  have hlg2 := s121_lg (s := (c : ℝ)) (L := L) hcR (by linarith) hcL
  have hlg3 : Real.log (2 * Real.exp 1 * s) ≤ 4 + ℓ := by
    have h1 : Real.log (2 * Real.exp 1 * s) ≤ Real.log (2 * (2 * Real.exp 1 * (L + 1))) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
    rw [Real.log_mul (x := 2) (y := 2 * Real.exp 1 * (L + 1)) (by norm_num) (by positivity)]
      at h1
    have h2 : Real.log (2 * Real.exp 1 * (L + 1)) ≤ 3 + ℓ := s062_Lg_le (by linarith)
    linarith
  have hg0 : (0 : ℝ) ≤ 1 + Real.log γ := by linarith
  have hg3 : 3 * (1 + ℓ) * (1 + Real.log γ) ≤ 3 * (1 + ℓ) * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hkγ : L * (1 + Real.log γ) - 9 * (1 + ℓ) ≤ k * (1 + Real.log γ) := by
    have h1 := mul_le_mul_of_nonneg_right hk3 hg0
    linarith
  have hcγ : L * (1 + Real.log γ) - 9 * (1 + ℓ) ≤ c * (1 + Real.log γ) := by
    have hc3 : L - 3 * (1 + ℓ) ≤ c := by
      rcases hrel with e | e
      · have : (c : ℝ) = y := by rw [show c = y from e.symm]
        linarith
      · have : (c : ℝ) = y + 1 := by rw [show c = y + 1 from e.symm]; push_cast; ring
        linarith
    have h1 := mul_le_mul_of_nonneg_right hc3 hg0
    linarith
  set Y := (k * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * k)) +
    (c * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * c)) +
    (s * (1 + Real.log (β * L / s)) - Real.log (2 * Real.exp 1 * s)) +
    (-(γ * L) - 2 * (β * L) - 1)
  have hY : 1 / 20 * L - 45 * (1 + ℓ) + Real.log 4 ≤ Y := by
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm2 : L * (1 / 20) ≤ L * (2 * (1 + Real.log γ) - γ - 2 * β + 8 / 5 * X) :=
      mul_le_mul_of_nonneg_left hmain hL0.le
    simp only [Y]
    simp only [X] at hR hm2
    linarith
  have hexpY : Real.exp Y = Real.exp (k * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * k)) *
      Real.exp (c * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * c)) *
      Real.exp (s * (1 + Real.log (β * L / s)) - Real.log (2 * Real.exp 1 * s)) *
      Real.exp (-(γ * L) - 2 * (β * L) - 1) := by
    simp only [Y, Real.exp_add]
  have hP : Real.exp Y ≤ ((n.choose k : ℝ) * xk ^ k) * ((n.choose c : ℝ) * xk ^ c) *
      ((n.choose s : ℝ) * xc ^ s) * s062e0 (1 - 1 / 2) D.s D.rq ^ n := by
    rw [hexpY, hE0]
    gcongr
  have he00 : (0 : ℝ) ≤ s062e0 (1 - 1 / 2) D.s D.rq ^ n :=
    pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _
  unfold s062Elow
  calc Real.exp (1 / 20 * L - 45 * (1 + ℓ))
      = 1 / 4 * Real.exp (1 / 20 * L - 45 * (1 + ℓ) + Real.log 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
    _ ≤ 1 / 4 * Real.exp Y := by gcongr
    _ ≤ (1 / 2) * ((∏ a, (n.choose (D.s a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s158α n *
          s062e0 (1 - 1 / 2) D.s D.rq ^ n) := by
        rw [hprod]; nlinarith [Real.exp_pos Y]
    _ ≤ (1 - (∑ a, (D.s a : ℝ)) ^ 2 / n) *
          ((∏ a, (n.choose (D.s a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s158α n *
          s062e0 (1 - 1 / 2) D.s D.rq ^ n) := by
        gcongr
    _ = ((∏ a, (n.choose (D.s a) : ℝ)) * (1 - (∑ a, (D.s a : ℝ)) ^ 2 / n)) *
          ((1 - 1 / 2 : ℝ) ^ s158α n * 1 * s062e0 (1 - 1 / 2) D.s D.rq ^ n) := by ring
    _ ≤ ((s062Cfg n D.s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s158α n * 1 *
          s062e0 (1 - 1 / 2) D.s D.rq ^ (n - ∑ a, D.s a)) := by
        gcongr

end Modal.Random
