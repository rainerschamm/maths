import Maths.Random.S121First

/-!
# S121, part 8: the first moment of Theorem 121 tends to infinity

`s121_Elow_ev`: `E_low ≥ e^{0.91 L - 30 (1 + ln L)}`. With `y = 2^{-r}`, `z = 2^{-(r-1)} = 2y` and
`ρ = n y / L ∈ [1/√2, √2]`:
`E_low ≥ ¼ C(n,r) z^r · C(n,r) y^r · C(n,r-1) y^{r-1} · C(n,t) z^t · e₀^n`, each factor
`C(n,s) x^s ≥ e^{s(1 + ln(n x/L)) - ln(2es)}`, `e₀^n ≥ e^{-4ρL - 1}`, and
`1.9(1 + ln 2ρ) + 2(1 + ln ρ) - 4ρ = 1.9 ln 2 + 3.9(1 + ln ρ - (40/39) ρ) ≥ 0.91` by concavity.
-/

namespace Modal.Random

open Finset Filter Topology

/-- The real inequality of the exponent. -/
lemma s121_exp {L ℓ r t a a2 ρ : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hr1 : L - 2 * (1 + ℓ) ≤ r) (_hr2 : r ≤ L) (ht1 : 9 / 10 * L - 1 ≤ t) (_ht2 : t ≤ 9 / 10 * L)
    (ga : 0 ≤ a) (ga' : a ≤ 3 / 2) (gb : 0 ≤ a2) (gb' : a2 ≤ 3)
    (hm : 91 / 100 ≤ 19 / 10 * a2 + 2 * a - 4 * ρ) :
    91 / 100 * L - 20 * (1 + ℓ) ≤ r * a2 + r * a + (r - 1) * a + t * a2 - 4 * ρ * L := by
  have h1 : 0 ≤ (r - (L - 2 * (1 + ℓ))) * a2 := mul_nonneg (by linarith) gb
  have h2 : 0 ≤ (r - (L - 2 * (1 + ℓ))) * a := mul_nonneg (by linarith) ga
  have h3 : 0 ≤ (t - (9 / 10 * L - 1)) * a2 := mul_nonneg (by linarith) gb
  have h4 : 0 ≤ L * (19 / 10 * a2 + 2 * a - 4 * ρ - 91 / 100) := mul_nonneg hL (by linarith)
  have h5 : 0 ≤ (2 * (1 + ℓ)) * (3 - a2) := mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ (2 * (1 + ℓ)) * (3 / 2 - a) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The concavity bound. -/
lemma s121_main {ρ : ℝ} (h1 : √2 / 2 ≤ ρ) (h2 : ρ ≤ √2) :
    91 / 100 ≤ 19 / 10 * (1 + Real.log (2 * ρ)) + 2 * (1 + Real.log ρ) - 4 * ρ := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hρ : 0 < ρ := by linarith
  have hm := s062_g_min (a := 40 / 39) (by norm_num) (by positivity) h1 h2
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
  rw [e1, s062_log_sqrt2] at hm
  have hm' : -(104 / 1000) ≤ 1 + Real.log ρ - 40 / 39 * ρ := by
    refine le_trans ?_ hm
    rw [le_min_iff]; constructor <;> nlinarith
  rw [Real.log_mul (by norm_num) hρ.ne']
  linarith

/-- `ln(2 e s) ≤ 3 + ln L` for `1 ≤ s ≤ L`. -/
lemma s121_lg {s : ℝ} {L : ℝ} (hs : 1 ≤ s) (hL : 1 ≤ L) (hsL : s ≤ L) :
    Real.log (2 * Real.exp 1 * s) ≤ 3 + Real.log L :=
  (Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])).trans (s062_Lg_le hL)

set_option maxHeartbeats 1600000 in
/-- **The first moment.** -/
theorem s121_Elow_ev : ∀ᶠ n : ℕ in atTop,
    Real.exp (91 / 100 * s059L n - 30 * (1 + Real.log (s059L n))) ≤
      s062Elow (1 / 2) (s121Dn n) (s121α (s121r n) (s121t n)) (s121ι n) := by
  filter_upwards [s121_sizes, s121_ι_tendsto.eventually (lt_mem_nhds
    (by norm_num : (1 / 2 : ℝ) < 1))] with n hs hι
  obtain ⟨hL, hn, hnL, hr2, hrL, hr3, c4, c5, ht1, ht1', ht2, -, -, -, -, -⟩ := hs
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n
  set r := s121r n
  set t := s121t n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r := by omega
  have hrr : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hr1' : 1 ≤ r - 1 := by omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  set y : ℝ := (1 / 2 : ℝ) ^ r with hy
  set z : ℝ := (1 / 2 : ℝ) ^ (r - 1) with hz
  have hzy : z = 2 * y := by
    rw [hy, hz, show r = r - 1 + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]; ring
  have hy0 : 0 ≤ y := by positivity
  set ρ : ℝ := n * y / L with hρ
  have hny : (n : ℝ) * y = ρ * L := by rw [hρ]; field_simp
  have hρ1 : √2 / 2 ≤ ρ := by rw [hρ, le_div_iff₀ hL0]; linarith
  have hρ2 : ρ ≤ √2 := by rw [hρ, div_le_iff₀ hL0]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hnz : (n : ℝ) * z = 2 * ρ * L := by rw [hzy]; linarith
  -- sizes
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ L → 2 * s ^ 2 ≤ n := fun s hs => by
    have : (2 * s ^ 2 : ℝ) ≤ n := by
      have h1 : (s : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      have h2 : L ^ 2 ≤ L ^ 3 := by nlinarith
      nlinarith
    exact_mod_cast this
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htL : (t : ℝ) ≤ L := by linarith
  have hr1L : ((r - 1 : ℕ) : ℝ) ≤ L := by rw [hrr]; linarith
  -- the four factors
  have FR := s062_T_ge (n := n) (s := r) (x := z) (ρ := 2 * ρ) (L := L) (by positivity)
    hr1 (hsn r hrL) (by positivity) hnz hrL
  have FQ := s062_T_ge (n := n) (s := r) (x := y) (ρ := ρ) (L := L) hy0 hr1 (hsn r hrL) hρ0
    hny hrL
  have FS := s062_T_ge (n := n) (s := r - 1) (x := y) (ρ := ρ) (L := L) hy0 hr1' (hsn _ hr1L)
    hρ0 hny hr1L
  have FT := s062_T_ge (n := n) (s := t) (x := z) (ρ := 2 * ρ) (L := L) (by positivity) ht1
    (hsn t htL) (by positivity) hnz htL
  -- `e₀ⁿ`
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hy2 : y ≤ 1 / 4 := by
    have : (n : ℝ) * y ≤ n * (1 / 4) := by nlinarith
    exact le_of_mul_le_mul_left this hn0
  have hE0 : s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq = (1 - y) * (1 - y) * (1 - z) := by
    simp only [s062e0, Fin.prod_univ_three]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    rfl
  have ey := s062_one_sub_pow_ge' hy0 (by linarith) n
  have ez := s062_one_sub_pow_ge' (x := z) (by positivity) (by linarith) n
  have hsq : (n : ℝ) * (2 * y ^ 2) * 2 + n * (2 * z ^ 2) ≤ 1 := by
    rw [hzy]
    have : (n : ℝ) * y ^ 2 * n = (ρ * L) ^ 2 := by rw [← hny]; ring
    have h2 : (ρ * L) ^ 2 ≤ 2 * L ^ 2 := by
      have : ρ ^ 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      nlinarith
    have h3 : (n : ℝ) * y ^ 2 * 12 * n ≤ n := by nlinarith
    have h4 : (n : ℝ) * y ^ 2 * 12 ≤ 1 := by
      by_contra h; push Not at h; nlinarith
    nlinarith
  have he0n : Real.exp (-(4 * ρ * L) - 1) ≤
      s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ n := by
    rw [hE0, mul_pow, mul_pow]
    calc Real.exp (-(4 * ρ * L) - 1)
        ≤ Real.exp (-(n * (y + 2 * y ^ 2))) * Real.exp (-(n * (y + 2 * y ^ 2))) *
            Real.exp (-(n * (z + 2 * z ^ 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith
      _ ≤ _ := by
          have h1 : 0 ≤ 1 - y := by linarith
          gcongr
  -- assembling
  have hcfg := s062_card_cfg_ge (s121Dn n).s hn
  have hsumR : ∑ a, ((s121Dn n).s a : ℝ) = ((∑ a, (s121Dn n).s a : ℕ) : ℝ) := by push_cast; rfl
  have hu : (∑ a, (s121Dn n).s a) = r + r + (r - 1) + t := s121_sum_s _ _
  have huL : ((∑ a, (s121Dn n).s a : ℕ) : ℝ) ≤ 4 * L := by
    rw [hu]; push_cast [Nat.cast_sub hr1]; linarith
  have hfr : 1 / 2 ≤ 1 - (∑ a, ((s121Dn n).s a : ℝ)) ^ 2 / n := by
    rw [hsumR]
    have h0 : (0 : ℝ) ≤ ((∑ a, (s121Dn n).s a : ℕ) : ℝ) := by positivity
    have : ((∑ a, (s121Dn n).s a : ℕ) : ℝ) ^ 2 ≤ 16 * L ^ 2 := by nlinarith
    rw [le_sub_comm, div_le_iff₀ hn0]; nlinarith
  have hprod : (∏ a, (n.choose ((s121Dn n).s a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s121α r t =
      ((n.choose r : ℝ) * z ^ r) * ((n.choose r : ℝ) * y ^ r) *
        ((n.choose (r - 1) : ℝ) * y ^ (r - 1)) * ((n.choose t : ℝ) * z ^ t) := by
    have e1 : ∏ a, (n.choose ((s121Dn n).s a) : ℝ) =
        n.choose r * n.choose r * n.choose (r - 1) * n.choose t := by
      simp only [s121Dn, s121D, s121s, Fin.prod_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      rfl
    have e2 : (1 - 1 / 2 : ℝ) ^ s121α r t = z ^ r * y ^ r * y ^ (r - 1) * z ^ t := by
      rw [hy, hz, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      congr 1; unfold s121α; ring
    rw [e1, e2]; ring
  have hιe : (1 - 1 / 2 : ℝ) ^ s121α r t * s121ι n * s062e0 (1 - 1 / 2) (s121Dn n).s
      (s121Dn n).rq ^ n ≤ (1 - 1 / 2 : ℝ) ^ s121α r t * s121ι n * s062e0 (1 - 1 / 2)
      (s121Dn n).s (s121Dn n).rq ^ (n - ∑ a, (s121Dn n).s a) := by
    have h0 := s062e0_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s121Dn n).s
      (s121Dn n).rq
    have h1 := s062e0_le_one (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s121Dn n).s
      (s121Dn n).rq
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (Nat.sub_le _ _))
      (mul_nonneg (by positivity) (by linarith))
  -- the exponent
  set ℓ := Real.log L
  have hlgR := s121_lg (s := (r : ℝ)) (L := L) (by linarith) (by linarith) hrL
  have hlgS := s121_lg (s := ((r - 1 : ℕ) : ℝ)) (L := L) (by rw [hrr]; linarith) (by linarith)
    hr1L
  have hlgT := s121_lg (s := (t : ℝ)) (L := L) ht1R (by linarith) htL
  have hm := s121_main hρ1 hρ2
  have hla : 0 ≤ 1 + Real.log ρ := by
    have := Real.log_le_log (by positivity) hρ1
    have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
      rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
    have := Real.log_two_lt_d9
    linarith
  have hla' : 1 + Real.log ρ ≤ 3 / 2 := by
    have := Real.log_le_log hρ0 hρ2
    rw [s062_log_sqrt2] at this
    have := Real.log_two_lt_d9
    linarith
  have hlb : 0 ≤ 1 + Real.log (2 * ρ) := by
    rw [Real.log_mul (by norm_num) hρ0.ne']; have := Real.log_two_gt_d9; linarith
  have hlb' : 1 + Real.log (2 * ρ) ≤ 3 := by
    rw [Real.log_mul (by norm_num) hρ0.ne']; have := Real.log_two_lt_d9; linarith
  have hX := s121_exp (L := L) (ℓ := ℓ) (r := r) (t := t) (a := 1 + Real.log ρ)
    (a2 := 1 + Real.log (2 * ρ)) (ρ := ρ) hL0.le hℓ hr3 hrL ht1' ht2 hla hla' hlb hlb' hm
  rw [hrr] at FS hlgS
  -- the product of the exponentials
  set Y := (r * (1 + Real.log (2 * ρ)) - Real.log (2 * Real.exp 1 * r)) +
    (r * (1 + Real.log ρ) - Real.log (2 * Real.exp 1 * r)) +
    ((r - 1) * (1 + Real.log ρ) - Real.log (2 * Real.exp 1 * (r - 1))) +
    (t * (1 + Real.log (2 * ρ)) - Real.log (2 * Real.exp 1 * t)) + (-(4 * ρ * L) - 1)
  have hY : 91 / 100 * L - 30 * (1 + ℓ) + Real.log 4 ≤ Y := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    simp only [Y]
    nlinarith
  have hexpY : Real.exp Y = Real.exp (r * (1 + Real.log (2 * ρ)) -
      Real.log (2 * Real.exp 1 * r)) * Real.exp (r * (1 + Real.log ρ) -
      Real.log (2 * Real.exp 1 * r)) * Real.exp ((r - 1) * (1 + Real.log ρ) -
      Real.log (2 * Real.exp 1 * (r - 1))) * Real.exp (t * (1 + Real.log (2 * ρ)) -
      Real.log (2 * Real.exp 1 * t)) * Real.exp (-(4 * ρ * L) - 1) := by
    simp only [Y, Real.exp_add]
  have hP : Real.exp Y ≤ ((n.choose r : ℝ) * z ^ r) * ((n.choose r : ℝ) * y ^ r) *
      ((n.choose (r - 1) : ℝ) * y ^ (r - 1)) * ((n.choose t : ℝ) * z ^ t) *
      s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ n := by
    rw [hexpY]
    gcongr
  -- `E_low`
  have hιpos : 1 / 2 < s121ι n := hι
  have hcard0 : (0 : ℝ) ≤ ∏ a, (n.choose ((s121Dn n).s a) : ℝ) := by positivity
  have hpow0 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s121α r t := by positivity
  have he00 : (0 : ℝ) ≤ s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ n :=
    pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _
  unfold s062Elow
  calc Real.exp (91 / 100 * L - 30 * (1 + ℓ))
      = 1 / 4 * Real.exp (91 / 100 * L - 30 * (1 + ℓ) + Real.log 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
    _ ≤ 1 / 4 * Real.exp Y := by gcongr
    _ ≤ (1 / 2) * (1 / 2) * ((∏ a, (n.choose ((s121Dn n).s a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s121α r t *
          s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ n) := by
        have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 2))
        rw [hprod]; linarith
    _ ≤ (1 - (∑ a, ((s121Dn n).s a : ℝ)) ^ 2 / n) * s121ι n *
          ((∏ a, (n.choose ((s121Dn n).s a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s121α r t *
          s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ n) := by
        gcongr
    _ = ((∏ a, (n.choose ((s121Dn n).s a) : ℝ)) * (1 - (∑ a, ((s121Dn n).s a : ℝ)) ^ 2 / n)) *
          ((1 - 1 / 2 : ℝ) ^ s121α r t * s121ι n *
          s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ n) := by ring
    _ ≤ ((s062Cfg n (s121Dn n).s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s121α r t * s121ι n *
          s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ (n - ∑ a, (s121Dn n).s a)) := by
        gcongr

end Modal.Random
