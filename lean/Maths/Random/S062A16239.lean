import Maths.Random.S062F16239

/-!
# S062, frame 16239: the sizes and the asymptotics at `p = 1/2`

Sizes (`L = log₂ n`): `n 2^{-k} ∈ [√2 L, 2√2 L]` (as for frames 215 and 30639),
`n 2^{-c} ∈ [L/(2√2), L/√2]`, `r = ⌊n 2^{-k}⌋` (the size of `Q`: the Poisson factor
`U^r e^{-U}/r!` of `Q` is `e^{-O(log L)}`, and the requirement "receives from `S`" costs the
other `e^{-U}`), `j = ⌈L⌉`; thresholds `i₁ = ⌊L/20⌋`, `i₂ = ⌈3L/5⌉`. The first moment:
`log E W ≥ L (Φ₁(γ) + (1 + ln β - 2β)) - O(log L)`, at least `(1.25 - 0.762) L - O(log L)`.
(The book takes `c = k + 2` as for frame 215; any window of `c` on which the exponent is
positive serves, and this one reuses the bound of frame 30639.)
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## Sizes and the first moment as a product -/

noncomputable def s062r16239 (n : ℕ) : ℕ := ⌊(n : ℝ) * (1 / 2 : ℝ) ^ s062k30639 n⌋₊

def s062α16239 (k c r j : ℕ) : ℕ := k * (k + r) + c * (k + j)
noncomputable def s062ι16239 (n k c r j : ℕ) : ℝ :=
  (1 - 3 * s059L n / n) ^ (6 * (k + c + r + j)) *
    (1 - (k * (1 - 1 / 2 : ℝ) ^ j + j * (1 - 1 / 2 : ℝ) ^ k))

noncomputable def s062D16239n (n : ℕ) : S062Data n 4 6 :=
  s062D16239 n (s062k30639 n) (s062b30639 n) (s062r16239 n) (s062j30639 n)
noncomputable def s062Elow16239 (n : ℕ) : ℝ :=
  s062Elow (1 / 2) (s062D16239n n)
    (s062α16239 (s062k30639 n) (s062b30639 n) (s062r16239 n) (s062j30639 n))
    (s062ι16239 n (s062k30639 n) (s062b30639 n) (s062r16239 n) (s062j30639 n))

lemma s062_e0_16239 (n k c r j : ℕ) :
    s062e0 (1 - 1 / 2) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq =
      (1 - (1 - 1 / 2 : ℝ) ^ k) * (1 - (1 - 1 / 2 : ℝ) ^ c) * (1 - (1 - 1 / 2 : ℝ) ^ r) *
        (1 - (1 - 1 / 2 : ℝ) ^ j) * (1 - (1 - 1 / 2 : ℝ) ^ k) * (1 - (1 - 1 / 2 : ℝ) ^ c) := by
  simp [s062e0, s062D16239, Fin.prod_univ_six]

lemma s062_t_16239 (n k c r j : ℕ) : ∑ a, (s062D16239 n k c r j).s a = k + c + r + j := by
  simp [s062D16239, Fin.sum_univ_four]

/-- `E_low ≥ (1 - t²/n) ι ∏ C(n, s) x^s · e₀^n`. -/
lemma s062_Elow16239_ge {n k c r j : ℕ} (hn : 1 ≤ n)
    (ht2 : ((k + c + r + j : ℕ) : ℝ) ^ 2 ≤ n) (hι : 0 ≤ s062ι16239 n k c r j) :
    (1 - ((k + c + r + j : ℕ) : ℝ) ^ 2 / n) * s062ι16239 n k c r j *
      ((n.choose k : ℝ) * ((1 - 1 / 2 : ℝ) ^ k) ^ k) *
      ((n.choose c : ℝ) * ((1 - 1 / 2 : ℝ) ^ k) ^ c) *
      ((n.choose r : ℝ) * ((1 - 1 / 2 : ℝ) ^ k) ^ r) *
      ((n.choose j : ℝ) * ((1 - 1 / 2 : ℝ) ^ c) ^ j) *
      s062e0 (1 - 1 / 2) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^ n ≤
      s062Elow (1 / 2) (s062D16239 n k c r j) (s062α16239 k c r j) (s062ι16239 n k c r j) := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q (s062D16239 n k c r j).s (s062D16239 n k c r j).rq
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hfr : 0 ≤ 1 - ((k + c + r + j : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge (s062D16239 n k c r j).s hn
  have hprod : ∏ a, (n.choose ((s062D16239 n k c r j).s a) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose r * n.choose j := by
    simp [s062D16239, Fin.prod_univ_four]
  have hsum : ∑ a, ((s062D16239 n k c r j).s a : ℝ) = ((k + c + r + j : ℕ) : ℝ) := by
    simp [s062D16239, Fin.sum_univ_four]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  rw [s062_t_16239]
  have hα : q ^ s062α16239 k c r j = (q ^ k) ^ k * (q ^ k) ^ c * (q ^ k) ^ r * (q ^ c) ^ j := by
    unfold s062α16239
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [hα]
  have he : e0 ^ n ≤ e0 ^ (n - (k + c + r + j)) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set N := ((s062Cfg n (s062D16239 n k c r j).s).card : ℝ)
  set P := (q ^ k) ^ k * (q ^ k) ^ c * (q ^ k) ^ r * (q ^ c) ^ j
  have hP : 0 ≤ P := by positivity
  set X := (n.choose k : ℝ) * n.choose c * n.choose r * n.choose j
  set F := 1 - ((k + c + r + j : ℕ) : ℝ) ^ 2 / n
  calc F * s062ι16239 n k c r j * ((n.choose k : ℝ) * (q ^ k) ^ k) * ((n.choose c : ℝ) *
        (q ^ k) ^ c) * ((n.choose r : ℝ) * (q ^ k) ^ r) * ((n.choose j : ℝ) * (q ^ c) ^ j) *
        e0 ^ n
      = (X * F) * (P * s062ι16239 n k c r j * e0 ^ n) := by ring
    _ ≤ N * (P * s062ι16239 n k c r j * e0 ^ (n - (k + c + r + j))) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- The exponent of `E W` (real-number step). -/
lemma s062_exp16239 {L ℓ k c j γ β : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hk : L - 2 * (2 + ℓ) ≤ k) (hc : L - 2 * ℓ ≤ c) (hj : L ≤ j) (hj' : j ≤ L + 1)
    (g1 : 1 ≤ 1 + Real.log γ) (g3 : 1 + Real.log γ ≤ 3) (c1 : -1 ≤ 1 + Real.log β)
    (f1 : 125 / 100 ≤ 2 + 2 * Real.log γ - γ) (f3 : -762 / 1000 ≤ 1 + Real.log β - 2 * β) :
    45 / 100 * L - 20 * ℓ - 20 ≤ (k + c) * (1 + Real.log γ) + γ * L +
      j * (1 + Real.log β) - (2 * γ + 2 * β) * L := by
  have h1 : 0 ≤ (k + c - (2 * L - 4 - 4 * ℓ)) * (1 + Real.log γ) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (j - L) * (1 + Real.log β + 1) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ L * ((2 + 2 * Real.log γ - γ) + (1 + Real.log β - 2 * β) - 488 / 1000) :=
    mul_nonneg hL (by linarith)
  have h5 : 0 ≤ (4 + 4 * ℓ) * (3 - (1 + Real.log γ)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma s062_Ybound16239 {A1 A3 j L γ β Lg s2 lg4 : ℝ} (h1 : 0 ≤ A1)
    (hj0 : 0 ≤ j) (hjL : j ≤ L + 1) (hA3 : -(1 / 20 : ℝ) ≤ A3) (hγ0 : 0 ≤ γ)
    (hβ0 : 0 ≤ β) (hγ : γ ≤ 2 * s2) (hβ : β ≤ s2 / 2)
    (hs2 : s2 ≤ 141422 / 100000) (hL : 100 ≤ L) (hLg : Lg ≤ 1 / 100 * L) (h4 : lg4 ≤ 2) :
    -6 * L ≤ A1 + γ * L + j * A3 - (2 * γ + 2 * β) * L - 3 * Lg - 16 - lg4 := by
  have h3 : -(L + 1) / 20 ≤ j * A3 := by nlinarith
  have hsum : γ + 2 * β ≤ 3 * s2 := by linarith
  have h5 : (γ + 2 * β) * L ≤ 3 * s2 * L := mul_le_mul_of_nonneg_right hsum (by linarith)
  nlinarith

lemma s062_Fι16239_ge {n t : ℕ} {L δ : ℝ} (hn0 : (0 : ℝ) < n) (hL : 100 ≤ L)
    (hLn : 400 * L ^ 2 ≤ n) (ht : (t : ℝ) ≤ 7 * L) (hδ : δ ≤ 1 / 10) :
    1 / 4 ≤ (1 - (t : ℝ) ^ 2 / n) * ((1 - 3 * L / n) ^ (6 * t) * (1 - δ)) := by
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have ht2 : (t : ℝ) ^ 2 ≤ n / 8 := by nlinarith
  have h3L : 3 * L / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
  have hb' := one_sub_pow_ge h3L (6 * t)
  have h5 : ((6 * t : ℕ) : ℝ) * (3 * L / n) ≤ 1 / 2 := by
    push_cast
    rw [mul_div_assoc', div_le_iff₀ hn0]
    nlinarith
  have hι : 1 / 2 ≤ (1 - 3 * L / n) ^ (6 * t) := by linarith
  have : 7 / 8 ≤ 1 - (t : ℝ) ^ 2 / n := by
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  have h9 : 9 / 20 ≤ (1 - 3 * L / n) ^ (6 * t) * (1 - δ) := by
    calc (9 / 20 : ℝ) = 1 / 2 * (9 / 10) := by norm_num
      _ ≤ _ := mul_le_mul hι (by linarith) (by norm_num) (by linarith)
  calc (1 / 4 : ℝ) ≤ 7 / 8 * (9 / 20) := by norm_num
    _ ≤ _ := mul_le_mul this h9 (by norm_num) (by linarith)

set_option maxHeartbeats 1600000 in
/-- **The first moment of frame 16239**, split as `E_low ≥ C(n,k) 2^{-k²} e^Y` with
`Y ≥ -6L` and `C(n,k) 2^{-k²} e^Y ≥ e^{0.45L - 24 (ln L)² - 50}`. -/
theorem s062_Elow16239_ev : ∀ᶠ n : ℕ in atTop, ∃ Y : ℝ, -6 * s059L n ≤ Y ∧
    (n.choose (s062k30639 n) : ℝ) * ((1 / 2 : ℝ) ^ s062k30639 n) ^ s062k30639 n * Real.exp Y ≤
      s062Elow16239 n ∧
    Real.exp (45 / 100 * s059L n - 24 * Real.log (s059L n) ^ 2 - 50) ≤
      (n.choose (s062k30639 n) : ℝ) * ((1 / 2 : ℝ) ^ s062k30639 n) ^ s062k30639 n *
        Real.exp Y := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have e1 := s062_ev_small 2 (b := 1) one_pos 400 (c := 1) one_pos
  have hlogL : Tendsto (fun L : ℝ => Real.log (2 * Real.exp 1 * (L + 1)) / L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun L : ℝ => (Real.log (4 * Real.exp 1) + Real.log L) / L) atTop
        (𝓝 0) := by
      have := (tendsto_const_nhds (x := Real.log (4 * Real.exp 1))).div_atTop tendsto_id
      simpa [add_div] using this.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      exact div_nonneg (Real.log_nonneg (by nlinarith [Real.add_one_le_exp 1])) (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
  have e2 : ∀ᶠ n : ℕ in atTop, Real.log (2 * Real.exp 1 * (s059L n + 1)) ≤ 1 / 100 * s059L n := by
    filter_upwards [s059_tendsto_L.eventually (hlogL.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 100))), s059_tendsto_L.eventually_ge_atTop 1] with n h hL
    rwa [div_le_iff₀ (by linarith)] at h
  filter_upwards [s062_sizes30639, e1, e2, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with n hs h1 hlog hL100 hn
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, -, ⟨b1, b2, b3, b4, b5⟩, ⟨j1, j2⟩⟩ := hs
  set L := s059L n with hL
  set k := s062k30639 n
  set c := s062b30639 n
  set j := s062j30639 n
  set r := s062r16239 n with hr
  have h1' : 400 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hLn : 400 * L ^ 2 ≤ n := by
    have e : 400 * L ^ 2 = 400 * (L ^ 2 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9; linarith)
  -- the size of `Q`
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  have hU0 : 0 ≤ U := by positivity
  have hrU : (r : ℝ) ≤ U := Nat.floor_le hU0
  have hrU' : U - 1 < r := by
    have := Nat.lt_floor_add_one U
    have e : (r : ℝ) = (⌊U⌋₊ : ℝ) := rfl
    linarith
  have hU3 : U ≤ 3 * L := by nlinarith
  have hU2 : √2 * L ≤ U := by nlinarith
  have hc3 : (n : ℝ) * (1 / 2 : ℝ) ^ c ≤ 3 * L := by nlinarith
  have hU14 : 14 / 10 * L ≤ U := by nlinarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hrL : L ≤ r := by linarith
  -- the sizes as reals
  have hjL : (j : ℝ) ≤ L + 1 := j2.le
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ 3 * L → 2 * s ^ 2 ≤ n := by
    intro s hs
    have : ((2 * s ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (s : ℝ) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      nlinarith
    exact_mod_cast this
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  -- the parameters
  set γ := U / L with hγ
  set β := (n : ℝ) * (1 / 2 : ℝ) ^ c / L with hβ
  have hγ1 : √2 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ hL0]; linarith
  have hβ1 : √2 / 4 ≤ β := by rw [hβ, le_div_iff₀ hL0]; linarith
  have hβ2 : β ≤ √2 / 2 := by rw [hβ, div_le_iff₀ hL0]; linarith
  have hγn : (n : ℝ) * (1 / 2 : ℝ) ^ k = γ * L := by rw [hγ, hU]; field_simp
  have hβn : (n : ℝ) * (1 / 2 : ℝ) ^ c = β * L := by rw [hβ]; field_simp
  have hUγ : U = γ * L := hγn
  -- logs
  have lg1 : 1 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have lg3 : 1 + Real.log γ ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < γ); linarith
  have lc1 : -1 ≤ 1 + Real.log β := by
    have h := Real.log_le_log (by positivity) hβ1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h; push_cast at h; linarith
  -- the factors
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have Tk := s062_T_ge (n := n) (s := k) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    k1 (hsn k (by linarith)) (by linarith) hγn k2
  have Tc := s062_T_ge (n := n) (s := c) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    b1 (hsn c (by linarith)) (by linarith) hγn b2
  have hr0 : (0 : ℝ) < r := by linarith
  have Tr := s062_T_ge (n := n) (s := r) (x := (1 / 2 : ℝ) ^ k) (ρ := U / r) (L := r)
    (by positivity) hr1 (hsn r (by linarith)) (by positivity) (by rw [← hU]; field_simp) le_rfl
  have Tj := s062_Tj_ge (n := n) (s := j) (x := (1 / 2 : ℝ) ^ c) (ρ := β) (L := L)
    (by positivity) hj1 (hsn j (by linarith)) (by linarith) hβn (by linarith) j1 j2
  have hlogUr : 0 ≤ Real.log (U / r) := Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)
  -- `e₀^n`
  have hx : ∀ s : ℕ, 1 ≤ s → (1 / 2 : ℝ) ^ s ≤ 1 / 2 := fun s hs => by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have hx3 : ∀ s : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ 3 * L → (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) ≤
      1 / 5 := by
    intro s hs
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
    have : (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 / n := by
      field_simp
    rw [this, div_le_iff₀ hn0]
    have : ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 ≤ 9 * L ^ 2 := by
      have h00 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s := by positivity
      have := pow_le_pow_left₀ h00 hs 2
      linarith only [this]
    linarith only [this, hLn]
  have hn1 : ∀ s : ℕ, L ≤ s → (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ 1 := by
    intro s hs
    have := s062_half_pow_le (i := s) (x := L) hs
    rw [hq, ← hinv] at this
    calc (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ n * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left this hn0.le
      _ = 1 := by field_simp
  have hnj := hn1 j j1
  have hnr := hn1 r hrL
  have hE0 : Real.exp (-(2 * γ + 2 * β) * L - 4) ≤
      s062e0 (1 / 2) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^ n := by
    have h := s062_e0_16239 n k c r j
    rw [hq] at h
    rw [h, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    have a1 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ k) (by positivity) (hx k k1) n
    have a2 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ c) (by positivity) (hx c b1) n
    have a3 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ r) (by positivity) (hx r hr1) n
    have a4 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ j) (by positivity) (hx j hj1) n
    have q1 := hx3 k (by linarith)
    have q2 := hx3 c (by linarith)
    have q3 := hx3 r (by linarith)
    have q4 := hx3 j (by linarith)
    have hp : ∀ s : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ s) ^ n := by
      intro s
      have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) n
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul a1 a2
      (Real.exp_pos _).le (hp k)) a3 (Real.exp_pos _).le (mul_nonneg (hp k) (hp c))) a4
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg (hp k) (hp c)) (hp r))) a1
      (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (hp k) (hp c)) (hp r)) (hp j)))
      a2 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp k) (hp c)) (hp r)) (hp j)) (hp k))
    refine le_trans ?_ hprod
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsplit : ∀ x : ℝ, (n : ℝ) * (x + 2 * x ^ 2) = n * x + n * (2 * x ^ 2) := fun x => by ring
    simp only [hsplit]
    linarith only [hγn, hβn, hnj, hnr, q1, q2, q3, q4]
  -- `(1 - t²/n) ι ≥ 1/4`
  have ht : ((k + c + r + j : ℕ) : ℝ) ≤ 7 * L := by push_cast; linarith
  have hδ : (k : ℝ) * (1 - 1 / 2) ^ j + j * (1 - 1 / 2) ^ k ≤ 1 / 10 := by
    rw [hq]
    have e1 : (k : ℝ) * (1 / 2) ^ j * n ≤ L := by
      calc (k : ℝ) * (1 / 2) ^ j * n = k * (n * (1 / 2) ^ j) := by ring
        _ ≤ k * 1 := mul_le_mul_of_nonneg_left hnj (by positivity)
        _ ≤ L := by linarith
    have e2 : (j : ℝ) * (1 / 2) ^ k * n ≤ (L + 1) * (3 * L) := by
      calc (j : ℝ) * (1 / 2) ^ k * n = j * U := by rw [hU]; ring
        _ ≤ (L + 1) * (3 * L) := mul_le_mul hjL hU3 hU0 (by linarith)
    rw [← mul_le_mul_iff_of_pos_right hn0]
    nlinarith
  have hFι : 1 / 4 ≤ (1 - ((k + c + r + j : ℕ) : ℝ) ^ 2 / n) * s062ι16239 n k c r j :=
    s062_Fι16239_ge (t := k + c + r + j) hn0 hL100 hLn ht hδ
  have ht2' : ((k + c + r + j : ℕ) : ℝ) ^ 2 ≤ n := by
    have := pow_le_pow_left₀ (by positivity) ht 2
    linarith
  have hι0 : 0 ≤ s062ι16239 n k c r j := by
    have : (0 : ℝ) ≤ 1 - ((k + c + r + j : ℕ) : ℝ) ^ 2 / n := by
      rw [sub_nonneg, div_le_one hn0]; exact ht2'
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos this h.le
    linarith
  have hlow := s062_Elow16239_ge (k := k) (c := c) (r := r) (j := j) hn ht2' hι0
  rw [hq] at hlow
  -- assemble
  set Lg := Real.log (2 * Real.exp 1 * (L + 1))
  have hlc : Real.log (2 * Real.exp 1 * c) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlj : Real.log (2 * Real.exp 1 * j) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlk : Real.log (2 * Real.exp 1 * k) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlr : Real.log (2 * Real.exp 1 * r) ≤ Lg + 2 := by
    show Real.log (2 * Real.exp 1 * r) ≤ Real.log (2 * Real.exp 1 * (L + 1)) + 2
    have : Real.log (2 * Real.exp 1 * r) ≤ Real.log (3 * (2 * Real.exp 1 * (L + 1))) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
    rw [Real.log_mul (x := 3) (y := 2 * Real.exp 1 * (L + 1)) (by norm_num) (by positivity)]
      at this
    have : Real.log 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.log (Real.exp 2) from (Real.log_exp 2).symm]
      exact Real.log_le_log (by norm_num) (by
        have := Real.add_one_le_exp 2; linarith)
    linarith
  have h5 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  refine ⟨c * (1 + Real.log γ) + γ * L + j * (1 + Real.log β) -
    (2 * γ + 2 * β) * L - 3 * Lg - 16 - Real.log 4, ?_, ?_, ?_⟩
  · -- `Y ≥ -6L`
    have h1 : 0 ≤ (c : ℝ) * (1 + Real.log γ) := by positivity
    have hlb20 : -(1 / 20 : ℝ) ≤ 1 + Real.log β := by
      have h := Real.log_le_log (by positivity) hβ1
      rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h; push_cast at h
      linarith
    exact s062_Ybound16239 h1 (by positivity) hjL hlb20 (by linarith) (by linarith)
      (by linarith) (by linarith) s2 hL100 hlog h5
  · -- `C(n,k) 2^{-k²} e^Y ≤ E_low`
    set E0 := s062e0 (1 / 2) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^ n
    set Tk' := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k
    set Tc' := (n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c
    set Tr' := (n.choose r : ℝ) * ((1 / 2 : ℝ) ^ k) ^ r
    set Tj' := (n.choose j : ℝ) * ((1 / 2 : ℝ) ^ c) ^ j
    have hE0' : 0 ≤ E0 := le_trans (Real.exp_pos _).le hE0
    have hY : Real.exp (c * (1 + Real.log γ) + γ * L + j * (1 + Real.log β) -
        (2 * γ + 2 * β) * L - 3 * Lg - 16 - Real.log 4) ≤ 1 / 4 * (Tc' * Tr' * Tj' * E0) := by
      have := mul_le_mul (mul_le_mul (mul_le_mul Tc Tr (Real.exp_pos _).le (by positivity)) Tj
        (Real.exp_pos _).le (by positivity)) hE0 (Real.exp_pos _).le (by positivity)
      rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hrr : γ * L - 1 ≤ (r : ℝ) * (1 + Real.log (U / r)) := by
        have : (r : ℝ) ≤ r * (1 + Real.log (U / r)) :=
          le_mul_of_one_le_right (by positivity) (by linarith only [hlogUr])
        linarith
      linarith only [hrr, hlc, hlj, hlr]
    have hTk0 : 0 ≤ Tk' := by positivity
    have hP : 0 ≤ Tk' * (Tc' * Tr' * Tj') * E0 := by positivity
    have hlow' : (1 - ((k + c + r + j : ℕ) : ℝ) ^ 2 / n) * s062ι16239 n k c r j *
        (Tk' * (Tc' * Tr' * Tj') * E0) ≤ s062Elow16239 n := by
      refine le_trans (le_of_eq ?_) hlow
      ring
    calc Tk' * Real.exp (c * (1 + Real.log γ) + γ * L + j * (1 + Real.log β) -
          (2 * γ + 2 * β) * L - 3 * Lg - 16 - Real.log 4)
        ≤ Tk' * (1 / 4 * (Tc' * Tr' * Tj' * E0)) := mul_le_mul_of_nonneg_left hY hTk0
      _ = 1 / 4 * (Tk' * (Tc' * Tr' * Tj') * E0) := by ring
      _ ≤ (1 - ((k + c + r + j : ℕ) : ℝ) ^ 2 / n) * s062ι16239 n k c r j *
          (Tk' * (Tc' * Tr' * Tj') * E0) := mul_le_mul_of_nonneg_right hFι hP
      _ ≤ s062Elow16239 n := hlow'
  · -- the exponent
    have hex := s062_exp16239 (L := L) (ℓ := Real.log L) (k := k) (c := c) (j := j)
      (γ := γ) (β := β) hL0.le (by linarith only [hlog1]) (by linarith only [k3])
      (by linarith only [b3]) j1 hjL lg1 lg3 lc1 (s062_f1_ge hγ1 hγ2) (s062_f3_ge hβ1 hβ2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Tk (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hLg := s062_Lg_le (L := L) (by linarith only [hL100])
    have hsq : Real.log L ≤ Real.log L ^ 2 := le_self_pow₀ hlog1 (by norm_num)
    linarith only [hex, hlk, hLg, h5, hsq]

noncomputable def s062i1_16239 (n : ℕ) : ℕ := ⌊s059L n / 20⌋₊

set_option maxHeartbeats 1600000 in
/-- **The middle range of frame 16239 is negligible**: `Mid / E_low² → 0`. -/
theorem s062_Mid16239_tendsto : Tendsto (fun n => s062Mid (1 / 2) n (s062k30639 n)
    (s062i1_16239 n) (s062i2_30639 n) / s062Elow16239 n ^ 2) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < Real.log 2 / 80 := by positivity
  have hlim : Tendsto (fun n : ℕ => Real.exp (13 * s059L n + 0 - Real.log 2 / 80 * s059L n ^ 2))
      atTop (𝓝 0) := (tendsto_exp_quad 13 0 hc).comp s059_tendsto_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    unfold s062Mid
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
      (sq_nonneg _)
  have ez := s062_ev_small 2 (b := 3 / 20) (by norm_num) 2 (c := 1) one_pos
  filter_upwards [s062_Elow16239_ev, s062_sizes30639, ez, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with n hE hs hz hL100 hn
  obtain ⟨Y, hY6, hYE, -⟩ := hE
  obtain ⟨⟨k1, k2, -, -, -⟩, -, -, -⟩ := hs
  set L := s059L n with hL
  set k := s062k30639 n
  set i₁ := s062i1_16239 n
  set i₂ := s062i2_30639 n
  have hz' : 2 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 20 * L))) ≤ 1 := hz
  have h2L : 2 * L ^ 2 ≤ (2 : ℝ) ^ (3 / 20 * L) := by
    have := mul_le_mul_of_nonneg_right hz' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 20 * L))
    rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num)] at this
    simpa using this
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  set Tk := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k with hTk
  have hk2 : 2 * k ^ 2 ≤ n := by
    have : ((2 * k ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
      have h1 := h2L
      have h2 : (2 : ℝ) ^ (3 / 20 * L) ≤ (2 : ℝ) ^ L :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [hnL]; linarith
    exact_mod_cast this
  have hchk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by nlinarith)
  have hTk0 : 0 < Tk := by positivity
  have hEpos : 0 < Tk * Real.exp Y := by positivity
  have hE0 : 0 < s062Elow16239 n := lt_of_lt_of_le hEpos hYE
  -- the parameter `z`
  set z := L ^ 2 * (2 : ℝ) ^ (3 / 5 * L + 1) / n with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hzq : z ≤ (2 : ℝ) ^ (-(1 / 4 * L)) := by
    rw [hzdef, div_le_iff₀ hn0, hnL]
    have e1 : (2 : ℝ) ^ (3 / 5 * L + 1) = 2 * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have e2 : (2 : ℝ) ^ (-(1 / 4 * L)) * (2 : ℝ) ^ L =
        (2 : ℝ) ^ (3 / 20 * L) * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right h2L (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 5 * L))
    linarith
  have hz1 : z ≤ 1 := hzq.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  -- the terms
  have hi₂L : (i₂ : ℝ) ≤ 3 / 5 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hi₁L : L / 20 ≤ (i₁ : ℝ) + 1 := (Nat.lt_floor_add_one (L / 20)).le
  have hterm : ∀ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) *
      ((n - k).choose (k - i) : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)) ≤
      2 * Tk ^ 2 * z ^ (i₁ + 1) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
    by_cases hik : i ≤ k
    · have hr := s062_meet_ratio hik k1 hk2
      have hq : (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k *
          ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2) := by
        have hle : i ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        have h1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (i ^ 2) =
            (1 / 2) ^ (2 * k ^ 2) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2 : (1 / 2 : ℝ) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2) = 1 := by
          rw [← mul_pow]; norm_num
        have h3 : (1 / 2 : ℝ) ^ (2 * k ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        calc (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)
            = (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * ((1 / 2) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2)) := by
              rw [h2, mul_one]
          _ = (1 / 2 : ℝ) ^ (2 * k ^ 2) * (2 : ℝ) ^ (i ^ 2) := by rw [← mul_assoc, h1]
          _ = _ := by rw [h3]
      have hki : (k : ℝ) ^ 2 * (2 : ℝ) ^ i / n ≤ z := by
        rw [hzdef]
        refine div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) k2 2)
          ?_ (by positivity) (by positivity)) hn0.le
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ i₂ := by exact_mod_cast hi2
          linarith)
      have hzi : ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i ≤ z ^ (i₁ + 1) :=
        (pow_le_pow_left₀ (by positivity) hki i).trans (pow_le_pow_of_le_one hz0 hz1 hi1)
      rw [hq]
      have e : ((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2) = ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, sq i]; ring
      calc (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2)))
          ≤ (n.choose k : ℝ) * ((2 * ((k : ℝ) ^ 2 / n) ^ i * (n.choose k : ℝ)) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2))) := by
            gcongr
        _ = 2 * Tk ^ 2 * (((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2)) := by rw [hTk]; ring
        _ ≤ 2 * Tk ^ 2 * z ^ (i₁ + 1) := by rw [e]; gcongr
    · push Not at hik
      rw [Nat.choose_eq_zero_of_lt hik]
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
  -- the sum
  have hsum : s062Mid (1 / 2) n k i₁ i₂ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
    unfold s062Mid
    rw [Finset.mul_sum]
    calc ∑ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2))
        ≤ ∑ _i ∈ Ioc i₁ i₂, 2 * Tk ^ 2 * z ^ (i₁ + 1) := Finset.sum_le_sum hterm
      _ = ((i₂ - i₁ : ℕ) : ℝ) * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((i₂ - i₁ : ℕ) : ℝ) ≤ i₂ := by exact_mod_cast Nat.sub_le _ _
          linarith
  -- conclude
  have hzp : z ^ (i₁ + 1) ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 20)) := by
    calc z ^ (i₁ + 1) ≤ ((2 : ℝ) ^ (-(1 / 4 * L))) ^ (i₁ + 1) :=
          pow_le_pow_left₀ hz0 hzq _
      _ = (2 : ℝ) ^ (-(1 / 4 * L) * ((i₁ + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 20)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          nlinarith
  have hYe : Real.exp (-(2 * Y)) ≤ Real.exp (12 * L) := Real.exp_le_exp.2 (by linarith)
  calc s062Mid (1 / 2) n k i₁ i₂ / s062Elow16239 n ^ 2
      ≤ s062Mid (1 / 2) n k i₁ i₂ / (Tk * Real.exp Y) ^ 2 := by
        refine div_le_div_of_nonneg_left (by
          unfold s062Mid
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
          (by positivity) (pow_le_pow_left₀ hEpos.le hYE 2)
    _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) / (Tk * Real.exp Y) ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = 2 * L * z ^ (i₁ + 1) * Real.exp (-(2 * Y)) := by
        have hT : Tk ≠ 0 := hTk0.ne'
        rw [show Real.exp (-(2 * Y)) = (Real.exp Y ^ 2)⁻¹ by
          rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num]
        field_simp
    _ ≤ 2 * L * (2 : ℝ) ^ (-(1 / 4 * L) * (L / 20)) * Real.exp (12 * L) := by
        gcongr
    _ ≤ Real.exp (13 * L + 0 - Real.log 2 / 80 * L ^ 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have hlog : Real.log (2 * L) ≤ L := by
          have := Real.log_le_sub_one_of_pos hL0
          rw [Real.log_mul (by norm_num) hL0.ne']
          have := Real.log_two_lt_d9
          linarith
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * L), ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e : Real.log 2 * (-(1 / 4 * L) * (L / 20)) = -(Real.log 2 / 80 * L ^ 2) := by ring
        rw [e]; linarith


/-! ## The remaining hypotheses -/

theorem s062_Elow16239_tendsto : Tendsto s062Elow16239 atTop atTop := by
  have hg := (s062_tendsto_lin_log (a := 45 / 100) (by norm_num) 24 50).comp s059_tendsto_L
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hg)
  filter_upwards [s062_Elow16239_ev] with n hE
  obtain ⟨Y, -, h1, h2⟩ := hE
  exact h2.trans h1

lemma s062_r16239_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ s062r16239 n ∧
    (s062r16239 n : ℝ) ≤ 3 * s059L n ∧ s059L n ≤ s062r16239 n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100] with n hs hL
  obtain ⟨⟨-, -, -, k4, k5⟩, -⟩ := hs
  have h1 : (s062r16239 n : ℝ) ≤ n * (1 / 2 : ℝ) ^ s062k30639 n := Nat.floor_le (by positivity)
  have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ s062k30639 n < s062r16239 n + 1 := Nat.lt_floor_add_one _
  have h3 : s059L n + 1 ≤ 2 * √2 * s059L n / 2 := by nlinarith
  have h4 : 2 * √2 * s059L n ≤ 3 * s059L n := by nlinarith
  refine ⟨?_, by linarith, by linarith⟩
  have : (1 : ℝ) ≤ s062r16239 n := by linarith
  exact_mod_cast this

theorem s062_ι16239_tendsto : Tendsto (fun n => s062ι16239 n (s062k30639 n) (s062b30639 n)
    (s062r16239 n) (s062j30639 n)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - 200 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) atTop
      (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (s062_tendsto_L_pow 2 one_pos 200)
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hev : ∀ᶠ n : ℕ in atTop, 0 ≤ 3 * s059L n / n ∧ 3 * s059L n / n ≤ 1 ∧
      ((6 * (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n) : ℕ) : ℝ) *
        (3 * s059L n / n) ≤ 126 * (s059L n ^ 2 * (2 : ℝ) ^ (-s059L n)) ∧
      0 ≤ (s062k30639 n : ℝ) * (1 - 1 / 2 : ℝ) ^ s062j30639 n +
        s062j30639 n * (1 - 1 / 2 : ℝ) ^ s062k30639 n ∧
      (s062k30639 n : ℝ) * (1 - 1 / 2 : ℝ) ^ s062j30639 n +
        s062j30639 n * (1 - 1 / 2 : ℝ) ^ s062k30639 n ≤
        74 * (s059L n ^ 2 * (2 : ℝ) ^ (-s059L n)) := by
    obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
    filter_upwards [s062_sizes30639, s062_r16239_facts, s059_tendsto_L.eventually_ge_atTop 100,
      s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1]
      with n hs hr hL h3 hn
    obtain ⟨⟨-, k2, -, -, k5⟩, -, ⟨-, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
    obtain ⟨-, r3, -⟩ := hr
    have hinv := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < s059L n := by linarith
    have h2L : 0 < (2 : ℝ) ^ (-s059L n) := by positivity
    have hx : 3 * s059L n / n = 3 * s059L n * (2 : ℝ) ^ (-s059L n) := by rw [div_eq_mul_inv, hinv]
    have h3' : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-s059L n)) ≤ 1 := by simpa using h3
    have hLL : s059L n ≤ s059L n ^ 2 := by nlinarith
    refine ⟨by positivity, ?_, ?_, by positivity, ?_⟩
    · rw [hx]
      have := mul_le_mul_of_nonneg_right hLL h2L.le
      linarith
    · rw [hx]
      have ht : ((6 * (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n) : ℕ) : ℝ) ≤
          42 * s059L n := by push_cast; linarith
      have := mul_le_mul_of_nonneg_right ht (by positivity :
        (0 : ℝ) ≤ 3 * s059L n * (2 : ℝ) ^ (-s059L n))
      nlinarith
    · rw [hq]
      have hj : (1 / 2 : ℝ) ^ s062j30639 n ≤ (2 : ℝ) ^ (-s059L n) := by
        have := s062_half_pow_le (i := s062j30639 n) (x := s059L n) j1
        rwa [hq] at this
      have hk : (1 / 2 : ℝ) ^ s062k30639 n ≤ 3 * s059L n * (2 : ℝ) ^ (-s059L n) := by
        rw [← hx, le_div_iff₀ hn0]; nlinarith
      have e1 := mul_le_mul k2 hj (by positivity) (by linarith)
      have e2 := mul_le_mul j2.le hk (by positivity) (by linarith)
      nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with n h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    unfold s062ι16239
    have hb := one_sub_pow_ge h1 (6 * (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n))
    simp only [one_mul]
    have hA1 : (1 - 3 * s059L n / n) ^
        (6 * (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n)) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hm := mul_le_of_le_one_left h3 hA1
    linarith
  · filter_upwards [hev] with n h
    obtain ⟨h0, h1, -, h3, -⟩ := h
    unfold s062ι16239
    have ha0 : 0 ≤ (1 - 3 * s059L n / n) ^
        (6 * (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n)) :=
      pow_nonneg (by linarith) _
    have ha1 : (1 - 3 * s059L n / n) ^
        (6 * (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n)) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    calc _ ≤ (1 - 3 * s059L n / n) ^
          (6 * (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ ≤ 1 := by linarith

/-- The far pairs of frame 16239. -/
theorem s062_Λ16239_ev : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s062D16239n n).s,
    ∀ ω' ∈ s062Cfg n (s062D16239n n).s, (ω (s062D16239n n).a0 ∩ ω' (s062D16239n n).a0).card ≤
      s062i1_16239 n →
      (2 : ℝ) ^ ((s062D16239n n).A ω ∩ (s062D16239n n).A ω').card ≤
        s062θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100] with n hs hL
  obtain ⟨⟨-, k2, -, -, -⟩, -, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
  intro ω hω ω' hω' hi
  have hΛ := s062_Lam_16239 hω hω' (L := s059L n) (by linarith) b2 (by push_cast; linarith)
  have hi' : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s059L n / 20 := by
    have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i1_16239 n := by exact_mod_cast hi
    exact this.trans (Nat.floor_le (by positivity))
  unfold s062θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  refine hΛ.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith

/-- **A good configuration gives a partition of frame 16239** on the event `Deg t`. -/
theorem s062_map16239 {n k c r j t : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hr : 1 ≤ r) (hj : 1 ≤ j)
    (ht : k + c + r + j ≤ t) (htn : t ≤ n) {x : Fin n × Fin n → Bool}
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s062D16239 n k c r j).s)
    (hG : (s062D16239 n k c r j).Good ω x) (hD : Modal.S045.Deg t x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) frame16239 := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s062D16239, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3 hG
  have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
    rw [← Finset.card_pos]; omega
  refine s059_mapsOnto_16239 (Finset.disjoint_left.2 d01) (Finset.disjoint_left.2 d02)
    (Finset.disjoint_left.2 d03) (Finset.disjoint_left.2 d12) (Finset.disjoint_left.2 d13)
    (Finset.disjoint_left.2 d23) (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega))
    (ne _ (by omega)) hG (s059_out_of_deg htn hD _ ?_)
  have := s059_card_union4_le (ω 0) (ω 1) (ω 2) (ω 3)
  omega

end Modal.Random
