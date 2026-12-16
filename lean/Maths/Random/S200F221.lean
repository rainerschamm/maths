import Maths.Random.S200EW

/-!
# S200, part 6: the sizes of Theorem 55(a) for frame 221

For `q = 1 - p` with `x = 1/(e q) ≥ 1` and `Φ₁(x) > 0` (`Φ₁(γ) = 2 + 2 log γ - γ`; this is
`1/(e γ₊) < q ≤ 1/e`, `γ₊` the larger root of `Φ₁`), put `α = 1/e + q Φ₁(x)/2`, so that
`α > 1/e` and `Φ₁(α/q) ≥ Φ₁(x)/2 > 0`. The book's sizes: `k = rhoN p α n`, i.e.
`α L < U = n q^k ≤ α L/q`, and `c = min(⌊U⌋, ⌊L - 2 log_{1/q} L⌋)`.

* `s200_221_sizes`: the hypotheses of `s200_second_moment` and `s200_EW_tendsto` hold, so
  `E W'' → ∞` and `E[W''²]/E[W'']² → 1` (`s200_221_moment`);
* `s200_221_eps`: the step-2 bound `s055eps2 p n k c c → 0`, and `(n-k-c) q^c > 0`.
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {p : ℝ}

/-- `Φ₁(γ) = 2 + 2 log γ - γ`. -/
noncomputable def s200Φ (γ : ℝ) : ℝ := 2 + 2 * Real.log γ - γ

lemma s200_Φ_concave : ConcaveOn ℝ (Set.Ioi 0) s200Φ := by
  have h1 : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun γ => 2 * Real.log γ) :=
    strictConcaveOn_log_Ioi.concaveOn.smul (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun γ => 2 * Real.log γ - γ) :=
    h1.sub (convexOn_id (convex_Ioi 0))
  have h3 := h2.add (concaveOn_const (2 : ℝ) (convex_Ioi 0))
  refine h3.congr fun γ _ => ?_
  simp only [s200Φ, Pi.add_apply]; ring

lemma s200_Φ_min {a b γ : ℝ} (ha : 0 < a) (h1 : a ≤ γ) (h2 : γ ≤ b) :
    min (s200Φ a) (s200Φ b) ≤ s200Φ γ :=
  s200_Φ_concave.min_le_of_mem_Icc (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 (ha.trans_le (h1.trans h2)))
    ⟨h1, h2⟩

lemma s200_Φ_drop {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : s200Φ x - (y - x) ≤ s200Φ y := by
  unfold s200Φ
  have := Real.log_le_log hx hxy
  linarith

lemma s200_Φ_34 : 1 / 2 ≤ s200Φ (3 / 4) := by
  unfold s200Φ
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  norm_num at this ⊢
  linarith

/-- The parameter `α = 1/e + q Φ₁(x)/2`, `x = 1/(eq)`. -/
noncomputable def s200α (p : ℝ) : ℝ :=
  1 / Real.exp 1 + (1 - p) * s200Φ (1 / (Real.exp 1 * (1 - p))) / 2

/-- `k = rhoN p α n`: `α L < n q^k ≤ α L/q`. -/
noncomputable def s200k221 (p : ℝ) (n : ℕ) : ℕ := rhoN p (s200α p) n

/-- `⌊L - 2 log_{1/q} L⌋`. -/
noncomputable def s200cL (p : ℝ) (n : ℕ) : ℕ :=
  ⌊coverL p n - 2 * Real.logb (1 / (1 - p)) (coverL p n)⌋₊

/-- `c = min(⌊U⌋, ⌊L - 2 log_{1/q} L⌋)`. -/
noncomputable def s200c221 (p : ℝ) (n : ℕ) : ℕ :=
  min ⌊(n : ℝ) * (1 - p) ^ s200k221 p n⌋₊ (s200cL p n)

section Params

variable (hp0 : 0 < p) (hp1 : p < 1) (hx1 : 1 ≤ 1 / (Real.exp 1 * (1 - p)))
  (hΦ : 0 < s200Φ (1 / (Real.exp 1 * (1 - p))))
include hp0 hp1 hx1 hΦ

lemma s200_α_facts :
    1 / Real.exp 1 < s200α p ∧ 0 < 1 + Real.log (s200α p) ∧
      1 ≤ s200α p / (1 - p) ∧ 0 < s200Φ (s200α p / (1 - p)) := by
  have hq0 : 0 < 1 - p := by linarith
  set x := 1 / (Real.exp 1 * (1 - p)) with hx
  have hαq : s200α p / (1 - p) = x + s200Φ x / 2 := by
    unfold s200α; rw [← hx, hx]; field_simp
  have h1 : 1 / Real.exp 1 < s200α p := by
    unfold s200α; rw [← hx]; have : 0 < (1 - p) * s200Φ x / 2 := by positivity
    linarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · have h0 : 0 < 1 / Real.exp 1 := by positivity
    have := Real.log_lt_log h0 h1
    rw [one_div, Real.log_inv, Real.log_exp] at this
    linarith
  · rw [hαq]; have : 0 < s200Φ x / 2 := by positivity
    linarith
  · rw [hαq]
    have := s200_Φ_drop (x := x) (y := x + s200Φ x / 2) (by linarith) (by linarith)
    linarith

omit hx1 hΦ in
/-- `U = n q^k = exp(β (L - k))`. -/
lemma s200_U_eq {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n : ℝ) * (1 - p) ^ j = Real.exp (s055β p * (coverL p n - j)) := by
  rw [s055_n_eq hp0 hp1 hn, s055_qpow_nat hp1, ← Real.exp_add]; ring_nf

/-- **The size `k`.** -/
lemma s200_221_k : ∀ᶠ n : ℕ in atTop, 1 ≤ coverL p n ∧
    s200α p * coverL p n < n * (1 - p) ^ s200k221 p n ∧
    (n : ℝ) * (1 - p) ^ s200k221 p n ≤ s200α p / (1 - p) * coverL p n ∧
    (s200k221 p n : ℝ) ≤ coverL p n ∧
    coverL p n - (Real.log (s200α p / (1 - p)) + Real.log (coverL p n)) / s055β p ≤
      s200k221 p n ∧ 1 ≤ s200k221 p n := by
  obtain ⟨hα, hα1, hαq, -⟩ := s200_α_facts hp0 hp1 hx1 hΦ
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have hα0 : 0 < s200α p := lt_trans (by positivity) hα
  have hL := tendsto_coverL hp0 hp1
  have hlog : ∀ᶠ n : ℕ in atTop,
      (Real.log (s200α p / (1 - p)) + Real.log (coverL p n)) / s055β p + 1 ≤ coverL p n := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2' := (h1.const_mul (1 / s055β p))
    rw [mul_zero] at h2'
    filter_upwards [hL.eventually (h2'.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
      hL.eventually_ge_atTop (2 * (Real.log (s200α p / (1 - p)) / s055β p + 1)),
      hL.eventually_gt_atTop 0] with n h3 h4 h5
    have e : (Real.log (s200α p / (1 - p)) + Real.log (coverL p n)) / s055β p =
        Real.log (s200α p / (1 - p)) / s055β p +
          1 / s055β p * (Real.log (coverL p n) / coverL p n) * coverL p n := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h3 h5.le
    linarith
  filter_upwards [hL.eventually_ge_atTop (max 1 (1 / s200α p)), eventually_ge_atTop 1,
    eventually_coverL_le hp0 hp1 (s200α p / (1 - p)) 1 1 one_pos, hlog] with n hL1 hn hbig hlg
  have hL1' : 1 ≤ coverL p n := le_trans (le_max_left _ _) hL1
  have hL0 : 0 < coverL p n := by linarith
  have hαL : 1 ≤ s200α p * coverL p n := by
    have := le_trans (le_max_right _ _) hL1
    rw [div_le_iff₀ hα0] at this; linarith
  have hspec := rhoN_spec hp0 hp1 (γ := s200α p) (n := n) (by positivity) (by
    rw [show s200α p * coverL p n / (1 - p) = s200α p / (1 - p) * coverL p n by ring]
    linarith)
  have hk := hspec
  rw [← s200k221] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have hk2' : (n : ℝ) * (1 - p) ^ s200k221 p n ≤ s200α p / (1 - p) * coverL p n := by
    rw [show s200α p / (1 - p) * coverL p n = s200α p * coverL p n / (1 - p) by ring]; exact hk2
  have hU := s200_U_eq hp0 hp1 hn (s200k221 p n)
  -- `k < L`
  have hkL : (s200k221 p n : ℝ) ≤ coverL p n := by
    have h1 : 1 < Real.exp (s055β p * (coverL p n - s200k221 p n)) := by
      rw [← hU]; linarith
    have : 0 < s055β p * (coverL p n - s200k221 p n) := by
      by_contra h; push Not at h
      have := Real.exp_le_one_iff.2 h; linarith
    have : 0 < coverL p n - s200k221 p n := pos_of_mul_pos_right this hβ.le
    linarith
  -- `k ≥ L - (log(α/q) + log L)/β`
  have hklo : coverL p n - (Real.log (s200α p / (1 - p)) + Real.log (coverL p n)) / s055β p ≤
      s200k221 p n := by
    have h1 : Real.exp (s055β p * (coverL p n - s200k221 p n)) ≤
        s200α p / (1 - p) * coverL p n := by
      rw [← hU]; exact hk2'
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul (by positivity) hL0.ne'] at h2
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hβ]
    linarith
  refine ⟨hL1', hk1, hk2', hkL, hklo, ?_⟩
  have : (1 : ℝ) ≤ s200k221 p n := by linarith
  exact_mod_cast this

/-- **The size `c`.** -/
lemma s200_221_c : ∀ᶠ n : ℕ in atTop,
    (s200c221 p n = ⌊(n : ℝ) * (1 - p) ^ s200k221 p n⌋₊ ∨
      (3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ s200k221 p n ∧
        coverL p n - 2 * Real.log (coverL p n) / s055β p - 1 ≤ s200c221 p n)) ∧
    (s200c221 p n : ℝ) ≤ (n : ℝ) * (1 - p) ^ s200k221 p n ∧
    (s200c221 p n : ℝ) ≤ coverL p n - 2 * Real.log (coverL p n) / s055β p ∧
    coverL p n / 3 ≤ s200c221 p n ∧ 1 ≤ s200c221 p n ∧
    coverL p n ^ 2 ≤ (n : ℝ) * (1 - p) ^ s200c221 p n ∧
    (1 - p) ^ s200c221 p n ≤ Real.exp (-(s055β p * coverL p n / 3)) := by
  obtain ⟨hα, hα1, hαq, -⟩ := s200_α_facts hp0 hp1 hx1 hΦ
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  have he3 : (1 : ℝ) / 3 + 1 / 100 < s200α p := by
    have := Real.exp_one_lt_d9
    have h : 1 / 3 + 1 / 100 < 1 / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have hlog : ∀ᶠ n : ℕ in atTop, 2 * Real.log (coverL p n) / s055β p + 2 ≤ coverL p n / 4 := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2' := h1.const_mul (2 / s055β p)
    rw [mul_zero] at h2'
    filter_upwards [hL.eventually (h2'.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))),
      hL.eventually_ge_atTop 16, hL.eventually_gt_atTop 0] with n h3 h4 h5
    have e : 2 * Real.log (coverL p n) / s055β p =
        2 / s055β p * (Real.log (coverL p n) / coverL p n) * coverL p n := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h3 h5.le
    linarith
  filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, hlog, hL.eventually_ge_atTop 300,
    eventually_ge_atTop 1] with n hk hlg hL300 hn
  obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := hk
  set L := coverL p n with hLdef
  set U := (n : ℝ) * (1 - p) ^ s200k221 p n with hUdef
  set y := L - 2 * Real.log L / s055β p with hy
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hy0 : 0 ≤ y := by
    have : 0 ≤ 2 * Real.log L / s055β p := by positivity
    linarith
  have hcL_eq : s200cL p n = ⌊y⌋₊ := by
    unfold s200cL; congr 1; rw [hy, Real.logb]; unfold s055β; ring
  have hcL1 : (s200cL p n : ℝ) ≤ y := by rw [hcL_eq]; exact Nat.floor_le hy0
  have hcL2 : y - 1 < s200cL p n := by
    rw [hcL_eq]; have := Nat.lt_floor_add_one y; linarith
  have hU0 : 0 ≤ U := by linarith [mul_pos (by linarith : (0 : ℝ) < s200α p) (by linarith : 0 < L)]
  have hfl1 : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU0
  have hfl2 : U - 1 < ⌊U⌋₊ := by have := Nat.lt_floor_add_one U; linarith
  have hc_def : s200c221 p n = min ⌊U⌋₊ (s200cL p n) := rfl
  have hc1 : (s200c221 p n : ℝ) ≤ ⌊U⌋₊ := by
    rw [hc_def]; exact_mod_cast min_le_left _ _
  have hc2 : (s200c221 p n : ℝ) ≤ s200cL p n := by
    rw [hc_def]; exact_mod_cast min_le_right _ _
  have hc3 : L / 3 ≤ s200c221 p n := by
    rcases min_choice ⌊U⌋₊ (s200cL p n) with h | h
    · rw [hc_def, h]
      nlinarith
    · rw [hc_def, h]; linarith
  have hcge1 : 1 ≤ s200c221 p n := by
    have : (1 : ℝ) ≤ s200c221 p n := by linarith
    exact_mod_cast this
  have hcy : (s200c221 p n : ℝ) ≤ y := hc2.trans hcL1
  refine ⟨?_, hc1.trans hfl1, hcy, hc3, hcge1, ?_, ?_⟩
  · by_cases h : ⌊U⌋₊ ≤ s200cL p n
    · left; rw [hc_def, min_eq_left h]
    · right
      push Not at h
      have hc_eq : s200c221 p n = s200cL p n := by rw [hc_def, min_eq_right h.le]
      have h' : (s200cL p n : ℝ) < ⌊U⌋₊ := by exact_mod_cast h
      refine ⟨by linarith, by rw [hc_eq]; linarith⟩
  · rw [s200_U_eq hp0 hp1 hn]
    have : 2 * Real.log L ≤ s055β p * (L - s200c221 p n) := by
      have := mul_le_mul_of_nonneg_left hcy hβ.le
      rw [hy] at this
      have e : s055β p * (L - 2 * Real.log L / s055β p) = s055β p * L - 2 * Real.log L := by
        field_simp
      nlinarith
    calc L ^ 2 = Real.exp (2 * Real.log L) := by
          rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add,
            Real.exp_log (by linarith)]; ring
      _ ≤ _ := Real.exp_le_exp.2 this
  · rw [s055_qpow_nat hp1]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hc3 hβ.le
    linarith

end Params

/-! ## The exponent of `E W''` in the two cases -/

lemma s200_key1 {L k c U α Γ β δ : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) (hΓ : 1 ≤ Γ) (hα0 : 0 < α)
    (hk : L - (Real.log Γ + Real.log L) / β ≤ k) (hc : U - 1 < c) (hU1 : α * L < U)
    (hU2 : U ≤ Γ * L) (hδ : δ ≤ 1 + Real.log α) (hα : 0 < 1 + Real.log α) :
    δ * L - ((1 + Real.log Γ) ^ 2 / β + 2 * (1 + Real.log Γ) / β + (1 + Real.log Γ) + 1) *
      (1 + Real.log L) ≤ k * (1 + Real.log (U / L)) + c * (1 + Real.log 1) - U := by
  set C := 1 + Real.log Γ with hC
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogΓ : 0 ≤ Real.log Γ := Real.log_nonneg hΓ
  have hC1 : 1 ≤ C := by linarith
  have hγ1 : α < U / L := by rw [lt_div_iff₀ hL0]; linarith
  have hγ2 : U / L ≤ Γ := by rw [div_le_iff₀ hL0]; linarith
  have hlg1 : Real.log α ≤ Real.log (U / L) := Real.log_le_log hα0 hγ1.le
  have hlg2 : Real.log (U / L) ≤ Real.log Γ := Real.log_le_log (hα0.trans hγ1) hγ2
  set E := (Real.log Γ + Real.log L) / β with hE
  have hE0 : 0 ≤ E := by positivity
  have h1 : (L - E) * (1 + Real.log (U / L)) ≤ k * (1 + Real.log (U / L)) :=
    mul_le_mul_of_nonneg_right hk (by linarith)
  have h2 : E * (1 + Real.log (U / L)) ≤ E * C := mul_le_mul_of_nonneg_left (by linarith) hE0
  have h3 : δ * L ≤ L * (1 + Real.log (U / L)) := by nlinarith
  have h4 : E * C ≤ C ^ 2 / β * (1 + Real.log L) := by
    rw [hE, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ]
    have e : Real.log Γ = C - 1 := by rw [hC]; ring
    rw [e]
    have : C * Real.log L ≤ C ^ 2 * Real.log L :=
      mul_le_mul_of_nonneg_right (by nlinarith) hlogL
    nlinarith
  have h5 : 0 ≤ (2 * C / β + C + 1) * (1 + Real.log L) - 1 := by
    have : 0 ≤ 2 * C / β := by positivity
    nlinarith
  rw [Real.log_one, add_zero, mul_one]
  nlinarith

lemma s200_key2 {L k c U Γ β δ : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) (hΓ : 1 ≤ Γ)
    (hk : L - (Real.log Γ + Real.log L) / β ≤ k) (hc : L - 2 * Real.log L / β - 1 ≤ c)
    (hU1 : 3 / 4 * L ≤ U) (hU2 : U ≤ Γ * L) (hδ : δ ≤ min (1 / 2) (s200Φ Γ)) :
    δ * L - ((1 + Real.log Γ) ^ 2 / β + 2 * (1 + Real.log Γ) / β + (1 + Real.log Γ) + 1) *
      (1 + Real.log L) ≤ k * (1 + Real.log (U / L)) + c * (1 + Real.log (U / L)) - U := by
  set C := 1 + Real.log Γ with hC
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogΓ : 0 ≤ Real.log Γ := Real.log_nonneg hΓ
  have hC1 : 1 ≤ C := by linarith
  have hγ1 : 3 / 4 ≤ U / L := by rw [le_div_iff₀ hL0]; linarith
  have hγ2 : U / L ≤ Γ := by rw [div_le_iff₀ hL0]; linarith
  have hlg1 : -(1 / 3) ≤ Real.log (U / L) := by
    have := Real.log_le_log (by norm_num) hγ1
    have h34 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    norm_num at h34
    linarith
  have hlg2 : Real.log (U / L) ≤ Real.log Γ := Real.log_le_log (by linarith) hγ2
  have hΦ : δ ≤ s200Φ (U / L) := by
    have := s200_Φ_min (by norm_num : (0 : ℝ) < 3 / 4) hγ1 hγ2
    have h34 := s200_Φ_34
    have : δ ≤ min (s200Φ (3 / 4)) (s200Φ Γ) := by
      refine le_min ?_ ?_
      · exact (hδ.trans (min_le_left _ _)).trans h34
      · exact hδ.trans (min_le_right _ _)
    linarith
  unfold s200Φ at hΦ
  set E' := (Real.log Γ + Real.log L) / β + 2 * Real.log L / β + 1 with hE'
  have hE0 : 0 ≤ E' := by positivity
  have hkc : 2 * L - E' ≤ k + c := by rw [hE']; linarith
  have h1 : (2 * L - E') * (1 + Real.log (U / L)) ≤ (k + c) * (1 + Real.log (U / L)) :=
    mul_le_mul_of_nonneg_right hkc (by linarith)
  have h2 : E' * (1 + Real.log (U / L)) ≤ E' * C := mul_le_mul_of_nonneg_left (by linarith) hE0
  have h3 : δ * L ≤ (2 + 2 * Real.log (U / L) - U / L) * L := mul_le_mul_of_nonneg_right hΦ hL0.le
  have hUL : U / L * L = U := by field_simp
  have h4 : E' * C ≤ (C ^ 2 / β + 2 * C / β + C + 1) * (1 + Real.log L) := by
    rw [hE']
    have e : ((Real.log Γ + Real.log L) / β + 2 * Real.log L / β + 1) * C =
        (C * Real.log Γ + 3 * C * Real.log L) / β + C := by field_simp; ring
    rw [e]
    have e2 : (C ^ 2 / β + 2 * C / β + C + 1) * (1 + Real.log L) =
        (C ^ 2 + 2 * C + (C ^ 2 + 2 * C) * Real.log L) / β + (C + 1) * (1 + Real.log L) := by
      field_simp; ring
    rw [e2]
    have : (C * Real.log Γ + 3 * C * Real.log L) / β ≤
        (C ^ 2 + 2 * C + (C ^ 2 + 2 * C) * Real.log L) / β := by
      refine div_le_div_of_nonneg_right ?_ hβ.le
      have e : Real.log Γ = C - 1 := by rw [hC]; ring
      rw [e]
      have : C * Real.log L ≤ C ^ 2 * Real.log L :=
        mul_le_mul_of_nonneg_right (by nlinarith) hlogL
      nlinarith
    nlinarith
  nlinarith

section Params2

variable (hp0 : 0 < p) (hp1 : p < 1) (hx1 : 1 ≤ 1 / (Real.exp 1 * (1 - p)))
  (hΦ : 0 < s200Φ (1 / (Real.exp 1 * (1 - p))))
include hp0 hp1 hx1 hΦ

/-- **Steps 1 and 3 of Theorem 55(a)** for the book's sizes: `E W'' → ∞` and
`E[W''²]/E[W'']² → 1`. -/
theorem s200_221_moment :
    Tendsto (fun n => s200EW p n (s200k221 p n) (s200c221 p n)) atTop atTop ∧
    Tendsto (fun n => s059ratio p n (s200k221 p n) (s200c221 p n)) atTop (𝓝 1) := by
  obtain ⟨hα, hα1, hαq, hΦα⟩ := s200_α_facts hp0 hp1 hx1 hΦ
  have hβ := s055β_pos hp0 hp1
  have hα0 : 0 < s200α p := lt_trans (by positivity) hα
  set Γ := s200α p / (1 - p) with hΓ
  set C := 1 + Real.log Γ with hC
  have hlogΓ : 0 ≤ Real.log Γ := Real.log_nonneg hαq
  set δ := min (1 + Real.log (s200α p)) (min (1 / 2) (s200Φ Γ)) with hδ
  have hδ0 : 0 < δ := lt_min hα1 (lt_min (by norm_num) hΦα)
  set A := C ^ 2 / s055β p + 2 * C / s055β p + C + 1 with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ C := by linarith
    positivity
  have hEW : Tendsto (fun n => s200EW p n (s200k221 p n) (s200c221 p n)) atTop atTop := by
    refine s200_EW_tendsto hp0 hp1 (s200k221 p) (s200c221 p)
      (fun n => (n : ℝ) * (1 - p) ^ s200k221 p n / coverL p n)
      (fun n => if s200c221 p n = ⌊(n : ℝ) * (1 - p) ^ s200k221 p n⌋₊ then 1
        else (n : ℝ) * (1 - p) ^ s200k221 p n / coverL p n)
      (δ := δ) (A := A) (Γ := Γ) hδ0 ?_
    filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, s200_221_c hp0 hp1 hx1 hΦ] with n hk hc
    obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := hk
    obtain ⟨hcase, hcU, hcy, hc3, hc1, -, -⟩ := hc
    set L := coverL p n with hLdef
    set U := (n : ℝ) * (1 - p) ^ s200k221 p n with hUdef
    have hL0 : 0 < L := by linarith
    have hU0 : 0 < U := lt_of_le_of_lt (by positivity) hU1
    have hcL : (s200c221 p n : ℝ) ≤ L := by
      have : 0 ≤ 2 * Real.log L / s055β p := by
        have := Real.log_nonneg hL1; positivity
      linarith
    have haL : U / L * L = U := by field_simp
    by_cases hce : s200c221 p n = ⌊U⌋₊
    · simp only [hce, ↓reduceIte]
      rw [← hce]
      refine ⟨hk1, hc1, hkL, hcL, div_pos hU0 hL0, le_of_eq haL, one_pos, by linarith, hU2, ?_⟩
      have hc' : U - 1 < s200c221 p n := by
        rw [hce]; have := Nat.lt_floor_add_one U; linarith
      exact s200_key1 hL1 hβ hαq hα0 hklo hc' hU1 hU2 (min_le_left _ _) hα1
    · simp only [hce, ↓reduceIte]
      obtain ⟨hU34, hclo⟩ := hcase.resolve_left hce
      refine ⟨hk1, hc1, hkL, hcL, div_pos hU0 hL0, le_of_eq haL, div_pos hU0 hL0, ?_, hU2, ?_⟩
      · calc U / L * s200c221 p n ≤ U / L * L :=
            mul_le_mul_of_nonneg_left hcL (div_pos hU0 hL0).le
          _ = U := haL
      · exact s200_key2 hL1 hβ hαq hklo hclo hU34 hU2 (min_le_right _ _)
  refine ⟨hEW, ?_⟩
  refine s200_second_moment hp0 hp1 (s200k221 p) (s200c221 p) (K := Γ) hαq ?_ hEW
  filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, s200_221_c hp0 hp1 hx1 hΦ] with n hk hc
  obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := hk
  obtain ⟨-, hcU, hcy, hc3, hc1, -, -⟩ := hc
  have hlog : 0 ≤ 2 * Real.log (coverL p n) / s055β p := by
    have := Real.log_nonneg hL1; positivity
  have hU0 : 0 ≤ (n : ℝ) * (1 - p) ^ s200k221 p n := by
    have : 0 < 1 - p := by linarith
    positivity
  refine ⟨hkL, by nlinarith, hU2, by nlinarith⟩

/-- **Step 2 of Theorem 55(a)** for the book's sizes: `s055eps2 → 0`, and the side
conditions of `s055_present_of_second_moment`. -/
theorem s200_221_eps :
    (∀ᶠ n : ℕ in atTop, 1 ≤ s200k221 p n ∧ 1 ≤ s200c221 p n ∧
      0 < ((n : ℝ) - s200k221 p n - s200c221 p n) * (1 - p) ^ s200c221 p n) ∧
    Tendsto (fun n => s055eps2 p n (s200k221 p n) (s200c221 p n) (s200c221 p n)) atTop
      (𝓝 0) := by
  have hβ := s055β_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hL := tendsto_coverL hp0 hp1
  set F : ℝ → ℝ := fun L => 2 * (L ^ 1 * Real.exp (-(s055β p / 3) * L)) + 8 / L ^ 2 +
    Real.exp (s055β p * L - p / 4 * L ^ 2) +
    Real.exp (1 * s055β p * L) * Real.exp (-(p / 4) * Real.exp (s055β p * L)) with hF
  have hF0 : Tendsto F atTop (𝓝 0) := by
    have t1 := (s055_tendsto_pow_exp 1 (b := s055β p / 3) (by positivity)).const_mul 2
    have t2 : Tendsto (fun L : ℝ => 8 / L ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have t3 : Tendsto (fun L : ℝ => Real.exp (s055β p * L - p / 4 * L ^ 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine Filter.tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
      filter_upwards [eventually_ge_atTop (4 * (s055β p + 1) / p)] with L hL
      have hL0 : 0 ≤ L := le_trans (by positivity) hL
      have : 4 * (s055β p + 1) ≤ p * L := by
        rw [div_le_iff₀ hp0] at hL; linarith
      nlinarith
    have t4 := s055_tendsto_exp_exp 1 (c := p / 4) (d := s055β p) (by positivity) hβ
    have := ((t1.add t2).add t3).add t4
    simpa [hF] using this
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-(s055β p * coverL p n / 3)) ≤ 1 / 4 := by
    have : Tendsto (fun L : ℝ => Real.exp (-(s055β p * L / 3))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h := tendsto_id.const_mul_atTop (by positivity : 0 < s055β p / 3)
      exact (tendsto_neg_atTop_atBot.comp h).congr fun L => by simp; ring
    exact hL.eventually (this.eventually (ge_mem_nhds (by norm_num)))
  have hev : ∀ᶠ n : ℕ in atTop, (1 ≤ s200k221 p n ∧ 1 ≤ s200c221 p n ∧
      0 < ((n : ℝ) - s200k221 p n - s200c221 p n) * (1 - p) ^ s200c221 p n) ∧
      0 ≤ s055eps2 p n (s200k221 p n) (s200c221 p n) (s200c221 p n) ∧
      s055eps2 p n (s200k221 p n) (s200c221 p n) (s200c221 p n) ≤ F (coverL p n) := by
    filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, s200_221_c hp0 hp1 hx1 hΦ,
      eventually_coverL_le hp0 hp1 16 0 1 one_pos, hsmall, eventually_ge_atTop 1]
      with n hk hc h16 hsm hn
    obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := hk
    obtain ⟨-, hcU, hcy, hc3, hc1, hLc, hqc⟩ := hc
    set L := coverL p n with hLdef
    set k := s200k221 p n
    set c := s200c221 p n
    have hlog : 0 ≤ 2 * Real.log L / s055β p := by
      have := Real.log_nonneg hL1; positivity
    have hcL : (c : ℝ) ≤ L := by linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hqc0 : 0 < (1 - p) ^ c := pow_pos hq0 c
    have hN : (n : ℝ) / 2 ≤ (n : ℝ) - k - c := by linarith
    have hNq : L ^ 2 / 2 ≤ ((n : ℝ) - k - c) * (1 - p) ^ c := by
      have := mul_le_mul_of_nonneg_right hN hqc0.le
      nlinarith
    have hL2 : 0 < L ^ 2 := by positivity
    have hpos : 0 < ((n : ℝ) - k - c) * (1 - p) ^ c := by linarith
    have hnexp : (n : ℝ) = Real.exp (s055β p * L) := s055_n_eq hp0 hp1 hn
    refine ⟨⟨hk1, hc1, hpos⟩, ?_, ?_⟩
    · unfold s055eps2
      have : 0 ≤ ((k : ℝ) + c) * (1 - p) ^ c := by positivity
      have : 0 ≤ 4 / (((n : ℝ) - k - c) * (1 - p) ^ c) := by positivity
      positivity
    · unfold s055eps2
      simp only [hF]
      have T1 : ((k : ℝ) + c) * (1 - p) ^ c ≤ 2 * (L ^ 1 * Real.exp (-(s055β p / 3) * L)) := by
        rw [pow_one, show -(s055β p / 3) * L = -(s055β p * L / 3) by ring]
        have : (k : ℝ) + c ≤ 2 * L := by linarith
        nlinarith
      have T2 : 4 / (((n : ℝ) - k - c) * (1 - p) ^ c) ≤ 8 / L ^ 2 := by
        rw [div_le_div_iff₀ hpos hL2]; nlinarith
      have T3 : (n : ℝ) * Real.exp (-p * (((n : ℝ) - k - c) * (1 - p) ^ c / 2)) ≤
          Real.exp (s055β p * L - p / 4 * L ^ 2) := by
        have e3 : (n : ℝ) * Real.exp (-p * (((n : ℝ) - k - c) * (1 - p) ^ c / 2)) =
            Real.exp (s055β p * L + -p * (((n : ℝ) - k - c) * (1 - p) ^ c / 2)) := by
          rw [Real.exp_add, ← hnexp]
        rw [e3]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      have T4 : (n : ℝ) * Real.exp (-p * ((n : ℝ) - k - c - 3 * ((n : ℝ) * (1 - p) ^ c) / 2)) ≤
          Real.exp (1 * s055β p * L) * Real.exp (-(p / 4) * Real.exp (s055β p * L)) := by
        rw [one_mul, ← hnexp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hn0.le
        have : (n : ℝ) * (1 - p) ^ c ≤ n / 4 := by nlinarith
        nlinarith
      linarith
  refine ⟨hev.mono fun n h => h.1, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hF0.comp hL)
    (hev.mono fun n h => h.2.1) (hev.mono fun n h => h.2.2)

end Params2

end Modal.Random
