import Maths.Random.S200F221

/-!
# S57 (monograph Theorem 7.6), part (a): the moments of `W''` with a smaller class

For `1/(eγ₊) < q ≤ 1/e` (`x = 1/(eq) ≥ 1`, `Φ₁(x) > 0`) the sizes of Theorem 55(a)
(`Maths/Random/S200F221.lean`): `k = s200k221 p n` (`α L < U = n q^k ≤ α L/q`), but the class
size `c = min(⌊U⌋, ⌊L - K log_{1/q} L⌋)` with a constant `K ≥ 2` (Theorem 55 has `K = 2`; the
book's Theorem 57 has `L - 3a√L`). The room `K log_{1/q} L` is left for the classes of the other
seeds whose index is in `I`.

* `s039_c57_facts`, `s039_key2K`: the analogues of `s200_221_c`, `s200_key2`;
* `s039_moment57`: `E W'' → ∞` and `E[W''²]/E[W'']² → 1`.
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {p : ℝ}

/-- `c = min(⌊U⌋, ⌊L - K log_{1/q} L⌋)`. -/
noncomputable def s039c57 (p K : ℝ) (n : ℕ) : ℕ :=
  min ⌊(n : ℝ) * (1 - p) ^ s200k221 p n⌋₊
    ⌊coverL p n - K * (Real.log (coverL p n) / s055β p)⌋₊

lemma s039_key2K {L k c U Γ β δ K : ℝ} (hL : 1 ≤ L) (hβ : 0 < β) (hΓ : 1 ≤ Γ) (hK : 0 ≤ K)
    (hk : L - (Real.log Γ + Real.log L) / β ≤ k) (hc : L - K * Real.log L / β - 1 ≤ c)
    (hU1 : 3 / 4 * L ≤ U) (hU2 : U ≤ Γ * L) (hδ : δ ≤ min (1 / 2) (s200Φ Γ)) :
    δ * L - ((1 + Real.log Γ) ^ 2 / β + K * (1 + Real.log Γ) / β + (1 + Real.log Γ) + 1) *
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
  set E' := (Real.log Γ + Real.log L) / β + K * Real.log L / β + 1 with hE'
  have hE0 : 0 ≤ E' := by positivity
  have hkc : 2 * L - E' ≤ k + c := by rw [hE']; linarith
  have h1 : (2 * L - E') * (1 + Real.log (U / L)) ≤ (k + c) * (1 + Real.log (U / L)) :=
    mul_le_mul_of_nonneg_right hkc (by linarith)
  have h2 : E' * (1 + Real.log (U / L)) ≤ E' * C := mul_le_mul_of_nonneg_left (by linarith) hE0
  have h3 : δ * L ≤ (2 + 2 * Real.log (U / L) - U / L) * L := mul_le_mul_of_nonneg_right hΦ hL0.le
  have hUL : U / L * L = U := by field_simp
  have h4 : E' * C ≤ (C ^ 2 / β + K * C / β + C + 1) * (1 + Real.log L) := by
    rw [hE']
    have e : ((Real.log Γ + Real.log L) / β + K * Real.log L / β + 1) * C =
        (C * Real.log Γ + (1 + K) * C * Real.log L) / β + C := by field_simp; ring
    rw [e]
    have e2 : (C ^ 2 / β + K * C / β + C + 1) * (1 + Real.log L) =
        (C ^ 2 + K * C + (C ^ 2 + K * C) * Real.log L) / β + (C + 1) * (1 + Real.log L) := by
      field_simp; ring
    rw [e2]
    have : (C * Real.log Γ + (1 + K) * C * Real.log L) / β ≤
        (C ^ 2 + K * C + (C ^ 2 + K * C) * Real.log L) / β := by
      refine div_le_div_of_nonneg_right ?_ hβ.le
      have e : Real.log Γ = C - 1 := by rw [hC]; ring
      rw [e]
      have : C * Real.log L ≤ C ^ 2 * Real.log L :=
        mul_le_mul_of_nonneg_right (by nlinarith) hlogL
      have : 0 ≤ K * C := by positivity
      nlinarith
    nlinarith
  nlinarith

section Params

variable (hp0 : 0 < p) (hp1 : p < 1) (hx1 : 1 ≤ 1 / (Real.exp 1 * (1 - p)))
  (hΦ : 0 < s200Φ (1 / (Real.exp 1 * (1 - p))))
include hp0 hp1 hx1 hΦ

/-- **The size `c`.** -/
lemma s039_c57_facts {K : ℝ} (hK : 0 ≤ K) : ∀ᶠ n : ℕ in atTop,
    (s039c57 p K n = ⌊(n : ℝ) * (1 - p) ^ s200k221 p n⌋₊ ∨
      (3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ s200k221 p n ∧
        coverL p n - K * Real.log (coverL p n) / s055β p - 1 ≤ s039c57 p K n)) ∧
    (s039c57 p K n : ℝ) ≤ (n : ℝ) * (1 - p) ^ s200k221 p n ∧
    (s039c57 p K n : ℝ) ≤ coverL p n - K * (Real.log (coverL p n) / s055β p) ∧
    coverL p n / 3 ≤ s039c57 p K n ∧ 1 ≤ s039c57 p K n := by
  obtain ⟨hα, hα1, hαq, -⟩ := s200_α_facts hp0 hp1 hx1 hΦ
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  have he3 : (1 : ℝ) / 3 + 1 / 100 < s200α p := by
    have := Real.exp_one_lt_d9
    have h : 1 / 3 + 1 / 100 < 1 / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have hlog : ∀ᶠ n : ℕ in atTop, K * (Real.log (coverL p n) / s055β p) + 2 ≤ coverL p n / 4 := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2' := h1.const_mul (K / s055β p)
    rw [mul_zero] at h2'
    filter_upwards [hL.eventually (h2'.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))),
      hL.eventually_ge_atTop 16, hL.eventually_gt_atTop 0] with n h3 h4 h5
    have e : K * (Real.log (coverL p n) / s055β p) =
        K / s055β p * (Real.log (coverL p n) / coverL p n) * coverL p n := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h3 h5.le
    linarith
  filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, hlog, hL.eventually_ge_atTop 300,
    eventually_ge_atTop 1] with n hk hlg hL300 hn
  obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := hk
  set L := coverL p n with hLdef
  set U := (n : ℝ) * (1 - p) ^ s200k221 p n with hUdef
  set y := L - K * (Real.log L / s055β p) with hy
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hy0 : 0 ≤ y := by
    have : 0 ≤ K * (Real.log L / s055β p) := by positivity
    linarith
  have hcL1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hcL2 : y - 1 < ⌊y⌋₊ := by have := Nat.lt_floor_add_one y; linarith
  have hU0 : 0 ≤ U := by linarith [mul_pos (by linarith : (0 : ℝ) < s200α p) (by linarith : 0 < L)]
  have hfl1 : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU0
  have hfl2 : U - 1 < ⌊U⌋₊ := by have := Nat.lt_floor_add_one U; linarith
  have hc_def : s039c57 p K n = min ⌊U⌋₊ ⌊y⌋₊ := rfl
  have hc1 : (s039c57 p K n : ℝ) ≤ ⌊U⌋₊ := by
    rw [hc_def]; exact_mod_cast min_le_left _ _
  have hc2 : (s039c57 p K n : ℝ) ≤ ⌊y⌋₊ := by
    rw [hc_def]; exact_mod_cast min_le_right _ _
  have hc3 : L / 3 ≤ s039c57 p K n := by
    rcases min_choice ⌊U⌋₊ ⌊y⌋₊ with h | h
    · rw [hc_def, h]
      nlinarith
    · rw [hc_def, h]; linarith
  have hcge1 : 1 ≤ s039c57 p K n := by
    have : (1 : ℝ) ≤ s039c57 p K n := by linarith
    exact_mod_cast this
  have hyK : y = L - K * Real.log L / s055β p - 0 := by rw [hy]; ring
  refine ⟨?_, hc1.trans hfl1, hc2.trans hcL1, hc3, hcge1⟩
  · by_cases h : ⌊U⌋₊ ≤ ⌊y⌋₊
    · left; rw [hc_def, min_eq_left h]
    · right
      push Not at h
      have hc_eq : s039c57 p K n = ⌊y⌋₊ := by rw [hc_def, min_eq_right h.le]
      have h' : (⌊y⌋₊ : ℝ) < ⌊U⌋₊ := by exact_mod_cast h
      refine ⟨by linarith, by rw [hc_eq]; linarith⟩

/-- **The moments** for `k = s200k221 p n` and `c = s039c57 p K n`, `K ≥ 0`: `E W'' → ∞` and
`E[W''²]/E[W'']² → 1`. -/
theorem s039_moment57 {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n => s200EW p n (s200k221 p n) (s039c57 p K n)) atTop atTop ∧
    Tendsto (fun n => s059ratio p n (s200k221 p n) (s039c57 p K n)) atTop (𝓝 1) := by
  obtain ⟨hα, hα1, hαq, hΦα⟩ := s200_α_facts hp0 hp1 hx1 hΦ
  have hβ := s055β_pos hp0 hp1
  have hα0 : 0 < s200α p := lt_trans (by positivity) hα
  set Γ := s200α p / (1 - p) with hΓ
  set C := 1 + Real.log Γ with hC
  have hlogΓ : 0 ≤ Real.log Γ := Real.log_nonneg hαq
  set δ := min (1 + Real.log (s200α p)) (min (1 / 2) (s200Φ Γ)) with hδ
  have hδ0 : 0 < δ := lt_min hα1 (lt_min (by norm_num) hΦα)
  set A := C ^ 2 / s055β p + K * C / s055β p + C + 1 with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ C := by linarith
    positivity
  set A₁ := C ^ 2 / s055β p + 2 * C / s055β p + C + 1 with hA₁
  have hA₁0 : 0 ≤ A₁ := by
    have : 0 ≤ C := by linarith
    positivity
  have hEW : Tendsto (fun n => s200EW p n (s200k221 p n) (s039c57 p K n)) atTop atTop := by
    refine s200_EW_tendsto hp0 hp1 (s200k221 p) (s039c57 p K)
      (fun n => (n : ℝ) * (1 - p) ^ s200k221 p n / coverL p n)
      (fun n => if s039c57 p K n = ⌊(n : ℝ) * (1 - p) ^ s200k221 p n⌋₊ then 1
        else (n : ℝ) * (1 - p) ^ s200k221 p n / coverL p n)
      (δ := δ) (A := A + A₁) (Γ := Γ) hδ0 ?_
    filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, s039_c57_facts hp0 hp1 hx1 hΦ hK] with n hk hc
    obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := hk
    obtain ⟨hcase, hcU, hcy, hc3, hc1⟩ := hc
    set L := coverL p n with hLdef
    set U := (n : ℝ) * (1 - p) ^ s200k221 p n with hUdef
    have hL0 : 0 < L := by linarith
    have hU0 : 0 < U := lt_of_le_of_lt (by positivity) hU1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hcL : (s039c57 p K n : ℝ) ≤ L := by
      have : 0 ≤ K * (Real.log L / s055β p) := by positivity
      linarith
    have haL : U / L * L = U := by field_simp
    have h1L : 0 ≤ 1 + Real.log L := by linarith
    by_cases hce : s039c57 p K n = ⌊U⌋₊
    · simp only [hce, ↓reduceIte]
      rw [← hce]
      refine ⟨hk1, hc1, hkL, hcL, div_pos hU0 hL0, le_of_eq haL, one_pos, by linarith, hU2, ?_⟩
      have hc' : U - 1 < s039c57 p K n := by
        rw [hce]; have := Nat.lt_floor_add_one U; linarith
      have := s200_key1 (δ := δ) hL1 hβ hαq hα0 hklo hc' hU1 hU2 (min_le_left _ _) hα1
      have : 0 ≤ A * (1 + Real.log L) := mul_nonneg hA0 h1L
      nlinarith
    · simp only [hce, ↓reduceIte]
      obtain ⟨hU34, hclo⟩ := hcase.resolve_left hce
      refine ⟨hk1, hc1, hkL, hcL, div_pos hU0 hL0, le_of_eq haL, div_pos hU0 hL0, ?_, hU2, ?_⟩
      · calc U / L * s039c57 p K n ≤ U / L * L :=
            mul_le_mul_of_nonneg_left hcL (div_pos hU0 hL0).le
          _ = U := haL
      · have := s039_key2K (δ := δ) hL1 hβ hαq hK hklo hclo hU34 hU2 (min_le_right _ _)
        have : 0 ≤ A₁ * (1 + Real.log L) := mul_nonneg hA₁0 h1L
        nlinarith
  refine ⟨hEW, ?_⟩
  refine s200_second_moment hp0 hp1 (s200k221 p) (s039c57 p K) (K := Γ) hαq ?_ hEW
  filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, s039_c57_facts hp0 hp1 hx1 hΦ hK] with n hk hc
  obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := hk
  obtain ⟨-, hcU, hcy, hc3, hc1⟩ := hc
  have hlog : 0 ≤ K * (Real.log (coverL p n) / s055β p) := by
    have := Real.log_nonneg hL1; positivity
  have hU0 : 0 ≤ (n : ℝ) * (1 - p) ^ s200k221 p n := by
    have : 0 < 1 - p := by linarith
    positivity
  refine ⟨hkL, by nlinarith, hU2, by nlinarith⟩

end Params

end Modal.Random
