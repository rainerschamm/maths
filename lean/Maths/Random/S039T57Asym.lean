import Maths.Random.S039Asym
import Maths.Random.S039T57EW

/-!
# S57 (monograph Theorem 7.6), part (a), presence: the seed point without a loop in `I`,
`1/(eγ₊) < q ≤ 1/e`

The seed point `s_{i₀}` has no loop and `i₀ ∈ I`; `x = 1/(eq) ≥ 1` with `Φ₁(x) > 0`. Sizes
(`ℓ = log_{1/q} L`): `k = s200k221 p n` (Theorem 55(a)), `c = min(⌊U⌋, ⌊L - Kℓ⌋)` with
`K = 2 + 5a/(2q)`; the other seeds with index in `I`: `2ℓ < n q^{k_j} ≤ 2ℓ/q` (classes of about
`log L` points, where the book takes `√L`); index not in `I`: `2L < n q^{k_j} ≤ 2L/q`.
`l₂ = (5/4)ℓ`, `l₃ = (5/4)L`, `l₅ = L - 2ℓ`, `l₆ = n/(2(n_b+1))`.
`s039_present_57`: the frame is present.
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Fintype F] [DecidableEq F] {a : ℕ}

/-- `ℓ = log_{1/q} L`. -/
noncomputable def s057ℓ (p : ℝ) (n : ℕ) : ℝ := Real.log (coverL p n) / s055β p

/-- `K = 2 + 5a/(2q)`. -/
noncomputable def s057K (p : ℝ) (a : ℕ) : ℝ := 2 + 5 * a / (2 * (1 - p))

section Defs

variable (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (i₀ : Fin a) (p : ℝ)

/-- The sizes of all seeds. -/
noncomputable def s057ks (n : ℕ) (j : Fin a) : ℕ :=
  if j = i₀ then s200k221 p n
  else if j ∈ D.Iset RF then rhoN p (2 * s057ℓ p n / coverL p n) n else rhoN p 2 n

/-- The class size of `i₀`. -/
noncomputable def s057c (n : ℕ) : ℕ := s039c57 p (s057K p a) n

/-- The lower windows. -/
noncomputable def s057lo (n : ℕ) (j : Fin a) : ℝ :=
  if j = i₀ then (s057c (a := a) p n : ℝ) else 3 / 4 * s039mu p n (s057ks D RF i₀ p n) j

/-- The upper windows. -/
noncomputable def s057hi (n : ℕ) (j : Fin a) : ℝ :=
  if j = i₀ then (s057c (a := a) p n : ℝ) else 5 / 4 * s039mu p n (s057ks D RF i₀ p n) j

end Defs

variable {RF : F → F → Prop} [DecidableRel RF] {D : InSeedData F a} {i₀ : Fin a} {p : ℝ}

/-- The facts for a small seed. -/
def s057RFs (p : ℝ) (n : ℕ) (k : ℕ) : Prop :=
  2 * s057ℓ p n < n * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ 2 * s057ℓ p n / (1 - p) ∧
    (k : ℝ) ≤ coverL p n ∧ 1 ≤ k

lemma s057_ℓ_ev (hp0 : 0 < p) (hp1 : p < 1) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ s057ℓ p n ∧ 8 * s057ℓ p n ≤ coverL p n := by
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := h1.const_mul (8 / s055β p)
  rw [mul_zero] at h2
  have hl : Tendsto (fun n : ℕ => s057ℓ p n) atTop atTop :=
    (Real.tendsto_log_atTop.comp hL).atTop_div_const hβ
  filter_upwards [hl.eventually_ge_atTop M,
    hL.eventually (h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))),
    hL.eventually_gt_atTop 0] with n h3 h4 h5
  refine ⟨h3, ?_⟩
  have e : 8 * s057ℓ p n = 8 / s055β p * (Real.log (coverL p n) / coverL p n) * coverL p n := by
    unfold s057ℓ; field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right h4 h5.le
  linarith

lemma s057_RFs_ev (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, s057RFs p n (rhoN p (2 * s057ℓ p n / coverL p n) n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  filter_upwards [s057_ℓ_ev hp0 hp1 1, eventually_coverL_le hp0 hp1 (2 / (1 - p)) 1 1 one_pos,
    eventually_ge_atTop 1] with n hℓ hbig hn
  obtain ⟨hℓ1, hℓL⟩ := hℓ
  set L := coverL p n
  set ℓ := s057ℓ p n
  have hL0 : 0 < L := by linarith
  have e : 2 * ℓ / L * L = 2 * ℓ := by field_simp
  have hspec := rhoN_spec hp0 hp1 (γ := 2 * ℓ / L) (n := n) (by rw [e]; linarith) (by
    rw [e]
    have : 2 * ℓ / (1 - p) ≤ 2 / (1 - p) * L := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq0]; linarith
    linarith)
  rw [e] at hspec
  obtain ⟨h1, h2⟩ := hspec
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hU := s200_U_eq hp0 hp1 hn (rhoN p (2 * ℓ / L) n)
  have hkL : (rhoN p (2 * ℓ / L) n : ℝ) ≤ L := by
    have h1' : 1 < Real.exp (s055β p * (L - rhoN p (2 * ℓ / L) n)) := by rw [← hU]; linarith
    have : 0 < s055β p * (L - rhoN p (2 * ℓ / L) n) := by
      by_contra h; push Not at h
      have := Real.exp_le_one_iff.2 h; linarith
    have : 0 < L - rhoN p (2 * ℓ / L) n := pos_of_mul_pos_right this hβ.le
    linarith
  refine ⟨h1, h2, hkL, ?_⟩
  by_contra h0
  push Not at h0
  have h00 : rhoN p (2 * ℓ / L) n = 0 := by omega
  rw [h00, pow_zero, mul_one] at h2
  have : 2 * ℓ / (1 - p) ≤ 2 / (1 - p) * L := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq0]; linarith
  linarith

/-- `Γ = α/q + 2/q + 1`. -/
noncomputable def s057Γ (p : ℝ) : ℝ := s200α p / (1 - p) + 2 / (1 - p) + 1

/-- **The facts for every seed size.** -/
lemma s057_ks_facts (hp0 : 0 < p) (hp1 : p < 1) (hI : i₀ ∈ D.Iset RF)
    (hα : 1 / Real.exp 1 < s200α p) {n : ℕ} (hL0 : 0 < coverL p n)
    (hℓ1 : 1 ≤ s057ℓ p n) (hℓL : 8 * s057ℓ p n ≤ coverL p n)
    (Fk : s200α p * coverL p n < n * (1 - p) ^ s200k221 p n ∧
      (n : ℝ) * (1 - p) ^ s200k221 p n ≤ s200α p / (1 - p) * coverL p n ∧
      (s200k221 p n : ℝ) ≤ coverL p n ∧ 1 ≤ s200k221 p n)
    (Fs : s057RFs p n (rhoN p (2 * s057ℓ p n / coverL p n) n))
    (F2 : s039RF p 2 n (rhoN p 2 n)) (j : Fin a) :
    1 ≤ s057ks D RF i₀ p n j ∧ (s057ks D RF i₀ p n j : ℝ) ≤ coverL p n ∧
    2 * s057ℓ p n < n * (1 - p) ^ s057ks D RF i₀ p n j ∧
    (n : ℝ) * (1 - p) ^ s057ks D RF i₀ p n j ≤ s057Γ p * coverL p n ∧
    (j ≠ i₀ → j ∈ D.Iset RF → (n : ℝ) * (1 - p) ^ s057ks D RF i₀ p n j ≤
      2 * s057ℓ p n / (1 - p)) ∧
    (j ∉ D.Iset RF → 2 * coverL p n < n * (1 - p) ^ s057ks D RF i₀ p n j) := by
  have hq0 : 0 < 1 - p := by linarith
  have he := Real.exp_one_lt_d9
  have he3 : 1 / 3 < 1 / Real.exp 1 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]; linarith
  set L := coverL p n
  set ℓ := s057ℓ p n
  have hα0 : 0 < s200α p := lt_trans (by positivity) hα
  have h2q : 0 < 2 / (1 - p) := by positivity
  have hαq : 0 < s200α p / (1 - p) := by positivity
  unfold s057Γ
  by_cases hj : j = i₀
  · subst hj
    have hks : s057ks D RF j p n j = s200k221 p n := by simp [s057ks]
    rw [hks]
    obtain ⟨h1, h2, h3, h4⟩ := Fk
    refine ⟨h4, h3, ?_, ?_, fun h => absurd rfl h, fun h => absurd hI h⟩
    · have hα3 : 1 / 3 < s200α p := by linarith
      have : 1 / 3 * L < s200α p * L := mul_lt_mul_of_pos_right hα3 hL0
      linarith
    · have : s200α p / (1 - p) * L ≤ (s200α p / (1 - p) + 2 / (1 - p) + 1) * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL0.le
      linarith
  · by_cases hjI : j ∈ D.Iset RF
    · have hks : s057ks D RF i₀ p n j = rhoN p (2 * ℓ / L) n := by simp [s057ks, hj, hjI, ℓ, L]
      rw [hks]
      obtain ⟨h1, h2, h3, h4⟩ := Fs
      refine ⟨h4, h3, h1, ?_, fun _ _ => h2, fun h => absurd hjI h⟩
      have : 2 * ℓ / (1 - p) ≤ 2 / (1 - p) * L := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq0]; linarith
      have : 2 / (1 - p) * L ≤ (s200α p / (1 - p) + 2 / (1 - p) + 1) * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL0.le
      linarith
    · have hks : s057ks D RF i₀ p n j = rhoN p 2 n := by simp [s057ks, hj, hjI]
      rw [hks]
      obtain ⟨h1, h2, h3, h4⟩ := F2
      refine ⟨h4, h3, by linarith, ?_, fun _ h => absurd h hjI, fun _ => h1⟩
      have : 2 / (1 - p) * L ≤ (s200α p / (1 - p) + 2 / (1 - p) + 1) * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL0.le
      linarith

/-- The bound `g(L)` of `ε_A + ε_B`. -/
noncomputable def s057g (p : ℝ) (a nb : ℕ) (L : ℝ) : ℝ :=
  ((a : ℝ) ^ 2 * s057Γ p + (a : ℝ) ^ 2 * s057Γ p ^ 2 + a * s057Γ p ^ 2) *
      (L ^ 2 * Real.exp (-s055β p * L)) +
    (a : ℝ) * (48 / 5) * (Real.log L / s055β p)⁻¹ +
    a * (a + 5 * a * s057Γ p / 4) * (L * Real.exp (-(5 / 4) * Real.log L)) +
    a * Real.exp (-(s055β p / 4) * L) +
    nb * Real.exp (s055β p * L - p ^ (a + 1) / (2 * (nb + 1)) * L ^ 2)

lemma s057_tendsto_g (hp0 : 0 < p) (hp1 : p < 1) (a nb : ℕ) :
    Tendsto (s057g p a nb) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have t1 := s055_tendsto_pow_exp 2 hβ
  have t3 : Tendsto (fun L : ℝ => (Real.log L / s055β p)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.atTop_div_const hβ).inv_tendsto_atTop
  have t4 : Tendsto (fun L : ℝ => L * Real.exp (-(5 / 4) * Real.log L)) atTop (𝓝 0) := by
    have h : Tendsto (fun L : ℝ => Real.exp (-(1 / 4) * Real.log L)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have := Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      exact (tendsto_neg_atTop_atBot.comp this).congr fun L => by
        simp only [Function.comp_apply]; ring
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [show L * Real.exp (-(5 / 4) * Real.log L) =
      Real.exp (Real.log L) * Real.exp (-(5 / 4) * Real.log L) by rw [Real.exp_log hL],
      ← Real.exp_add]
    congr 1; ring
  have t5 : Tendsto (fun L : ℝ => Real.exp (-(s055β p / 4) * L)) atTop (𝓝 0) := by
    have := s055_tendsto_pow_exp 0 (b := s055β p / 4) (by positivity)
    simpa using this
  have hc : 0 < p ^ (a + 1) / (2 * ((nb : ℝ) + 1)) := by positivity
  have t6 : Tendsto (fun L : ℝ => Real.exp (s055β p * L - p ^ (a + 1) / (2 * (nb + 1)) * L ^ 2))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine Filter.tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
    filter_upwards [eventually_ge_atTop ((s055β p + 1) / (p ^ (a + 1) / (2 * (nb + 1))))]
      with L hL
    have hL0 : 0 ≤ L := le_trans (by positivity) hL
    have : s055β p + 1 ≤ p ^ (a + 1) / (2 * (nb + 1)) * L := by
      rw [div_le_iff₀ hc] at hL; linarith
    nlinarith
  have := ((((t1.const_mul ((a : ℝ) ^ 2 * s057Γ p + (a : ℝ) ^ 2 * s057Γ p ^ 2 +
    a * s057Γ p ^ 2)).add (t3.const_mul ((a : ℝ) * (48 / 5)))).add
    (t4.const_mul ((a : ℝ) * (a + 5 * a * s057Γ p / 4)))).add (t5.const_mul (a : ℝ))).add
    (t6.const_mul (nb : ℝ))
  convert this using 1
  · funext L; simp only [s057g]
  · simp

set_option maxHeartbeats 1000000 in
/-- **The sizes and the bound at one `n`** (the seed point without a loop has index in `I`). -/
theorem s057_at_n (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hI : i₀ ∈ D.Iset RF)
    (hα : 1 / Real.exp 1 < s200α p) {n : ℕ} (hn1 : 1 ≤ n) (hL1 : 1 ≤ coverL p n)
    (hℓ1 : 1 ≤ s057ℓ p n) (hℓL : 8 * s057ℓ p n ≤ coverL p n)
    (Fk : s200α p * coverL p n < n * (1 - p) ^ s200k221 p n ∧
      (n : ℝ) * (1 - p) ^ s200k221 p n ≤ s200α p / (1 - p) * coverL p n ∧
      (s200k221 p n : ℝ) ≤ coverL p n ∧ 1 ≤ s200k221 p n)
    (Fc : (s057c (a := a) p n : ℝ) ≤ (n : ℝ) * (1 - p) ^ s200k221 p n ∧
      (s057c (a := a) p n : ℝ) ≤ coverL p n - s057K p a * s057ℓ p n ∧
      coverL p n / 3 ≤ s057c (a := a) p n ∧ 1 ≤ s057c (a := a) p n)
    (Fs : s057RFs p n (rhoN p (2 * s057ℓ p n / coverL p n) n))
    (F2 : s039RF p 2 n (rhoN p 2 n))
    (e1 : ((a : ℝ) * a + 1 + s057Γ p) * coverL p n + a ≤ 1 * n)
    (e2 : (a : ℝ) * coverL p n + 0 ≤ 1 / 6 * n)
    (e3 : ((a : ℝ) + 5 * a * s057Γ p / 4) * coverL p n + 2 ≤
      1 / (2 * ((D.nb : ℝ) + 1)) * n) :
    s039SizeOK D RF i₀ p n (s200k221 p n) (s057c (a := a) p n) (s057ks D RF i₀ p n)
        (s057lo D RF i₀ p n) (s057hi D RF i₀ p n) (5 / 4 * s057ℓ p n) (5 / 4 * coverL p n)
        (coverL p n - 2 * s057ℓ p n) (n / (2 * ((D.nb : ℝ) + 1))) ∧
      s039eps p n D.nb (s057c (a := a) p n) (s057ks D RF i₀ p n) (s057hi D RF i₀ p n)
        (5 / 4 * s057ℓ p n) (5 / 4 * coverL p n) (coverL p n - 2 * s057ℓ p n)
        (n / (2 * ((D.nb : ℝ) + 1))) ≤ s057g p a D.nb (coverL p n) := by
  classical
  have hfacts := fun j => s057_ks_facts (D := D) (RF := RF) (i₀ := i₀) hp0 hp1 hI hα
    (by linarith) hℓ1 hℓL Fk Fs F2 j
  obtain ⟨hU0lo, hU0hi, hkL, hk1⟩ := Fk
  obtain ⟨hc1, hcK, hc3, hc1'⟩ := Fc
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hβ := s055β_pos hp0 hp1
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hnb : (0 : ℝ) ≤ D.nb := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn1
  have hα0 : 0 < s200α p := lt_trans (by positivity) hα
  have hℓdef : s055β p * s057ℓ p n = Real.log (coverL p n) := by
    unfold s057ℓ; field_simp
  set L := coverL p n with hLdef
  set ℓ := s057ℓ p n with hℓdef'
  set ks := s057ks D RF i₀ p n with hksdef
  set k := s200k221 p n with hkdef
  set c := s057c (a := a) p n with hcdef
  set K := s057K p a with hKdef
  set Γ := s057Γ p with hΓdef
  have hL0 : 0 < L := by linarith
  have hΓ1 : 1 ≤ Γ := by
    have : 0 < s200α p / (1 - p) + 2 / (1 - p) := by positivity
    rw [hΓdef, s057Γ]; linarith
  have hk0 : ks i₀ = k := by simp [hksdef, s057ks, hkdef]
  set U0 := (n : ℝ) * (1 - p) ^ k with hU0def
  have hU0Γ : U0 ≤ Γ * L := by have := (hfacts i₀).2.2.2.1; rw [hk0] at this; exact this
  have hcΓ : (c : ℝ) ≤ Γ * L := hc1.trans hU0Γ
  have hc0 : (0 : ℝ) < c := by have : (1 : ℝ) ≤ c := by exact_mod_cast hc1'
                               linarith
  -- sums
  have hsum : ∑ j, (ks j : ℝ) ≤ a * L := by
    calc ∑ j, (ks j : ℝ) ≤ ∑ _j : Fin a, L := Finset.sum_le_sum fun j _ => (hfacts j).2.1
      _ = a * L := by simp
  have hsum0 : (0 : ℝ) ≤ ∑ j, (ks j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hsumn : ∑ j, (ks j : ℝ) ≤ n / 6 := by linarith
  have hsumlt : ∑ j, ks j < n := by
    have : ((∑ j, ks j : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this
  -- `μ_j`
  set U : Fin a → ℝ := fun j => (n : ℝ) * (1 - p) ^ ks j with hUdef
  have hmu_lo : ∀ j, 5 / 6 * U j ≤ s039mu p n ks j := fun j => by
    unfold s039mu
    have h := pow_nonneg hq0.le (ks j)
    have : 5 / 6 * (n : ℝ) ≤ n - ∑ i, (ks i : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right this h
    simp only [hUdef]; linarith
  have hmu_hi : ∀ j, s039mu p n ks j ≤ U j := fun j => by
    unfold s039mu
    have h := pow_nonneg hq0.le (ks j)
    exact mul_le_mul_of_nonneg_right (by linarith) h
  have hUlo : ∀ j, 2 * ℓ < U j := fun j => (hfacts j).2.2.1
  have hUhi : ∀ j, U j ≤ Γ * L := fun j => (hfacts j).2.2.2.1
  have hmu0 : ∀ j, 0 < s039mu p n ks j := fun j => by
    have := hmu_lo j; have := hUlo j; linarith
  -- the windows
  have hlo_eq : ∀ j, s057lo D RF i₀ p n j = if j = i₀ then (c : ℝ) else 3 / 4 * s039mu p n ks j :=
    fun j => rfl
  have hhi_eq : ∀ j, s057hi D RF i₀ p n j = if j = i₀ then (c : ℝ) else 5 / 4 * s039mu p n ks j :=
    fun j => rfl
  have hhi_le : ∀ j, s057hi D RF i₀ p n j ≤ 5 / 4 * (Γ * L) := fun j => by
    rw [hhi_eq]; split_ifs
    · have : 0 ≤ Γ * L := by positivity
      linarith
    · have := hmu_hi j; have := hUhi j; linarith
  have hsumhi : ∑ j, s057hi D RF i₀ p n j ≤ 5 * a * Γ / 4 * L := by
    calc ∑ j, s057hi D RF i₀ p n j ≤ ∑ _j : Fin a, 5 / 4 * (Γ * L) :=
          Finset.sum_le_sum fun j _ => hhi_le j
      _ = 5 * a * Γ / 4 * L := by simp; ring
  refine ⟨⟨hk0, hc1', fun j => (hfacts j).1, ?_, ?_, hsumlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, ?_⟩
  · -- the blocks fit
    have hKb : ((a * s039Kb ks : ℕ) : ℝ) ≤ a * (a * L + 1) := by
      unfold s039Kb; push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hkc : ((k + c : ℕ) : ℝ) ≤ L + Γ * L := by push_cast; linarith
    have : ((a * s039Kb ks + (k + c) : ℕ) : ℝ) ≤ n := by
      push_cast at hKb hkc ⊢; nlinarith
    have : a * s039Kb ks + (k + c) ≤ n := by exact_mod_cast this
    omega
  · have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  · intro i; rw [hlo_eq]; split_ifs
    · exact hc0
    · have := hmu0 i; positivity
  · rw [hlo_eq]; simp
  · rw [hhi_eq]; simp
  · intro j hj; rw [hlo_eq]; simp [hj]
  · intro j hj; rw [hhi_eq]; simp [hj]
  · -- `l₂`
    intro i; rw [hlo_eq]; split_ifs with h
    · linarith
    · have := hmu_lo i; have := hUlo i; linarith
  · -- `l₃`
    intro i hi; rw [hlo_eq]; split_ifs with h
    · rw [h] at hi; exact absurd hI hi
    · have := hmu_lo i; have := (hfacts i).2.2.2.2.2 hi; simp only [hUdef] at *
      have : ℓ ≤ L := by linarith
      linarith
  · -- `l₅`
    have hbd : ∀ i ∈ D.Iset RF, s057hi D RF i₀ p n i ≤
        (if i = i₀ then L - K * ℓ else 0) + 5 * ℓ / (2 * (1 - p)) := by
      intro i hi
      rw [hhi_eq]; split_ifs with h
      · have : 0 ≤ 5 * ℓ / (2 * (1 - p)) := by positivity
        linarith
      · have h1 := (hfacts i).2.2.2.2.1 h hi
        have := hmu_hi i
        have e2 : 5 / 4 * (2 * ℓ / (1 - p)) = 5 * ℓ / (2 * (1 - p)) := by field_simp; ring
        simp only [hUdef] at this
        linarith
    calc ∑ i ∈ D.Iset RF, s057hi D RF i₀ p n i
        ≤ ∑ i ∈ D.Iset RF, ((if i = i₀ then L - K * ℓ else 0) + 5 * ℓ / (2 * (1 - p))) :=
          Finset.sum_le_sum hbd
      _ = (if i₀ ∈ D.Iset RF then L - K * ℓ else 0) +
            (D.Iset RF).card * (5 * ℓ / (2 * (1 - p))) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L - K * ℓ) + a * (5 * ℓ / (2 * (1 - p))) := by
          simp only [hI, ↓reduceIte]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have := Finset.card_le_univ (D.Iset RF)
          rw [Fintype.card_fin] at this
          exact_mod_cast this
      _ = L - 2 * ℓ := by rw [hKdef, s057K]; field_simp; ring
  · linarith
  · -- `l₆`
    have hf := s039_floor_div_ge n D.nb
    have e3' : ((a : ℝ) + 5 * a * Γ / 4) * L + 2 ≤ n / (2 * (D.nb + 1)) := by
      rw [div_eq_mul_one_div (n : ℝ), mul_comm (n : ℝ)]; exact e3
    have : (n : ℝ) / (D.nb + 1) = 2 * (n / (2 * (D.nb + 1))) := by field_simp
    nlinarith
  · -- the bound
    set E := Real.exp (-s055β p * L) with hE
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hexpL : (n : ℝ) * E = 1 := by rw [hn, hE, ← Real.exp_add]; simp
    have hqk : ∀ j, (1 - p) ^ ks j = U j * E := fun j => by
      simp only [hUdef]; rw [mul_comm (n : ℝ), mul_assoc, hexpL, mul_one]
    have hqkΓ : ∀ j, (1 - p) ^ ks j ≤ Γ * L * E := fun j => by
      rw [hqk]; exact mul_le_mul_of_nonneg_right (hUhi j) hE0
    have hT1 : ∑ i, ∑ j, (ks i : ℝ) * (1 - p) ^ ks j ≤ (a : ℝ) ^ 2 * Γ * (L ^ 2 * E) := by
      calc _ ≤ ∑ _i : Fin a, ∑ _j : Fin a, L * (Γ * L * E) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul (hfacts i).2.1 (hqkΓ j) (pow_nonneg hq0.le _) hL0.le
        _ = _ := by simp; ring
    have hT2 : ∑ i, ∑ j, (n : ℝ) * (1 - p) ^ (ks i + ks j) ≤
        (a : ℝ) ^ 2 * Γ ^ 2 * (L ^ 2 * E) := by
      calc _ ≤ ∑ _i : Fin a, ∑ _j : Fin a, Γ * L * (Γ * L * E) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [pow_add, ← mul_assoc]
              exact mul_le_mul (hUhi i) (hqkΓ j) (pow_nonneg hq0.le _) (by positivity)
        _ = _ := by simp; ring
    have hT3 : ∑ i, 16 / s039mu p n ks i ≤ a * (48 / 5) * (Real.log L / s055β p)⁻¹ := by
      calc _ ≤ ∑ _i : Fin a, 48 / 5 * ℓ⁻¹ :=
            Finset.sum_le_sum fun i _ => by
              have hlo : 5 / 6 * (2 * ℓ) ≤ s039mu p n ks i := by
                have := hmu_lo i; have := hUlo i; linarith
              calc 16 / s039mu p n ks i ≤ 16 / (5 / 6 * (2 * ℓ)) :=
                    div_le_div_of_nonneg_left (by norm_num) (by positivity) hlo
                _ = _ := by field_simp; ring
        _ = _ := by simp [hℓdef', s057ℓ]; ring
    have hT4 : ∑ j, (c : ℝ) * (1 - p) ^ ks j ≤ a * Γ ^ 2 * (L ^ 2 * E) := by
      calc _ ≤ ∑ _j : Fin a, Γ * L * (Γ * L * E) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul hcΓ (hqkΓ j) (pow_nonneg hq0.le _) (by positivity)
        _ = _ := by simp; ring
    have hT5 : (a : ℝ) * (∑ i, (ks i : ℝ) + ∑ i, s057hi D RF i₀ p n i) *
        (1 - p) ^ (5 / 4 * ℓ) ≤
        a * (a + 5 * a * Γ / 4) * (L * Real.exp (-(5 / 4) * Real.log L)) := by
      have hX : (1 - p) ^ (5 / 4 * ℓ) = Real.exp (-(5 / 4) * Real.log L) := by
        rw [s055_qpow hp1, ← hℓdef]; congr 1; ring
      rw [hX]
      have hS : ∑ i, (ks i : ℝ) + ∑ i, s057hi D RF i₀ p n i ≤ ((a : ℝ) + 5 * a * Γ / 4) * L := by
        have : ((a : ℝ) + 5 * a * Γ / 4) * L = a * L + 5 * a * Γ / 4 * L := by ring
        rw [this]; linarith
      have hX0 := (Real.exp_pos (-(5 / 4) * Real.log L)).le
      calc (a : ℝ) * (∑ i, (ks i : ℝ) + ∑ i, s057hi D RF i₀ p n i) *
            Real.exp (-(5 / 4) * Real.log L)
          ≤ a * (((a : ℝ) + 5 * a * Γ / 4) * L) * Real.exp (-(5 / 4) * Real.log L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) hX0
        _ = _ := by ring
    have hT6 : (n : ℝ) * a * (1 - p) ^ (5 / 4 * L) = a * Real.exp (-(s055β p / 4) * L) := by
      rw [s055_qpow hp1, hn, mul_comm _ (a : ℝ), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hT7 : (n : ℝ) * D.nb * Real.exp (-((1 - p) ^ (L - 2 * ℓ) * p ^ (a + 1)) *
        ((n : ℝ) / (2 * (D.nb + 1)))) =
        D.nb * Real.exp (s055β p * L - p ^ (a + 1) / (2 * (D.nb + 1)) * L ^ 2) := by
      have hL2 : Real.exp (2 * Real.log L) = L ^ 2 := by
        rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add,
          Real.exp_log hL0]; ring
      have h1 : (1 - p) ^ (L - 2 * ℓ) * Real.exp (s055β p * L) = L ^ 2 := by
        rw [s055_qpow hp1, ← Real.exp_add, ← hL2]; congr 1; rw [← hℓdef]; ring
      have key : -((1 - p) ^ (L - 2 * ℓ) * p ^ (a + 1)) *
          (Real.exp (s055β p * L) / (2 * (D.nb + 1))) =
          -(p ^ (a + 1) / (2 * (D.nb + 1))) * L ^ 2 := by
        rw [← h1]; field_simp
      rw [hn, key, show s055β p * L - p ^ (a + 1) / (2 * (D.nb + 1)) * L ^ 2 =
        s055β p * L + -(p ^ (a + 1) / (2 * (D.nb + 1))) * L ^ 2 by ring, Real.exp_add]
      ring
    unfold s039eps s057g
    rw [hT6, hT7]
    rw [← hΓdef]
    linarith [hT1, hT2, hT3, hT4, hT5]

/-- **Theorem 57(a), presence**: the seed point `s_{i₀}` without a loop has `i₀ ∈ I`, and
`x = 1/(eq) ≥ 1` with `Φ₁(x) > 0` (`Φ₁(γ) = 2 + 2 log γ - γ`); then the frame is present. -/
theorem s039_present_57 (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (i₀ : Fin a) (hloop0 : ¬ RF (D.seed i₀) (D.seed i₀))
    (hloop : ∀ i, ¬ RF (D.seed i) (D.seed i) → i = i₀) (hI : i₀ ∈ D.Iset RF)
    (hx1 : 1 ≤ 1 / (Real.exp 1 * (1 - p))) (hΦ : 0 < s200Φ (1 / (Real.exp 1 * (1 - p)))) :
    Present p RF := by
  obtain ⟨hα, -, -, -⟩ := s200_α_facts hp0 hp1 hx1 hΦ
  have hq0 : 0 < 1 - p := by linarith
  have hK : 0 ≤ s057K p a := by unfold s057K; positivity
  obtain ⟨hEW, hsm⟩ := s039_moment57 hp0 hp1 hx1 hΦ hK
  have hΓ0 : 0 < s057Γ p := by
    unfold s057Γ; have := lt_trans (by positivity) hα; positivity
  have hev : ∀ᶠ n : ℕ in atTop,
      s039SizeOK D RF i₀ p n (s200k221 p n) (s057c (a := a) p n) (s057ks D RF i₀ p n)
        (s057lo D RF i₀ p n) (s057hi D RF i₀ p n) (5 / 4 * s057ℓ p n) (5 / 4 * coverL p n)
        (coverL p n - 2 * s057ℓ p n) (n / (2 * ((D.nb : ℝ) + 1))) ∧
      s039eps p n D.nb (s057c (a := a) p n) (s057ks D RF i₀ p n) (s057hi D RF i₀ p n)
        (5 / 4 * s057ℓ p n) (5 / 4 * coverL p n) (coverL p n - 2 * s057ℓ p n)
        (n / (2 * ((D.nb : ℝ) + 1))) ≤ s057g p a D.nb (coverL p n) := by
    filter_upwards [s200_221_k hp0 hp1 hx1 hΦ, s039_c57_facts hp0 hp1 hx1 hΦ hK,
      s057_RFs_ev hp0 hp1, s039_RF_ev hp0 hp1 (γ := 2) (by norm_num), s057_ℓ_ev hp0 hp1 1,
      eventually_coverL_le hp0 hp1 ((a : ℝ) * a + 1 + s057Γ p) a 1 one_pos,
      eventually_coverL_le hp0 hp1 (a : ℝ) 0 (1 / 6) (by norm_num),
      eventually_coverL_le hp0 hp1 ((a : ℝ) + 5 * a * s057Γ p / 4) 2
        (1 / (2 * ((D.nb : ℝ) + 1))) (by positivity), eventually_ge_atTop 1]
      with n Fk Fc Fs F2 hℓ e1 e2 e3 hn1
    obtain ⟨hL1, hU1, hU2, hkL, -, hk1⟩ := Fk
    obtain ⟨-, hcU, hcK, hc3, hc1⟩ := Fc
    exact s057_at_n hp0 hp1 ha hI hα hn1 hL1 hℓ.1 hℓ.2 ⟨hU1, hU2, hkL, hk1⟩
      ⟨hcU, hcK, hc3, hc1⟩ Fs F2 e1 e2 e3
  refine s039_present_of hp0 hp1 hH ha i₀ hloop0 hloop (s200k221 p) (s057c (a := a) p)
    (s057ks D RF i₀ p) (s057lo D RF i₀ p) (s057hi D RF i₀ p)
    (fun n => 5 / 4 * s057ℓ p n) (fun n => 5 / 4 * coverL p n)
    (fun n => coverL p n - 2 * s057ℓ p n) (fun n => n / (2 * ((D.nb : ℝ) + 1)))
    (hev.mono fun n h => h.1) ?_ (hEW.eventually_gt_atTop 0) hsm
  refine s055_squeeze hp0 hp1 _ (s057_tendsto_g hp0 hp1 a D.nb)
    (hev.mono fun n h => s039_eps_nonneg hp0 hp1 h.1) (hev.mono fun n h => h.2)

end Modal.S008
