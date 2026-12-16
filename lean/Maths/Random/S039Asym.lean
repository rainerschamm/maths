import Maths.Random.S039Fixed
import Maths.Random.S039EW

/-!
# S39 (monograph Theorem 7.4) with a seed point without a loop: the sizes and the limit

The seed point `s_{i₀}` has no loop, the others have loops. Sizes (`q = 1 - p`, `L = log_{1/q} n`):
* `α = (q + 1/e)/2` if `i₀ ∈ I` (so `α > 1/e` and `α/q = θ₁ < 1` exactly when `q > 1/e`, (H5)),
  `α = 2` if `i₀ ∉ I`; `k = rhoN p α n` (`α L < U = n q^k ≤ α L/q`) and `c = ⌊U⌋`;
* `η = 1 - α/q` if `i₀ ∈ I`, `η = 1` otherwise, and `τ = η/(4a)`;
* the other seeds: `qτL < n q^{k_j} ≤ τL` for `j ∈ I`, `2L < n q^{k_j} ≤ 2L/q` for `j ∉ I`.

The classes: `A` with `|A| = c` for `i₀` (`lo = hi = c`), the window `(3μ_j/4, 5μ_j/4)` for the
others; `l₂ = (5/8)qτL`, `l₃ = (5/4)L`, `l₅ = (1 - η/2)L`, `l₆ = n/(2(n_b+1))`.
`s039_present_unlooped`: the frame is present.
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Fintype F] [DecidableEq F] {a : ℕ}

section Defs

variable (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (i₀ : Fin a) (p : ℝ)

/-- `α`. -/
noncomputable def s039α : ℝ := if i₀ ∈ D.Iset RF then ((1 - p) + 1 / Real.exp 1) / 2 else 2

/-- `η`. -/
noncomputable def s039η : ℝ := if i₀ ∈ D.Iset RF then 1 - s039α D RF i₀ p / (1 - p) else 1

/-- `τ = η/(4a)`. -/
noncomputable def s039τ : ℝ := s039η D RF i₀ p / (4 * a)

/-- `k`. -/
noncomputable def s039k (n : ℕ) : ℕ := rhoN p (s039α D RF i₀ p) n

/-- `c = ⌊n q^k⌋`. -/
noncomputable def s039c (n : ℕ) : ℕ := ⌊(n : ℝ) * (1 - p) ^ s039k D RF i₀ p n⌋₊

/-- The sizes of all seeds. -/
noncomputable def s039ks (n : ℕ) (j : Fin a) : ℕ :=
  if j = i₀ then s039k D RF i₀ p n
  else if j ∈ D.Iset RF then rhoN p ((1 - p) * s039τ D RF i₀ p) n else rhoN p 2 n

/-- The lower windows. -/
noncomputable def s039lo (n : ℕ) (j : Fin a) : ℝ :=
  if j = i₀ then (s039c D RF i₀ p n : ℝ) else 3 / 4 * s039mu p n (s039ks D RF i₀ p n) j

/-- The upper windows. -/
noncomputable def s039hi (n : ℕ) (j : Fin a) : ℝ :=
  if j = i₀ then (s039c D RF i₀ p n : ℝ) else 5 / 4 * s039mu p n (s039ks D RF i₀ p n) j

end Defs

variable {RF : F → F → Prop} [DecidableRel RF] {D : InSeedData F a} {i₀ : Fin a} {p : ℝ}

/-- The facts about `α`, `η`, `τ`. -/
lemma s039_params (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hH5 : i₀ ∈ D.Iset RF → 1 < Real.exp 1 * (1 - p)) :
    1 / Real.exp 1 < s039α D RF i₀ p ∧ 1 / 3 ≤ s039α D RF i₀ p ∧ s039α D RF i₀ p ≤ 2 ∧
    0 < s039η D RF i₀ p ∧ s039η D RF i₀ p ≤ 1 ∧
    (i₀ ∈ D.Iset RF → s039α D RF i₀ p / (1 - p) = 1 - s039η D RF i₀ p) ∧
    (i₀ ∉ D.Iset RF → s039α D RF i₀ p = 2) ∧
    0 < s039τ D RF i₀ p ∧ s039τ D RF i₀ p ≤ 1 / 4 ∧
    (a : ℝ) * s039τ D RF i₀ p = s039η D RF i₀ p / 4 := by
  have hq0 : 0 < 1 - p := by linarith
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have he3 : 1 / 3 < 1 / Real.exp 1 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]; linarith
  have he2 : 1 / Real.exp 1 < 1 / 2 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hτ : ∀ η : ℝ, 0 < η → η ≤ 1 → 0 < η / (4 * a) ∧ η / (4 * a) ≤ 1 / 4 := by
    intro η h0 h1
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hατ : (a : ℝ) * (s039η D RF i₀ p / (4 * a)) = s039η D RF i₀ p / 4 := by
    field_simp
  by_cases hI : i₀ ∈ D.Iset RF
  · have hq := hH5 hI
    have hα : s039α D RF i₀ p = ((1 - p) + 1 / Real.exp 1) / 2 := by simp [s039α, hI]
    have hη : s039η D RF i₀ p = 1 - s039α D RF i₀ p / (1 - p) := by simp [s039η, hI]
    have heq : 1 / Real.exp 1 < 1 - p := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
    have hαq : s039α D RF i₀ p / (1 - p) < 1 := by
      rw [div_lt_one hq0, hα]; linarith
    have hα0 : 0 < s039α D RF i₀ p := by rw [hα]; positivity
    have hη0 : 0 < s039η D RF i₀ p := by rw [hη]; linarith
    have hη1 : s039η D RF i₀ p ≤ 1 := by
      rw [hη]; have : 0 < s039α D RF i₀ p / (1 - p) := by positivity
      linarith
    obtain ⟨t0, t1⟩ := hτ (s039η D RF i₀ p) hη0 hη1
    refine ⟨by rw [hα]; linarith, by rw [hα]; linarith, by rw [hα]; linarith, hη0, hη1,
      fun _ => by rw [hη]; ring, fun h => absurd hI h, t0, t1, hατ⟩
  · have hα : s039α D RF i₀ p = 2 := by simp [s039α, hI]
    have hη : s039η D RF i₀ p = 1 := by simp [s039η, hI]
    obtain ⟨t0, t1⟩ := hτ (s039η D RF i₀ p) (by rw [hη]; norm_num) (by rw [hη])
    refine ⟨by rw [hα]; linarith, by rw [hα]; norm_num, by rw [hα], by rw [hη]; norm_num,
      by rw [hη], fun h => absurd h hI, fun _ => hα, t0, t1, hατ⟩

/-- The facts for one seed size. -/
def s039RF (p γ : ℝ) (n : ℕ) (k : ℕ) : Prop :=
  γ * coverL p n < n * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ γ / (1 - p) * coverL p n ∧
    (k : ℝ) ≤ coverL p n ∧ 1 ≤ k

lemma s039_RF_ev (hp0 : 0 < p) (hp1 : p < 1) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, s039RF p γ n (rhoN p γ n) := by
  filter_upwards [s039_rho_facts hp0 hp1 hγ] with n h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- **The facts for every seed size.** -/
lemma s039_ks_facts (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hH5 : i₀ ∈ D.Iset RF → 1 < Real.exp 1 * (1 - p)) {n : ℕ} (hL : 0 < coverL p n)
    (Fα : s039RF p (s039α D RF i₀ p) n (s039k D RF i₀ p n))
    (Fτ : s039RF p ((1 - p) * s039τ D RF i₀ p) n (rhoN p ((1 - p) * s039τ D RF i₀ p) n))
    (F2 : s039RF p 2 n (rhoN p 2 n)) (j : Fin a) :
    1 ≤ s039ks D RF i₀ p n j ∧ (s039ks D RF i₀ p n j : ℝ) ≤ coverL p n ∧
    (1 - p) * s039τ D RF i₀ p * coverL p n < n * (1 - p) ^ s039ks D RF i₀ p n j ∧
    (n : ℝ) * (1 - p) ^ s039ks D RF i₀ p n j ≤ (2 / (1 - p) + 1) * coverL p n ∧
    (j ≠ i₀ → j ∈ D.Iset RF → (n : ℝ) * (1 - p) ^ s039ks D RF i₀ p n j ≤
      s039τ D RF i₀ p * coverL p n) ∧
    (j ∉ D.Iset RF → 2 * coverL p n < n * (1 - p) ^ s039ks D RF i₀ p n j) := by
  obtain ⟨hα1, hα3, hα2, hη0, hη1, hαη, hα2', hτ0, hτ1, haτ⟩ := s039_params hp0 hp1 ha hH5
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set L := coverL p n
  set τ := s039τ D RF i₀ p
  set α := s039α D RF i₀ p
  have h2q : 2 ≤ 2 / (1 - p) := by rw [le_div_iff₀ hq0]; linarith
  have hqτ : (1 - p) * τ ≤ τ := mul_le_of_le_one_left hτ0.le hq1.le
  by_cases hj : j = i₀
  · subst hj
    have hks : s039ks D RF j p n j = s039k D RF j p n := by simp [s039ks]
    rw [hks]
    obtain ⟨h1, h2, h3, h4⟩ := Fα
    refine ⟨h4, h3, ?_, ?_, fun h => absurd rfl h, fun hI => ?_⟩
    · have : (1 - p) * τ * L < α * L := mul_lt_mul_of_pos_right (by linarith) hL
      linarith
    · have : α / (1 - p) ≤ 2 / (1 - p) + 1 := by
        have : α / (1 - p) ≤ 2 / (1 - p) := div_le_div_of_nonneg_right hα2 hq0.le
        linarith
      have := mul_le_mul_of_nonneg_right this hL.le
      linarith
    · rw [hα2' hI] at h1; exact h1
  · by_cases hI : j ∈ D.Iset RF
    · have hks : s039ks D RF i₀ p n j = rhoN p ((1 - p) * τ) n := by simp [s039ks, hj, hI, τ]
      rw [hks]
      obtain ⟨h1, h2, h3, h4⟩ := Fτ
      have e : (1 - p) * τ / (1 - p) * L = τ * L := by field_simp
      rw [e] at h2
      refine ⟨h4, h3, h1, ?_, fun _ _ => h2, fun h => absurd hI h⟩
      have : τ * L ≤ (2 / (1 - p) + 1) * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
      linarith
    · have hks : s039ks D RF i₀ p n j = rhoN p 2 n := by simp [s039ks, hj, hI]
      rw [hks]
      obtain ⟨h1, h2, h3, h4⟩ := F2
      refine ⟨h4, h3, ?_, ?_, fun _ h => absurd h hI, fun _ => h1⟩
      · have : (1 - p) * τ * L < 2 * L := mul_lt_mul_of_pos_right (by linarith) hL
        linarith
      · have : 2 / (1 - p) * L ≤ (2 / (1 - p) + 1) * L :=
          mul_le_mul_of_nonneg_right (by linarith) hL.le
        linarith

/-- The bound `g(L)` of `ε_A + ε_B`. -/
noncomputable def s039g (p τ η : ℝ) (a nb : ℕ) (L : ℝ) : ℝ :=
  ((a : ℝ) ^ 2 * (2 / (1 - p) + 1) + (a : ℝ) ^ 2 * (2 / (1 - p) + 1) ^ 2 +
      a * (2 / (1 - p) + 1) ^ 2) * (L ^ 2 * Real.exp (-s055β p * L)) +
    a * (96 / (5 * ((1 - p) * τ))) * L⁻¹ +
    a * (a + 5 * a * (2 / (1 - p) + 1) / 4) *
      (L ^ 1 * Real.exp (-(s055β p * (5 * ((1 - p) * τ) / 8)) * L)) +
    a * Real.exp (-(s055β p / 4) * L) +
    nb * (Real.exp (2 / η * (s055β p * η / 2) * L) *
      Real.exp (-(p ^ (a + 1) / (2 * (nb + 1))) * Real.exp (s055β p * η / 2 * L)))

lemma s039_tendsto_g (hp0 : 0 < p) (hp1 : p < 1) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (a nb : ℕ) : Tendsto (s039g p τ η a nb) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have t1 := s055_tendsto_pow_exp 2 hβ
  have t3 : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have t4 := s055_tendsto_pow_exp 1 (b := s055β p * (5 * ((1 - p) * τ) / 8)) (by positivity)
  have t5 : Tendsto (fun L : ℝ => Real.exp (-(s055β p / 4) * L)) atTop (𝓝 0) := by
    have := s055_tendsto_pow_exp 0 (b := s055β p / 4) (by positivity)
    simpa using this
  have t6 := s055_tendsto_exp_exp (2 / η) (c := p ^ (a + 1) / (2 * (nb + 1)))
    (d := s055β p * η / 2) (by positivity) (by positivity)
  have := ((((t1.const_mul ((a : ℝ) ^ 2 * (2 / (1 - p) + 1) + (a : ℝ) ^ 2 *
    (2 / (1 - p) + 1) ^ 2 + a * (2 / (1 - p) + 1) ^ 2)).add
    (t3.const_mul (a * (96 / (5 * ((1 - p) * τ)))))).add
    (t4.const_mul (a * (a + 5 * a * (2 / (1 - p) + 1) / 4)))).add (t5.const_mul (a : ℝ))).add
    (t6.const_mul (nb : ℝ))
  convert this using 1
  · funext L; simp only [s039g]
  · simp

lemma s039_floor_div_ge (n m : ℕ) : (n : ℝ) / (m + 1) - 1 ≤ ((n / (m + 1) : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := n) (Nat.succ_pos m)
  have h' : (n : ℝ) < ((n / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) + ((m : ℝ) + 1) := by
    exact_mod_cast h
  rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The sizes and the bound at one `n`.** -/
theorem s039_at_n (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a)
    (hH5 : i₀ ∈ D.Iset RF → 1 < Real.exp 1 * (1 - p)) {n : ℕ} (hn1 : 1 ≤ n)
    (hL8 : 8 ≤ coverL p n)
    (Fα : s039RF p (s039α D RF i₀ p) n (s039k D RF i₀ p n))
    (Fτ : s039RF p ((1 - p) * s039τ D RF i₀ p) n (rhoN p ((1 - p) * s039τ D RF i₀ p) n))
    (F2 : s039RF p 2 n (rhoN p 2 n))
    (e1 : ((a : ℝ) * a + 1 + (2 / (1 - p) + 1)) * coverL p n + a ≤ 1 * n)
    (e2 : (a : ℝ) * coverL p n + 0 ≤ 1 / 6 * n)
    (e3 : ((a : ℝ) + 5 * a * (2 / (1 - p) + 1) / 4) * coverL p n + 2 ≤
      1 / (2 * ((D.nb : ℝ) + 1)) * n) :
    s039SizeOK D RF i₀ p n (s039k D RF i₀ p n) (s039c D RF i₀ p n) (s039ks D RF i₀ p n)
        (s039lo D RF i₀ p n) (s039hi D RF i₀ p n) (5 / 8 * ((1 - p) * s039τ D RF i₀ p) *
          coverL p n) (5 / 4 * coverL p n) ((1 - s039η D RF i₀ p / 2) * coverL p n)
        (n / (2 * ((D.nb : ℝ) + 1))) ∧
      s039eps p n D.nb (s039c D RF i₀ p n) (s039ks D RF i₀ p n) (s039hi D RF i₀ p n)
        (5 / 8 * ((1 - p) * s039τ D RF i₀ p) * coverL p n) (5 / 4 * coverL p n)
        ((1 - s039η D RF i₀ p / 2) * coverL p n) (n / (2 * ((D.nb : ℝ) + 1))) ≤
      s039g p (s039τ D RF i₀ p) (s039η D RF i₀ p) a D.nb (coverL p n) := by
  classical
  obtain ⟨hα1, hα3, hα2, hη0, hη1, hαη, hα2', hτ0, hτ1, haτ⟩ := s039_params hp0 hp1 ha hH5
  have hfacts := fun j => s039_ks_facts hp0 hp1 ha hH5 (by linarith) Fα Fτ F2 j
  obtain ⟨hU0lo, hU0hi, hkL, hk1⟩ := Fα
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hβ := s055β_pos hp0 hp1
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hnb : (0 : ℝ) ≤ D.nb := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn1
  set L := coverL p n with hLdef
  set ks := s039ks D RF i₀ p n with hksdef
  set k := s039k D RF i₀ p n with hkdef
  set c := s039c D RF i₀ p n with hcdef
  set τ := s039τ D RF i₀ p with hτdef
  set η := s039η D RF i₀ p with hηdef
  set α := s039α D RF i₀ p with hαdef
  set Γ := 2 / (1 - p) + 1 with hΓdef
  have hL0 : 0 < L := by linarith
  have hΓ1 : 1 ≤ Γ := by have : 0 < 2 / (1 - p) := by positivity
                         linarith
  have hk0 : ks i₀ = k := by simp [hksdef, s039ks, hkdef]
  -- the class of `i₀`
  set U0 := (n : ℝ) * (1 - p) ^ k with hU0def
  have hU0pos : 0 < U0 := lt_of_le_of_lt (by positivity) hU0lo
  have hc1 : (c : ℝ) ≤ U0 := Nat.floor_le hU0pos.le
  have hc2 : U0 - 1 < c := by have := Nat.lt_floor_add_one U0; rw [hcdef, s039c]; linarith
  have hαL : 8 / 3 ≤ α * L := by nlinarith
  have hcge : (1 : ℝ) < c := by linarith
  have hc1' : 1 ≤ c := by have : (1 : ℝ) ≤ c := by linarith
                          exact_mod_cast this
  have hU0Γ : U0 ≤ Γ * L := by have := (hfacts i₀).2.2.2.1; rw [hk0] at this; exact this
  have hcΓ : (c : ℝ) ≤ Γ * L := hc1.trans hU0Γ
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
  have hUlo : ∀ j, (1 - p) * τ * L < U j := fun j => (hfacts j).2.2.1
  have hUhi : ∀ j, U j ≤ Γ * L := fun j => (hfacts j).2.2.2.1
  have hqτ0 : 0 < (1 - p) * τ * L := by positivity
  have hmu0 : ∀ j, 0 < s039mu p n ks j := fun j => by
    have := hmu_lo j; have := hUlo j; linarith
  -- the windows
  have hlo_eq : ∀ j, s039lo D RF i₀ p n j = if j = i₀ then (c : ℝ) else 3 / 4 * s039mu p n ks j :=
    fun j => rfl
  have hhi_eq : ∀ j, s039hi D RF i₀ p n j = if j = i₀ then (c : ℝ) else 5 / 4 * s039mu p n ks j :=
    fun j => rfl
  have hhi_le : ∀ j, s039hi D RF i₀ p n j ≤ 5 / 4 * (Γ * L) := fun j => by
    rw [hhi_eq]; split_ifs
    · have : 0 ≤ Γ * L := by positivity
      linarith
    · have := hmu_hi j; have := hUhi j; linarith
  have hhi0 : ∀ j, 0 ≤ s039hi D RF i₀ p n j := fun j => by
    rw [hhi_eq]; split_ifs
    · positivity
    · have := hmu0 j; positivity
  have hsumhi : ∑ j, s039hi D RF i₀ p n j ≤ 5 * a * Γ / 4 * L := by
    calc ∑ j, s039hi D RF i₀ p n j ≤ ∑ _j : Fin a, 5 / 4 * (Γ * L) :=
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
    · linarith
    · have := hmu0 i; positivity
  · rw [hlo_eq]; simp
  · rw [hhi_eq]; simp
  · intro j hj; rw [hlo_eq]; simp [hj]
  · intro j hj; rw [hhi_eq]; simp [hj]
  · -- `l₂`
    intro i; rw [hlo_eq]; split_ifs with h
    · have : (1 - p) * τ ≤ 1 / 4 := (mul_le_of_le_one_left hτ0.le hq1.le).trans hτ1
      nlinarith
    · have := hmu_lo i; have := hUlo i; linarith
  · -- `l₃`
    intro i hi; rw [hlo_eq]; split_ifs with h
    · have := (hfacts i).2.2.2.2.2 hi
      rw [h, hk0] at this
      have : 2 * L < U0 := this
      linarith
    · have := hmu_lo i; have := (hfacts i).2.2.2.2.2 hi; simp only [hUdef] at *; linarith
  · -- `l₅`
    have hbd : ∀ i ∈ D.Iset RF, s039hi D RF i₀ p n i ≤
        (if i = i₀ then (1 - η) * L else 0) + 5 * η / (16 * a) * L := by
      intro i hi
      rw [hhi_eq]; split_ifs with h
      · subst h
        have h1 := hαη hi
        have : U0 ≤ (1 - η) * L := by rw [← h1]; exact hU0hi
        have : 0 ≤ 5 * η / (16 * a) * L := by positivity
        linarith
      · have h1 := (hfacts i).2.2.2.2.1 h hi
        have := hmu_hi i
        have e : τ = η / (4 * a) := rfl
        have e2 : 5 / 4 * (τ * L) = 5 * η / (16 * a) * L := by rw [e]; field_simp; ring
        simp only [hUdef] at this
        linarith
    calc ∑ i ∈ D.Iset RF, s039hi D RF i₀ p n i
        ≤ ∑ i ∈ D.Iset RF, ((if i = i₀ then (1 - η) * L else 0) + 5 * η / (16 * a) * L) :=
          Finset.sum_le_sum hbd
      _ = (if i₀ ∈ D.Iset RF then (1 - η) * L else 0) +
            (D.Iset RF).card * (5 * η / (16 * a) * L) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 - η) * L + a * (5 * η / (16 * a) * L) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))
          · split_ifs
            · exact le_rfl
            · exact mul_nonneg (by linarith) hL0.le
          · have := Finset.card_le_univ (D.Iset RF)
            rw [Fintype.card_fin] at this
            exact_mod_cast this
      _ ≤ (1 - η / 2) * L := by
          have e : (a : ℝ) * (5 * η / (16 * a) * L) = 5 / 16 * η * L := by field_simp
          rw [e]; nlinarith
  · have : 0 ≤ 1 - η / 2 := by linarith
    positivity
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
    have hU0' : ∀ j, 0 ≤ U j := fun j => by simp only [hUdef]; positivity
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
    have hT3 : ∑ i, 16 / s039mu p n ks i ≤ a * (96 / (5 * ((1 - p) * τ))) * L⁻¹ := by
      calc _ ≤ ∑ _i : Fin a, 96 / (5 * ((1 - p) * τ)) * L⁻¹ :=
            Finset.sum_le_sum fun i _ => by
              have hlo : 5 / 6 * ((1 - p) * τ * L) ≤ s039mu p n ks i := by
                have := hmu_lo i; have := hUlo i; linarith
              calc 16 / s039mu p n ks i ≤ 16 / (5 / 6 * ((1 - p) * τ * L)) :=
                    div_le_div_of_nonneg_left (by norm_num) (by positivity) hlo
                _ = _ := by field_simp; ring
        _ = _ := by simp; ring
    have hT4 : ∑ j, (c : ℝ) * (1 - p) ^ ks j ≤ a * Γ ^ 2 * (L ^ 2 * E) := by
      calc _ ≤ ∑ _j : Fin a, Γ * L * (Γ * L * E) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul hcΓ (hqkΓ j) (pow_nonneg hq0.le _) (by positivity)
        _ = _ := by simp; ring
    have hT5 : (a : ℝ) * (∑ i, (ks i : ℝ) + ∑ i, s039hi D RF i₀ p n i) *
        (1 - p) ^ (5 / 8 * ((1 - p) * τ) * L) ≤
        a * (a + 5 * a * (2 / (1 - p) + 1) / 4) *
          (L ^ 1 * Real.exp (-(s055β p * (5 * ((1 - p) * τ) / 8)) * L)) := by
      have hX : (1 - p) ^ (5 / 8 * ((1 - p) * τ) * L) =
          Real.exp (-(s055β p * (5 * ((1 - p) * τ) / 8)) * L) := by
        rw [s055_qpow hp1]; congr 1; ring
      rw [hX, pow_one]
      have hS : ∑ i, (ks i : ℝ) + ∑ i, s039hi D RF i₀ p n i ≤
          ((a : ℝ) + 5 * a * (2 / (1 - p) + 1) / 4) * L := by
        rw [← hΓdef]
        have : ((a : ℝ) + 5 * a * Γ / 4) * L = a * L + 5 * a * Γ / 4 * L := by ring
        rw [this]; linarith
      have hX0 := (Real.exp_pos (-(s055β p * (5 * ((1 - p) * τ) / 8)) * L)).le
      calc (a : ℝ) * (∑ i, (ks i : ℝ) + ∑ i, s039hi D RF i₀ p n i) *
            Real.exp (-(s055β p * (5 * ((1 - p) * τ) / 8)) * L)
          ≤ a * (((a : ℝ) + 5 * a * (2 / (1 - p) + 1) / 4) * L) *
            Real.exp (-(s055β p * (5 * ((1 - p) * τ) / 8)) * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) hX0
        _ = _ := by ring
    have hT6 : (n : ℝ) * a * (1 - p) ^ (5 / 4 * L) = a * Real.exp (-(s055β p / 4) * L) := by
      rw [s055_qpow hp1, hn, mul_comm _ (a : ℝ), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hT7 : (n : ℝ) * D.nb * Real.exp (-((1 - p) ^ ((1 - η / 2) * L) * p ^ (a + 1)) *
        ((n : ℝ) / (2 * (D.nb + 1)))) = D.nb * (Real.exp (2 / η * (s055β p * η / 2) * L) *
        Real.exp (-(p ^ (a + 1) / (2 * (D.nb + 1))) * Real.exp (s055β p * η / 2 * L))) := by
      rw [s055_qpow hp1, hn]
      have h1 : Real.exp (2 / η * (s055β p * η / 2) * L) = Real.exp (s055β p * L) := by
        congr 1; field_simp
      have h2 : -(Real.exp (-s055β p * ((1 - η / 2) * L)) * p ^ (a + 1)) *
          (Real.exp (s055β p * L) / (2 * (D.nb + 1))) =
          -(p ^ (a + 1) / (2 * (D.nb + 1))) * Real.exp (s055β p * η / 2 * L) := by
        have : Real.exp (-s055β p * ((1 - η / 2) * L)) * Real.exp (s055β p * L) =
            Real.exp (s055β p * η / 2 * L) := by rw [← Real.exp_add]; congr 1; ring
        rw [← this]; field_simp
      rw [h1, h2]; ring
    unfold s039eps s039g
    rw [hT6, hT7]
    have hfirst : (a : ℝ) ^ 2 * Γ * (L ^ 2 * E) + (a : ℝ) ^ 2 * Γ ^ 2 * (L ^ 2 * E) +
        a * Γ ^ 2 * (L ^ 2 * E) = ((a : ℝ) ^ 2 * (2 / (1 - p) + 1) +
          (a : ℝ) ^ 2 * (2 / (1 - p) + 1) ^ 2 + a * (2 / (1 - p) + 1) ^ 2) *
          (L ^ 2 * Real.exp (-s055β p * L)) := by rw [hΓdef, hE]; ring
    linarith [hT1, hT2, hT3, hT4, hT5, hfirst]

lemma s039_eps_nonneg (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} {ks : Fin a → ℕ}
    {lo hi : Fin a → ℝ} {l2 l3 l5 l6 : ℝ}
    (hok : s039SizeOK D RF i₀ p n k c ks lo hi l2 l3 l5 l6) :
    0 ≤ s039eps p n D.nb c ks hi l2 l3 l5 l6 := by
  obtain ⟨hk0, hc1, hks1, hN, hkc, hsum, hlo0, hloA, hhiA, hlo, hhi, h2, h3, h5, h5', h6⟩ := hok
  have hq0 : 0 < 1 - p := by linarith
  have hmu : ∀ j, 0 < s039mu p n ks j := fun j => by
    unfold s039mu
    have : (∑ i, (ks i : ℝ)) < n := by exact_mod_cast hsum
    have : 0 < (n : ℝ) - ∑ i, (ks i : ℝ) := by linarith
    positivity
  have hhi0 : 0 ≤ ∑ i, hi i := Finset.sum_nonneg fun i _ => by
    by_cases h : i = i₀
    · subst h; have := Nat.cast_nonneg (α := ℝ) c; linarith
    · have := hhi i h; have := hmu i; linarith
  unfold s039eps
  have : 0 ≤ ∑ i, 16 / s039mu p n ks i := Finset.sum_nonneg fun i _ => (div_pos (by norm_num)
    (hmu i)).le
  positivity

/-- **S39 when one seed point has no loop** (with (H5) as the hypothesis `hH5`). -/
theorem s039_present_unlooped (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (i₀ : Fin a) (hloop0 : ¬ RF (D.seed i₀) (D.seed i₀))
    (hloop : ∀ i, ¬ RF (D.seed i) (D.seed i) → i = i₀)
    (hH5 : i₀ ∈ D.Iset RF → 1 < Real.exp 1 * (1 - p)) : Present p RF := by
  obtain ⟨hα1, hα3, hα2, hη0, hη1, hαη, hα2', hτ0, hτ1, haτ⟩ :=
    s039_params (D := D) (RF := RF) (i₀ := i₀) hp0 hp1 ha hH5
  have hq0 : 0 < 1 - p := by linarith
  obtain ⟨hEW, hsm⟩ := s039_moment hp0 hp1 hα1
  have hev : ∀ᶠ n : ℕ in atTop,
      s039SizeOK D RF i₀ p n (s039k D RF i₀ p n) (s039c D RF i₀ p n) (s039ks D RF i₀ p n)
        (s039lo D RF i₀ p n) (s039hi D RF i₀ p n) (5 / 8 * ((1 - p) * s039τ D RF i₀ p) *
          coverL p n) (5 / 4 * coverL p n) ((1 - s039η D RF i₀ p / 2) * coverL p n)
        (n / (2 * ((D.nb : ℝ) + 1))) ∧
      s039eps p n D.nb (s039c D RF i₀ p n) (s039ks D RF i₀ p n) (s039hi D RF i₀ p n)
        (5 / 8 * ((1 - p) * s039τ D RF i₀ p) * coverL p n) (5 / 4 * coverL p n)
        ((1 - s039η D RF i₀ p / 2) * coverL p n) (n / (2 * ((D.nb : ℝ) + 1))) ≤
      s039g p (s039τ D RF i₀ p) (s039η D RF i₀ p) a D.nb (coverL p n) := by
    filter_upwards [s039_RF_ev hp0 hp1 (lt_trans (by positivity) hα1),
      s039_RF_ev hp0 hp1 (γ := (1 - p) * s039τ D RF i₀ p) (by positivity),
      s039_RF_ev hp0 hp1 (γ := 2) (by norm_num),
      (tendsto_coverL hp0 hp1).eventually_ge_atTop 8,
      eventually_coverL_le hp0 hp1 ((a : ℝ) * a + 1 + (2 / (1 - p) + 1)) a 1 one_pos,
      eventually_coverL_le hp0 hp1 (a : ℝ) 0 (1 / 6) (by norm_num),
      eventually_coverL_le hp0 hp1 ((a : ℝ) + 5 * a * (2 / (1 - p) + 1) / 4) 2
        (1 / (2 * ((D.nb : ℝ) + 1))) (by positivity), eventually_ge_atTop 1]
      with n Fα Fτ F2 hL8 e1 e2 e3 hn1
    exact s039_at_n hp0 hp1 ha hH5 hn1 hL8 Fα Fτ F2 e1 e2 e3
  refine s039_present_of hp0 hp1 hH ha i₀ hloop0 hloop (s039k D RF i₀ p) (s039c D RF i₀ p)
    (s039ks D RF i₀ p) (s039lo D RF i₀ p) (s039hi D RF i₀ p)
    (fun n => 5 / 8 * ((1 - p) * s039τ D RF i₀ p) * coverL p n) (fun n => 5 / 4 * coverL p n)
    (fun n => (1 - s039η D RF i₀ p / 2) * coverL p n) (fun n => n / (2 * ((D.nb : ℝ) + 1)))
    (hev.mono fun n h => h.1) ?_ (hEW.eventually_gt_atTop 0) hsm
  refine s055_squeeze hp0 hp1 _ (s039_tendsto_g hp0 hp1 hτ0 hη0 a D.nb)
    (hev.mono fun n h => s039_eps_nonneg hp0 hp1 h.1) (hev.mono fun n h => h.2)

end Modal.S008
