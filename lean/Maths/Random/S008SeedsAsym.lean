import Maths.Random.S008SeedsProb

/-!
# S39 (monograph Theorem 7.4) when every seed point has a loop: the sizes and the limit

Sizes as in the book (with `ρ = 1`, `τ = 1/(4a)`): `k_i = k_I` with `qτL < n q^{k_I} ≤ τL` for
`i ∈ I`, and `k_i = k_N` with `2L < n q^{k_N} ≤ 2L/q` for `i ∉ I` (`rhoN`). The seeds are fixed
in advance: `S_i` = the first `k_i` points of the `i`-th block of `k_I + k_N + 1` points.

The parameters of `pr_seeds_fail_le`: `l₂ = (3qτ/8)L`, `l₃ = (5/4)L`, `l₅ = (5/16)L`,
`l₆ = n/(2(n_b+1))`; every term of `ε_A + ε_B` is at most a function of `L` that tends to `0`.
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p : ℝ} {F : Type*} [Fintype F] [DecidableEq F] {a : ℕ} {RF : F → F → Prop}
  [DecidableRel RF] {D : InSeedData F a}

/-- `τ = 1/(4a)`. -/
noncomputable def tau (a : ℕ) : ℝ := 1 / (4 * a)

/-- `k_I`: `qτL < n q^{k_I} ≤ τL`. -/
noncomputable def kI (p : ℝ) (a n : ℕ) : ℕ := rhoN p ((1 - p) * tau a) n

/-- `k_N`: `2L < n q^{k_N} ≤ 2L/q`. -/
noncomputable def kN (p : ℝ) (n : ℕ) : ℕ := rhoN p 2 n

/-- The size of the seed `S_i`. -/
noncomputable def kOf (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (p : ℝ)
    (n : ℕ) (i : Fin a) : ℕ :=
  if i ∈ D.Iset RF then kI p a n else kN p n

/-- The block length. -/
noncomputable def Kb (p : ℝ) (a n : ℕ) : ℕ := kI p a n + kN p n + 1

/-- The seeds, fixed in advance. -/
noncomputable def seeds (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (p : ℝ)
    (n : ℕ) (i : Fin a) : Finset (Fin n) :=
  univ.filter fun v => v.val / Kb p a n = i.val ∧ v.val % Kb p a n < kOf D RF p n i

lemma kOf_lt_Kb (i : Fin a) {n : ℕ} : kOf D RF p n i < Kb p a n := by
  unfold kOf Kb; split_ifs <;> omega

lemma seeds_disjoint {n : ℕ} (i j : Fin a) (hij : i ≠ j) :
    Disjoint (seeds D RF p n i) (seeds D RF p n j) := by
  refine Finset.disjoint_left.2 fun v hi hj => hij ?_
  simp only [seeds, mem_filter, mem_univ, true_and] at hi hj
  exact Fin.ext (hi.1.symm.trans hj.1)

lemma seeds_card {n : ℕ} (hn : a * Kb p a n ≤ n) (i : Fin a) :
    (seeds D RF p n i).card = kOf D RF p n i := by
  have hK : 0 < Kb p a n := by unfold Kb; omega
  have hlt := kOf_lt_Kb (D := D) (RF := RF) (p := p) i (n := n)
  let f : Fin (kOf D RF p n i) → Fin n := fun t => ⟨i.val * Kb p a n + t.val, by
    have h1 : (i.val + 1) * Kb p a n ≤ a * Kb p a n := Nat.mul_le_mul_right _ i.isLt
    have := t.isLt
    nlinarith⟩
  have hf : Function.Injective f := fun t t' h => Fin.ext (by
    have := congrArg Fin.val h; simp only [f] at this; omega)
  have himg : univ.image f = seeds D RF p n i := by
    ext v
    simp only [mem_image, mem_univ, true_and, seeds, mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [f]
      have ht := t.isLt
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact ht
    · rintro ⟨h1, h2⟩
      refine ⟨⟨v.val % Kb p a n, h2⟩, Fin.ext ?_⟩
      simp only [f]
      rw [← h1]
      exact Nat.div_add_mod' v.val (Kb p a n)
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

lemma SU_seeds_card {n : ℕ} (hn : a * Kb p a n ≤ n) :
    (SU (seeds D RF p n)).card = ∑ i, kOf D RF p n i := by
  unfold SU
  rw [Finset.card_biUnion fun i _ j _ hij => seeds_disjoint i j hij]
  exact Finset.sum_congr rfl fun i _ => seeds_card hn i

/-- The function of `L` that bounds `ε_A + ε_B`. -/
noncomputable def gBound (p : ℝ) (a nb : ℕ) (L : ℝ) : ℝ :=
  let q := 1 - p
  let β := s055β p
  (a : ℝ) ^ 2 * (2 / q) * (L ^ 2 * Real.exp (-β * L)) +
  (a : ℝ) ^ 2 * (2 / q) ^ 2 * (L ^ 2 * Real.exp (-β * L)) +
  a * (32 / (q * tau a)) * L⁻¹ +
  a * (a + 5 * a / (2 * q)) * (L ^ 1 * Real.exp (-(β * (3 * q * tau a / 8)) * L)) +
  a * Real.exp (-(β / 4) * L) +
  nb * (Real.exp (16 / 11 * (11 * β / 16) * L) *
    Real.exp (-(p ^ (a + 1) / (2 * (nb + 1))) * Real.exp (11 * β / 16 * L)))

lemma tendsto_gBound (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (nb : ℕ) :
    Tendsto (gBound p a nb) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have hτ : 0 < tau a := by
    unfold tau; have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have t1 := s055_tendsto_pow_exp 2 hβ
  have t3 : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have t4 := s055_tendsto_pow_exp 1 (b := s055β p * (3 * (1 - p) * tau a / 8)) (by positivity)
  have t5 : Tendsto (fun L : ℝ => Real.exp (-(s055β p / 4) * L)) atTop (𝓝 0) := by
    have := s055_tendsto_pow_exp 0 (b := s055β p / 4) (by positivity)
    simpa using this
  have t6 := s055_tendsto_exp_exp (16 / 11) (c := p ^ (a + 1) / (2 * (nb + 1)))
    (d := 11 * s055β p / 16) (by positivity) (by positivity)
  have := ((((((t1.const_mul ((a : ℝ) ^ 2 * (2 / (1 - p)))).add
    (t1.const_mul ((a : ℝ) ^ 2 * (2 / (1 - p)) ^ 2))).add
    (t3.const_mul (a * (32 / ((1 - p) * tau a))))).add
    (t4.const_mul (a * (a + 5 * a / (2 * (1 - p)))))).add (t5.const_mul (a : ℝ))).add
    (t6.const_mul (nb : ℝ)))
  convert this using 1
  · rfl
  · simp

lemma floor_div_ge (n m : ℕ) : (n : ℝ) / (m + 1) - 1 ≤ ((n / (m + 1) : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := n) (Nat.succ_pos m)
  have h' : (n : ℝ) < ((n / (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) + ((m : ℝ) + 1) := by
    exact_mod_cast h
  rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
  linarith


/-- The bound at one `n` (all seed points with loops). -/
lemma bound_at_n (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (hloop : ∀ i, RF (D.seed i) (D.seed i)) {n : ℕ}
    (hL : 1 / ((1 - p) * tau a) ≤ coverL p n)
    (e1 : (2 / (1 - p) + 1) * coverL p n + 1 ≤ 1 * n)
    (e2 : 2 * (a : ℝ) * coverL p n + a ≤ 1 * n)
    (e3 : (a : ℝ) * coverL p n + 0 ≤ 1 / 6 * n)
    (e4 : (a + 5 * a / (2 * (1 - p))) * coverL p n + 2 ≤ 1 / (2 * ((D.nb : ℝ) + 1)) * n)
    (hn1 : 1 ≤ n) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ gBound p a D.nb (coverL p n) := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hβ := s055β_pos hp0 hp1
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hτ : 0 < tau a := by unfold tau; positivity
  have haτ : (a : ℝ) * tau a = 1 / 4 := by unfold tau; field_simp
  have hτ1 : tau a ≤ 1 / 4 := by
    unfold tau; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hqτ : 0 < (1 - p) * tau a := by positivity
  have hnb : (0 : ℝ) ≤ D.nb := Nat.cast_nonneg _
  have hn : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 ≤ (1 - p) * tau a * coverL p n := by
    rw [div_le_iff₀ hqτ] at hL; linarith
  have hL0 : 0 < coverL p n := pos_of_mul_pos_right (by linarith) hqτ.le
  have hqτ1 : (1 - p) * tau a ≤ 1 / 4 := (mul_le_of_le_one_left hτ.le hq1).trans hτ1
  have hqτL : (1 - p) * tau a * coverL p n ≤ 2 * coverL p n :=
    mul_le_mul_of_nonneg_right (by linarith) hL0.le
  have h2q : 0 ≤ 2 / (1 - p) := by positivity
  -- the sizes
  have hbigI : (1 - p) * tau a * coverL p n / (1 - p) < n := by
    have e : (1 - p) * tau a * coverL p n / (1 - p) = tau a * coverL p n := by field_simp
    rw [e]
    have : tau a * coverL p n ≤ (2 / (1 - p) + 1) * coverL p n :=
      mul_le_mul_of_nonneg_right (by linarith) hL0.le
    linarith
  obtain ⟨hI1, hI2⟩ := rhoN_spec hp0 hp1 (γ := (1 - p) * tau a) (n := n) (by positivity) hbigI
  have hbigN : 2 * coverL p n / (1 - p) < n := by
    have : 2 * coverL p n / (1 - p) = 2 / (1 - p) * coverL p n := by ring
    have h' : 2 / (1 - p) * coverL p n ≤ (2 / (1 - p) + 1) * coverL p n :=
      mul_le_mul_of_nonneg_right (by linarith) hL0.le
    rw [this]; linarith
  obtain ⟨hN1, hN2⟩ := rhoN_spec hp0 hp1 (γ := 2) (n := n) (by positivity) hbigN
  have hI2' : (n : ℝ) * (1 - p) ^ kI p a n ≤ tau a * coverL p n := by
    have e : (1 - p) * tau a * coverL p n / (1 - p) = tau a * coverL p n := by field_simp
    unfold kI; rw [← e]; exact hI2
  have hI1' : (1 - p) * tau a * coverL p n < (n : ℝ) * (1 - p) ^ kI p a n := hI1
  have hN1' : 2 * coverL p n < (n : ℝ) * (1 - p) ^ kN p n := hN1
  have hN2' : (n : ℝ) * (1 - p) ^ kN p n ≤ 2 * coverL p n / (1 - p) := hN2
  have hexpL : (n : ℝ) * Real.exp (-s055β p * coverL p n) = 1 := by
    rw [hn, ← Real.exp_add]; simp
  -- `k ≤ L`
  have hk_le : ∀ k : ℕ, 1 ≤ (n : ℝ) * (1 - p) ^ k → (k : ℝ) ≤ coverL p n := by
    intro k hk
    by_contra h
    push Not at h
    have h1 : (1 - p) ^ k = Real.exp (-s055β p * k) := s055_qpow_nat hp1 k
    have h2 : Real.exp (-s055β p * k) < Real.exp (-s055β p * coverL p n) :=
      Real.exp_lt_exp.2 (by have := mul_lt_mul_of_pos_left h hβ; linarith)
    have h3 : (n : ℝ) * (1 - p) ^ k < n * Real.exp (-s055β p * coverL p n) := by
      rw [h1]; exact mul_lt_mul_of_pos_left h2 hn0
    linarith
  have hkI : (kI p a n : ℝ) ≤ coverL p n := hk_le _ (by linarith)
  have hkN : (kN p n : ℝ) ≤ coverL p n := hk_le _ (by linarith)
  have hkOf : ∀ i, (kOf D RF p n i : ℝ) ≤ coverL p n := fun i => by
    unfold kOf; split_ifs; exacts [hkI, hkN]
  have hKb : a * Kb p a n ≤ n := by
    have h : ((a * Kb p a n : ℕ) : ℝ) ≤ n := by
      push_cast
      unfold Kb
      push_cast
      have : (a : ℝ) * ((kI p a n : ℝ) + kN p n + 1) ≤ a * (2 * coverL p n + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    exact_mod_cast h
  -- the seeds
  have hcard : ∀ i, (seeds D RF p n i).card = kOf D RF p n i := seeds_card hKb
  have hSU : ((SU (seeds D RF p n)).card : ℝ) ≤ a * coverL p n := by
    rw [SU_seeds_card hKb]
    push_cast
    calc ∑ i, (kOf D RF p n i : ℝ) ≤ ∑ _i : Fin a, coverL p n :=
          Finset.sum_le_sum fun i _ => hkOf i
      _ = a * coverL p n := by simp
  have hSU0 : (0 : ℝ) ≤ (SU (seeds D RF p n)).card := Nat.cast_nonneg _
  have hSUn : ((SU (seeds D RF p n)).card : ℝ) ≤ n / 6 := by linarith
  have hcompl : (((SU (seeds D RF p n))ᶜ).card : ℝ) = n - (SU (seeds D RF p n)).card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (Finset.card_le_univ _ |>.trans
      (by simp))]
  -- bounds on `n q^{k_i}` and `μ_i`
  have hkq_lo : ∀ i, (1 - p) * tau a * coverL p n < (n : ℝ) * (1 - p) ^ kOf D RF p n i :=
    fun i => by
      unfold kOf; split_ifs
      · exact hI1'
      · linarith
  have hkq_hi : ∀ i, (n : ℝ) * (1 - p) ^ kOf D RF p n i ≤ 2 * coverL p n / (1 - p) :=
    fun i => by
      unfold kOf; split_ifs
      · have : tau a * coverL p n ≤ 2 * coverL p n / (1 - p) := by
          rw [le_div_iff₀ hq0]
          have : tau a * coverL p n * (1 - p) ≤ tau a * coverL p n :=
            mul_le_of_le_one_right (by positivity) hq1
          have : tau a * coverL p n ≤ 2 * coverL p n :=
            mul_le_mul_of_nonneg_right (by linarith) hL0.le
          linarith
        linarith
      · exact hN2'
  have hmu : ∀ i, mu p (seeds D RF p n) i =
      (n - (SU (seeds D RF p n)).card) * (1 - p) ^ kOf D RF p n i := fun i => by
    unfold mu; rw [hcompl, hcard]
  have hmu_lo : ∀ i, 5 / 6 * ((n : ℝ) * (1 - p) ^ kOf D RF p n i) ≤ mu p (seeds D RF p n) i :=
    fun i => by
      rw [hmu]
      have h := pow_nonneg hq0.le (kOf D RF p n i)
      have : 5 / 6 * (n : ℝ) ≤ n - (SU (seeds D RF p n)).card := by linarith
      have := mul_le_mul_of_nonneg_right this h
      linarith
  have hmu_hi : ∀ i, mu p (seeds D RF p n) i ≤ (n : ℝ) * (1 - p) ^ kOf D RF p n i := fun i => by
    rw [hmu]
    have h := pow_nonneg hq0.le (kOf D RF p n i)
    exact mul_le_mul_of_nonneg_right (by linarith) h
  have hμ : ∀ i, 0 < mu p (seeds D RF p n) i := fun i => by
    have := hmu_lo i; have := hkq_lo i; linarith
  -- the hypotheses of `pr_seeds_fail_le`
  have hne : ∀ i, (seeds D RF p n i).Nonempty := fun i => by
    rw [← Finset.card_pos, hcard]
    by_contra h0
    push Not at h0
    have h0' : kOf D RF p n i = 0 := by omega
    have := hkq_hi i
    rw [h0', pow_zero, mul_one] at this
    linarith
  have h2 : ∀ i, 3 * (1 - p) * tau a / 8 * coverL p n ≤ 3 / 4 * mu p (seeds D RF p n) i :=
    fun i => by have := hmu_lo i; have := hkq_lo i; linarith
  have h3 : ∀ i ∉ D.Iset RF, 5 / 4 * coverL p n ≤ 3 / 4 * mu p (seeds D RF p n) i := by
    intro i hi
    have h := hmu_lo i
    have : 2 * coverL p n < (n : ℝ) * (1 - p) ^ kOf D RF p n i := by
      unfold kOf; rw [if_neg hi]; exact hN1'
    linarith
  have h5 : ∑ i ∈ D.Iset RF, 5 / 4 * mu p (seeds D RF p n) i ≤ 5 / 16 * coverL p n := by
    calc ∑ i ∈ D.Iset RF, 5 / 4 * mu p (seeds D RF p n) i
        ≤ ∑ _i ∈ D.Iset RF, 5 / 4 * (tau a * coverL p n) :=
          Finset.sum_le_sum fun i hi => by
            have := hmu_hi i
            have : (n : ℝ) * (1 - p) ^ kOf D RF p n i ≤ tau a * coverL p n := by
              unfold kOf; rw [if_pos hi]; exact hI2'
            linarith
      _ ≤ ∑ _i : Fin a, 5 / 4 * (tau a * coverL p n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
            positivity
      _ = 5 / 16 * coverL p n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc (a : ℝ) * (5 / 4 * (tau a * coverL p n)) = 5 / 4 * ((a : ℝ) * tau a) * coverL p n
              := by ring
            _ = _ := by rw [haτ]; ring
  have hsumμ : ∑ i, 5 / 4 * mu p (seeds D RF p n) i ≤ 5 * a / (2 * (1 - p)) * coverL p n := by
    calc ∑ i, 5 / 4 * mu p (seeds D RF p n) i ≤ ∑ _i : Fin a, 5 / 4 * (2 * coverL p n / (1 - p))
          := Finset.sum_le_sum fun i _ => by have := hmu_hi i; have := hkq_hi i; linarith
      _ = 5 * a / (2 * (1 - p)) * coverL p n := by simp; field_simp; ring
  have h6 : (n : ℝ) / (2 * (D.nb + 1)) ≤ ((n / (D.nb + 1) : ℕ) : ℝ) -
      (SU (seeds D RF p n)).card - ∑ i, 5 / 4 * mu p (seeds D RF p n) i - 1 := by
    have hf := floor_div_ge n D.nb
    have e4' : (a + 5 * a / (2 * (1 - p))) * coverL p n + 2 ≤ n / (2 * (D.nb + 1)) := by
      rw [div_eq_mul_one_div (n : ℝ), mul_comm (n : ℝ)]; exact e4
    have : (n : ℝ) / (D.nb + 1) = 2 * (n / (2 * (D.nb + 1))) := by field_simp
    linarith
  -- the bound for this `n`
  have hmain := pr_seeds_fail_le hp0 hp1 hH ha (seeds D RF p n)
    (fun i j hij => seeds_disjoint i j hij) hne hμ h2 h3 h5 (by positivity) h6
  have hind : ∀ x, Indep D RF (seeds D RF p n) x := fun x i hi => absurd (hloop i) hi
  have hpI : pr p (Indep D RF (seeds D RF p n)) = 1 := by
    rw [pr_congr (fun x => iff_true_intro (hind x))]; exact pr_true
  rw [hpI, one_mul] at hmain
  rw [prob_eq_pr]
  refine (le_of_eq (pr_congr fun x => (and_iff_right (hind x)).symm)).trans (hmain.trans ?_)
  -- `ε_A + ε_B ≤ g(L)`
  set L := coverL p n with hLdef
  set E := Real.exp (-s055β p * L) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hqk : ∀ i, (1 - p) ^ kOf D RF p n i ≤ 2 / (1 - p) * L * E := fun i => by
    have e : (1 - p) ^ kOf D RF p n i = ((n : ℝ) * (1 - p) ^ kOf D RF p n i) * E := by
      rw [mul_comm (n : ℝ), mul_assoc, hexpL, mul_one]
    rw [e]
    calc (n : ℝ) * (1 - p) ^ kOf D RF p n i * E ≤ 2 * L / (1 - p) * E :=
          mul_le_mul_of_nonneg_right (hkq_hi i) hE0
      _ = _ := by ring
  have hkq0 : ∀ i, 0 ≤ (1 - p) ^ kOf D RF p n i := fun i => pow_nonneg hq0.le _
  have hT1 : ∑ i, ∑ j, ((seeds D RF p n i).card : ℝ) * (1 - p) ^ (seeds D RF p n j).card ≤
      (a : ℝ) ^ 2 * (2 / (1 - p)) * (L ^ 2 * E) := by
    calc _ ≤ ∑ _i : Fin a, ∑ _j : Fin a, L * (2 / (1 - p) * L * E) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [hcard, hcard]
            exact mul_le_mul (hkOf i) (hqk j) (hkq0 j) hL0.le
      _ = _ := by simp; ring
  have hT2 : ∑ i, ∑ j, (n : ℝ) * (1 - p) ^ ((seeds D RF p n i).card + (seeds D RF p n j).card)
      ≤ (a : ℝ) ^ 2 * (2 / (1 - p)) ^ 2 * (L ^ 2 * E) := by
    calc _ ≤ ∑ _i : Fin a, ∑ _j : Fin a, 2 * L / (1 - p) * (2 / (1 - p) * L * E) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [hcard, hcard, pow_add, ← mul_assoc]
            exact mul_le_mul (hkq_hi i) (hqk j) (hkq0 j) (by positivity)
      _ = _ := by simp; ring
  have hT3 : ∑ i, 16 / mu p (seeds D RF p n) i ≤ a * (32 / ((1 - p) * tau a)) * L⁻¹ := by
    calc _ ≤ ∑ _i : Fin a, 32 / ((1 - p) * tau a) * L⁻¹ :=
          Finset.sum_le_sum fun i _ => by
            have h1 := hmu_lo i
            have h2 := hkq_lo i
            have hlo : (1 - p) * tau a * L / 2 ≤ mu p (seeds D RF p n) i := by linarith
            calc 16 / mu p (seeds D RF p n) i ≤ 16 / ((1 - p) * tau a * L / 2) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) hlo
              _ = _ := by field_simp; ring
      _ = _ := by simp; ring
  have hB1 : (a : ℝ) * ((SU (seeds D RF p n)).card + ∑ i, 5 / 4 * mu p (seeds D RF p n) i) *
      (1 - p) ^ (3 * (1 - p) * tau a / 8 * L) ≤
      a * (a + 5 * a / (2 * (1 - p))) *
        (L ^ 1 * Real.exp (-(s055β p * (3 * (1 - p) * tau a / 8)) * L)) := by
    rw [s055_qpow hp1, pow_one]
    have hx : -s055β p * (3 * (1 - p) * tau a / 8 * L) = -(s055β p * (3 * (1 - p) * tau a / 8)) * L
      := by ring
    rw [hx, ← mul_assoc, mul_assoc (a : ℝ) (a + _) L]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Real.exp_pos _).le
    have : (a + 5 * a / (2 * (1 - p))) * L = a * L + 5 * a / (2 * (1 - p)) * L := by ring
    rw [this]; linarith
  have hB2 : (n : ℝ) * a * (1 - p) ^ (5 / 4 * L) = a * Real.exp (-(s055β p / 4) * L) := by
    rw [s055_qpow hp1, hn, mul_comm _ (a : ℝ), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hB3 : (n : ℝ) * D.nb * Real.exp (-((1 - p) ^ (5 / 16 * L) * p ^ (a + 1)) *
      ((n : ℝ) / (2 * (D.nb + 1)))) = D.nb * (Real.exp (16 / 11 * (11 * s055β p / 16) * L) *
      Real.exp (-(p ^ (a + 1) / (2 * (D.nb + 1))) * Real.exp (11 * s055β p / 16 * L))) := by
    rw [s055_qpow hp1, hn]
    have h1 : Real.exp (16 / 11 * (11 * s055β p / 16) * L) = Real.exp (s055β p * L) := by
      congr 1; ring
    have h2 : -(Real.exp (-s055β p * (5 / 16 * L)) * p ^ (a + 1)) *
        (Real.exp (s055β p * L) / (2 * (D.nb + 1))) =
        -(p ^ (a + 1) / (2 * (D.nb + 1))) * Real.exp (11 * s055β p / 16 * L) := by
      have : Real.exp (-s055β p * (5 / 16 * L)) * Real.exp (s055β p * L) =
          Real.exp (11 * s055β p / 16 * L) := by rw [← Real.exp_add]; congr 1; ring
      rw [← this]; field_simp
    rw [h1, h2]; ring
  unfold epsA epsB gBound
  simp only
  rw [hB2, hB3]
  linarith [hT1, hT2, hT3, hB1]

/-- **S39 when every seed point has a loop.** Under (H1), (H2), (H4) (with the central point
among the bulk points), an in-seed frame whose seed points all have loops is present, for every
`0 < p < 1`. -/
theorem inSeeds_present_looped (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (hloop : ∀ i, RF (D.seed i) (D.seed i)) : Present p RF := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hβ := s055β_pos hp0 hp1
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hτ : 0 < tau a := by unfold tau; positivity
  have haτ : (a : ℝ) * tau a = 1 / 4 := by unfold tau; field_simp
  have hτ1 : tau a ≤ 1 / 4 := by
    unfold tau; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hqτ : 0 < (1 - p) * tau a := by positivity
  have hnb : (0 : ℝ) ≤ D.nb := Nat.cast_nonneg _
  have hnot : Tendsto (fun n => prob p (fun E : Config n => ¬ MapsOnto (rel E) RF)) atTop
      (𝓝 0) := by
    refine s055_squeeze hp0 hp1 (gBound p a D.nb) (tendsto_gBound hp0 hp1 ha D.nb)
      (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
    have hL := (tendsto_coverL hp0 hp1).eventually_ge_atTop (1 / ((1 - p) * tau a))
    have e1 := eventually_coverL_le hp0 hp1 (2 / (1 - p) + 1) 1 1 one_pos
    have e2 := eventually_coverL_le hp0 hp1 (2 * a) a 1 one_pos
    have e3 := eventually_coverL_le hp0 hp1 a 0 (1 / 6) (by norm_num)
    have e4 := eventually_coverL_le hp0 hp1 (a + 5 * a / (2 * (1 - p))) 2
      (1 / (2 * ((D.nb : ℝ) + 1))) (by positivity)
    filter_upwards [hL, e1, e2, e3, e4, eventually_ge_atTop 1] with n hL e1 e2 e3 e4 hn1
    exact bound_at_n hp0 hp1 hH ha hloop hL e1 e2 e3 e4 hn1
  have : Tendsto (fun n => 1 - prob p (fun E : Config n => ¬ MapsOnto (rel E) RF)) atTop
      (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot
  refine this.congr fun n => ?_
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  linarith

end Modal.S008
