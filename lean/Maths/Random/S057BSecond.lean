import Maths.Random.S039T57Asym
import Maths.Random.S056Second

/-!
# S57(a) along a subsequence: the construction and the second moment at one size

`s039_present_57` (Theorem 57(a), presence) is stated for all sizes at once, with the size
`k(n) = s200k221 p n` of the seed without a loop, which exists for every `n` only when
`q > 1/(e γ₊)`. Here the same argument is run at one size `n` (`s057b_window_at`): if some `k`
has `3/4 L ≤ n q^k ≤ Γ L` with `Γ ≥ 1`, `Φ₁(Γ) > 0` (`L = log_{1/q} n`), then with the class
size `c = ⌊L - K ℓ⌋` (`ℓ = log_{1/q} L`, `K = 2 + 5a/(2q)`, `s057bc`)

  `Pr(𝒢_n has no ℱ-partition) ≤ G(n)/(1 - g(L))² - 1`,

where `G(n) → 1` and `g(L) → 0` do not depend on `k`.

* `s057b_notmaps_le`: the reduction to the second moment of `W''` at one size (the proofs of
  `s059_present_of_W''_core` and `s039_present_of` at one `n`);
* `s057b_ks_facts`, `s057b_at_n`: the sizes of the other seeds and the bound for the failure
  probability of the construction (the proofs of `s057_ks_facts`, `s057_at_n` with `k` and `c`
  as parameters);
* `s057b_EW_ge`: `log E W'' ≥ g_E(L)` (the proof of `s056_EW_ge` with `s039_key2K`);
* `s057b_window_at`: the bound at one size.

Only the case `c = ⌊L - K ℓ⌋` of the choice `c = min(⌊U⌋, ·)` is treated, which is why the
window starts at `3/4` and not at `1/e`. As in `S039T57Asym.lean` the classes of the other
seeds with index in `I` have about `2 log_{1/q} L` points (the book: about `√L`).
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Fintype F] [DecidableEq F] {a : ℕ}

section Defs

variable (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (i₀ : Fin a) (p : ℝ)

/-- The sizes of all seeds, `k` for the seed without a loop. -/
noncomputable def s057bks (k n : ℕ) (j : Fin a) : ℕ :=
  if j = i₀ then k
  else if j ∈ D.Iset RF then rhoN p (2 * s057ℓ p n / coverL p n) n else rhoN p 2 n

/-- The lower windows. -/
noncomputable def s057blo (k c n : ℕ) (j : Fin a) : ℝ :=
  if j = i₀ then (c : ℝ) else 3 / 4 * s039mu p n (s057bks D RF i₀ p k n) j

/-- The upper windows. -/
noncomputable def s057bhi (k c n : ℕ) (j : Fin a) : ℝ :=
  if j = i₀ then (c : ℝ) else 5 / 4 * s039mu p n (s057bks D RF i₀ p k n) j

end Defs

/-- The class size `c = ⌊L - K ℓ⌋`. -/
noncomputable def s057bc (p : ℝ) (a n : ℕ) : ℕ := ⌊coverL p n - s057K p a * s057ℓ p n⌋₊

variable {RF : F → F → Prop} [DecidableRel RF] {D : InSeedData F a} {i₀ : Fin a} {p : ℝ}

/-- **The reduction to the second moment at one size** (the proofs of
`s059_present_of_W''_core` and `s039_present_of` at one `n`). -/
theorem s057b_notmaps_le (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (i₀ : Fin a) (hloop0 : ¬ RF (D.seed i₀) (D.seed i₀))
    (hloop : ∀ i, ¬ RF (D.seed i) (D.seed i) → i = i₀) {n k c : ℕ} {ks : Fin a → ℕ}
    {lo hi : Fin a → ℝ} {l2 l3 l5 l6 : ℝ}
    (hok : s039SizeOK D RF i₀ p n k c ks lo hi l2 l3 l5 l6) {ε : ℝ}
    (hε : s039eps p n D.nb c ks hi l2 l3 l5 l6 ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hpos : 0 < s200EW p n k c) :
    pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      s059ratio p n k c / (1 - ε) ^ 2 - 1 := by
  classical
  have hbad : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      pr p (fun x => s055F'' c S x ∧ ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
        ε * pr p (s055F'' c S) := by
    intro S hS
    have hSk := (mem_powersetCard.1 hS).2
    refine s059_bad_le hp0.le hp1.le S c _
      (fun A => s039Fail D RF i₀ p (s039Ss i₀ ks (n - k - c) S A) A) ?_ ?_ hε0 ?_
    · intro A hAS
      have h := s039_fail_dependsOn (D := D) (RF := RF) (p := p) i₀
        (s039Ss i₀ ks (n - k - c) S A) (fun i j h => s039_Ss_disjoint i j h) A
        (s039_A_sub_SU hAS)
      rwa [s039_Ss_i₀] at h
    · intro x hF hnf
      exact (s039_fixed hp0 hp1 hH ha i₀ hloop0 hloop hok S (s055cls x S) hSk
        (Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS) hF.2).2 x hF.1 rfl
        hnf
    · intro A hAS hA
      exact (s039_fixed hp0 hp1 hH ha i₀ hloop0 hloop hok S A hSk hAS hA).1.trans hε
  unfold s200EW at hpos
  have := s059_second_moment hp0.le hp1.le RF
    (fun S x => MapsOnto (fun u v : Fin n => x (u, v) = true) RF) (fun S x h => h)
    _ (s055F'' c) hε1 hbad hpos
  refine this.trans (le_of_eq ?_)
  have : (1 - ε) ≠ 0 := by linarith
  unfold s059ratio
  field_simp

/-- **The facts for every seed size** (the proof of `s057_ks_facts`). -/
lemma s057b_ks_facts (hp0 : 0 < p) (hp1 : p < 1) (hI : i₀ ∈ D.Iset RF)
    {Γ₀ Γ : ℝ} (hΓ1 : 1 ≤ Γ) (hΓ₀ : Γ₀ ≤ Γ) (hqΓ : 2 / (1 - p) ≤ Γ) {n k : ℕ}
    (hL0 : 0 < coverL p n)
    (hℓ1 : 1 ≤ s057ℓ p n) (hℓL : 8 * s057ℓ p n ≤ coverL p n)
    (Fk : 3 / 4 * coverL p n ≤ n * (1 - p) ^ k ∧
      (n : ℝ) * (1 - p) ^ k ≤ Γ₀ * coverL p n ∧ (k : ℝ) ≤ coverL p n ∧ 1 ≤ k)
    (Fs : s057RFs p n (rhoN p (2 * s057ℓ p n / coverL p n) n))
    (F2 : s039RF p 2 n (rhoN p 2 n)) (j : Fin a) :
    1 ≤ s057bks D RF i₀ p k n j ∧ (s057bks D RF i₀ p k n j : ℝ) ≤ coverL p n ∧
    2 * s057ℓ p n < n * (1 - p) ^ s057bks D RF i₀ p k n j ∧
    (n : ℝ) * (1 - p) ^ s057bks D RF i₀ p k n j ≤ Γ * coverL p n ∧
    (j ≠ i₀ → j ∈ D.Iset RF → (n : ℝ) * (1 - p) ^ s057bks D RF i₀ p k n j ≤
      2 * s057ℓ p n / (1 - p)) ∧
    (j ∉ D.Iset RF → 2 * coverL p n < n * (1 - p) ^ s057bks D RF i₀ p k n j) := by
  have hq0 : 0 < 1 - p := by linarith
  set L := coverL p n
  set ℓ := s057ℓ p n
  by_cases hj : j = i₀
  · subst hj
    have hks : s057bks D RF j p k n j = k := by simp [s057bks]
    rw [hks]
    obtain ⟨h1, h2, h3, h4⟩ := Fk
    refine ⟨h4, h3, by linarith, ?_, fun h => absurd rfl h, fun h => absurd hI h⟩
    have : Γ₀ * L ≤ Γ * L := mul_le_mul_of_nonneg_right hΓ₀ hL0.le
    linarith
  · by_cases hjI : j ∈ D.Iset RF
    · have hks : s057bks D RF i₀ p k n j = rhoN p (2 * ℓ / L) n := by
        simp [s057bks, hj, hjI, ℓ, L]
      rw [hks]
      obtain ⟨h1, h2, h3, h4⟩ := Fs
      refine ⟨h4, h3, h1, ?_, fun _ _ => h2, fun h => absurd hjI h⟩
      have : 2 * ℓ / (1 - p) ≤ 2 / (1 - p) * L := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq0]; linarith
      have : 2 / (1 - p) * L ≤ Γ * L := mul_le_mul_of_nonneg_right hqΓ hL0.le
      linarith
    · have hks : s057bks D RF i₀ p k n j = rhoN p 2 n := by simp [s057bks, hj, hjI]
      rw [hks]
      obtain ⟨h1, h2, h3, h4⟩ := F2
      refine ⟨h4, h3, by linarith, ?_, fun _ h => absurd h hjI, fun _ => h1⟩
      have : 2 / (1 - p) * L ≤ Γ * L := mul_le_mul_of_nonneg_right hqΓ hL0.le
      linarith

/-- The bound `g(L)` of `ε_A + ε_B`. -/
noncomputable def s057bg (p Γ : ℝ) (a nb : ℕ) (L : ℝ) : ℝ :=
  ((a : ℝ) ^ 2 * Γ + (a : ℝ) ^ 2 * Γ ^ 2 + a * Γ ^ 2) *
      (L ^ 2 * Real.exp (-s055β p * L)) +
    (a : ℝ) * (48 / 5) * (Real.log L / s055β p)⁻¹ +
    a * (a + 5 * a * Γ / 4) * (L * Real.exp (-(5 / 4) * Real.log L)) +
    a * Real.exp (-(s055β p / 4) * L) +
    nb * Real.exp (s055β p * L - p ^ (a + 1) / (2 * (nb + 1)) * L ^ 2)

lemma s057b_tendsto_g (hp0 : 0 < p) (hp1 : p < 1) (Γ : ℝ) (a nb : ℕ) :
    Tendsto (s057bg p Γ a nb) atTop (𝓝 0) := by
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
  have := ((((t1.const_mul ((a : ℝ) ^ 2 * Γ + (a : ℝ) ^ 2 * Γ ^ 2 +
    a * Γ ^ 2)).add (t3.const_mul ((a : ℝ) * (48 / 5)))).add
    (t4.const_mul ((a : ℝ) * (a + 5 * a * Γ / 4)))).add (t5.const_mul (a : ℝ))).add
    (t6.const_mul (nb : ℝ))
  convert this using 1
  · funext L; simp only [s057bg]
  · simp


set_option maxHeartbeats 1000000 in
-- a long proof with many abbreviations and real-arithmetic steps
/-- **The sizes and the bound at one `n`** (the proof of `s057_at_n` with any size `k` of the
seed without a loop such that `3/4 L ≤ n q^k ≤ Γ₀ L`, and any class size `c ≤ L - K ℓ`). -/
theorem s057b_at_n (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hI : i₀ ∈ D.Iset RF)
    {Γ₀ Γ : ℝ} (hΓ1 : 1 ≤ Γ) (hΓ₀ : Γ₀ ≤ Γ) (hqΓ : 2 / (1 - p) ≤ Γ) {n k c : ℕ}
    (hn1 : 1 ≤ n) (hL1 : 1 ≤ coverL p n)
    (hℓ1 : 1 ≤ s057ℓ p n) (hℓL : 8 * s057ℓ p n ≤ coverL p n)
    (Fk : 3 / 4 * coverL p n ≤ n * (1 - p) ^ k ∧
      (n : ℝ) * (1 - p) ^ k ≤ Γ₀ * coverL p n ∧ (k : ℝ) ≤ coverL p n ∧ 1 ≤ k)
    (Fc : (c : ℝ) ≤ coverL p n - s057K p a * s057ℓ p n ∧ coverL p n / 3 ≤ c ∧ 1 ≤ c)
    (Fs : s057RFs p n (rhoN p (2 * s057ℓ p n / coverL p n) n))
    (F2 : s039RF p 2 n (rhoN p 2 n))
    (e1 : ((a : ℝ) * a + 1 + Γ) * coverL p n + a ≤ 1 * n)
    (e2 : (a : ℝ) * coverL p n + 0 ≤ 1 / 6 * n)
    (e3 : ((a : ℝ) + 5 * a * Γ / 4) * coverL p n + 2 ≤
      1 / (2 * ((D.nb : ℝ) + 1)) * n) :
    s039SizeOK D RF i₀ p n k c (s057bks D RF i₀ p k n)
        (s057blo D RF i₀ p k c n) (s057bhi D RF i₀ p k c n) (5 / 4 * s057ℓ p n)
        (5 / 4 * coverL p n)
        (coverL p n - 2 * s057ℓ p n) (n / (2 * ((D.nb : ℝ) + 1))) ∧
      s039eps p n D.nb c (s057bks D RF i₀ p k n) (s057bhi D RF i₀ p k c n)
        (5 / 4 * s057ℓ p n) (5 / 4 * coverL p n) (coverL p n - 2 * s057ℓ p n)
        (n / (2 * ((D.nb : ℝ) + 1))) ≤ s057bg p Γ a D.nb (coverL p n) := by
  classical
  have hfacts := fun j => s057b_ks_facts (D := D) (RF := RF) (i₀ := i₀) hp0 hp1 hI hΓ1 hΓ₀ hqΓ
    (by linarith) hℓ1 hℓL Fk Fs F2 j
  obtain ⟨hU0lo, hU0hi, hkL, hk1⟩ := Fk
  obtain ⟨hcK, hc3, hc1'⟩ := Fc
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hβ := s055β_pos hp0 hp1
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hnb : (0 : ℝ) ≤ D.nb := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn1
  have hℓdef : s055β p * s057ℓ p n = Real.log (coverL p n) := by
    unfold s057ℓ; field_simp
  set L := coverL p n with hLdef
  set ℓ := s057ℓ p n with hℓdef'
  set ks := s057bks D RF i₀ p k n with hksdef
  set K := s057K p a with hKdef
  have hL0 : 0 < L := by linarith
  have hk0 : ks i₀ = k := by simp [hksdef, s057bks]
  set U0 := (n : ℝ) * (1 - p) ^ k with hU0def
  have hU0Γ : U0 ≤ Γ * L := by have := (hfacts i₀).2.2.2.1; rw [hk0] at this; exact this
  have hcΓ : (c : ℝ) ≤ Γ * L := by
    have hK0 : 0 ≤ K := by rw [hKdef, s057K]; positivity
    have : 0 ≤ K * ℓ := mul_nonneg hK0 (by linarith)
    nlinarith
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
  have hlo_eq : ∀ j, s057blo D RF i₀ p k c n j =
      if j = i₀ then (c : ℝ) else 3 / 4 * s039mu p n ks j :=
    fun j => rfl
  have hhi_eq : ∀ j, s057bhi D RF i₀ p k c n j =
      if j = i₀ then (c : ℝ) else 5 / 4 * s039mu p n ks j :=
    fun j => rfl
  have hhi_le : ∀ j, s057bhi D RF i₀ p k c n j ≤ 5 / 4 * (Γ * L) := fun j => by
    rw [hhi_eq]; split_ifs
    · have : 0 ≤ Γ * L := by positivity
      linarith
    · have := hmu_hi j; have := hUhi j; linarith
  have hsumhi : ∑ j, s057bhi D RF i₀ p k c n j ≤ 5 * a * Γ / 4 * L := by
    calc ∑ j, s057bhi D RF i₀ p k c n j ≤ ∑ _j : Fin a, 5 / 4 * (Γ * L) :=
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
    have hbd : ∀ i ∈ D.Iset RF, s057bhi D RF i₀ p k c n i ≤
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
    calc ∑ i ∈ D.Iset RF, s057bhi D RF i₀ p k c n i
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
    have hT5 : (a : ℝ) * (∑ i, (ks i : ℝ) + ∑ i, s057bhi D RF i₀ p k c n i) *
        (1 - p) ^ (5 / 4 * ℓ) ≤
        a * (a + 5 * a * Γ / 4) * (L * Real.exp (-(5 / 4) * Real.log L)) := by
      have hX : (1 - p) ^ (5 / 4 * ℓ) = Real.exp (-(5 / 4) * Real.log L) := by
        rw [s055_qpow hp1, ← hℓdef]; congr 1; ring
      rw [hX]
      have hS : ∑ i, (ks i : ℝ) + ∑ i, s057bhi D RF i₀ p k c n i ≤
          ((a : ℝ) + 5 * a * Γ / 4) * L := by
        have : ((a : ℝ) + 5 * a * Γ / 4) * L = a * L + 5 * a * Γ / 4 * L := by ring
        rw [this]; linarith
      have hX0 := (Real.exp_pos (-(5 / 4) * Real.log L)).le
      calc (a : ℝ) * (∑ i, (ks i : ℝ) + ∑ i, s057bhi D RF i₀ p k c n i) *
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
    unfold s039eps s057bg
    rw [hT6, hT7]
    linarith [hT1, hT2, hT3, hT4, hT5]


/-! ## The first moment of `W''` at one size -/

/-- The lower bound for `log E W''`, as a function of `L` (`s056gE` with `K` in place of `2`). -/
noncomputable def s057bgE (p Γ K δ L : ℝ) : ℝ :=
  δ * L - (((1 + Real.log Γ) ^ 2 / s055β p + K * (1 + Real.log Γ) / s055β p +
    (1 + Real.log Γ) + 1) + 1) * Real.log L -
    (((1 + Real.log Γ) ^ 2 / s055β p + K * (1 + Real.log Γ) / s055β p +
    (1 + Real.log Γ) + 1) + 1 + 2 + (2 * Γ ^ 2 + 6))

lemma s057b_gE_tendsto (p Γ K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (s057bgE p Γ K δ) atTop atTop := by
  unfold s057bgE
  generalize ((1 + Real.log Γ) ^ 2 / s055β p + K * (1 + Real.log Γ) / s055β p +
    (1 + Real.log Γ) + 1) = A
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : Tendsto (fun L : ℝ => δ - (A + 1) * (Real.log L / L)) atTop (𝓝 δ) := by
    simpa using (hlog.const_mul (A + 1)).const_sub δ
  have h2 := (tendsto_id (α := ℝ)).atTop_mul_pos hδ h1
  refine (tendsto_atTop_add_const_right _ (-(A + 1 + 2 + (2 * Γ ^ 2 + 6))) h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL0
  simp only [id]
  field_simp
  ring

/-- Step 1 at one size: `log E W'' ≥ g_E(L)` (the proof of `s056_EW_ge`, with `s039_key2K`). -/
lemma s057b_EW_ge (hp0 : 0 < p) (hp1 : p < 1) {Γ δ K : ℝ} (hΓ1 : 1 ≤ Γ) (hK : 0 ≤ K)
    (hδ : δ ≤ min (1 / 2) (s200Φ Γ)) {n k c : ℕ} {L : ℝ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hc1 : 1 ≤ c) (hkL : (k : ℝ) ≤ L) (hcL : (c : ℝ) ≤ L) (hL1 : 1 ≤ L) (h8 : 8 * L ≤ n)
    (hLsq : L ^ 2 ≤ n) (hU1 : 3 / 4 * L ≤ (n : ℝ) * (1 - p) ^ k)
    (hU2 : (n : ℝ) * (1 - p) ^ k ≤ Γ * L)
    (hklo : L - (Real.log Γ + Real.log L) / s055β p ≤ k)
    (hclo : L - K * Real.log L / s055β p - 1 ≤ c) (hqk : (1 - p) ^ k ≤ 1 / 2) :
    s057bgE p Γ K δ L ≤ Real.log (s200EW p n k c) := by
  have hβ := s055β_pos hp0 hp1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < (n : ℝ) * (1 - p) ^ k := by nlinarith
  have haL : (n : ℝ) * (1 - p) ^ k / L * L = (n : ℝ) * (1 - p) ^ k := by field_simp
  have hmain := s200_log_EW_ge' hp0 hp1 (L := L) (a := (n : ℝ) * (1 - p) ^ k / L)
    (b := (n : ℝ) * (1 - p) ^ k / L) hk1 hc1 hkL hcL
    hL1 h8 (div_pos hU0 hL0) (le_of_eq haL) (div_pos hU0 hL0)
    (by
      calc (n : ℝ) * (1 - p) ^ k / L * c ≤ (n : ℝ) * (1 - p) ^ k / L * L :=
            mul_le_mul_of_nonneg_left hcL (div_pos hU0 hL0).le
        _ = (n : ℝ) * (1 - p) ^ k := haL) hqk
  have hkey := s039_key2K hL1 hβ hΓ1 hK hklo hclo hU1 hU2 hδ
  refine le_trans ?_ hmain
  unfold s057bgE
  generalize (n : ℝ) * (1 - p) ^ k = U at *
  generalize s055β p = β at *
  have hUU : 2 * U ^ 2 / n ≤ 2 * Γ ^ 2 := by
    rw [div_le_iff₀ hn0]
    have : U ^ 2 ≤ (Γ * L) ^ 2 := pow_le_pow_left₀ hU0.le hU2 2
    nlinarith
  have hL2 : 6 * L ^ 2 / n ≤ 6 := by
    rw [div_le_iff₀ hn0]
    nlinarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  generalize (1 + Real.log Γ) ^ 2 / β + K * (1 + Real.log Γ) / β + (1 + Real.log Γ) + 1 = A
    at *
  linarith

/-! ## The bound at one size -/

/-- `Γ' = Γ + 2/q + 1`: the bound for all `n q^{k_j} / L`. -/
noncomputable def s057bΓ (p Γ : ℝ) : ℝ := Γ + 2 / (1 - p) + 1

set_option maxHeartbeats 1000000 in
-- a long proof with many real-arithmetic steps
/-- **Theorem 57(a) at one size.** If `3/4 L ≤ n q^k ≤ Γ L` with `Γ ≥ 1` and
`δ ≤ min(1/2, Φ₁(Γ))`, and `n` is large (the side conditions), then the probability of no
`ℱ`-partition is at most `G/(1 - g)² - 1`, with `G`, `g` independent of `k`. -/
theorem s057b_window_at (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (i₀ : Fin a) (hloop0 : ¬ RF (D.seed i₀) (D.seed i₀))
    (hloop : ∀ i, ¬ RF (D.seed i) (D.seed i) → i = i₀) (hI : i₀ ∈ D.Iset RF)
    {Γ δ : ℝ} (hΓ1 : 1 ≤ Γ) (hδ : δ ≤ min (1 / 2) (s200Φ Γ)) {n k : ℕ} (hn : 1 ≤ n)
    (hU1 : 3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k)
    (hU2 : (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n)
    (hL300 : 300 ≤ coverL p n)
    (hℓ1 : 1 ≤ s057ℓ p n) (hℓL : 8 * s057ℓ p n ≤ coverL p n)
    (hKℓ : s057K p a * s057ℓ p n + 2 ≤ coverL p n / 4)
    (Fs : s057RFs p n (rhoN p (2 * s057ℓ p n / coverL p n) n))
    (F2 : s039RF p 2 n (rhoN p 2 n))
    (e1 : ((a : ℝ) * a + 1 + s057bΓ p Γ) * coverL p n + a ≤ 1 * n)
    (e2 : (a : ℝ) * coverL p n + 0 ≤ 1 / 6 * n)
    (e3 : ((a : ℝ) + 5 * a * s057bΓ p Γ / 4) * coverL p n + 2 ≤
      1 / (2 * ((D.nb : ℝ) + 1)) * n)
    (hbig : 4 * (1 + (Γ + 2)) * coverL p n ≤ n)
    (hLsq : coverL p n ^ 2 ≤ n)
    (ht1 : 2 * (coverL p n ^ 2 / Real.sqrt n) ≤ 1 / 2)
    (ht2 : (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (coverL p n ^ 3 / Real.sqrt n) ≤ 1 / 2)
    (hg1 : s057bg p (s057bΓ p Γ) a D.nb (coverL p n) < 1) :
    pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      s200G (Γ + 2) (coverL p n ^ 2 / Real.sqrt n) (coverL p n ^ 3 / Real.sqrt n)
        (Real.exp (s057bgE p Γ (s057K p a) δ (coverL p n))) /
          (1 - s057bg p (s057bΓ p Γ) a D.nb (coverL p n)) ^ 2 - 1 := by
  have hβ := s055β_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hnexp : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn
  have hUexp : ∀ j : ℕ, (n : ℝ) * (1 - p) ^ j = Real.exp (s055β p * (coverL p n - j)) :=
    fun j => by rw [hnexp, s055_qpow_nat hp1, ← Real.exp_add]; ring_nf
  have hK2 : 2 ≤ s057K p a := by
    unfold s057K
    have : 0 ≤ 5 * (a : ℝ) / (2 * (1 - p)) := by positivity
    linarith
  have hL0 : 0 < coverL p n := by linarith
  have hKℓ0 : 0 ≤ s057K p a * s057ℓ p n := mul_nonneg (by linarith) (by linarith)
  have hlogℓ : 2 * Real.log (coverL p n) / s055β p = 2 * s057ℓ p n := by
    unfold s057ℓ; ring
  have hKlogℓ : s057K p a * Real.log (coverL p n) / s055β p = s057K p a * s057ℓ p n := by
    unfold s057ℓ; ring
  have hlog : 2 * Real.log (coverL p n) / s055β p + 2 ≤ coverL p n / 4 := by
    rw [hlogℓ]; nlinarith
  obtain ⟨-, -, -, -, -, -, hkL, hklo⟩ :=
    s056_sizes_facts hβ hL300 hlog rfl rfl (hUexp k) hU1 hU2 hΓ1
  -- the class size
  have hy0 : 0 ≤ coverL p n - s057K p a * s057ℓ p n := by linarith
  have hcy : (s057bc p a n : ℝ) ≤ coverL p n - s057K p a * s057ℓ p n := Nat.floor_le hy0
  have hcy1 : coverL p n - s057K p a * s057ℓ p n - 1 < s057bc p a n := by
    have := Nat.lt_floor_add_one (coverL p n - s057K p a * s057ℓ p n)
    unfold s057bc
    linarith
  have hc3 : coverL p n / 3 ≤ s057bc p a n := by linarith
  have hc1 : 1 ≤ s057bc p a n := by
    have : (1 : ℝ) ≤ s057bc p a n := by linarith
    exact_mod_cast this
  have hcL : (s057bc p a n : ℝ) ≤ coverL p n := by linarith
  have hclo : coverL p n - s057K p a * Real.log (coverL p n) / s055β p - 1 ≤ s057bc p a n := by
    rw [hKlogℓ]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, mul_one] at hU2
    nlinarith
  -- the construction
  have hG1 : 1 ≤ s057bΓ p Γ := by
    unfold s057bΓ
    have : 0 < 2 / (1 - p) := by positivity
    linarith
  have hGΓ : Γ ≤ s057bΓ p Γ := by
    unfold s057bΓ
    have : 0 < 2 / (1 - p) := by positivity
    linarith
  have hGq : 2 / (1 - p) ≤ s057bΓ p Γ := by unfold s057bΓ; linarith
  obtain ⟨hok, heps⟩ := s057b_at_n (D := D) (RF := RF) (i₀ := i₀) hp0 hp1 ha hI hG1 hGΓ hGq hn
    (by linarith) hℓ1 hℓL ⟨hU1, hU2, hkL, hk1⟩ ⟨hcy, hc3, hc1⟩ Fs F2 e1 e2 e3
  have hε0 := (s039_eps_nonneg hp0 hp1 hok).trans heps
  have hred := fun hpos => s057b_notmaps_le hp0 hp1 hH ha i₀ hloop0 hloop hok heps hε0 hg1 hpos
  have hratioF := @s200_ratio_le_G p hp0 hp1 n k (s057bc p a n) (Γ + 2) (by linarith) hn
  clear hok heps e1 e2 e3 Fs F2 hcy hcy1 hlog hlogℓ hKlogℓ hKℓ hℓ1 hℓL hKℓ0 hy0 hUexp hnexp
  generalize s057bg p (s057bΓ p Γ) a D.nb (coverL p n) = g at *
  generalize s057bc p a n = c at *
  generalize s057K p a = K at *
  generalize coverL p n = L at *
  have hqk : (1 - p) ^ k ≤ 1 / 2 := by
    have h1 : (n : ℝ) * (1 - p) ^ k ≤ n / 2 := by
      have : Γ * L ≤ n / 2 := by nlinarith
      linarith
    rw [div_eq_mul_inv, mul_comm] at h1
    nlinarith
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hcn : c ≤ n - k := by
    have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    have : k + c ≤ n := by exact_mod_cast this
    omega
  have hpos : 0 < s200EW p n k c := by
    rw [s200_EW_eq]
    unfold s200P1
    have h1 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
    have h2 : (0 : ℝ) < (n - k).choose c := by exact_mod_cast Nat.choose_pos hcn
    have h3 : 0 < 1 - (1 - p) ^ k := by linarith
    positivity
  have hEW := s057b_EW_ge hp0 hp1 hΓ1 (by linarith) hδ hn hk1 hc1 hkL hcL (by linarith)
    (by nlinarith) hLsq hU1 hU2 hklo hclo hqk
  have hEWexp : Real.exp (s057bgE p Γ K δ L) ≤ s200EW p n k c := by
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.2 hEW
  have hU0 : 0 ≤ (n : ℝ) * (1 - p) ^ k := by nlinarith
  have hratio := hratioF hL0.le hkL (by nlinarith) (by nlinarith)
    (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Γ - 1) hU0]) hbig ht1 ht2 hpos
  have hden : 0 < 1 - (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (L ^ 3 / Real.sqrt n) := by
    linarith
  have hG : s200G (Γ + 2) (L ^ 2 / Real.sqrt n) (L ^ 3 / Real.sqrt n) (s200EW p n k c) ≤
      s200G (Γ + 2) (L ^ 2 / Real.sqrt n) (L ^ 3 / Real.sqrt n)
        (Real.exp (s057bgE p Γ K δ L)) := by
    unfold s200G
    refine add_le_add (le_refl _) ?_
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le
      (mul_pos hden (Real.exp_pos _)) ?_
    exact mul_le_mul_of_nonneg_left hEWexp hden.le
  refine (hred hpos).trans ?_
  have h1g : 0 < 1 - g := by linarith
  have : s059ratio p n k c / (1 - g) ^ 2 ≤
      s200G (Γ + 2) (L ^ 2 / Real.sqrt n) (L ^ 3 / Real.sqrt n)
        (Real.exp (s057bgE p Γ K δ L)) / (1 - g) ^ 2 :=
    div_le_div_of_nonneg_right (hratio.trans hG) (by positivity)
  linarith

end Modal.S008
