import Maths.Random.S200F221
import Maths.Random.S200Asym

/-!
# S56 / S55(a), part 4: the second moment at the sizes where the lattice meets a window

`s200_present221` (Theorem 55(a)) is stated for all sizes at once, with a size `k(n)` that
exists for every `n` only when `q > 1/(e γ₊)`. Here the same argument is run at one size `n`
(`s056_window_at`): if some `k` has `3/4 L ≤ n q^k ≤ Γ L` with `Γ ≥ 1`, `Φ₁(Γ) > 0`
(`L = log_{1/q} n`), then with `c = ⌊L - 2 log_{1/q} L⌋` (`s200cL`)

  `Pr(𝒢_n has no 221-partition) ≤ G(n)/(1 - F(L))² - 1`,

where `G(n) → 1` and `F(L) → 0` do not depend on `k`. So the probability of a `221`-partition
tends to `1` along the sizes `n` whose lattice `{n q^k / L}` meets `[3/4, Γ]`
(`s056_window_tendsto`), for every `0 < p < 1`.

The ingredients are the fixed-size lemmas of the S200 files (`s200_ratio_le_G`,
`s200_log_EW_ge'`, `s200_key2`, `s055_second_moment`, `s055_bad_le`, `s055_pr_fail_le_eps2`);
the proofs of `s055_present_of_second_moment`, `s200_EW_tendsto`, `s200_221_c` and
`s200_221_eps` are repeated at one size. Only the case `c = ⌊L - 2 log_{1/q} L⌋` of the book's
`c = min(⌊U⌋, ·)` is treated, which is why the window starts at `3/4` and not at `1/e`.
-/

namespace Modal.Random

open Finset Filter Real Topology

/-- **Theorem 55(a), the reduction at one size** (the proof of
`s055_present_of_second_moment` at one `n`). -/
theorem s056_notmaps_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} (hk1 : 1 ≤ k)
    (hc1 : 1 ≤ c) (hlo : 0 < ((n : ℝ) - k - c) * (1 - p) ^ c) (hpos : 0 < s200EW p n k c)
    (hε1 : s055eps2 p n k c c < 1) :
    pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤
      s059ratio p n k c / (1 - s055eps2 p n k c c) ^ 2 - 1 := by
  classical
  have hε0 : 0 ≤ s055eps2 p n k c c := by
    unfold s055eps2
    have : (0 : ℝ) ≤ (k : ℝ) + c := by positivity
    have : 0 ≤ ((k : ℝ) + c) * (1 - p) ^ c := mul_nonneg this (pow_nonneg (by linarith) _)
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlo.le
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos
      (-p * (((n : ℝ) - k - c) * (1 - p) ^ c / 2))).le
    have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos
      (-p * (n - k - c - 3 * (n * (1 - p) ^ c) / 2))).le
    linarith
  have hbad : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      pr p (fun x => s055F'' c S x ∧ ¬ s055Good x S) ≤
        s055eps2 p n k c c * pr p (s055F'' c S) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
    have := s055_bad_le hp0.le hp1.le S hSne (s055F'' c S) (s055_dep_F'' c S)
      (fun x h => h.1) c c hc1 hε0 (fun a had ha1 ha2 => by
        have := s055_pr_fail_le_eps2 hp0 hp1 S a c c had ha1 ha2
          (by rw [hSk]; exact hlo)
        rwa [hSk] at this)
    have h0 : pr p (fun x => s055F'' c S x ∧
        ¬ (c ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ c)) = 0 :=
      (pr_congr fun x => by
        simp only [s055F'', iff_false, not_and]; intro _ h; omega).trans pr_false
    rw [h0, zero_add] at this
    linarith
  unfold s200EW at hpos
  have := s055_second_moment hp0.le hp1.le _ (s055F'' c) hε1 hbad hpos
  refine this.trans (le_of_eq ?_)
  unfold s059ratio
  have : (1 - s055eps2 p n k c c) ≠ 0 := by linarith
  field_simp

/-- The bound for the failure probability of step 2, as a function of `L`. -/
noncomputable def s056Fε (p L : ℝ) : ℝ :=
  2 * (L ^ 1 * Real.exp (-(s055β p / 3) * L)) + 8 / L ^ 2 +
    Real.exp (s055β p * L - p / 4 * L ^ 2) +
    Real.exp (1 * s055β p * L) * Real.exp (-(p / 4) * Real.exp (s055β p * L))

lemma s056_Fε_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (s056Fε p) atTop (𝓝 0) := by
  have hβ := s055β_pos hp0 hp1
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
  unfold s056Fε
  simpa using this

/-- The lower bound for `log E W''`, as a function of `L`. -/
noncomputable def s056gE (p Γ δ L : ℝ) : ℝ :=
  δ * L - (((1 + Real.log Γ) ^ 2 / s055β p + 2 * (1 + Real.log Γ) / s055β p +
    (1 + Real.log Γ) + 1) + 1) * Real.log L -
    (((1 + Real.log Γ) ^ 2 / s055β p + 2 * (1 + Real.log Γ) / s055β p +
    (1 + Real.log Γ) + 1) + 1 + 2 + (2 * Γ ^ 2 + 6))

lemma s056_gE_tendsto (p Γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (s056gE p Γ δ) atTop atTop := by
  unfold s056gE
  generalize ((1 + Real.log Γ) ^ 2 / s055β p + 2 * (1 + Real.log Γ) / s055β p +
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

/-- Step 2 at one size: `s055eps2 ≤ F(L)`. -/
lemma s056_eps_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} {L : ℝ} (hn : 1 ≤ n)
    (hnexp : (n : ℝ) = Real.exp (s055β p * L)) (hL0 : 0 < L) (hkc : (k : ℝ) + c ≤ 2 * L)
    (hqc : (1 - p) ^ c ≤ Real.exp (-(s055β p * L / 3)))
    (hsm : Real.exp (-(s055β p * L / 3)) ≤ 1 / 4)
    (h16 : 16 * L ≤ n)
    (hNq : L ^ 2 / 2 ≤ ((n : ℝ) - k - c) * (1 - p) ^ c) :
    s055eps2 p n k c c ≤ s056Fε p L := by
  unfold s055eps2 s056Fε
  generalize s055β p = β at *
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < 1 - p := by linarith
  have hqc0 : 0 < (1 - p) ^ c := pow_pos hq0 c
  have hLsq0 : 0 < L ^ 2 := by positivity
  have hlo : 0 < ((n : ℝ) - k - c) * (1 - p) ^ c := by linarith
  have T1 : ((k : ℝ) + c) * (1 - p) ^ c ≤ 2 * (L ^ 1 * Real.exp (-(β / 3) * L)) := by
    rw [pow_one, show -(β / 3) * L = -(β * L / 3) by ring]
    have h0 : 0 ≤ (k : ℝ) + c := by positivity
    calc ((k : ℝ) + c) * (1 - p) ^ c ≤ (2 * L) * Real.exp (-(β * L / 3)) :=
          mul_le_mul hkc hqc hqc0.le (by linarith)
      _ = _ := by ring
  have T2 : 4 / (((n : ℝ) - k - c) * (1 - p) ^ c) ≤ 8 / L ^ 2 := by
    rw [div_le_div_iff₀ hlo hLsq0]; nlinarith
  have T3 : (n : ℝ) * Real.exp (-p * (((n : ℝ) - k - c) * (1 - p) ^ c / 2)) ≤
      Real.exp (β * L - p / 4 * L ^ 2) := by
    have e3 : (n : ℝ) * Real.exp (-p * (((n : ℝ) - k - c) * (1 - p) ^ c / 2)) =
        Real.exp (β * L + -p * (((n : ℝ) - k - c) * (1 - p) ^ c / 2)) := by
      rw [Real.exp_add, ← hnexp]
    rw [e3]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have T4 : (n : ℝ) * Real.exp (-p * ((n : ℝ) - k - c - 3 * ((n : ℝ) * (1 - p) ^ c) / 2)) ≤
      Real.exp (1 * β * L) * Real.exp (-(p / 4) * Real.exp (β * L)) := by
    rw [one_mul, ← hnexp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hn0.le
    have : (n : ℝ) * (1 - p) ^ c ≤ n / 4 := by nlinarith
    have hX : (n : ℝ) / 4 ≤ (n : ℝ) - k - c - 3 * ((n : ℝ) * (1 - p) ^ c) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hX hp0.le]
  linarith

/-- Step 1 at one size: `log E W'' ≥ g(L)`. -/
lemma s056_EW_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Γ δ : ℝ} (hΓ1 : 1 ≤ Γ)
    (hδ : δ ≤ min (1 / 2) (s200Φ Γ)) {n k c : ℕ} {L : ℝ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hc1 : 1 ≤ c) (hkL : (k : ℝ) ≤ L) (hcL : (c : ℝ) ≤ L) (hL1 : 1 ≤ L) (h8 : 8 * L ≤ n)
    (hLsq : L ^ 2 ≤ n) (hU1 : 3 / 4 * L ≤ (n : ℝ) * (1 - p) ^ k)
    (hU2 : (n : ℝ) * (1 - p) ^ k ≤ Γ * L)
    (hklo : L - (Real.log Γ + Real.log L) / s055β p ≤ k)
    (hclo : L - 2 * Real.log L / s055β p - 1 ≤ c) (hqk : (1 - p) ^ k ≤ 1 / 2) :
    s056gE p Γ δ L ≤ Real.log (s200EW p n k c) := by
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
  have hkey := s200_key2 hL1 hβ hΓ1 hklo hclo hU1 hU2 hδ
  refine le_trans ?_ hmain
  unfold s056gE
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
  generalize (1 + Real.log Γ) ^ 2 / β + 2 * (1 + Real.log Γ) / β + (1 + Real.log Γ) + 1 = A
    at *
  linarith

/-- The sizes `c = ⌊L - 2 log L/β⌋` and `k` at one `n` (real-number facts). -/
lemma s056_sizes_facts {β L y Γ U : ℝ} {c k : ℕ} (hβ : 0 < β) (hL300 : 300 ≤ L)
    (hlog : 2 * Real.log L / β + 2 ≤ L / 4) (hy : y = L - 2 * Real.log L / β)
    (hc : c = ⌊y⌋₊) (hUk : U = Real.exp (β * (L - k))) (hU1 : 3 / 4 * L ≤ U)
    (hU2 : U ≤ Γ * L) (hΓ1 : 1 ≤ Γ) :
    (c : ℝ) ≤ y ∧ y - 1 < c ∧ L / 3 ≤ c ∧ 1 ≤ c ∧ (c : ℝ) ≤ L ∧
      2 * Real.log L ≤ β * (L - c) ∧ (k : ℝ) ≤ L ∧
      L - (Real.log Γ + Real.log L) / β ≤ k := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogβ : 0 ≤ 2 * Real.log L / β := by positivity
  have hy0 : 0 ≤ y := by linarith
  have hcy : (c : ℝ) ≤ y := by rw [hc]; exact Nat.floor_le hy0
  have hcy1 : y - 1 < c := by
    rw [hc]; have := Nat.lt_floor_add_one y; linarith
  have hc3 : L / 3 ≤ c := by linarith
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ c := by linarith
    exact_mod_cast this
  have h2 : 2 * Real.log L ≤ β * (L - c) := by
    have h1 := mul_le_mul_of_nonneg_left hcy hβ.le
    have e : β * y = β * L - 2 * Real.log L := by
      rw [hy]; field_simp
    linarith
  have hkL : (k : ℝ) ≤ L := by
    have h1 : (1 : ℝ) ≤ U := by linarith
    rw [hUk] at h1
    have h2 : Real.exp 0 ≤ Real.exp (β * (L - k)) := by rwa [Real.exp_zero]
    have h3 := Real.exp_le_exp.1 h2
    have h4 : β * 0 ≤ β * (L - k) := by linarith
    have := le_of_mul_le_mul_left h4 hβ
    linarith
  have hklo : L - (Real.log Γ + Real.log L) / β ≤ k := by
    have h1 := hU2
    rw [hUk] at h1
    have h2 : β * (L - k) ≤ Real.log (Γ * L) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; exact h1
    rw [Real.log_mul (by linarith) hL0.ne'] at h2
    have h3 : L - k ≤ (Real.log Γ + Real.log L) / β := by
      rw [le_div_iff₀ hβ]; linarith
    linarith
  exact ⟨hcy, hcy1, hc3, hc1, by linarith, h2, hkL, hklo⟩

set_option maxHeartbeats 1000000 in
-- a long proof with many real-arithmetic steps
/-- **Theorem 55(a) at one size.** If `3/4 L ≤ n q^k ≤ Γ L` with `Γ ≥ 1` and
`δ ≤ min(1/2, Φ₁(Γ))`, and `n` is large (the side conditions), then the probability of no
`221`-partition is at most `G/(1 - F)² - 1`, with `G`, `F` independent of `k`. -/
theorem s056_window_at {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Γ δ : ℝ} (hΓ1 : 1 ≤ Γ)
    (hδ : δ ≤ min (1 / 2) (s200Φ Γ)) {n k : ℕ} (hn : 1 ≤ n)
    (hU1 : 3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k)
    (hU2 : (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n)
    (hL300 : 300 ≤ coverL p n)
    (hlog : 2 * Real.log (coverL p n) / s055β p + 2 ≤ coverL p n / 4)
    (hbig : 4 * (1 + (Γ + 2)) * coverL p n ≤ n)
    (hLsq : coverL p n ^ 2 ≤ n)
    (ht1 : 2 * (coverL p n ^ 2 / Real.sqrt n) ≤ 1 / 2)
    (ht2 : (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (coverL p n ^ 3 / Real.sqrt n) ≤ 1 / 2)
    (hsm : Real.exp (-(s055β p * coverL p n / 3)) ≤ 1 / 4)
    (hF1 : s056Fε p (coverL p n) < 1) :
    pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤
      s200G (Γ + 2) (coverL p n ^ 2 / Real.sqrt n) (coverL p n ^ 3 / Real.sqrt n)
        (Real.exp (s056gE p Γ δ (coverL p n))) / (1 - s056Fε p (coverL p n)) ^ 2 - 1 := by
  have hβ := s055β_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hnexp : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn
  have hUexp : ∀ j : ℕ, (n : ℝ) * (1 - p) ^ j = Real.exp (s055β p * (coverL p n - j)) :=
    fun j => by rw [hnexp, s055_qpow_nat hp1, ← Real.exp_add]; ring_nf
  have hcL_eq : s200cL p n =
      ⌊coverL p n - 2 * Real.log (coverL p n) / s055β p⌋₊ := by
    unfold s200cL; congr 1; rw [Real.logb]; unfold s055β; ring
  have hratioF := @s200_ratio_le_G p hp0 hp1 n k (s200cL p n) (Γ + 2) (by linarith) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < coverL p n := by linarith
  obtain ⟨hcy, hcy1, hc3, hc1, hcL, h2log, hkL, hklo⟩ :=
    s056_sizes_facts hβ hL300 hlog rfl hcL_eq (hUexp k) hU1 hU2 hΓ1
  have hqc : (1 - p) ^ s200cL p n ≤ Real.exp (-(s055β p * coverL p n / 3)) := by
    rw [s055_qpow_nat hp1]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hc3 hβ.le
    linarith
  have hLc : coverL p n ^ 2 ≤ (n : ℝ) * (1 - p) ^ s200cL p n := by
    rw [hUexp]
    calc coverL p n ^ 2 = Real.exp (2 * Real.log (coverL p n)) := by
          rw [show 2 * Real.log (coverL p n) = Real.log (coverL p n) + Real.log (coverL p n)
            by ring, Real.exp_add, Real.exp_log hL0]; ring
      _ ≤ _ := Real.exp_le_exp.2 h2log
  generalize s200cL p n = c at *
  generalize coverL p n = L at *
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, mul_one] at hU2
    nlinarith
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
  have hEW := s056_EW_ge hp0 hp1 hΓ1 hδ hn hk1 hc1 hkL hcL (by linarith) (by nlinarith)
    hLsq hU1 hU2 hklo (by linarith) hqk (c := c)
  have hEWexp : Real.exp (s056gE p Γ δ L) ≤ s200EW p n k c := by
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.2 hEW
  have hratio := hratioF hL0.le hkL (by nlinarith) (by nlinarith) (by nlinarith) hbig ht1 ht2
    hpos
  have hden : 0 < 1 - (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (L ^ 3 / Real.sqrt n) := by
    linarith
  have hG : s200G (Γ + 2) (L ^ 2 / Real.sqrt n) (L ^ 3 / Real.sqrt n) (s200EW p n k c) ≤
      s200G (Γ + 2) (L ^ 2 / Real.sqrt n) (L ^ 3 / Real.sqrt n)
        (Real.exp (s056gE p Γ δ L)) := by
    unfold s200G
    refine add_le_add (le_refl _) ?_
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le
      (mul_pos hden (Real.exp_pos _)) ?_
    exact mul_le_mul_of_nonneg_left hEWexp hden.le
  have hG0 : 0 ≤ s200G (Γ + 2) (L ^ 2 / Real.sqrt n) (L ^ 3 / Real.sqrt n)
      (Real.exp (s056gE p Γ δ L)) := by
    unfold s200G
    have h1 : 0 < 1 - 2 * (L ^ 2 / Real.sqrt n) := by linarith
    have := mul_pos hden (Real.exp_pos (s056gE p Γ δ L))
    positivity
  have hN : (n : ℝ) / 2 ≤ (n : ℝ) - k - c := by nlinarith
  have hqc0 : 0 < (1 - p) ^ c := pow_pos hq0 c
  have hNq : L ^ 2 / 2 ≤ ((n : ℝ) - k - c) * (1 - p) ^ c := by
    have := mul_le_mul_of_nonneg_right hN hqc0.le
    nlinarith
  have hLsq0 : 0 < L ^ 2 := by positivity
  have hlo : 0 < ((n : ℝ) - k - c) * (1 - p) ^ c := by linarith
  have hε := s056_eps_le hp0 hp1 hn hnexp hL0 (by linarith) hqc hsm (by nlinarith) hNq
  have hε1 : s055eps2 p n k c c < 1 := lt_of_le_of_lt hε hF1
  have hmain := s056_notmaps_le hp0 hp1 hk1 hc1 hlo hpos hε1
  refine hmain.trans ?_
  have h1F : 0 < 1 - s056Fε p L := by linarith
  have hsq : (1 - s056Fε p L) ^ 2 ≤ (1 - s055eps2 p n k c c) ^ 2 :=
    pow_le_pow_left₀ h1F.le (by linarith) 2
  have : s059ratio p n k c / (1 - s055eps2 p n k c c) ^ 2 ≤
      s200G (Γ + 2) (L ^ 2 / Real.sqrt n) (L ^ 3 / Real.sqrt n)
        (Real.exp (s056gE p Γ δ L)) / (1 - s056Fε p L) ^ 2 :=
    div_le_div₀ hG0 (hratio.trans hG) (by positivity) hsq
  linarith

end Modal.Random
