import Maths.Random.S101BGen

/-!
# Lemma 33 on `n - |U|` points, uniformly in `U` (file `S101BLim`)

Statement file `101-three-joins-present.md` ("Lemma 33, applied to the random frame on the
`n' = n - |U|` points of `V \ U`, ... uniformly in `U`"); `033-independent-sets-exist.md`.

* `s101b_lemma33`: for sizes `k_n` with, eventually, `1 ≤ k ≤ L`, `ϑ L ≤ e n q^k` for a constant
  `ϑ > 1` and `n q^k ≤ K L`: for every `ε > 0`, eventually, for **every** set `U` of at most `L²`
  points, the number `I^U` of independent `k`-subsets of `V \ U` has `E[I^U] > 0` and
  `Pr(I^U ≤ E[I^U]/2) ≤ ε`. (The second moment of Lemma 33 on a block, `S041.pr_IW_le`, with
  `r = √n`; `E[I^U] ≥ ((1+ϑ)/2)^{L/2}/(e L)`.)
* `s101b_delta`: a bound that holds eventually for all `U` with `|U| ≤ s_n`, for every `ε`,
  gives a sequence `δ_n → 0` (the maximum over `U`).
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

set_option linter.style.openClassical false

open scoped Classical

variable {p : ℝ}

lemma s101b_card_sdiff {n : ℕ} (U : Finset (Fin n)) :
    ((univ \ U).card : ℝ) = n - U.card := by
  rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub (by simpa using Finset.card_le_univ U)]

lemma s101b_aux_bound {x y μ ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ε / 16) (hε : ε ≤ 1)
    (_hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hμ : 16 / ε ≤ μ) (hε0 : 0 < ε) :
    4 * (1 / (1 - x) + 1 / ((1 - y) * μ) - 1) ≤ ε := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hx1 : x ≤ 1 / 2 := by linarith
  have h1 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : 1 / ((1 - y) * μ) ≤ 2 / μ := by
    rw [div_le_div_iff₀ (by nlinarith) hμ0]; nlinarith
  have h3 : 2 / μ ≤ ε / 8 := by
    rw [div_le_iff₀ hμ0]; rw [div_le_iff₀ hε0] at hμ; nlinarith
  nlinarith

/-- The real-number core of `s101b_lemma33` at one `n`. -/
lemma s101b_lemma33_real {L r N m k a ϑ K e ε E E' sk : ℝ} (hϑ : 1 < ϑ) (hε0 : 0 < ε)
    (hL1 : 1 ≤ L) (hr0 : 0 < r) (hrr : r * r = N) (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (ha0 : 0 ≤ a) (he : 0 < e)
    (hϑL : ϑ * L ≤ e * (N * a)) (hKL : N * a ≤ K * L)
    (hm : N - L ^ 2 ≤ m) (hmN : m ≤ N)
    (hd1 : L ^ 2 + 2 * L ≤ 1 / 2 * N) (hd2 : 2 * ϑ * (L ^ 2 + 2 * L) ≤ (ϑ - 1) * N)
    (ht2 : 2 * (L ^ 2 / r) ≤ ε / 16) (ht3 : K ^ 2 * (L ^ 3 / r) ≤ 1 / 2)
    (hE : E * E' = 1) (hE0 : 0 < E) (hLE : L * E' ≤ ε / (16 * e))
    (hsk0 : 0 < sk) (hsk : sk ≤ L) :
    k ^ 2 * r / (m - 2 * k) ≤ ε / 16 ∧ 0 < m - 2 * k ∧ k * m * a ^ 2 * r ≤ 1 / 2 ∧
      (1 + ϑ) / 2 * k ≤ e * ((m - k) * a) ∧ 16 / ε ≤ E / (e * sk) := by
  have hN0 : 0 < N := by rw [← hrr]; positivity
  have hL0 : 0 < L := by linarith
  have hk0 : 0 < k := by linarith
  have hm2k : N / 2 ≤ m - 2 * k := by nlinarith
  have hL2r : L ^ 2 ≤ ε / 32 * r := by
    have : L ^ 2 / r ≤ ε / 32 := by linarith
    rwa [div_le_iff₀ hr0] at this
  have hL3r : K ^ 2 * L ^ 3 ≤ r / 2 := by
    have : K ^ 2 * L ^ 3 / r ≤ 1 / 2 := by rw [mul_div_assoc]; exact ht3
    rw [div_le_iff₀ hr0] at this
    linarith
  refine ⟨?_, by linarith, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    have h1 : k ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hk0.le hkL 2
    calc k ^ 2 * r ≤ L ^ 2 * r := mul_le_mul_of_nonneg_right h1 hr0.le
      _ ≤ ε / 32 * r * r := mul_le_mul_of_nonneg_right hL2r hr0.le
      _ = ε / 16 * (N / 2) := by rw [mul_assoc, hrr]; ring
      _ ≤ ε / 16 * (m - 2 * k) := mul_le_mul_of_nonneg_left hm2k (by positivity)
  · -- `N (k m a² r) ≤ L (N a)² r ≤ K² L³ r ≤ r²/2 = N/2`
    have hNa0 : 0 ≤ N * a := mul_nonneg hN0.le ha0
    have hK0 : 0 ≤ K * L := hNa0.trans hKL
    have h1 : (N * a) ^ 2 ≤ (K * L) ^ 2 := pow_le_pow_left₀ hNa0 hKL 2
    have hm0 : 0 ≤ m := by linarith
    have h2 : N * (k * m * a ^ 2 * r) ≤ N / 2 := by
      calc N * (k * m * a ^ 2 * r) = k * m * (N * a ^ 2) * r := by ring
        _ ≤ L * N * (N * a ^ 2) * r := by
            have : k * m ≤ L * N := mul_le_mul hkL hmN hm0 hL0.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right this (by positivity)) hr0.le
        _ = L * (N * a) ^ 2 * r := by ring
        _ ≤ L * (K * L) ^ 2 * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL0.le) hr0.le
        _ = K ^ 2 * L ^ 3 * r := by ring
        _ ≤ r / 2 * r := mul_le_mul_of_nonneg_right hL3r hr0.le
        _ = N / 2 := by rw [← hrr]; ring
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon hN0
    linarith
  · -- `ϑ (m - k) ≥ ((1+ϑ)/2) N`
    have hA : (1 + ϑ) / 2 * N ≤ ϑ * (m - k) := by nlinarith
    have hea : 0 ≤ e * a := mul_nonneg he.le ha0
    have h1 : (1 + ϑ) / 2 * N * (e * a) ≤ ϑ * (m - k) * (e * a) :=
      mul_le_mul_of_nonneg_right hA hea
    have h2 : (1 + ϑ) / 2 * (ϑ * L) ≤ (1 + ϑ) / 2 * (e * (N * a)) :=
      mul_le_mul_of_nonneg_left hϑL (by linarith)
    have h3 : (1 + ϑ) / 2 * (ϑ * k) ≤ (1 + ϑ) / 2 * (ϑ * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkL (by linarith)) (by linarith)
    have h4 : ϑ * ((1 + ϑ) / 2 * k) ≤ ϑ * (e * ((m - k) * a)) := by nlinarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  · rw [div_le_div_iff₀ hε0 (by positivity)]
    have h1 : L * E' * E ≤ ε / (16 * e) * E := mul_le_mul_of_nonneg_right hLE hE0.le
    have h2 : L * E' * E = L := by rw [mul_assoc, mul_comm E' E, hE, mul_one]
    rw [h2] at h1
    have h3 : 16 * e * L ≤ ε * E := by
      have : ε / (16 * e) * E = ε * E / (16 * e) := by ring
      rw [this, le_div_iff₀ (by positivity)] at h1
      linarith
    calc 16 * (e * sk) ≤ 16 * (e * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsk he.le) (by norm_num)
      _ = 16 * e * L := by ring
      _ ≤ ε * E := h3
      _ = E * ε := mul_comm _ _

/-- **Lemma 33 on `V \ U`, uniformly in `|U| ≤ L²`.** -/
theorem s101b_lemma33 (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ → ℕ) {ϑ K : ℝ} (hϑ : 1 < ϑ)
    (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ coverL p n ∧
      ϑ * coverL p n ≤ Real.exp 1 * (n * (1 - p) ^ k n) ∧
      (n : ℝ) * (1 - p) ^ k n ≤ K * coverL p n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), (U.card : ℝ) ≤ coverL p n ^ 2 →
      0 < ((univ \ U).card.choose (k n) : ℝ) * (1 - p) ^ (k n ^ 2) ∧
      pr p (fun x => S041.IW (univ \ U) (k n) x ≤
        ((univ \ U).card.choose (k n) : ℝ) * (1 - p) ^ (k n ^ 2) / 2) ≤ ε := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  set ϑ₁ := (1 + ϑ) / 2 with hϑ₁
  have hϑ₁1 : 1 < ϑ₁ := by rw [hϑ₁]; linarith
  set ν := Real.log ϑ₁ with hν
  have hν0 : 0 < ν := Real.log_pos hϑ₁1
  have hpoly := s101_poly_div_tendsto hp0 hp1 1 2 0
  have hc2 : 0 < (ϑ - 1) / (2 * ϑ) := by
    have : 0 < ϑ - 1 := by linarith
    positivity
  have hd1 := hpoly.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hd2 := hpoly.eventually (gt_mem_nhds hc2)
  have ht2 := ((s200_tendsto_L_div_sqrt hp0 hp1 2).const_mul 2).eventually
    (ge_mem_nhds (by rw [mul_zero]; positivity : (2 : ℝ) * 0 < ε / 16))
  have ht3 := ((s200_tendsto_L_div_sqrt hp0 hp1 3).const_mul (K ^ 2)).eventually
    (ge_mem_nhds (by rw [mul_zero]; norm_num : K ^ 2 * 0 < (1 : ℝ) / 2))
  have ht1 := ((s200_tendsto_L_div_sqrt hp0 hp1 1).const_mul K).eventually
    (ge_mem_nhds (by rw [mul_zero]; norm_num : K * 0 < (1 : ℝ)))
  have hLE := hL.eventually ((s055_tendsto_pow_exp 1 (b := ν / 2) (by positivity)).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε / (16 * Real.exp 1))))
  filter_upwards [hk, hL.eventually_ge_atTop 1, eventually_ge_atTop 1, hd1, hd2, ht2, ht3, ht1,
    hLE] with n ⟨hk1, hkL, hϑL, hKL⟩ hL1 hn1 hd1 hd2 ht2 ht3 ht1 hLE U hU
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hn0] at hd1 hd2
  simp only [one_mul, add_zero, pow_one] at hd1 hd2 hLE ht1
  have hd2' : 2 * ϑ * (coverL p n ^ 2 + 2 * coverL p n) ≤ (ϑ - 1) * n := by
    have e : (ϑ - 1) / (2 * ϑ) * n * (2 * ϑ) = (ϑ - 1) * n := by field_simp
    have := mul_lt_mul_of_pos_right hd2 (by linarith : (0 : ℝ) < 2 * ϑ)
    linarith
  have hr0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hrr : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hneq := s055_n_eq hp0 hp1 hn1
  have hsq := s200_sqrt_eq hp0 hp1 hn1
  have hqk := s055_qpow_nat (p := p) hp1 (k n)
  have hk1' : (1 : ℝ) ≤ k n := by exact_mod_cast hk1
  -- `k ≥ L/2`
  have hkL2 : coverL p n / 2 ≤ k n := by
    have h1 : (n : ℝ) * (1 - p) ^ k n ≤ Real.sqrt n := by
      have : K * coverL p n ≤ Real.sqrt n := by
        have : K * coverL p n / Real.sqrt n ≤ 1 := by rw [mul_div_assoc]; exact ht1
        rwa [div_le_one hr0] at this
      linarith
    rw [hqk, hsq, hneq, ← Real.exp_add, Real.exp_le_exp] at h1
    have h2 : s055β p * (coverL p n / 2) ≤ s055β p * k n := by linarith
    exact le_of_mul_le_mul_left h2 hβ
  set m := (univ \ U).card with hmdef
  have hm : (m : ℝ) = n - U.card := s101b_card_sdiff U
  have hE : Real.exp (ν * coverL p n / 2) * Real.exp (-(ν / 2) * coverL p n) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hsk0 : 0 < Real.sqrt (k n) := Real.sqrt_pos.2 (by linarith)
  have hsk : Real.sqrt (k n) ≤ coverL p n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨hx, hm2k, hy, hb, hEI⟩ := s101b_lemma33_real (L := coverL p n) (r := Real.sqrt n)
    (N := n) (m := m) (k := k n) (a := (1 - p) ^ k n) (K := K) (e := Real.exp 1) (ε := ε)
    (E := Real.exp (ν * coverL p n / 2)) (E' := Real.exp (-(ν / 2) * coverL p n))
    (sk := Real.sqrt (k n)) hϑ hε0 hL1 hr0 hrr hk1' hkL (pow_nonneg hq0.le _)
    (Real.exp_pos 1) hϑL hKL (by rw [hm]; linarith)
    (by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) U.card]) hd1.le hd2' ht2 ht3 hE
    (Real.exp_pos _) hLE hsk0 hsk
  have h2k : 2 * k n < m := by
    have : (2 * (k n : ℝ)) < m := by linarith
    exact_mod_cast this
  have hkm : k n ≤ m := by omega
  have hcast : (((m - 2 * k n : ℕ) : ℝ)) = m - 2 * k n := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- the expected number
  have hEIge := s055_EI_ge hq0 m (k n) hk1 hkm
  have hbase : ϑ₁ ≤ Real.exp 1 * (((m : ℝ) - k n) * (1 - p) ^ k n) / k n := by
    rw [le_div_iff₀ (by linarith)]; exact hb
  have hpow : Real.exp (ν * coverL p n / 2) ≤
      (Real.exp 1 * (((m : ℝ) - k n) * (1 - p) ^ k n) / k n) ^ k n := by
    calc Real.exp (ν * coverL p n / 2) ≤ Real.exp (k n * ν) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = ϑ₁ ^ k n := by rw [Real.exp_natCast_mul, hν, Real.exp_log (by linarith)]
      _ ≤ _ := pow_le_pow_left₀ (by linarith) hbase _
  have hM : 16 / ε ≤ (m.choose (k n) : ℝ) * (1 - p) ^ (k n ^ 2) := by
    refine hEI.trans (le_trans ?_ hEIge)
    exact div_le_div_of_nonneg_right hpow (by positivity)
  have hMpos : 0 < (m.choose (k n) : ℝ) * (1 - p) ^ (k n ^ 2) :=
    lt_of_lt_of_le (by positivity) hM
  refine ⟨hMpos, ?_⟩
  have hxle : (k n : ℝ) ^ 2 * Real.sqrt n / ((m - 2 * k n : ℕ) : ℝ) ≤ ε / 16 := by
    rw [hcast]; exact hx
  have hyle : (k n : ℝ) * m * (1 - p) ^ (2 * k n) * Real.sqrt n ≤ 1 / 2 := by
    rw [mul_comm 2 (k n), pow_mul]; exact hy
  have hx0 : 0 ≤ (k n : ℝ) ^ 2 * Real.sqrt n / ((m - 2 * k n : ℕ) : ℝ) := by positivity
  have hy0 : 0 ≤ (k n : ℝ) * m * (1 - p) ^ (2 * k n) * Real.sqrt n := by positivity
  have hmain := S041.pr_IW_le hp0 hp1 (univ \ U) (k n) h2k hkL (s200_hr hp0 hp1 hn1)
    (lt_of_le_of_lt hxle (by linarith)) (lt_of_le_of_lt hyle (by norm_num))
  exact hmain.trans (s101b_aux_bound hx0 hxle hε1 hy0 hyle hM hε0)

/-- From "for every `ε`, eventually for all small `U`" to a sequence `δ_n → 0`. -/
lemma s101b_delta (s : ℕ → ℕ) (F : ∀ n : ℕ, Finset (Fin n) → ℝ) (h0 : ∀ n U, 0 ≤ F n U)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), U.card ≤ s n →
      F n U ≤ ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n (U : Finset (Fin n)), U.card ≤ s n → F n U ≤ δ n := by
  let T : ∀ n, Finset (Finset (Fin n)) := fun n => univ.filter fun U => U.card ≤ s n
  have hT : ∀ n, (T n).Nonempty := fun n => ⟨∅, by simp [T]⟩
  have hmem : ∀ n (U : Finset (Fin n)), U ∈ T n ↔ U.card ≤ s n := fun n U => by simp [T]
  refine ⟨fun n => (T n).sup' (hT n) (F n), ?_, fun n U hU =>
    Finset.le_sup' (F n) ((hmem n U).2 hU)⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact Eventually.of_forall fun n => lt_of_lt_of_le ha
      ((h0 n ∅).trans (Finset.le_sup' (F n) ((hmem n ∅).2 (by simp))))
  · filter_upwards [h (a / 2) (by linarith)] with n hn
    exact lt_of_le_of_lt (Finset.sup'_le _ _ fun U hU => hn U ((hmem n U).1 hU)) (by linarith)

end Modal
