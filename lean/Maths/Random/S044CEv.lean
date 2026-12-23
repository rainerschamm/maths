import Maths.Random.S044CLim

/-!
# S44 (monograph Theorem 7.10) in general: the bound for all large `n`

`s044c_eventually`: for every `ε > 0`, for all large `n`, every tuple of seeds `Σ` in the part
`W` outside the candidates, disjoint and of size `k = kS p ℱ⁻ n` (Lemma 43's size for `ℱ⁻`),
satisfies `Pr(Ind_Σ ∧ no ℱ-partition) ≤ ε Pr(Ind_Σ)`.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {r t c x0 : F}
  [Nonempty (s044c_Fm r t)] {p : ℝ}

/-- The cut-offs of the window for `|C|`. -/
noncomputable def s044c_cl (p : ℝ) (n : ℕ) : ℕ := ⌈2 / 5 * (1 - p) * coverL p n⌉₊

noncomputable def s044c_ch (p : ℝ) (n : ℕ) : ℕ := ⌊19 / 20 * coverL p n⌋₊

/-- The bound `MU ≈ √n + 2 n q^{cl}`. -/
noncomputable def s044c_MU (p : ℝ) (n : ℕ) : ℕ :=
  ⌈Real.sqrt n⌉₊ + ⌈2 * ((n : ℝ) * (1 - p) ^ s044c_cl p n)⌉₊

lemma s044c_scale {C x y e : ℝ} (hC : 0 < C) (h : x ≤ e / C * y) : C * x ≤ e * y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hC] at h
  rw [mul_comm]; exact h

set_option maxHeartbeats 1600000 in
/-- **The bound for all large `n`.** -/
theorem s044c_eventually (hp0 : 0 < p) (hp1 : p < 1)
    {D : ForestData (s044c_RFm RF r t)} {cm : s044c_Fm r t}
    (hx0 : IsCentral RF x0) (hx0r : x0 ≠ r)
    (hx0t : x0 ≠ t) (hcm : cm.1 = c) (hcs : D.IsSeed cm) (hccl : RF c c)
    (F1 : ∀ b, RF r b) (F2 : ∀ b, b ≠ r → RF t b) (F3 : ∀ a, a ≠ t → RF a r)
    (F4 : ∀ a, a ≠ c → RF a t) (F5 : ∀ b, b ≠ c → RF (D.lc cm).1 b) (htr : t ≠ r)
    (G2 : ¬ RF t r) (G4 : ¬ RF c t) (G5 : ¬ RF (D.lc cm).1 c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Sg : s044c_Fm r t → Finset (Fin n),
      (∀ y, Sg y ⊆ s044b_W (s044b_kr p n) (s044b_M p n)) →
      (∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
        Disjoint (Sg y) (Sg y')) →
      (∀ y, D.IsSeed y → y ≠ cm → (Sg y).card = kS p (s044c_Fm r t) n) →
      pr p (fun x => s044c_Ind D Sg x ∧ ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
        pr p (s044c_Ind D Sg) * ε := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  obtain ⟨hs0, hs1⟩ := s044b_s_pos_lt hp0 hp1
  set G := Fintype.card (s044c_Fm r t) with hGdef
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast (Fintype.card_pos : 0 < G)
  have hG0 : (0 : ℝ) < G := by linarith
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 40 ∧ δ ≤ ε / 16 ∧
      δ * (32 * (G : ℝ) ^ 2) ≤ ε / 16 * (1 - p) := by
    refine ⟨min (1 / 40) (min (ε / 16) (ε / 16 * (1 - p) / (32 * G ^ 2))), ?_, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    · have h1 : min (1 / 40) (min (ε / 16) (ε / 16 * (1 - p) / (32 * G ^ 2))) ≤
          ε / 16 * (1 - p) / (32 * G ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 32 * G ^ 2)
      rwa [div_mul_cancel₀ _ (by positivity)] at h2
  obtain ⟨A, hA⟩ : ∃ A : ℝ, Real.exp (-A) ≤ ε / 16 :=
    ⟨Real.log (16 / ε), by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]⟩
  have hY : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 5 * (1 - p))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hsqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [s044b_ev_sizes hp0 hp1 hδ0 hδ1,
    hLt.eventually_ge_atTop (20000 / (ε * (1 - p))),
    hLt.eventually_ge_atTop (16 * (G : ℝ) ^ 2 / ε),
    s044b_ev_log hp0 hp1 (a := 2 / 5 * (1 - p)) (by positivity) 1
      (δ := ε / 16 / (64 * (G : ℝ) ^ 2 / (1 - p))) (by positivity),
    hY.eventually_ge_atTop (16 * (G : ℝ) ^ 2),
    s044b_ev_log hp0 hp1 (a := s044b_s p / 2) (by linarith) 1
      (δ := 2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) / (|A| + 1))
      (by positivity),
    s044b_ev_log hp0 hp1 (a := 1) one_pos 2
      (δ := ε / 16 / (2048 * (G : ℝ) ^ 4 / (1 - p) ^ 2)) (by positivity),
    s041_ev_sqrt (96 * (G : ℝ) ^ 2),
    s044b_ev_log hp0 hp1 (a := 1 / 2) (by norm_num) 1 (δ := (1 - p) / (64 * G)) (by positivity),
    s044b_ev_log hp0 hp1 (a := s044b_s p / 2) (by linarith) 2 (δ := ε / 16 / G) (by positivity),
    s044b_ev_log hp0 hp1 (a := 1 / 20) (by norm_num) 1 (δ := (1 - p) / (32 * G)) (by positivity),
    hsqt.eventually_ge_atTop (32 * G / ε),
    eventually_nq hp0 hp1 (4 * G - 1) (by positivity : 0 < ε / (16 * G)),
    eventually_ge_atTop 1]
    with n hsz hF2 hF3 hF4 hF8 hF5 hF6 hF7 hF11 hF9 hF10 hF12 hF13 hn1
    Sg hSgW hSgd hSgk
  obtain ⟨hL1, ⟨hks1, hksL, hks_lo, hks_hi⟩, ⟨hkr1, hkrL, hkr_lo, hkr_hi⟩, hXM, htot, hB⟩ := hsz
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL0 : 0 < coverL p n := (mul_pos_iff_of_pos_left hq0).1 (by linarith only [hL1])
  have hsqrt : Real.sqrt n = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  rw [pow_one] at hF4 hF5 hF11 hF10
  rw [Real.rpow_one] at hF6
  rw [← hsqrt] at hF11
  have hL2 : 20000 ≤ ε * ((1 - p) * coverL p n) := by
    rw [div_le_iff₀ (by positivity)] at hF2; linarith only [hF2]
  have hL3 : 16 * (G : ℝ) ^ 2 ≤ ε * coverL p n := by
    rw [div_le_iff₀ hε] at hF3; linarith only [hF3]
  have hE3 := s044c_scale (by positivity : (0 : ℝ) < 64 * (G : ℝ) ^ 2 / (1 - p)) hF4
  have hE4 : (coverL p n + 1) * A ≤
      2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) *
        (n : ℝ) ^ (s044b_s p / 2) := by
    have hA1 : 0 < |A| + 1 := by positivity
    have h1 : (coverL p n + 1) * A ≤ (coverL p n + 1) * (|A| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [le_abs_self A]) (by linarith only [hL0])
    have h2 := mul_le_mul_of_nonneg_right hF5 hA1.le
    have h3 : 2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) / (|A| + 1) *
        (n : ℝ) ^ (s044b_s p / 2) * (|A| + 1) =
        2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) *
          (n : ℝ) ^ (s044b_s p / 2) := by
      field_simp
    rw [h3] at h2
    exact h1.trans h2
  have hE5 := s044c_scale (by positivity : (0 : ℝ) < 2048 * (G : ℝ) ^ 4 / (1 - p) ^ 2) hF6
  have hE11' := s044c_scale (by positivity : (0 : ℝ) < 64 * G / (1 - p))
    (x := coverL p n + 1) (y := Real.sqrt n) (e := 1) (by rw [one_div_div]; exact hF11)
  have hE11 : 64 * (G : ℝ) * (coverL p n + 1) / (1 - p) ≤ Real.sqrt n := by
    rw [show 64 * (G : ℝ) * (coverL p n + 1) / (1 - p) = 64 * G / (1 - p) * (coverL p n + 1) by
      ring]
    linarith only [hE11']
  have hE10' := s044c_scale (by positivity : (0 : ℝ) < 32 * G / (1 - p))
    (x := coverL p n + 1) (y := (n : ℝ) ^ ((1 : ℝ) / 20)) (e := 1)
    (by rw [one_div_div]; exact hF10)
  have hE10 : 32 * (G : ℝ) * (coverL p n + 1) / (1 - p) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [show 32 * (G : ℝ) * (coverL p n + 1) / (1 - p) = 32 * G / (1 - p) * (coverL p n + 1) by
      ring]
    linarith only [hE10']
  have hE9 := s044c_scale hG0 hF9
  have hE12 : 32 * (G : ℝ) ≤ ε * Real.sqrt n := by
    rw [div_le_iff₀ hε] at hF12; linarith only [hF12]
  have hsqle : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hn1R]
  have hE7 : 16 * (G : ℝ) ^ 2 * (Real.sqrt n + coverL p n + 6) ≤ n := by
    have h1 : coverL p n + 1 ≤ Real.sqrt n := by
      have h2 : (1 : ℝ) ≤ 64 * G / (1 - p) := by
        rw [le_div_iff₀ hq0]; nlinarith only [hGr, hq0, hq1]
      have h3 : 0 ≤ coverL p n + 1 := by linarith only [hL0]
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      linarith only [h4, hE11']
    have h5 : (0 : ℝ) ≤ G ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h1 h5
    have h7 : (0 : ℝ) ≤ G ^ 2 * Real.sqrt n := by positivity
    linarith only [h6, hF7, h5, h7]
  have hnq : (n : ℝ) * (1 - p) ^ (n / (4 * G)) ≤ ε / (16 * G) := by
    have e : 4 * G - 1 + 1 = 4 * G := by have : 1 ≤ G := Fintype.card_pos; omega
    rw [e] at hF13; exact hF13
  -- `k`
  have hk := rhoN_spec (γ := gS (s044c_Fm r t)) (n := n) hp0 hp1
    (by unfold gS; positivity) (by
      unfold gS
      have h1 : 32 * (G : ℝ) * coverL p n / (1 - p) < 64 * G * (coverL p n + 1) / (1 - p) := by
        rw [div_lt_div_iff_of_pos_right hq0]; nlinarith only [hG0, hL0]
      linarith only [h1, hE11, hsqle])
  have hgS : gS (s044c_Fm r t) = 32 * G := rfl
  rw [hgS] at hk
  -- `m`, `cl`, `ch`, `MU`
  have hm : ((mS p n : ℕ) : ℝ) = 2 * ⌈coverL p n⌉₊ := by unfold mS; push_cast; ring
  have hm_lo : 2 * coverL p n ≤ mS p n := by rw [hm]; linarith only [Nat.le_ceil (coverL p n)]
  have hm_hi : ((mS p n : ℕ) : ℝ) ≤ 2 * coverL p n + 2 := by
    rw [hm]; linarith only [Nat.ceil_lt_add_one hL0.le]
  have hqLpos : 0 < 2 / 5 * (1 - p) * coverL p n := by positivity
  have hcl_lo : 2 / 5 * (1 - p) * coverL p n ≤ s044c_cl p n := Nat.le_ceil _
  have hcl_hi : (s044c_cl p n : ℝ) < 2 / 5 * (1 - p) * coverL p n + 1 :=
    Nat.ceil_lt_add_one hqLpos.le
  have hch_hi : (s044c_ch p n : ℝ) ≤ 19 / 20 * coverL p n := Nat.floor_le (by positivity)
  have hch_lo : 19 / 20 * coverL p n - 1 < s044c_ch p n := Nat.sub_one_lt_floor _
  have hMUc : (s044c_MU p n : ℝ) = (⌈Real.sqrt n⌉₊ : ℝ) +
      (⌈2 * ((n : ℝ) * (1 - p) ^ s044c_cl p n)⌉₊ : ℝ) := by unfold s044c_MU; push_cast; ring
  have hc1 := Nat.le_ceil (Real.sqrt n)
  have hc2 := Nat.le_ceil (2 * ((n : ℝ) * (1 - p) ^ s044c_cl p n))
  have hc3 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
  have hc4 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) * (1 - p) ^
    s044c_cl p n))
  have hsq0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hc5 : (0 : ℝ) ≤ 2 * ((n : ℝ) * (1 - p) ^ s044c_cl p n) := by positivity
  have hMU1 : Real.sqrt n ≤ s044c_MU p n := by rw [hMUc]; linarith only [hc1, hc2, hc5]
  have hMU2 : 2 * ((n : ℝ) * (1 - p) ^ s044c_cl p n) ≤ s044c_MU p n := by
    rw [hMUc]; linarith only [hc1, hc2, hsq0]
  have hMU3 : (s044c_MU p n : ℝ) ≤ Real.sqrt n + 2 + 2 * ((n : ℝ) * (1 - p) ^ s044c_cl p n) := by
    rw [hMUc]; linarith only [hc3, hc4]
  exact s044c_final_fixed hp0 hp1 hx0 hx0r hx0t hcm hcs hccl F1 F2 F3 F4 F5 htr G2 G4 G5
    hδ1 hδ2 hδ3 hA hL1 hL2 hL3 hks1 hksL.le hks_lo hks_hi hkr1 hkrL.le hkr_lo hkr_hi hXM
    (Nat.floor_le (Real.rpow_nonneg hn0.le _)) htot hB hE3 hF8 hE4 hE5 hE7 hE9 hE10 hE11 hE12
    hnq hk.1 hk.2 hm_lo hm_hi hcl_lo hcl_hi hch_hi hch_lo hMU1 hMU2 hMU3 hSgW hSgd hSgk

end Modal.S044C
