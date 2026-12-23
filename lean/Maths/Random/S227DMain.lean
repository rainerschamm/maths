import Maths.Random.S227DType

/-!
# S227D: the second-moment argument for `DA`; parts (a) and (b) for abstract data with `J`

Theorem 227's `S227Main` with `DA` for `D`: the count `Ycnt8`, its second moment `ex_Y2_le8`
(Theorem 223's ratio `Rr`, unchanged), Lemma 2 transferred by the flip (`pr_bad8`), and the type
computation `tp3_r8`. `s227da`: along `n_k = ⌈θ k 2^k⌉`; `s227db`: along all `n` on a window of
ratio `> 2`; for the type `(col r, Dat8.Tcomp)`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227D

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S227 Finset Real Filter Topology
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Dat8 ι} {n : ℕ}

variable (f) in
/-- The number of configurations with `D_Z` and `Good7`. -/
noncomputable def Ygood8 (k : ℕ) (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if (DA Z.1 Z.2 f x ∧ Good7 f.e Z.1 Z.2 x) then (1 : ℝ) else 0

/-- **The second-moment argument at one size.** -/
theorem pr_not_realises_le8 (hwf : f.WF8) {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => DA Z.1 Z.2 f x ∧ ¬ Good7 f.e Z.1 Z.2 x) ≤
      PD f.e.d n k * ε) :
    pr (1 / 2) (fun x : St n => ¬ RealisesX (f.e.d.col f.e.d.r, f.Tcomp) x) ≤
      Rr f.e.d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set F : St n → ℝ := Ycnt8 f k
  set G : St n → ℝ := Ygood8 f k
  have hPD : 0 < PD f.e.d n k := by unfold PD; have := pok_pos (d := f.e.d) hk; positivity
  have hC : 0 < ((Cf ι n k).card : ℝ) := by
    refine lt_of_lt_of_le ?_ (card_Cf_ge k)
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hEf : ex (1 / 2) F = (Cf ι n k).card * PD f.e.d n k := ex_Y8 k
  have hf : 0 < ex (1 / 2) F := by rw [hEf]; positivity
  have hg0 : ∀ x, 0 ≤ G x := fun x => by
    simp only [G]; unfold Ygood8; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, G x ≤ F x := fun x => by
    simp only [G, F]; unfold Ygood8 Ycnt8
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : DA Z.1 Z.2 f x <;> by_cases h2 : Good7 f.e Z.1 Z.2 x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) F ≤ ex (1 / 2) G := by
    have hEg : ex (1 / 2) G = ∑ Z ∈ Cf ι n k,
        pr (1 / 2) (fun x => DA Z.1 Z.2 f x ∧ Good7 f.e Z.1 Z.2 x) := by
      simp only [G]
      unfold Ygood8
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD f.e.d n k ≤
        pr (1 / 2) (fun x => DA Z.1 Z.2 f x ∧ Good7 f.e Z.1 Z.2 x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => Good7 f.e Z.1 Z.2 x) (DA Z.1 Z.2 f)
      rw [pr_DA (mem_Cf.1 hZ)] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => DA Z.1 Z.2 f x ∧ Good7 f.e Z.1 Z.2 x)
        (B := fun x => Good7 f.e Z.1 Z.2 x ∧ DA Z.1 Z.2 f x) (fun x => and_comm)]
      rw [pr_congr (A := fun x => DA Z.1 Z.2 f x ∧ ¬ Good7 f.e Z.1 Z.2 x)
        (B := fun x => ¬ Good7 f.e Z.1 Z.2 x ∧ DA Z.1 Z.2 f x) (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD f.e.d n k) =
          ∑ _Z ∈ Cf ι n k, (1 - ε) * PD f.e.d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, ¬ RealisesX (f.e.d.col f.e.d.r, f.Tcomp) x → G x = 0 := by
    intro x hx
    simp only [G]; unfold Ygood8
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    rintro ⟨hD, hG⟩
    exact hx ⟨Val7 f.e Z.1 Z.2 x, Z.2 f.e.d.r, tp3_r8 (mem_Cf.1 hZ) hwf.J_cin (fun j hc => by
      rcases h : f.J j
      · rfl
      · rw [hwf.J_col j h] at hc; exact absurd hc (by simp)) hwf.wf7 hD hG⟩
  have h := Modal.S222.s222_second F G hg0 hgf hε hf hE _ hBad
  have h2 := ex_Y2_le8 (f := f) (n := n) k hk hn
  have hpos : 0 < ((1 - ε) * ex (1 / 2) F) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  refine h.trans ?_
  have : ex (1 / 2) (fun x => F x ^ 2) / ((1 - ε) * ex (1 / 2) F) ^ 2 ≤
      Rr f.e.d n k / (1 - ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by have : 0 < 1 - ε := by linarith
                                 positivity)]
    calc ex (1 / 2) (fun x => F x ^ 2) * (1 - ε) ^ 2
        ≤ Rr f.e.d n k * ex (1 / 2) F ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ = Rr f.e.d n k * ((1 - ε) * ex (1 / 2) F) ^ 2 := by ring
  linarith

/-- **The criterion in a window.** -/
theorem s227d_window (hwf : f.WF8) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁)
    (hf1 : 0 < fH3 f.e.d θ₁) (hf2 : 0 < fH3 f.e.d θ₂) (hW : 1 < θ₁ * wsh f.e) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      θ₁ * k * 2 ^ k ≤ n → (n : ℝ) ≤ θ₂ * k * 2 ^ k →
        pr (1 / 2) (fun x : St n => ¬ RealisesX (f.e.d.col f.e.d.r, f.Tcomp) x) ≤ g k := by
  set s := Fintype.card ι
  set δ := min (fH3 f.e.d θ₁) (fH3 f.e.d θ₂) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hf1 hf2)
  have hf : ∀ θ, θ₁ ≤ θ → θ ≤ θ₂ → 2 * δ ≤ fH3 f.e.d θ := fun θ h1 h2 => by
    rw [hδdef]; have := f_lower (d := f.e.d) h0 h1 h2; linarith
  have hR := Rmaj_tendsto s f.e.d.N2 (θ₁ := θ₁) (θ₂ := θ₂) hδ
  have eR := condR_eventually s (θ₂ := θ₂) h0 hδ
  have eE := condE_eventually s h0
  have e1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ s ≤ k := (eventually_ge_atTop (max 1 s)).mono
    fun k hk => ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  have ht := tendsto_t
  set γ := θ₁ * wsh f.e - 1
  have hγ0 : 0 < γ := by simp only [γ]; linarith
  set q := ⌈4 / γ⌉₊ + 1
  have hq : 1 ≤ q := by omega
  have hqγ : 4 ≤ (q : ℝ) * γ := by
    have h1 : 4 / γ ≤ (⌈4 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (4 / γ) * γ = 4 := by field_simp
    have : (q : ℝ) = ⌈4 / γ⌉₊ + 1 := by simp only [q]; push_cast; ring
    rw [this]; nlinarith
  set gE := g7 s θ₁ θ₂ γ q
  have hgE := g7_tendsto s θ₁ θ₂ γ hq
  have key : Tendsto (fun k => Rmaj s f.e.d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 - 1) atTop (𝓝 0) := by
    have := (hR.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hgE |>.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  refine ⟨fun k => Rmaj s f.e.d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 - 1, key, ?_⟩
  have e2 : ∀ᶠ k : ℕ in atTop, (2 + θ₁) * (1 / 2 : ℝ) ^ k ≤ γ / 4 := by
    have := ht.const_mul (2 + θ₁)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 2 := hgE.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eR, eE, e1, e2, e3] with k hkR hkE hk1 hk2 hk3
  intro n hlo hhi
  have hw := win_of h0 hk1.1 hk1.2 hkE hlo hhi
  obtain ⟨hmμ, hεle⟩ := eps7_le (e := f.e) hw hkE hq hγ0 hqγ hk2
  have hε1 : eps7 f.e n k (k + k / q) < 1 := by linarith
  have h := pr_not_realises_le8 (f := f) hwf hk1.1 hw.big hε1
    (fun Z hZ => pr_bad8 (mem_Cf.1 hZ) hwf.J_cin hk1.1 _ hmμ)
  refine h.trans ?_
  have hRr := Rr_le (d := f.e.d) hw hf hkR
  have hRr0 : 0 ≤ Rr f.e.d n k := by
    unfold Rr
    have := pok_pos (d := f.e.d) hk1.1
    exact div_nonneg (Finset.sum_nonneg fun i _ => Tm_nonneg n k i hk1.1) (by positivity)
  have hd : (1 - gE k) ^ 2 ≤ (1 - eps7 f.e n k (k + k / q)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hd0 : 0 < (1 - gE k) ^ 2 := by
    have : 0 < 1 - gE k := by linarith
    positivity
  have : Rr f.e.d n k / (1 - eps7 f.e n k (k + k / q)) ^ 2 ≤
      Rmaj s f.e.d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 :=
    (div_le_div_of_nonneg_left hRr0 hd0 hd).trans (div_le_div_of_nonneg_right hRr hd0.le)
  linarith

/-- **(a)**: along `n_k = ⌈θ k 2^k⌉`, `P(𝒢_{n_k} realises τ) → 1`. -/
theorem s227da (hwf : f.WF8) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 f.e.d θ) (hW : 1 < θ * wsh f.e) :
    Tendsto (fun k : ℕ => pr (1 / 2) (fun x : St ⌈θ * k * 2 ^ k⌉₊ =>
      ¬ RealisesX (f.e.d.col f.e.d.r, f.Tcomp) x)) atTop (𝓝 0) := by
  -- a window `[θ, θ₂]`
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 (fH3_continuousAt (d := f.e.d) hθ) _ hf
  set θ₂ := θ + η / 2
  have hf2 : 0 < fH3 f.e.d θ₂ := by
    have := hball (x := θ₂) (by rw [Real.dist_eq]; simp only [θ₂]
                                rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq] at this
    have := neg_abs_le (fH3 f.e.d θ₂ - fH3 f.e.d θ)
    linarith
  obtain ⟨g, hg, hev⟩ := s227d_window hwf hθ hf hf2 hW
  refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hg
  have hk : Tendsto (fun k : ℕ => (k : ℝ) * 2 ^ k) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have e' := hk.eventually_ge_atTop (1 / (θ₂ - θ))
  filter_upwards [hev, e'] with k hk' hk1
  have hk0 : (0 : ℝ) ≤ k * 2 ^ k := by positivity
  refine hk' _ (Nat.le_ceil _) ?_
  have hc : (⌈θ * k * 2 ^ k⌉₊ : ℝ) < θ * k * 2 ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hη2 : 0 < θ₂ - θ := by simp only [θ₂]; linarith
  have : 1 ≤ (θ₂ - θ) * (k * 2 ^ k) := by
    rw [div_le_iff₀ hη2] at hk1; linarith
  nlinarith

/-- **(b)**: on a window with `θ₂ > 2θ₁`, `P(𝒢_n realises τ) → 1` along all `n`. -/
theorem s227db (hwf : f.WF8) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hf1 : 0 < fH3 f.e.d θ₁) (hf2 : 0 < fH3 f.e.d θ₂) (hW : 1 < θ₁ * wsh f.e) :
    Tendsto (fun n : ℕ => pr (1 / 2) (fun x : St n =>
      ¬ RealisesX (f.e.d.col f.e.d.r, f.Tcomp) x)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hev⟩ := s227d_window hwf h0 hf1 hf2 hW
  exact all_of_window (fun n => pr_nonneg (by norm_num) (by norm_num) _) h0 h12 hg hev

end Modal.S227D
