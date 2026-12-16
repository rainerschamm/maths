import Maths.Random.S223Main

/-!
# S223: the criterion in a window of sizes

`s223_window`: let `d` satisfy the structural conditions `WF`, `0 < θ₁ ≤ θ₂`, (H3) at both
endpoints (`fH3 θ₁ > 0`, `fH3 θ₂ > 0`; by concavity then on `[θ₁, θ₂]`), and (H2) on the
interval: either `small = false` and `θ₁ m_e > 1`, or `small = true` and `θ₂ m_e < 1`. Then there
is `g → 0` with `P(𝒢_n does not realise (col r, Tcomp small)) ≤ g k` for all `n` with
`θ₁ k 2^k ≤ n ≤ θ₂ k 2^k`, once `k` is large.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

lemma me_pos (hwf : d.WF) : 0 < d.me := by
  rw [me_eq]
  exact lt_of_lt_of_le (by positivity) (shareP_ge _ hwf.me_pos)

/-- The window gives `Win` for large `k`. -/
lemma win_of {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) {n k : ℕ} (hk1 : 1 ≤ k) (hks : Fintype.card ι ≤ k)
    (hE : CondE (Fintype.card ι) θ₁ k) (hlo : θ₁ * k * 2 ^ k ≤ n) (hhi : (n : ℝ) ≤ θ₂ * k * 2 ^ k) :
    Win (ι := ι) θ₁ θ₂ n k := by
  have ht2 := t_mul_two_pow k
  have ht0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  refine ⟨h0, hk1, hks, ?_, ?_, ?_⟩
  · have h1 := hE.big
    have h2 : 4 * (2 * (k : ℝ) + Fintype.card ι) ≤ n := by
      have : θ₁ * k ≤ n * (1 / 2) ^ k := by
        have := mul_le_mul_of_nonneg_right hlo ht0.le
        rwa [mul_assoc (θ₁ * k), mul_comm ((2 : ℝ) ^ k), ht2, mul_one] at this
      exact le_of_mul_le_mul_right (h1.trans this) ht0
    have : (2 * (k + Fintype.card ι) : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right hlo ht0.le
    rwa [mul_assoc (θ₁ * k), mul_comm ((2 : ℝ) ^ k), ht2, mul_one] at this
  · have := mul_le_mul_of_nonneg_right hhi ht0.le
    rwa [mul_assoc (θ₂ * k), mul_comm ((2 : ℝ) ^ k), ht2, mul_one] at this

/-- **The criterion in a window.** -/
theorem s223_window (hwf : d.WF) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hf1 : 0 < fH3 d θ₁) (hf2 : 0 < fH3 d θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < d.me * θ₁) ∨ (small = true ∧ θ₂ * d.me < 1)) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      θ₁ * k * 2 ^ k ≤ n → (n : ℝ) ≤ θ₂ * k * 2 ^ k →
        pr (1 / 2) (fun x : St n => ¬ RealisesX (d.col d.r, d.Tcomp small) x) ≤ g k := by
  set s := Fintype.card ι
  set δ := min (fH3 d θ₁) (fH3 d θ₂) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hf1 hf2)
  have hf : ∀ θ, θ₁ ≤ θ → θ ≤ θ₂ → 2 * δ ≤ fH3 d θ := fun θ h1 h2 => by
    rw [hδdef]; have := f_lower (d := d) h0 h1 h2; linarith
  have hme := me_pos hwf
  have hR := Rmaj_tendsto s d.N2 (θ₁ := θ₁) (θ₂ := θ₂) hδ
  -- the common eventual conditions
  have eR := condR_eventually s (θ₂ := θ₂) h0 hδ
  have eE := condE_eventually s h0
  have e1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ s ≤ k := (eventually_ge_atTop (max 1 s)).mono
    fun k hk => ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  have ht := tendsto_t
  -- the final function
  have key : ∀ gE : ℕ → ℝ, Tendsto gE atTop (𝓝 0) →
      Tendsto (fun k => Rmaj s d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 - 1) atTop (𝓝 0) := by
    intro gE hgE
    have := (hR.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hgE |>.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  rcases hreg with ⟨hs, hγ⟩ | ⟨hs, hγ⟩
  · -- the regime `θ₁ m_e > 1`
    subst hs
    set γ := d.me * θ₁ - 1
    have hγ0 : 0 < γ := by simp only [γ]; linarith
    set q := ⌈4 / γ⌉₊ + 1
    have hq : 1 ≤ q := by omega
    have hqγ : 4 ≤ (q : ℝ) * γ := by
      have h1 : 4 / γ ≤ (⌈4 / γ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (4 / γ) * γ = 4 := by field_simp
      have : (q : ℝ) = ⌈4 / γ⌉₊ + 1 := by simp only [q]; push_cast; ring
      rw [this]; nlinarith
    set gE := gL s θ₁ θ₂ d.me γ q
    have hgE := gL_tendsto s θ₁ θ₂ d.me γ hq
    refine ⟨fun k => Rmaj s d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 - 1, key gE hgE, ?_⟩
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * d.me ≤ γ / 4 := by
      have := (ht.const_mul 2).mul_const d.me
      rw [mul_zero, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 2 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3] with k hkR hkE hk1 hk2 hk3
    intro n hlo hhi
    have hw := win_of h0 hk1.1 hk1.2 hkE hlo hhi
    obtain ⟨hmμ, hεle⟩ := epsL_le (d := d) hw hkE hq hγ0 hqγ hk2
    have hε1 : epsL d n k (k + k / q) < 1 := by linarith
    have h := pr_not_realises_le (d := d) hwf hk1.1 hw.big false hε1
      (fun Z hZ => pr_bad_L (mem_Cf.1 hZ) hk1.1 hwf _ hmμ)
    refine h.trans ?_
    have hRr := Rr_le (d := d) hw hf hkR
    have hRr0 : 0 ≤ Rr d n k := by
      unfold Rr
      have := pok_pos (d := d) hk1.1
      exact div_nonneg (Finset.sum_nonneg fun i _ => Tm_nonneg n k i hk1.1) (by positivity)
    have hd : (1 - gE k) ^ 2 ≤ (1 - epsL d n k (k + k / q)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd0 : 0 < (1 - gE k) ^ 2 := by
      have : 0 < 1 - gE k := by linarith
      positivity
    have : Rr d n k / (1 - epsL d n k (k + k / q)) ^ 2 ≤
        Rmaj s d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 :=
      (div_le_div_of_nonneg_left hRr0 hd0 hd).trans (div_le_div_of_nonneg_right hRr hd0.le)
    linarith
  · -- the regime `θ₂ m_e < 1`
    subst hs
    set γ := 1 - θ₂ * d.me
    have hγ0 : 0 < γ := by simp only [γ]; linarith
    set gE := gS s θ₁ θ₂ d.me γ
    have hgE := gS_tendsto s θ₁ θ₂ d.me γ
    refine ⟨fun k => Rmaj s d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 - 1, key gE hgE, ?_⟩
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * θ₂ * d.me ≤ γ / 2 := by
      have := ((ht.const_mul 2).mul_const θ₂).mul_const d.me
      rw [mul_zero, zero_mul, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 2 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3] with k hkR hkE hk1 hk2 hk3
    intro n hlo hhi
    have hw := win_of h0 hk1.1 hk1.2 hkE hlo hhi
    obtain ⟨hμ0, hμ1, hεle⟩ := epsS_le (d := d) hw hkE hme hγ0 hk2
    have hε1 : epsS d n k k < 1 := by linarith
    have h := pr_not_realises_le (d := d) hwf hk1.1 hw.big true hε1
      (fun Z hZ => pr_bad_S (mem_Cf.1 hZ) hk1.1 hwf k hμ0 hμ1)
    refine h.trans ?_
    have hRr := Rr_le (d := d) hw hf hkR
    have hRr0 : 0 ≤ Rr d n k := by
      unfold Rr
      have := pok_pos (d := d) hk1.1
      exact div_nonneg (Finset.sum_nonneg fun i _ => Tm_nonneg n k i hk1.1) (by positivity)
    have hd : (1 - gE k) ^ 2 ≤ (1 - epsS d n k k) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd0 : 0 < (1 - gE k) ^ 2 := by
      have : 0 < 1 - gE k := by linarith
      positivity
    have : Rr d n k / (1 - epsS d n k k) ^ 2 ≤ Rmaj s d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 :=
      (div_le_div_of_nonneg_left hRr0 hd0 hd).trans (div_le_div_of_nonneg_right hRr hd0.le)
    linarith

end Modal.S223
