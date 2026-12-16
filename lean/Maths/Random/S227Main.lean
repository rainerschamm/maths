import Maths.Random.S227Lim
import Maths.Random.S223AB

/-!
# S227: the second-moment argument assembled; parts (a) and (b) for abstract data

* `pr_not_realises_le7`: Theorem 223's second-moment argument (`pr_not_realises_le`) with the good
  event `Good7` and the type computation `tp3_r7` (the second moment `ex_Y2_le` is Theorem 223's,
  unchanged: the configuration and `D_Z` are the same);
* `s227_window`: `P(𝒢_n does not realise (col r, Tcomp)) ≤ g k → 0` for all `n` with
  `θ₁ k 2^k ≤ n ≤ θ₂ k 2^k`, under (K2) at both endpoints and `θ₁ wsh > 1` (the book's
  `θ > 2^e`);
* `s227a`: along `n_k = ⌈θ k 2^k⌉`; `s227b`: along all `n` if the window has ratio `> 2`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset Real Filter Topology
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}

variable (e) in
/-- The number of configurations with `D_Z` and `Good7`. -/
noncomputable def Ygood7 (k : ℕ) (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if (D e.d Z.1 Z.2 x ∧ Good7 e Z.1 Z.2 x) then (1 : ℝ) else 0

/-- **The second-moment argument at one size.** -/
theorem pr_not_realises_le7 (hwf : e.WF7) {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D e.d Z.1 Z.2 x ∧ ¬ Good7 e Z.1 Z.2 x) ≤
      PD e.d n k * ε) :
    pr (1 / 2) (fun x : St n => ¬ RealisesX (e.d.col e.d.r, e.Tcomp) x) ≤
      Rr e.d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set f : St n → ℝ := Ycnt e.d k
  set g : St n → ℝ := Ygood7 e k
  have hPD : 0 < PD e.d n k := by unfold PD; have := pok_pos (d := e.d) hk; positivity
  have hC : 0 < ((Cf ι n k).card : ℝ) := by
    refine lt_of_lt_of_le ?_ (card_Cf_ge k)
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hEf : ex (1 / 2) f = (Cf ι n k).card * PD e.d n k := ex_Y k
  have hf : 0 < ex (1 / 2) f := by rw [hEf]; positivity
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; unfold Ygood7; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, g x ≤ f x := fun x => by
    simp only [g, f]; unfold Ygood7 Ycnt
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : D e.d Z.1 Z.2 x <;> by_cases h2 : Good7 e Z.1 Z.2 x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) f ≤ ex (1 / 2) g := by
    have hEg : ex (1 / 2) g = ∑ Z ∈ Cf ι n k,
        pr (1 / 2) (fun x => D e.d Z.1 Z.2 x ∧ Good7 e Z.1 Z.2 x) := by
      simp only [g]
      unfold Ygood7
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD e.d n k ≤
        pr (1 / 2) (fun x => D e.d Z.1 Z.2 x ∧ Good7 e Z.1 Z.2 x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => Good7 e Z.1 Z.2 x) (D e.d Z.1 Z.2)
      rw [pr_D (mem_Cf.1 hZ)] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => D e.d Z.1 Z.2 x ∧ Good7 e Z.1 Z.2 x)
        (B := fun x => Good7 e Z.1 Z.2 x ∧ D e.d Z.1 Z.2 x) (fun x => and_comm)]
      rw [pr_congr (A := fun x => D e.d Z.1 Z.2 x ∧ ¬ Good7 e Z.1 Z.2 x)
        (B := fun x => ¬ Good7 e Z.1 Z.2 x ∧ D e.d Z.1 Z.2 x) (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD e.d n k) =
          ∑ _Z ∈ Cf ι n k, (1 - ε) * PD e.d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, ¬ RealisesX (e.d.col e.d.r, e.Tcomp) x → g x = 0 := by
    intro x hx
    simp only [g]; unfold Ygood7
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    rintro ⟨hD, hG⟩
    exact hx ⟨Val7 e Z.1 Z.2 x, Z.2 e.d.r, tp3_r7 (mem_Cf.1 hZ) hwf hD hG⟩
  have h := Modal.S222.s222_second f g hg0 hgf hε hf hE _ hBad
  have h2 := ex_Y2_le (d := e.d) (n := n) k hk hn
  have hpos : 0 < ((1 - ε) * ex (1 / 2) f) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  refine h.trans ?_
  have : ex (1 / 2) (fun x => f x ^ 2) / ((1 - ε) * ex (1 / 2) f) ^ 2 ≤
      Rr e.d n k / (1 - ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by have : 0 < 1 - ε := by linarith
                                 positivity)]
    calc ex (1 / 2) (fun x => f x ^ 2) * (1 - ε) ^ 2
        ≤ Rr e.d n k * ex (1 / 2) f ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ = Rr e.d n k * ((1 - ε) * ex (1 / 2) f) ^ 2 := by ring
  linarith

/-- **The criterion in a window.** -/
theorem s227_window (hwf : e.WF7) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁)
    (hf1 : 0 < fH3 e.d θ₁) (hf2 : 0 < fH3 e.d θ₂) (hW : 1 < θ₁ * wsh e) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      θ₁ * k * 2 ^ k ≤ n → (n : ℝ) ≤ θ₂ * k * 2 ^ k →
        pr (1 / 2) (fun x : St n => ¬ RealisesX (e.d.col e.d.r, e.Tcomp) x) ≤ g k := by
  set s := Fintype.card ι
  set δ := min (fH3 e.d θ₁) (fH3 e.d θ₂) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hf1 hf2)
  have hf : ∀ θ, θ₁ ≤ θ → θ ≤ θ₂ → 2 * δ ≤ fH3 e.d θ := fun θ h1 h2 => by
    rw [hδdef]; have := f_lower (d := e.d) h0 h1 h2; linarith
  have hR := Rmaj_tendsto s e.d.N2 (θ₁ := θ₁) (θ₂ := θ₂) hδ
  have eR := condR_eventually s (θ₂ := θ₂) h0 hδ
  have eE := condE_eventually s h0
  have e1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ s ≤ k := (eventually_ge_atTop (max 1 s)).mono
    fun k hk => ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  have ht := tendsto_t
  set γ := θ₁ * wsh e - 1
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
  have key : Tendsto (fun k => Rmaj s e.d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 - 1) atTop (𝓝 0) := by
    have := (hR.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hgE |>.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  refine ⟨fun k => Rmaj s e.d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 - 1, key, ?_⟩
  have e2 : ∀ᶠ k : ℕ in atTop, (2 + θ₁) * (1 / 2 : ℝ) ^ k ≤ γ / 4 := by
    have := ht.const_mul (2 + θ₁)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 2 := hgE.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eR, eE, e1, e2, e3] with k hkR hkE hk1 hk2 hk3
  intro n hlo hhi
  have hw := win_of h0 hk1.1 hk1.2 hkE hlo hhi
  obtain ⟨hmμ, hεle⟩ := eps7_le (e := e) hw hkE hq hγ0 hqγ hk2
  have hε1 : eps7 e n k (k + k / q) < 1 := by linarith
  have h := pr_not_realises_le7 (e := e) hwf hk1.1 hw.big hε1
    (fun Z hZ => pr_bad7 (mem_Cf.1 hZ) hk1.1 _ hmμ)
  refine h.trans ?_
  have hRr := Rr_le (d := e.d) hw hf hkR
  have hRr0 : 0 ≤ Rr e.d n k := by
    unfold Rr
    have := pok_pos (d := e.d) hk1.1
    exact div_nonneg (Finset.sum_nonneg fun i _ => Tm_nonneg n k i hk1.1) (by positivity)
  have hd : (1 - gE k) ^ 2 ≤ (1 - eps7 e n k (k + k / q)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hd0 : 0 < (1 - gE k) ^ 2 := by
    have : 0 < 1 - gE k := by linarith
    positivity
  have : Rr e.d n k / (1 - eps7 e n k (k + k / q)) ^ 2 ≤
      Rmaj s e.d.N2 θ₁ θ₂ δ k / (1 - gE k) ^ 2 :=
    (div_le_div_of_nonneg_left hRr0 hd0 hd).trans (div_le_div_of_nonneg_right hRr hd0.le)
  linarith

/-- **(a)**: along `n_k = ⌈θ k 2^k⌉`, `P(𝒢_{n_k} realises τ) → 1`. -/
theorem s227a (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 e.d θ) (hW : 1 < θ * wsh e) :
    Tendsto (fun k : ℕ => pr (1 / 2) (fun x : St ⌈θ * k * 2 ^ k⌉₊ =>
      ¬ RealisesX (e.d.col e.d.r, e.Tcomp) x)) atTop (𝓝 0) := by
  -- a window `[θ, θ₂]`
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 (fH3_continuousAt (d := e.d) hθ) _ hf
  set θ₂ := θ + η / 2
  have hf2 : 0 < fH3 e.d θ₂ := by
    have := hball (x := θ₂) (by rw [Real.dist_eq]; simp only [θ₂]
                                rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq] at this
    have := neg_abs_le (fH3 e.d θ₂ - fH3 e.d θ)
    linarith
  obtain ⟨g, hg, hev⟩ := s227_window hwf hθ hf hf2 hW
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

/-- From a window of ratio `> 2` to all sizes. -/
lemma all_of_window {P : ℕ → ℝ} (hP : ∀ n, 0 ≤ P n) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁)
    (h12 : 2 * θ₁ < θ₂) {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hev : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, θ₁ * k * 2 ^ k ≤ n → (n : ℝ) ≤ θ₂ * k * 2 ^ k →
      P n ≤ g k) : Tendsto P atTop (𝓝 0) := by
  classical
  let kn : ℕ → ℕ := fun n => Nat.findGreatest (fun k => θ₁ * k * 2 ^ k ≤ n) n
  have kn_spec : ∀ n, θ₁ * kn n * 2 ^ kn n ≤ n := fun n =>
    Nat.findGreatest_spec (P := fun k => θ₁ * k * 2 ^ k ≤ (n : ℝ)) (Nat.zero_le n) (by simp)
  have kn_ge : ∀ {K n : ℕ}, K ≤ n → θ₁ * K * 2 ^ K ≤ n → K ≤ kn n := fun h1 h2 =>
    Nat.le_findGreatest h1 h2
  have kn_tendsto : Tendsto kn atTop atTop := by
    refine tendsto_atTop_atTop.2 fun K => ⟨K + ⌈θ₁ * K * 2 ^ K⌉₊, fun n hn => kn_ge (by omega)
      ?_⟩
    have : (⌈θ₁ * K * 2 ^ K⌉₊ : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_add_left _ _) hn
    exact (Nat.le_ceil _).trans this
  have hup : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ θ₂ * kn n * 2 ^ kn n := by
    have e1 : ∀ᶠ k : ℕ in atTop, 2 * θ₁ * (k + 1) ≤ θ₂ * k := by
      have := tendsto_natCast_atTop_atTop (R := ℝ)
      filter_upwards [this.eventually_ge_atTop (2 * θ₁ / (θ₂ - 2 * θ₁))] with k hk
      rw [div_le_iff₀ (by linarith)] at hk; linarith
    have e2 : ∀ᶠ n : ℕ in atTop, 1 < θ₁ * 2 ^ n := by
      have : Tendsto (fun n : ℕ => θ₁ * (2 : ℝ) ^ n) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop h0
      exact this.eventually_gt_atTop 1
    filter_upwards [kn_tendsto.eventually e1, e2, eventually_ge_atTop 1] with n hn hn2 hn1
    have hlt : (n : ℝ) < θ₁ * (kn n + 1) * 2 ^ (kn n + 1) := by
      by_contra hc
      push_neg at hc
      by_cases hkn : kn n + 1 ≤ n
      · have := kn_ge hkn (by push_cast; exact hc)
        omega
      · have hk : kn n = n := le_antisymm (Nat.findGreatest_le n) (by omega)
        have := kn_spec n
        rw [hk] at this
        have : (n : ℝ) * 1 < n * (θ₁ * 2 ^ n) := by
          have : (0 : ℝ) < n := by exact_mod_cast hn1
          exact mul_lt_mul_of_pos_left hn2 this
        nlinarith
    refine le_of_lt ?_
    calc (n : ℝ) < θ₁ * (kn n + 1) * 2 ^ (kn n + 1) := hlt
      _ = 2 * θ₁ * (kn n + 1) * 2 ^ kn n := by rw [pow_succ]; ring
      _ ≤ θ₂ * kn n * 2 ^ kn n := by
          have : (0 : ℝ) ≤ 2 ^ kn n := by positivity
          exact mul_le_mul_of_nonneg_right hn this
  refine squeeze_zero' (Eventually.of_forall hP) ?_ (hg.comp kn_tendsto)
  filter_upwards [kn_tendsto.eventually hev, hup] with n hk hu
  exact hk n (kn_spec n) hu

/-- **(b)**: on a window with `θ₂ > 2θ₁`, `P(𝒢_n realises τ) → 1` along all `n`. -/
theorem s227b (hwf : e.WF7) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hf1 : 0 < fH3 e.d θ₁) (hf2 : 0 < fH3 e.d θ₂) (hW : 1 < θ₁ * wsh e) :
    Tendsto (fun n : ℕ => pr (1 / 2) (fun x : St n =>
      ¬ RealisesX (e.d.col e.d.r, e.Tcomp) x)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hev⟩ := s227_window hwf h0 hf1 hf2 hW
  exact all_of_window (fun n => pr_nonneg (by norm_num) (by norm_num) _) h0 h12 hg hev

end Modal.S227
