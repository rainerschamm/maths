import Maths.Random.S226Ratio

/-!
# S226: the second-moment argument assembled; the criterion along all sizes

* `pr_not_realises_le6`: if every configuration fails `Good6 small` given `D6` with probability
  at most `ε < 1` (relative to `P(D6)`), then
  `P(𝒢_n does not realise (col r, Tcomp small)) ≤ Rr6/(1-ε)² - 1`;
* `s226_window`: for `0 < θ₁ ≤ θ₂` and the side of `1/m_e` (`small = false`: `θ₁ m_e > 1`;
  `small = true`: `θ₂ m_e < 1`), a function `g → 0` with `P(not realised) ≤ g k` for every `n`
  with `θ₁ k 2^k ≤ n ≤ θ₂ k 2^k`, `k` large. No condition like (H3);
* `s226_all`: if moreover `θ₂ > 2θ₁`, `P(𝒢_n realises τ) → 1` along all `n` (the book's (a)).
* `s226_side`: the two sides of (H1') give such windows: `[2/m_e, 5/m_e]` (`small = false`) and
  `[1/(10 m_e), 2/(5 m_e)]` (`small = true`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S209 Modal.S222 Modal.S223 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat6 ι} {n : ℕ}

variable (e) in
/-- The number of configurations with `D6` and `Good6`. -/
noncomputable def Ygood6 (small : Bool) (k : ℕ) (x : Modal.S223.St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k,
    if (D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x) then (1 : ℝ) else 0

/-- **The second-moment argument at one size.** -/
theorem pr_not_realises_le6 (hwf : e.WF6) {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) (small : Bool) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧ ¬ Good6 e Z.1 Z.2 small x) ≤
      PD6 e.d n k * ε) :
    pr (1 / 2) (fun x : Modal.S223.St n => ¬ RealisesX (e.d.col e.d.r, e.Tcomp small) x) ≤
      Rr6 e.d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set f : Modal.S223.St n → ℝ := Ycnt6 e k
  set g : Modal.S223.St n → ℝ := Ygood6 e small k
  have hcin := hwf.cin
  have hp := pok_pos (d := e.d) hk
  have hPD : 0 < PD6 e.d n k := by unfold PD6; positivity
  have hC : 0 < ((Cf ι n k).card : ℝ) := by
    refine lt_of_lt_of_le ?_ (card_Cf_ge k)
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hEf : ex (1 / 2) f = (Cf ι n k).card * PD6 e.d n k := ex_Y6 hcin k
  have hf : 0 < ex (1 / 2) f := by rw [hEf]; positivity
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; unfold Ygood6; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, g x ≤ f x := fun x => by
    simp only [g, f]; unfold Ygood6 Ycnt6
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : D6 e Z.1 Z.2 x <;> by_cases h2 : Good6 e Z.1 Z.2 small x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) f ≤ ex (1 / 2) g := by
    have hEg : ex (1 / 2) g = ∑ Z ∈ Cf ι n k,
        pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x) := by
      simp only [g]
      unfold Ygood6
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD6 e.d n k ≤
        pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => Good6 e Z.1 Z.2 small x) (D6 e Z.1 Z.2)
      rw [pr_D6 (mem_Cf.1 hZ) hcin] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x)
        (B := fun x => Good6 e Z.1 Z.2 small x ∧ D6 e Z.1 Z.2 x) (fun x => and_comm)]
      rw [pr_congr (A := fun x => D6 e Z.1 Z.2 x ∧ ¬ Good6 e Z.1 Z.2 small x)
        (B := fun x => ¬ Good6 e Z.1 Z.2 small x ∧ D6 e Z.1 Z.2 x) (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD6 e.d n k) =
          ∑ _Z ∈ Cf ι n k, (1 - ε) * PD6 e.d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, ¬ RealisesX (e.d.col e.d.r, e.Tcomp small) x → g x = 0 := by
    intro x hx
    simp only [g]; unfold Ygood6
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    rintro ⟨hD, hG⟩
    exact hx ⟨Val e.d Z.1 Z.2, Z.2 e.d.r, tp3_r6 (mem_Cf.1 hZ) hwf hD hG⟩
  have h := s222_second f g hg0 hgf hε hf hE _ hBad
  have h2 := ex_Y2_le6 (e := e) (n := n) hcin k hk hn
  have hpos : 0 < ((1 - ε) * ex (1 / 2) f) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  refine h.trans ?_
  have : ex (1 / 2) (fun x => f x ^ 2) / ((1 - ε) * ex (1 / 2) f) ^ 2 ≤
      Rr6 e.d n k / (1 - ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by have : 0 < 1 - ε := by linarith
                                 positivity)]
    calc ex (1 / 2) (fun x => f x ^ 2) * (1 - ε) ^ 2
        ≤ Rr6 e.d n k * ex (1 / 2) f ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ = Rr6 e.d n k * ((1 - ε) * ex (1 / 2) f) ^ 2 := by ring
  linarith

/-- **The criterion in a window** (no condition like (H3)). -/
theorem s226_window (hwf : e.WF6) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) {small : Bool}
    (hreg : (small = false ∧ 1 < e.d.me * θ₁) ∨ (small = true ∧ θ₂ * e.d.me < 1)) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      θ₁ * k * 2 ^ k ≤ n → (n : ℝ) ≤ θ₂ * k * 2 ^ k →
        pr (1 / 2) (fun x : Modal.S223.St n =>
          ¬ RealisesX (e.d.col e.d.r, e.Tcomp small) x) ≤ g k := by
  set s := Fintype.card ι
  have hme := me_pos hwf.wf
  have hR := Rmaj6_tendsto s e.d.N2 θ₁ θ₂
  have eR := condR6_eventually s e.d.N2 (θ₂ := θ₂) h0
  have eE := condE_eventually s h0
  have e1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ s ≤ k := (eventually_ge_atTop (max 1 s)).mono
    fun k hk => ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  have ht := tendsto_t
  have hkt : Tendsto (fun k : ℕ => (k : ℝ) * (1 / 2) ^ k) atTop (𝓝 0) := by
    have := tendsto_kt 1; simpa using this
  have key : ∀ gE : ℕ → ℝ, Tendsto gE atTop (𝓝 0) →
      Tendsto (fun k => Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - (gE k + k * (1 / 2) ^ k)) ^ 2 - 1) atTop
        (𝓝 0) := by
    intro gE hgE
    have := (hR.div ((tendsto_const_nhds (x := (1 : ℝ))).sub (hgE.add hkt) |>.pow 2)
      (by norm_num)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  have e4 : ∀ᶠ k : ℕ in atTop, (k : ℝ) * (1 / 2) ^ k ≤ 1 / 4 :=
    hkt.eventually (ge_mem_nhds (by norm_num))
  -- the common final step
  have fin : ∀ (k n : ℕ) (ε G : ℝ), 1 ≤ k → Win (ι := ι) θ₁ θ₂ n k →
      CondR6 s e.d.N2 θ₁ θ₂ k → ε ≤ G → G ≤ 1 / 2 + 1 / 4 →
      (∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧ ¬ Good6 e Z.1 Z.2 small x) ≤
        PD6 e.d n k * ε) →
      pr (1 / 2) (fun x : Modal.S223.St n =>
        ¬ RealisesX (e.d.col e.d.r, e.Tcomp small) x) ≤
        Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - G) ^ 2 - 1 := by
    intro k n ε G hk1 hw hkR hεG hG hbad
    have hε1 : ε < 1 := by linarith
    have h := pr_not_realises_le6 (e := e) hwf hk1 hw.big small hε1 hbad
    refine h.trans ?_
    have hRr := Rr6_le (e := e) hw hkR
    have hRr0 : 0 ≤ Rr6 e.d n k := by
      unfold Rr6
      have := pok_pos (d := e.d) hk1
      exact div_nonneg (Finset.sum_nonneg fun i _ => Tm6_nonneg n k i hk1) (by positivity)
    have hε0 : 0 ≤ 1 - G := by linarith
    have hd : (1 - G) ^ 2 ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ hε0 (by linarith) 2
    have hd0 : 0 < (1 - G) ^ 2 := by
      have : 0 < 1 - G := by linarith
      positivity
    have : Rr6 e.d n k / (1 - ε) ^ 2 ≤ Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - G) ^ 2 :=
      (div_le_div_of_nonneg_left hRr0 hd0 hd).trans (div_le_div_of_nonneg_right hRr hd0.le)
    linarith
  rcases hreg with ⟨hs, hγ⟩ | ⟨hs, hγ⟩
  · subst hs
    set γ := e.d.me * θ₁ - 1
    have hγ0 : 0 < γ := by simp only [γ]; linarith
    set q := ⌈4 / γ⌉₊ + 1
    have hq : 1 ≤ q := by omega
    have hqγ : 4 ≤ (q : ℝ) * γ := by
      have h1 : 4 / γ ≤ (⌈4 / γ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (4 / γ) * γ = 4 := by field_simp
      have : (q : ℝ) = ⌈4 / γ⌉₊ + 1 := by simp only [q]; push_cast; ring
      rw [this]; nlinarith
    set gE := gL s θ₁ θ₂ e.d.me γ q
    have hgE := gL_tendsto s θ₁ θ₂ e.d.me γ hq
    refine ⟨fun k => Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - (gE k + k * (1 / 2) ^ k)) ^ 2 - 1,
      key gE hgE, ?_⟩
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * e.d.me ≤ γ / 4 := by
      have := (ht.const_mul 2).mul_const e.d.me
      rw [mul_zero, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 2 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3, e4] with k hkR hkE hk1 hk2 hk3 hk4
    intro n hlo hhi
    have hw := win_of h0 hk1.1 hk1.2 hkE hlo hhi
    obtain ⟨hmμ, hεle⟩ := epsL_le (d := e.d) hw hkE hq hγ0 hqγ hk2
    refine fin k n _ _ hk1.1 hw hkR (by linarith) (by linarith) fun Z hZ =>
      pr_bad6 (mem_Cf.1 hZ) hwf.cin (pr_bad_L (mem_Cf.1 hZ) hk1.1 hwf.wf _ hmμ)
  · subst hs
    set γ := 1 - θ₂ * e.d.me
    have hγ0 : 0 < γ := by simp only [γ]; linarith
    set gE := gS s θ₁ θ₂ e.d.me γ
    have hgE := gS_tendsto s θ₁ θ₂ e.d.me γ
    refine ⟨fun k => Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - (gE k + k * (1 / 2) ^ k)) ^ 2 - 1,
      key gE hgE, ?_⟩
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * θ₂ * e.d.me ≤ γ / 2 := by
      have := ((ht.const_mul 2).mul_const θ₂).mul_const e.d.me
      rw [mul_zero, zero_mul, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 2 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3, e4] with k hkR hkE hk1 hk2 hk3 hk4
    intro n hlo hhi
    have hw := win_of h0 hk1.1 hk1.2 hkE hlo hhi
    obtain ⟨hμ0, hμ1, hεle⟩ := epsS_le (d := e.d) hw hkE hme hγ0 hk2
    refine fin k n _ _ hk1.1 hw hkR (by linarith) (by linarith) fun Z hZ =>
      pr_bad6 (mem_Cf.1 hZ) hwf.cin (pr_bad_S (mem_Cf.1 hZ) hk1.1 hwf.wf k hμ0 hμ1)

/-- **Sizes in a window**: `P(𝒢_{n_k} realises τ) → 1`. -/
theorem s226_sizes (hwf : e.WF6) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) {small : Bool}
    (hreg : (small = false ∧ 1 < e.d.me * θ₁) ∨ (small = true ∧ θ₂ * e.d.me < 1))
    (nk : ℕ → ℕ) (hnk : ∀ᶠ k : ℕ in atTop, θ₁ * k * 2 ^ k ≤ nk k ∧ (nk k : ℝ) ≤ θ₂ * k * 2 ^ k) :
    Tendsto (fun k => pr (1 / 2) (fun x : Modal.S223.St (nk k) =>
      ¬ RealisesX (e.d.col e.d.r, e.Tcomp small) x)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hev⟩ := s226_window hwf h0 hreg
  refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hg
  filter_upwards [hev, hnk] with k hk hn
  exact hk (nk k) hn.1 hn.2

/-- **All sizes**: on a window with `θ₂ > 2θ₁`, `P(𝒢_n realises τ) → 1`. -/
theorem s226_all (hwf : e.WF6) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < e.d.me * θ₁) ∨ (small = true ∧ θ₂ * e.d.me < 1)) :
    Tendsto (fun n : ℕ => pr (1 / 2) (fun x : Modal.S223.St n =>
      ¬ RealisesX (e.d.col e.d.r, e.Tcomp small) x)) atTop (𝓝 0) := by
  classical
  obtain ⟨g, hg, hev⟩ := s226_window hwf h0 hreg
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
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ (hg.comp kn_tendsto)
  filter_upwards [kn_tendsto.eventually hev, hup] with n hk hu
  exact hk n (kn_spec n) hu

/-- **The two sides of (H1')**: `small = (θ m_e < 1)` for some `θ` with `θ m_e ≠ 1` determines a
window of ratio `> 2` on that side. Hence `P(𝒢_n realises (col r, Tcomp small)) → 1` along all
`n`, for either value of `small`. -/
theorem s226_side (hwf : e.WF6) (small : Bool) :
    Tendsto (fun n : ℕ => pr (1 / 2) (fun x : Modal.S223.St n =>
      ¬ RealisesX (e.d.col e.d.r, e.Tcomp small) x)) atTop (𝓝 0) := by
  have hme := me_pos hwf.wf
  rcases small
  · refine s226_all hwf (θ₁ := 2 / e.d.me) (θ₂ := 5 / e.d.me) (by positivity) ?_
      (Or.inl ⟨rfl, ?_⟩)
    · rw [mul_div_assoc', div_lt_div_iff_of_pos_right hme]; norm_num
    · rw [mul_div_assoc', lt_div_iff₀ hme]; nlinarith
  · refine s226_all hwf (θ₁ := 1 / (10 * e.d.me)) (θ₂ := 2 / (5 * e.d.me)) (by positivity) ?_
      (Or.inr ⟨rfl, ?_⟩)
    · rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith

end Modal.S226
