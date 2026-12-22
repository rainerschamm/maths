import Maths.Random.S227CLim

/-!
# S227C: Theorem 227(c) for abstract data

* `pr_no_cfgC`: the second-moment argument of Theorem 223 with an arbitrary good event;
* `s227c_config`: along `n_k = ⌈θ k 2^k⌉`, with probability tending to `1` some configuration
  has `D_Z`, `Good7`, Theorem 224's `H_Z` and the new event `HevC`;
* `s227c_maps`: the probability that `𝒢_{n_k}` has an `𝓕''_{Σ,θ}`-partition tends to `1`;
  `s227c_not_absent`; `s227c_type`: the type of `r`; `s227c_notMem_Lam`: `¬τ̂ ∉ Λ`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Modal.S209 Finset Filter Topology
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}

/-- The number of configurations with `D_Z` and a good event. -/
noncomputable def YC (e : Dat7 ι) (G : Finset (Fin n) × (ι → Fin n) → St n → Prop) (k : ℕ)
    (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if (D e.d Z.1 Z.2 x ∧ G Z x) then (1 : ℝ) else 0

/-- **The second-moment argument with an arbitrary good event.** -/
theorem pr_no_cfgC {k : ℕ} (hk : 1 ≤ k) (hn : 2 * (k + Fintype.card ι) ≤ n)
    (G : Finset (Fin n) × (ι → Fin n) → St n → Prop) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D e.d Z.1 Z.2 x ∧ ¬ G Z x) ≤
      PD e.d n k * ε) :
    pr (1 / 2) (fun x : St n => ¬ ∃ Z ∈ Cf ι n k, D e.d Z.1 Z.2 x ∧ G Z x) ≤
      Rr e.d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set f : St n → ℝ := Ycnt e.d k
  set g : St n → ℝ := YC e G k
  have hPD : 0 < PD e.d n k := by unfold PD; have := pok_pos (d := e.d) hk; positivity
  have hC : 0 < ((Cf ι n k).card : ℝ) := by
    refine lt_of_lt_of_le ?_ (card_Cf_ge k)
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hEf : ex (1 / 2) f = (Cf ι n k).card * PD e.d n k := ex_Y k
  have hf : 0 < ex (1 / 2) f := by rw [hEf]; positivity
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; unfold YC; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, g x ≤ f x := fun x => by
    simp only [g, f]; unfold YC Ycnt
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : D e.d Z.1 Z.2 x <;> by_cases h2 : G Z x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) f ≤ ex (1 / 2) g := by
    have hEg : ex (1 / 2) g = ∑ Z ∈ Cf ι n k,
        pr (1 / 2) (fun x => D e.d Z.1 Z.2 x ∧ G Z x) := by
      simp only [g]
      unfold YC
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD e.d n k ≤
        pr (1 / 2) (fun x => D e.d Z.1 Z.2 x ∧ G Z x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => G Z x) (D e.d Z.1 Z.2)
      rw [pr_D (mem_Cf.1 hZ)] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => D e.d Z.1 Z.2 x ∧ G Z x)
        (B := fun x => G Z x ∧ D e.d Z.1 Z.2 x) (fun x => and_comm)]
      rw [pr_congr (A := fun x => D e.d Z.1 Z.2 x ∧ ¬ G Z x)
        (B := fun x => ¬ G Z x ∧ D e.d Z.1 Z.2 x) (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD e.d n k) =
          ∑ _Z ∈ Cf ι n k, (1 - ε) * PD e.d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, (¬ ∃ Z ∈ Cf ι n k, D e.d Z.1 Z.2 x ∧ G Z x) → g x = 0 := by
    intro x hx
    simp only [g]; unfold YC
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    exact fun h => hx ⟨Z, hZ, h⟩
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

/-- The good event of (c): `Good7`, Theorem 224's `H_Z` and `HevC`. -/
def GoodC (e : Dat7 ι) (θ : ℝ) (Z : Finset (Fin n) × (ι → Fin n)) (x : St n) : Prop :=
  Good7 e Z.1 Z.2 x ∧ Hev e.d Z.1 Z.2 θ x ∧ HevC e Z.1 Z.2 θ x

lemma pr_bad_sum3 {S : Finset (Fin n)} {ρ : ι → Fin n} {θ a b c : ℝ}
    (h1 : pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ Good7 e S ρ x) ≤ a)
    (h2 : pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ Hev e.d S ρ θ x) ≤ b)
    (h3 : pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ HevC e S ρ θ x) ≤ c) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ GoodC e θ (S, ρ) x) ≤ a + (b + c) := by
  refine (pr_mono half_pos' half_le_one' (B := fun x => (D e.d S ρ x ∧ ¬ Good7 e S ρ x) ∨
    ((D e.d S ρ x ∧ ¬ Hev e.d S ρ θ x) ∨ (D e.d S ρ x ∧ ¬ HevC e S ρ θ x))) fun x ⟨hD, h⟩ => by
      by_cases hG : Good7 e S ρ x
      · by_cases hH : Hev e.d S ρ θ x
        · exact Or.inr (Or.inr ⟨hD, fun hC => h ⟨hG, hH, hC⟩⟩)
        · exact Or.inr (Or.inl ⟨hD, hH⟩)
      · exact Or.inl ⟨hD, hG⟩).trans ((pr_or_le half_pos' half_le_one' _ _).trans
    (add_le_add h1 ((pr_or_le half_pos' half_le_one' _ _).trans (add_le_add h2 h3))))

/-- **Some configuration has `D_Z` and the good event of (c)**, with probability tending
to `1` along `n_k`. -/
theorem s227c_config {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 e.d θ) (hW : 1 < θ * wsh e)
    (hg : GenericC e θ) :
    Tendsto (fun k : ℕ => pr (1 / 2) (fun x : St (nk θ k) => ¬ ∃ Z ∈ Cf ι (nk θ k) k,
      D e.d Z.1 Z.2 x ∧ GoodC e θ Z x)) atTop (𝓝 0) := by
  obtain ⟨η', hη', hball⟩ := Metric.continuousAt_iff.1 (fH3_continuousAt (d := e.d) hθ) _ hf
  set θ₂ := θ + η' / 2
  have hθ2 : 0 < θ₂ - θ := by simp only [θ₂]; linarith
  have hf2 : 0 < fH3 e.d θ₂ := by
    have := hball (x := θ₂) (by rw [Real.dist_eq]; simp only [θ₂]
                                rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq] at this
    have := neg_abs_le (fH3 e.d θ₂ - fH3 e.d θ)
    linarith
  obtain ⟨ε, η, hp, hη1⟩ := exists_parC hθ hg
  have hB := boundB_tendsto hp.par hη1
  have hBC := boundBC_tendsto hp hη1
  set s := Fintype.card ι
  set δ := min (fH3 e.d θ) (fH3 e.d θ₂) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hf hf2)
  have hfw : ∀ θ', θ ≤ θ' → θ' ≤ θ₂ → 2 * δ ≤ fH3 e.d θ' := fun θ' h1 h2 => by
    rw [hδdef]; have := f_lower (d := e.d) hθ h1 h2; linarith
  have hR := Rmaj_tendsto s e.d.N2 (θ₁ := θ) (θ₂ := θ₂) hδ
  have eR := condR_eventually s (θ₂ := θ₂) hθ hδ
  have eE := condE_eventually s hθ
  have e1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ s ≤ k := (eventually_ge_atTop (max 1 s)).mono
    fun k hk => ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  have ht := tendsto_t
  set γ := θ * wsh e - 1
  have hγ0 : 0 < γ := by simp only [γ]; linarith
  set q := ⌈4 / γ⌉₊ + 1
  have hq : 1 ≤ q := by omega
  have hqγ : 4 ≤ (q : ℝ) * γ := by
    have h1 : 4 / γ ≤ (⌈4 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (4 / γ) * γ = 4 := by field_simp
    have : (q : ℝ) = ⌈4 / γ⌉₊ + 1 := by simp only [q]; push_cast; ring
    rw [this]; nlinarith
  set gE := g7 s θ θ₂ γ q
  have hgE := g7_tendsto s θ θ₂ γ hq
  set Er : ℕ → ℝ := fun k => gE k + (BoundB e.d θ ε η (nk θ k) k + BoundBC e θ ε η (nk θ k) k)
  have hEr : Tendsto Er atTop (𝓝 0) := by
    have := hgE.add (hB.add hBC)
    simpa using this
  have key : Tendsto (fun k => Rmaj s e.d.N2 θ θ₂ δ k / (1 - Er k) ^ 2 - 1) atTop (𝓝 0) := by
    have := (hR.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hEr |>.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ key
  have e2 : ∀ᶠ k : ℕ in atTop, (2 + θ) * (1 / 2 : ℝ) ^ k ≤ γ / 4 := by
    have := ht.const_mul (2 + θ)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have e3 : ∀ᶠ k : ℕ in atTop, Er k ≤ 1 / 2 := hEr.eventually (ge_mem_nhds (by norm_num))
  have ew : ∀ᶠ k : ℕ in atTop, (nk θ k : ℝ) ≤ θ₂ * k * 2 ^ k := by
    have hk : Tendsto (fun k : ℕ => (k : ℝ) * 2 ^ k) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    filter_upwards [hk.eventually_ge_atTop (1 / (θ₂ - θ))] with k hk1
    have hc := nk_lt hθ.le k
    have : 1 ≤ (θ₂ - θ) * (k * 2 ^ k) := by
      rw [div_le_iff₀ hθ2] at hk1; linarith
    nlinarith
  have emu := muN_close (d := e.d) hθ
  have emuW := muWo_close (e := e) hθ
  have eεk : ∀ᶠ k : ℕ in atTop, 4 ≤ ε * k := by
    have := tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / ε)
    exact this.mono fun k hk => by rw [div_le_iff₀ hp.εpos] at hk; linarith
  filter_upwards [eR, eE, e1, e2, e3, ew, emu, emuW, eεk] with k hkR hkE hk1 hk2 hk3 hkw hmu
    hmuW hεk
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1.1
  have hk4 : (4 : ℝ) ≤ k := by have := hp.ε1; nlinarith
  have hw := win_of hθ hk1.1 hk1.2 hkE (nk_ge θ k) hkw
  obtain ⟨hmμ, hεle⟩ := eps7_le (e := e) hw hkE hq hγ0 hqγ hk2
  set εk := eps7 e (nk θ k) k (k + k / q) +
    (BoundB e.d θ ε η (nk θ k) k + BoundBC e θ ε η (nk θ k) k) with hεkdef
  have hεE : εk ≤ Er k := by simp only [εk, Er]; linarith
  have hε1 : εk < 1 := by linarith
  have hbad : ∀ Z ∈ Cf ι (nk θ k) k, pr (1 / 2) (fun x => D e.d Z.1 Z.2 x ∧
      ¬ GoodC e θ Z x) ≤ PD e.d (nk θ k) k * εk := by
    intro Z hZ
    have hv := mem_Cf.1 hZ
    have b1 := pr_bad7 (e := e) hv hk1.1 _ hmμ
    have b2 := lemmaB (d := e.d) hv hk1.1 hp.par (fun π _ => (hmu π).trans (by linarith))
      (fun π _ => by
        have h := hmu π
        have hw1 := w_le (d := e.d) π
        have := le_abs_self (muN e.d (nk θ k) k π - θ * w e.d π * k)
        have : θ * w e.d π * k ≤ θ * k := by
          have := w_nonneg (d := e.d) π
          calc θ * w e.d π * k ≤ θ * 1 * k := by gcongr
            _ = θ * k := by ring
        linarith)
    have b3 := lemmaBC (e := e) hv hk1.1 hp (fun π _ => (hmu π).trans (by linarith))
      (fun π _ => by
        have h := hmu π
        have hw1 := w_le (d := e.d) π
        have := le_abs_self (muN e.d (nk θ k) k π - θ * w e.d π * k)
        have : θ * w e.d π * k ≤ θ * k := by
          have := w_nonneg (d := e.d) π
          calc θ * w e.d π * k ≤ θ * 1 * k := by gcongr
            _ = θ * k := by ring
        linarith)
      (fun o => (hmuW o).trans (by linarith))
      (fun o => by
        have h := hmuW o
        have hw1 := ww_le (e := e) o
        have := le_abs_self (muWo e (nk θ k) k o - θ * ww e o * k)
        have : θ * ww e o * k ≤ θ * k := by
          have := ww_nonneg (e := e) o
          calc θ * ww e o * k ≤ θ * 1 * k := by gcongr
            _ = θ * k := by ring
        linarith)
    have h3 := pr_bad_sum3 (e := e) (S := Z.1) (ρ := Z.2) b1 b2 b3
    refine h3.trans (le_of_eq ?_)
    simp only [εk]; ring
  have h := pr_no_cfgC (e := e) hk1.1 hw.big (GoodC e θ) hε1 hbad
  refine h.trans ?_
  have hRr := Rr_le (d := e.d) hw hfw hkR
  have hRr0 : 0 ≤ Rr e.d (nk θ k) k := by
    unfold Rr
    have := pok_pos (d := e.d) hk1.1
    exact div_nonneg (Finset.sum_nonneg fun i _ => Tm_nonneg (nk θ k) k i hk1.1) (by positivity)
  have hd : (1 - Er k) ^ 2 ≤ (1 - εk) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hd0 : 0 < (1 - Er k) ^ 2 := by
    have : 0 < 1 - Er k := by linarith
    positivity
  have : Rr e.d (nk θ k) k / (1 - εk) ^ 2 ≤ Rmaj s e.d.N2 θ θ₂ δ k / (1 - Er k) ^ 2 :=
    (div_le_div_of_nonneg_left hRr0 hd0 hd).trans (div_le_div_of_nonneg_right hRr hd0.le)
  linarith

/-- **Theorem 227(c), the partition**: along `n_k = ⌈θ k 2^k⌉` the probability that `𝒢_{n_k}`
has an `𝓕''_{Σ,θ}`-partition tends to `1`. -/
theorem s227c_maps (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 e.d θ)
    (hW : 1 < θ * wsh e) (hg : GenericC e θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) (RFC e θ)))
      atTop (𝓝 1) := by
  have h := s227c_config hθ hf hW hg
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_)
    (fun k => prob_le_one (by norm_num) (by norm_num) _)
  rw [prob_eq_pr]
  have hsplit := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
    D e.d Z.1 Z.2 x ∧ GoodC e θ Z x)
  have hm := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (A := fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k, D e.d Z.1 Z.2 x ∧ GoodC e θ Z x)
    (B := fun x : St (nk θ k) => MapsOnto (rel (fun u v => x (u, v))) (RFC e θ))
    (fun x ⟨Z, hZ, hD, hG, hH, hC⟩ => (of_configC hwf (mem_Cf.1 hZ) hD hG hH hC).1)
  simp only at hm ⊢
  linarith

/-- **Theorem 227(c)**: every p-morphic image of `𝓕''_{Σ,θ}` is not absent. -/
theorem s227c_image_not_absent (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 e.d θ)
    (hW : 1 < θ * wsh e) (hg : GenericC e θ) {G : Type*} {RG : G → G → Prop}
    (h : MapsOnto (RFC e θ) RG) : ¬ Absent (1 / 2) RG := by
  intro hA
  have h0 := hA.comp (nk_tendsto hθ)
  have h1 : Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) RG))
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (s227c_maps hwf hθ hf hW hg) tendsto_const_nhds
      (fun _ => prob_mono (by norm_num) (by norm_num) fun _ hE => hE.trans h)
      (fun _ => prob_le_one (by norm_num) (by norm_num) _)
  exact absurd (tendsto_nhds_unique h0 h1) (by norm_num)

/-- **Theorem 227(c)**: `𝓕''_{Σ,θ}` is not absent. -/
theorem s227c_not_absent (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 e.d θ)
    (hW : 1 < θ * wsh e) (hg : GenericC e θ) : ¬ Absent (1 / 2) (RFC e θ) :=
  s227c_image_not_absent hwf hθ hf hW hg
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩

/-- **Theorem 227(c)**: under `VFC` the point `r` of `𝓕''_{Σ,θ}` has the type `τ`. -/
theorem s227c_type (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 e.d θ)
    (hW : 1 < θ * wsh e) (hg : GenericC e θ) :
    tp3 (RFC e θ) (VFC e θ) ⟨.role e.d.r, trivial⟩ = (e.d.col e.d.r, e.Tcomp) := by
  have h := s227c_config hθ hf hW hg
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hsplit := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
    D e.d Z.1 Z.2 x ∧ GoodC e θ Z x)
  have hpos : 0 < pr (1 / 2) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
      D e.d Z.1 Z.2 x ∧ GoodC e θ Z x) := by linarith
  by_contra hne'
  have h0 : pr (1 / 2) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
      D e.d Z.1 Z.2 x ∧ GoodC e θ Z x) = 0 := by
    rw [pr_congr (B := fun _ => False) (fun x => ⟨fun ⟨Z, hZ, hD, hG, hH, hC⟩ =>
      hne' (of_configC hwf (mem_Cf.1 hZ) hD hG hH hC).2, False.elim⟩)]
    unfold pr; simp
  linarith

/-- **Theorem 227(c)**: `¬τ̂ ∉ Λ`. -/
theorem s227c_notMem_Lam (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 e.d θ)
    (hW : 1 < θ * wsh e) (hg : GenericC e θ) :
    Formula.neg (hat3 (e.d.col e.d.r, e.Tcomp)) ∉ s203Lam (1 / 2) ℕ :=
  notMem_Lam_of ⟨_, centralC e θ⟩ (s227c_not_absent hwf hθ hf hW hg)
    (s227c_type hwf hθ hf hW hg)

end Modal.S227C
