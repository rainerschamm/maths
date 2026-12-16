import Maths.Random.S224Lim2
import Maths.Random.S223AB
import Maths.Modal.Preservation

/-!
# S224: the second moment with `H_Z`, and the theorem for abstract data

* `pr_no_config_le`: Theorem 223's second-moment argument for `Y** = #{Z : D_Z ∧ Good ∧ H_Z}`
  (the book: `E[Y**] = (1 - o(1)) E[Y]`, `E[Y**²] ≤ E[Y²]`);
* `s224_config`: along `n_k = ⌈θ k 2^k⌉` some configuration has `D_Z ∧ Good ∧ H_Z` with
  probability tending to `1`;
* `s224a`: the probability of an `𝓕_{Σ,θ}`-partition tends to `1`; `s224_not_absent`;
* `s224b`: under the valuation `VF` (true at the parts and at the roles of colour 1) the point
  `r` of `𝓕_{Σ,θ}` has the type `(col r, Tcomp small)`, `small = (θ m_e < 1)`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset Filter Topology
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}

variable (d) in
/-- `Y**`. -/
noncomputable def Yall (small : Bool) (θ : ℝ) (k : ℕ) (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k,
    if (D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x) then (1 : ℝ) else 0

/-- **The second-moment argument with `H_Z`.** -/
theorem pr_no_config_le {k : ℕ} (hk : 1 ≤ k) (hn : 2 * (k + Fintype.card ι) ≤ n)
    (small : Bool) (θ : ℝ) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D d Z.1 Z.2 x ∧
      ¬ (Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x)) ≤ PD d n k * ε) :
    pr (1 / 2) (fun x : St n => ¬ ∃ Z ∈ Cf ι n k,
      D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x) ≤
      Rr d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set f : St n → ℝ := Ycnt d k
  set g : St n → ℝ := Yall d small θ k
  have hp := pok_pos (d := d) hk
  have hPD : 0 < PD d n k := by unfold PD; positivity
  have hC : 0 < ((Cf ι n k).card : ℝ) := by
    refine lt_of_lt_of_le ?_ (card_Cf_ge k)
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hEf : ex (1 / 2) f = (Cf ι n k).card * PD d n k := ex_Y k
  have hf : 0 < ex (1 / 2) f := by rw [hEf]; positivity
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; unfold Yall; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, g x ≤ f x := fun x => by
    simp only [g, f]; unfold Yall Ycnt
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : D d Z.1 Z.2 x <;>
      by_cases h2 : Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) f ≤ ex (1 / 2) g := by
    have hEg : ex (1 / 2) g = ∑ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D d Z.1 Z.2 x ∧
        Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x) := by
      simp only [g]
      unfold Yall
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD d n k ≤ pr (1 / 2) (fun x => D d Z.1 Z.2 x ∧
        Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x)
        (D d Z.1 Z.2)
      rw [pr_D (mem_Cf.1 hZ)] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x)
        (B := fun x => (Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x) ∧ D d Z.1 Z.2 x)
        (fun x => by tauto)]
      rw [pr_congr (A := fun x => D d Z.1 Z.2 x ∧ ¬ (Good d Z.1 Z.2 small x ∧
          Hev d Z.1 Z.2 θ x))
        (B := fun x => ¬ (Good d Z.1 Z.2 small x ∧ Hev d Z.1 Z.2 θ x) ∧ D d Z.1 Z.2 x)
        (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD d n k) = ∑ _Z ∈ Cf ι n k, (1 - ε) * PD d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, (¬ ∃ Z ∈ Cf ι n k, D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x ∧
      Hev d Z.1 Z.2 θ x) → g x = 0 := by
    intro x hx
    simp only [g]; unfold Yall
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    exact fun h => hx ⟨Z, hZ, h⟩
  have h := Modal.S222.s222_second f g hg0 hgf hε hf hE _ hBad
  have h2 := ex_Y2_le (d := d) (n := n) k hk hn
  have hpos : 0 < ((1 - ε) * ex (1 / 2) f) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  refine h.trans ?_
  have : ex (1 / 2) (fun x => f x ^ 2) / ((1 - ε) * ex (1 / 2) f) ^ 2 ≤
      Rr d n k / (1 - ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by have : 0 < 1 - ε := by linarith
                                 positivity)]
    calc ex (1 / 2) (fun x => f x ^ 2) * (1 - ε) ^ 2
        ≤ Rr d n k * ex (1 / 2) f ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ = Rr d n k * ((1 - ε) * ex (1 / 2) f) ^ 2 := by ring
  linarith

lemma pr_bad_sum {S : Finset (Fin n)} {ρ : ι → Fin n} (small : Bool) (θ : ℝ) {a b : ℝ}
    (h1 : pr (1 / 2) (fun x => D d S ρ x ∧ ¬ Good d S ρ small x) ≤ a)
    (h2 : pr (1 / 2) (fun x => D d S ρ x ∧ ¬ Hev d S ρ θ x) ≤ b) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ (Good d S ρ small x ∧ Hev d S ρ θ x)) ≤ a + b := by
  refine (pr_mono half_pos' half_le_one' (B := fun x => (D d S ρ x ∧ ¬ Good d S ρ small x) ∨
    (D d S ρ x ∧ ¬ Hev d S ρ θ x)) fun x ⟨hD, h⟩ => by
      by_cases hG : Good d S ρ small x
      · exact Or.inr ⟨hD, fun hH => h ⟨hG, hH⟩⟩
      · exact Or.inl ⟨hD, hG⟩).trans ((pr_or_le half_pos' half_le_one' _ _).trans
    (add_le_add h1 h2))

/-- The window of Theorem 223 contains `n_k`. -/
lemma nk_window {θ θ₁ θ₂ : ℝ} (h1 : θ₁ < θ) (h2 : θ < θ₂) (h0 : 0 < θ₁) :
    ∀ᶠ k : ℕ in atTop, θ₁ * k * 2 ^ k ≤ nk θ k ∧ (nk θ k : ℝ) ≤ θ₂ * k * 2 ^ k := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ) * 2 ^ k) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have e := hk.eventually_ge_atTop (1 / (θ₂ - θ))
  filter_upwards [e] with k hk1
  have hk0 : (0 : ℝ) ≤ k * 2 ^ k := by positivity
  constructor
  · calc θ₁ * k * 2 ^ k ≤ θ * k * 2 ^ k := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h1.le hk0
      _ ≤ nk θ k := nk_ge θ k
  · have hc := nk_lt (by linarith : (0 : ℝ) ≤ θ) k
    have : 1 ≤ (θ₂ - θ) * (k * 2 ^ k) := by
      rw [div_le_iff₀ (by linarith)] at hk1; linarith
    nlinarith

/-- **Some configuration has `D_Z ∧ Good ∧ H_Z`**, with probability tending to `1`. -/
theorem s224_config (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ) (hne : θ * d.me ≠ 1)
    (hg : Generic d θ) :
    Tendsto (fun k : ℕ => pr (1 / 2) (fun x : St (nk θ k) => ¬ ∃ Z ∈ Cf ι (nk θ k) k,
      D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 (decide (θ * d.me < 1)) x ∧ Hev d Z.1 Z.2 θ x))
      atTop (𝓝 0) := by
  have hme := me_pos hwf
  obtain ⟨θ₁, θ₂, h0, h1, h2, hf1, hf2, hL, hS⟩ := exists_window (d := d) hθ hf hme hne
  obtain ⟨ε, η, hp, hη1⟩ := exists_par hθ hg
  have hB := boundB_tendsto hp hη1
  set s := Fintype.card ι
  set δ := min (fH3 d θ₁) (fH3 d θ₂) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hf1 hf2)
  have hfw : ∀ θ', θ₁ ≤ θ' → θ' ≤ θ₂ → 2 * δ ≤ fH3 d θ' := fun θ' h1 h2 => by
    rw [hδdef]; have := f_lower (d := d) h0 h1 h2; linarith
  have hR := Rmaj_tendsto s d.N2 (θ₁ := θ₁) (θ₂ := θ₂) hδ
  have eR := condR_eventually s (θ₂ := θ₂) h0 hδ
  have eE := condE_eventually s h0
  have e1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ s ≤ k := (eventually_ge_atTop (max 1 s)).mono
    fun k hk => ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  have ew := nk_window h1 h2 h0
  have emu := muN_close (d := d) hθ
  have eεk : ∀ᶠ k : ℕ in atTop, 2 ≤ ε * k := by
    have := tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε)
    exact this.mono fun k hk => by rw [div_le_iff₀ hp.εpos] at hk; linarith
  have ht := tendsto_t
  have key : ∀ gE : ℕ → ℝ, Tendsto gE atTop (𝓝 0) →
      Tendsto (fun k => Rmaj s d.N2 θ₁ θ₂ δ k / (1 - (gE k + BoundB d θ ε η (nk θ k) k)) ^ 2 - 1)
        atTop (𝓝 0) := by
    intro gE hgE
    have hs := hgE.add hB
    rw [add_zero] at hs
    have := (hR.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hs |>.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  -- the bound of Lemma B at `n_k`
  have hHk : ∀ᶠ k : ℕ in atTop, ∀ Z ∈ Cf ι (nk θ k) k, pr (1 / 2) (fun x =>
      D d Z.1 Z.2 x ∧ ¬ Hev d Z.1 Z.2 θ x) ≤ PD d (nk θ k) k * BoundB d θ ε η (nk θ k) k := by
    filter_upwards [e1, emu, eεk] with k hk hmu hεk Z hZ
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    refine lemmaB (mem_Cf.1 hZ) hk.1 hp (fun π _ => (hmu π).trans (by linarith)) fun π _ => ?_
    have h := hmu π
    have hw := w_le (d := d) π
    have := le_abs_self (muN d (nk θ k) k π - θ * w d π * k)
    have : θ * w d π * k ≤ θ * k := by
      have := w_nonneg (d := d) π
      calc θ * w d π * k ≤ θ * 1 * k := by gcongr
        _ = θ * k := by ring
    linarith
  let G : ℕ → ℝ := fun k => if decide (θ * d.me < 1) = false then
      Rmaj s d.N2 θ₁ θ₂ δ k / (1 - (gL s θ₁ θ₂ d.me (d.me * θ₁ - 1) (⌈4 / (d.me * θ₁ - 1)⌉₊ + 1) k
        + BoundB d θ ε η (nk θ k) k)) ^ 2 - 1
      else Rmaj s d.N2 θ₁ θ₂ δ k / (1 - (gS s θ₁ θ₂ d.me (1 - θ₂ * d.me) k +
        BoundB d θ ε η (nk θ k) k)) ^ 2 - 1
  have hG : Tendsto G atTop (𝓝 0) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : decide (θ * d.me < 1) = true := by simpa using hlt
      simp only [G, hd, Bool.true_eq_false, if_false]
      exact key _ (gS_tendsto s θ₁ θ₂ d.me (1 - θ₂ * d.me))
    · have hd : decide (θ * d.me < 1) = false := by simpa using hgt.le
      simp only [G, hd, if_true]
      exact key _ (gL_tendsto s θ₁ θ₂ d.me (d.me * θ₁ - 1) (by omega))
  refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hG
  have hBk : ∀ᶠ k : ℕ in atTop, BoundB d θ ε η (nk θ k) k ≤ 1 / 4 :=
    hB.eventually (ge_mem_nhds (by norm_num))
  have hRr0 : ∀ {n k : ℕ}, 1 ≤ k → 0 ≤ Rr d n k := fun {n k} hk => by
    unfold Rr
    have := pok_pos (d := d) hk
    exact div_nonneg (Finset.sum_nonneg fun i _ => Tm_nonneg n k i hk) (by positivity)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- the regime `θ m_e < 1`
    have hd : decide (θ * d.me < 1) = true := by simpa using hlt
    have hγ : θ₂ * d.me < 1 := hS hlt
    set γ := 1 - θ₂ * d.me
    have hγ0 : 0 < γ := by simp only [γ]; linarith
    set gE := gS s θ₁ θ₂ d.me γ
    have hgE := gS_tendsto s θ₁ θ₂ d.me γ
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * θ₂ * d.me ≤ γ / 2 := by
      have := ((ht.const_mul 2).mul_const θ₂).mul_const d.me
      rw [mul_zero, zero_mul, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 4 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3, ew, hHk, hBk] with k hkR hkE hk1 hk2 hk3 hkw hH hBk
    show _ ≤ G k
    simp only [G, hd, Bool.true_eq_false, if_false]
    have hw := win_of h0 hk1.1 hk1.2 hkE hkw.1 hkw.2
    obtain ⟨hμ0, hμ1, hεle⟩ := epsS_le (d := d) hw hkE hme hγ0 hk2
    have hε1 : epsS d (nk θ k) k k + BoundB d θ ε η (nk θ k) k < 1 := by linarith
    have h := pr_no_config_le (d := d) hk1.1 hw.big true θ hε1 (fun Z hZ =>
      pr_bad_sum true θ (pr_bad_S (mem_Cf.1 hZ) hk1.1 hwf k hμ0 hμ1) (hH Z hZ) |>.trans
        (le_of_eq (by ring)))
    refine h.trans ?_
    have hRr := Rr_le (d := d) hw hfw hkR
    have hd' : (1 - (gE k + BoundB d θ ε η (nk θ k) k)) ^ 2 ≤
        (1 - (epsS d (nk θ k) k k + BoundB d θ ε η (nk θ k) k)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd0 : 0 < (1 - (gE k + BoundB d θ ε η (nk θ k) k)) ^ 2 := by
      have : 0 < 1 - (gE k + BoundB d θ ε η (nk θ k) k) := by linarith
      positivity
    have : Rr d (nk θ k) k / (1 - (epsS d (nk θ k) k k + BoundB d θ ε η (nk θ k) k)) ^ 2 ≤
        Rmaj s d.N2 θ₁ θ₂ δ k / (1 - (gE k + BoundB d θ ε η (nk θ k) k)) ^ 2 :=
      (div_le_div_of_nonneg_left (hRr0 hk1.1) hd0 hd').trans
        (div_le_div_of_nonneg_right hRr hd0.le)
    linarith
  · -- the regime `θ m_e > 1`
    have hd : decide (θ * d.me < 1) = false := by simpa using hgt.le
    have hγ' : 1 < d.me * θ₁ := hL hgt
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
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * d.me ≤ γ / 4 := by
      have := (ht.const_mul 2).mul_const d.me
      rw [mul_zero, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 4 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3, ew, hHk, hBk] with k hkR hkE hk1 hk2 hk3 hkw hH hBk
    show _ ≤ G k
    simp only [G, hd, if_true]
    have hw := win_of h0 hk1.1 hk1.2 hkE hkw.1 hkw.2
    obtain ⟨hmμ, hεle⟩ := epsL_le (d := d) hw hkE hq hγ0 hqγ hk2
    have hε1 : epsL d (nk θ k) k (k + k / q) + BoundB d θ ε η (nk θ k) k < 1 := by linarith
    have h := pr_no_config_le (d := d) hk1.1 hw.big false θ hε1 (fun Z hZ =>
      pr_bad_sum false θ (pr_bad_L (mem_Cf.1 hZ) hk1.1 hwf _ hmμ) (hH Z hZ) |>.trans
        (le_of_eq (by ring)))
    refine h.trans ?_
    have hRr := Rr_le (d := d) hw hfw hkR
    have hd' : (1 - (gE k + BoundB d θ ε η (nk θ k) k)) ^ 2 ≤
        (1 - (epsL d (nk θ k) k (k + k / q) + BoundB d θ ε η (nk θ k) k)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd0 : 0 < (1 - (gE k + BoundB d θ ε η (nk θ k) k)) ^ 2 := by
      have : 0 < 1 - (gE k + BoundB d θ ε η (nk θ k) k) := by linarith
      positivity
    have : Rr d (nk θ k) k / (1 - (epsL d (nk θ k) k (k + k / q) +
        BoundB d θ ε η (nk θ k) k)) ^ 2 ≤
        Rmaj s d.N2 θ₁ θ₂ δ k / (1 - (gE k + BoundB d θ ε η (nk θ k) k)) ^ 2 :=
      (div_le_div_of_nonneg_left (hRr0 hk1.1) hd0 hd').trans
        (div_le_div_of_nonneg_right hRr hd0.le)
    linarith

end Modal.S224
