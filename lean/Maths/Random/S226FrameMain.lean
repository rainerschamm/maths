import Maths.Random.S226Frame

/-!
# S226 (b): the second moment with `H_Z`, and the frames `𝓕'_{Σ,θ}` for abstract data

* `pr_no_config_le6`: the second-moment argument for `Y** = #{Z : D6 ∧ Good6 ∧ H_Z}`;
* `s226_config`: along `n_k = ⌈θ k 2^k⌉` (`θ > 0`, `θ m_e ≠ 1`, `θ` generic) some configuration
  has `D6 ∧ Good6 ∧ H_Z` with probability tending to `1` (no condition like (H3));
* `s226b_partition`: `P(𝒢_{n_k} ↠ 𝓕'_{Σ,θ}) → 1`; `s226b_not_absent`;
* `s226b_type`: under `VF` the point `r` of `𝓕'_{Σ,θ}` has the type `(col r, Tcomp small)`,
  `small = (θ m_e < 1)`; `s226b_notMem_Lam`: `¬τ̂ ∉ Λ`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.S224 Modal.S223 Modal.Random Modal.S236 Finset Filter Topology
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat6 ι} {n : ℕ}

variable (e) in
/-- `Y**`. -/
noncomputable def Yall6 (small : Bool) (θ : ℝ) (k : ℕ) (x : Modal.S223.St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k,
    if (D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x) then (1 : ℝ) else 0

/-- **The second-moment argument with `H_Z`.** -/
theorem pr_no_config_le6 (hcin : ∀ j, e.d.cin j = true) {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) (small : Bool) (θ : ℝ) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧
      ¬ (Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x)) ≤ PD6 e.d n k * ε) :
    pr (1 / 2) (fun x : Modal.S223.St n => ¬ ∃ Z ∈ Cf ι n k,
      D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x) ≤
      Rr6 e.d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set f : Modal.S223.St n → ℝ := Ycnt6 e k
  set g : Modal.S223.St n → ℝ := Yall6 e small θ k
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
    simp only [g]; unfold Yall6; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, g x ≤ f x := fun x => by
    simp only [g, f]; unfold Yall6 Ycnt6
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : D6 e Z.1 Z.2 x <;>
      by_cases h2 : Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) f ≤ ex (1 / 2) g := by
    have hEg : ex (1 / 2) g = ∑ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧
        Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x) := by
      simp only [g]
      unfold Yall6
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD6 e.d n k ≤ pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧
        Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x)
        (D6 e Z.1 Z.2)
      rw [pr_D6 (mem_Cf.1 hZ) hcin] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x ∧
          Hev e.d Z.1 Z.2 θ x)
        (B := fun x => (Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x) ∧ D6 e Z.1 Z.2 x)
        (fun x => by tauto)]
      rw [pr_congr (A := fun x => D6 e Z.1 Z.2 x ∧ ¬ (Good6 e Z.1 Z.2 small x ∧
          Hev e.d Z.1 Z.2 θ x))
        (B := fun x => ¬ (Good6 e Z.1 Z.2 small x ∧ Hev e.d Z.1 Z.2 θ x) ∧ D6 e Z.1 Z.2 x)
        (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD6 e.d n k) =
          ∑ _Z ∈ Cf ι n k, (1 - ε) * PD6 e.d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, (¬ ∃ Z ∈ Cf ι n k, D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 small x ∧
      Hev e.d Z.1 Z.2 θ x) → g x = 0 := by
    intro x hx
    simp only [g]; unfold Yall6
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    exact fun h => hx ⟨Z, hZ, h⟩
  have h := Modal.S222.s222_second f g hg0 hgf hε hf hE _ hBad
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

lemma pr_bad_sum6 {S : Finset (Fin n)} {ρ : ι → Fin n} (small : Bool) (θ : ℝ) {a b : ℝ}
    (h1 : pr (1 / 2) (fun x => D6 e S ρ x ∧ ¬ Good6 e S ρ small x) ≤ a)
    (h2 : pr (1 / 2) (fun x => D6 e S ρ x ∧ ¬ Hev e.d S ρ θ x) ≤ b) :
    pr (1 / 2) (fun x => D6 e S ρ x ∧ ¬ (Good6 e S ρ small x ∧ Hev e.d S ρ θ x)) ≤ a + b := by
  refine (pr_mono half_pos' half_le_one' (B := fun x => (D6 e S ρ x ∧ ¬ Good6 e S ρ small x) ∨
    (D6 e S ρ x ∧ ¬ Hev e.d S ρ θ x)) fun x ⟨hD, h⟩ => by
      by_cases hG : Good6 e S ρ small x
      · exact Or.inr ⟨hD, fun hH => h ⟨hG, hH⟩⟩
      · exact Or.inl ⟨hD, hG⟩).trans ((pr_or_le half_pos' half_le_one' _ _).trans
    (add_le_add h1 h2))

/-- A window around `θ` on the same side of `1/m_e`. -/
lemma exists_window6 {θ me : ℝ} (hθ : 0 < θ) (hme : 0 < me) (hne : θ * me ≠ 1) :
    ∃ θ₁ θ₂, 0 < θ₁ ∧ θ₁ < θ ∧ θ < θ₂ ∧
      (1 < θ * me → 1 < me * θ₁) ∧ (θ * me < 1 → θ₂ * me < 1) := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨θ / 2, (θ + 1 / me) / 2, by positivity, by linarith, ?_, fun h' => absurd h' (by
      linarith), fun _ => ?_⟩
    · have : θ < 1 / me := by rw [lt_div_iff₀ hme]; exact h
      linarith
    · have e' : (θ + 1 / me) / 2 * me = (θ * me + 1) / 2 := by field_simp
      rw [e']; linarith
  · have h1 : 1 / me < θ := by rw [div_lt_iff₀ hme]; linarith
    refine ⟨(θ + 1 / me) / 2, 2 * θ, by positivity, by linarith, by linarith, fun _ => ?_,
      fun h' => absurd h' (by linarith)⟩
    have e' : me * ((θ + 1 / me) / 2) = (θ * me + 1) / 2 := by field_simp
    rw [e']; linarith

/-- **Some configuration has `D6 ∧ Good6 ∧ H_Z`**, with probability tending to `1`. -/
theorem s226_config (hwf : e.WF6) {θ : ℝ} (hθ : 0 < θ) (hne : θ * e.d.me ≠ 1)
    (hg : Generic e.d θ) :
    Tendsto (fun k : ℕ => pr (1 / 2) (fun x : Modal.S223.St (nk θ k) => ¬ ∃ Z ∈ Cf ι (nk θ k) k,
      D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 (decide (θ * e.d.me < 1)) x ∧ Hev e.d Z.1 Z.2 θ x))
      atTop (𝓝 0) := by
  have hme := me_pos hwf.wf
  have hcin := hwf.cin
  obtain ⟨θ₁, θ₂, h0, h1, h2, hL, hS⟩ := exists_window6 hθ hme hne
  obtain ⟨ε, η, hp, hη1⟩ := exists_par hθ hg
  have hB := boundB_tendsto hp hη1
  set s := Fintype.card ι
  have hR := Rmaj6_tendsto s e.d.N2 θ₁ θ₂
  have eR := condR6_eventually s e.d.N2 (θ₂ := θ₂) h0
  have eE := condE_eventually s h0
  have e1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ s ≤ k := (eventually_ge_atTop (max 1 s)).mono
    fun k hk => ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩
  have ew := nk_window h1 h2 h0
  have emu := muN_close (d := e.d) hθ
  have eεk : ∀ᶠ k : ℕ in atTop, 2 ≤ ε * k := by
    have := tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε)
    exact this.mono fun k hk => by rw [div_le_iff₀ hp.εpos] at hk; linarith
  have ht := tendsto_t
  have hkt : Tendsto (fun k : ℕ => (k : ℝ) * (1 / 2) ^ k) atTop (𝓝 0) := by
    have := tendsto_kt 1; simpa using this
  have key : ∀ gE : ℕ → ℝ, Tendsto gE atTop (𝓝 0) →
      Tendsto (fun k => Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - (gE k + k * (1 / 2) ^ k +
        BoundB e.d θ ε η (nk θ k) k)) ^ 2 - 1) atTop (𝓝 0) := by
    intro gE hgE
    have hs := (hgE.add hkt).add hB
    rw [add_zero, add_zero] at hs
    have := (hR.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hs |>.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  -- the bound of Lemma B at `n_k`
  have hHk : ∀ᶠ k : ℕ in atTop, ∀ Z ∈ Cf ι (nk θ k) k, pr (1 / 2) (fun x =>
      D6 e Z.1 Z.2 x ∧ ¬ Hev e.d Z.1 Z.2 θ x) ≤
        PD6 e.d (nk θ k) k * BoundB e.d θ ε η (nk θ k) k := by
    filter_upwards [e1, emu, eεk] with k hk hmu hεk Z hZ
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    refine pr_D6_notHev (mem_Cf.1 hZ) hcin (lemmaB (mem_Cf.1 hZ) hk.1 hp
      (fun π _ => (hmu π).trans (by linarith)) fun π _ => ?_)
    have h := hmu π
    have hw := w_le (d := e.d) π
    have := le_abs_self (muN e.d (nk θ k) k π - θ * w e.d π * k)
    have : θ * w e.d π * k ≤ θ * k := by
      have := w_nonneg (d := e.d) π
      calc θ * w e.d π * k ≤ θ * 1 * k := by gcongr
        _ = θ * k := by ring
    linarith
  have e4 : ∀ᶠ k : ℕ in atTop, (k : ℝ) * (1 / 2) ^ k ≤ 1 / 8 :=
    hkt.eventually (ge_mem_nhds (by norm_num))
  have hBk : ∀ᶠ k : ℕ in atTop, BoundB e.d θ ε η (nk θ k) k ≤ 1 / 8 :=
    hB.eventually (ge_mem_nhds (by norm_num))
  have hRr0 : ∀ {n k : ℕ}, 1 ≤ k → 0 ≤ Rr6 e.d n k := fun {n k} hk => by
    unfold Rr6
    have := pok_pos (d := e.d) hk
    exact div_nonneg (Finset.sum_nonneg fun i _ => Tm6_nonneg n k i hk) (by positivity)
  -- the final step at one `k`
  have fin : ∀ (k : ℕ) (ε₀ G₀ : ℝ) (sm : Bool), 1 ≤ k →
      Win (ι := ι) θ₁ θ₂ (nk θ k) k → CondR6 s e.d.N2 θ₁ θ₂ k → ε₀ ≤ G₀ → G₀ ≤ 1 / 4 →
      (k : ℝ) * (1 / 2) ^ k ≤ 1 / 8 → BoundB e.d θ ε η (nk θ k) k ≤ 1 / 8 →
      (∀ Z ∈ Cf ι (nk θ k) k, pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧ ¬ Good6 e Z.1 Z.2 sm x) ≤
        PD6 e.d (nk θ k) k * (ε₀ + k * (1 / 2) ^ k)) →
      (∀ Z ∈ Cf ι (nk θ k) k, pr (1 / 2) (fun x => D6 e Z.1 Z.2 x ∧ ¬ Hev e.d Z.1 Z.2 θ x) ≤
        PD6 e.d (nk θ k) k * BoundB e.d θ ε η (nk θ k) k) →
      pr (1 / 2) (fun x : Modal.S223.St (nk θ k) => ¬ ∃ Z ∈ Cf ι (nk θ k) k,
        D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 sm x ∧ Hev e.d Z.1 Z.2 θ x) ≤
        Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - (G₀ + k * (1 / 2) ^ k +
          BoundB e.d θ ε η (nk θ k) k)) ^ 2 - 1 := by
    intro k ε₀ G₀ sm hk1 hw hkR hεG hG hkt' hBk' hbad hH
    set B := BoundB e.d θ ε η (nk θ k) k
    set τk : ℝ := k * (1 / 2) ^ k
    have hε1 : ε₀ + τk + B < 1 := by linarith
    have h := pr_no_config_le6 (e := e) hcin hk1 hw.big sm θ hε1 (fun Z hZ =>
      (pr_bad_sum6 sm θ (hbad Z hZ) (hH Z hZ)).trans (le_of_eq (by ring)))
    refine h.trans ?_
    have hRr := Rr6_le (e := e) hw hkR
    have hd' : (1 - (G₀ + τk + B)) ^ 2 ≤ (1 - (ε₀ + τk + B)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hd0 : 0 < (1 - (G₀ + τk + B)) ^ 2 := by
      have : 0 < 1 - (G₀ + τk + B) := by linarith
      positivity
    have : Rr6 e.d (nk θ k) k / (1 - (ε₀ + τk + B)) ^ 2 ≤
        Rmaj6 s e.d.N2 θ₁ θ₂ k / (1 - (G₀ + τk + B)) ^ 2 :=
      (div_le_div_of_nonneg_left (hRr0 hk1) hd0 hd').trans
        (div_le_div_of_nonneg_right hRr hd0.le)
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- the side `θ m_e < 1`
    have hd : decide (θ * e.d.me < 1) = true := by simpa using hlt
    rw [hd]
    have hγ : θ₂ * e.d.me < 1 := hS hlt
    set γ := 1 - θ₂ * e.d.me
    have hγ0 : 0 < γ := by simp only [γ]; linarith
    set gE := gS s θ₁ θ₂ e.d.me γ
    have hgE := gS_tendsto s θ₁ θ₂ e.d.me γ
    refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
      ?_ (key gE hgE)
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * θ₂ * e.d.me ≤ γ / 2 := by
      have := ((ht.const_mul 2).mul_const θ₂).mul_const e.d.me
      rw [mul_zero, zero_mul, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 4 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3, ew, hHk, hBk, e4] with k hkR hkE hk1 hk2 hk3 hkw hH hBk
      hk4
    have hw := win_of h0 hk1.1 hk1.2 hkE hkw.1 hkw.2
    obtain ⟨hμ0, hμ1, hεle⟩ := epsS_le (d := e.d) hw hkE hme hγ0 hk2
    exact fin k _ _ true hk1.1 hw hkR hεle hk3 hk4 hBk (fun Z hZ =>
      pr_bad6 (mem_Cf.1 hZ) hcin (pr_bad_S (mem_Cf.1 hZ) hk1.1 hwf.wf k hμ0 hμ1)) hH
  · -- the side `θ m_e > 1`
    have hd : decide (θ * e.d.me < 1) = false := by simpa using hgt.le
    rw [hd]
    have hγ' : 1 < e.d.me * θ₁ := hL hgt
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
    refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
      ?_ (key gE hgE)
    have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ k * e.d.me ≤ γ / 4 := by
      have := (ht.const_mul 2).mul_const e.d.me
      rw [mul_zero, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by positivity))
    have e3 : ∀ᶠ k : ℕ in atTop, gE k ≤ 1 / 4 := hgE.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [eR, eE, e1, e2, e3, ew, hHk, hBk, e4] with k hkR hkE hk1 hk2 hk3 hkw hH hBk
      hk4
    have hw := win_of h0 hk1.1 hk1.2 hkE hkw.1 hkw.2
    obtain ⟨hmμ, hεle⟩ := epsL_le (d := e.d) hw hkE hq hγ0 hqγ hk2
    exact fin k _ _ false hk1.1 hw hkR hεle hk3 hk4 hBk (fun Z hZ =>
      pr_bad6 (mem_Cf.1 hZ) hcin (pr_bad_L (mem_Cf.1 hZ) hk1.1 hwf.wf _ hmμ)) hH

/-! ## Theorem 226(b) for abstract data -/

/-- **Theorem 226(b)**: along `n_k = ⌈θ k 2^k⌉` the probability that `𝒢_{n_k}` has an
`𝓕'_{Σ,θ}`-partition tends to `1`. -/
theorem s226b_partition (hwf : e.WF6) {θ : ℝ} (hθ : 0 < θ) (hne : θ * e.d.me ≠ 1)
    (hg : Generic e.d θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) (RF6 e θ)))
      atTop (𝓝 1) := by
  have h := s226_config hwf hθ hne hg
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_)
    (fun k => prob_le_one (by norm_num) (by norm_num) _)
  rw [prob_eq_pr]
  have hsplit := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Modal.S223.St (nk θ k) =>
    ∃ Z ∈ Cf ι (nk θ k) k, D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 (decide (θ * e.d.me < 1)) x ∧
      Hev e.d Z.1 Z.2 θ x)
  have hm := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (A := fun x : Modal.S223.St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
      D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 (decide (θ * e.d.me < 1)) x ∧ Hev e.d Z.1 Z.2 θ x)
    (B := fun x : Modal.S223.St (nk θ k) => MapsOnto (rel (fun u v => x (u, v))) (RF6 e θ))
    (fun x ⟨Z, hZ, hD, hG, hH⟩ => (of_config6 hwf (mem_Cf.1 hZ) hD hG hH).1)
  simp only at hm ⊢
  linarith

/-- **Theorem 226(b)**: every p-morphic image of `𝓕'_{Σ,θ}` is not absent. -/
theorem s226b_image_not_absent (hwf : e.WF6) {θ : ℝ} (hθ : 0 < θ) (hne : θ * e.d.me ≠ 1)
    (hg : Generic e.d θ) {G : Type*} {RG : G → G → Prop} (h : MapsOnto (RF6 e θ) RG) :
    ¬ Absent (1 / 2) RG := by
  intro hA
  have h0 := hA.comp (nk_tendsto hθ)
  have h1 : Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) RG))
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (s226b_partition hwf hθ hne hg) tendsto_const_nhds
      (fun _ => prob_mono (by norm_num) (by norm_num) fun _ hE => hE.trans h)
      (fun _ => prob_le_one (by norm_num) (by norm_num) _)
  exact absurd (tendsto_nhds_unique h0 h1) (by norm_num)

/-- **Theorem 226(b)**: `𝓕'_{Σ,θ}` is not absent. -/
theorem s226b_not_absent (hwf : e.WF6) {θ : ℝ} (hθ : 0 < θ) (hne : θ * e.d.me ≠ 1)
    (hg : Generic e.d θ) : ¬ Absent (1 / 2) (RF6 e θ) :=
  s226b_image_not_absent hwf hθ hne hg
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩

/-- **Theorem 226(b)**: under `VF` the point `r` of `𝓕'_{Σ,θ}` has the type `τ`. -/
theorem s226b_type (hwf : e.WF6) {θ : ℝ} (hθ : 0 < θ) (hne : θ * e.d.me ≠ 1)
    (hg : Generic e.d θ) :
    tp3 (RF6 e θ) (VF e.d θ) ⟨.role e.d.r, trivial⟩ =
      (e.d.col e.d.r, e.Tcomp (decide (θ * e.d.me < 1))) := by
  have h := s226_config hwf hθ hne hg
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hsplit := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Modal.S223.St (nk θ k) =>
    ∃ Z ∈ Cf ι (nk θ k) k, D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 (decide (θ * e.d.me < 1)) x ∧
      Hev e.d Z.1 Z.2 θ x)
  by_contra hne'
  have h0 : pr (1 / 2) (fun x : Modal.S223.St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
      D6 e Z.1 Z.2 x ∧ Good6 e Z.1 Z.2 (decide (θ * e.d.me < 1)) x ∧
        Hev e.d Z.1 Z.2 θ x) = 0 := by
    rw [pr_congr (B := fun _ => False) (fun x => ⟨fun ⟨Z, hZ, hD, hG, hH⟩ =>
      hne' (of_config6 hwf (mem_Cf.1 hZ) hD hG hH).2, False.elim⟩)]
    unfold pr; simp
  linarith

/-- **Theorem 226(b)**: `¬τ̂ ∉ Λ`. -/
theorem s226b_notMem_Lam (hwf : e.WF6) {θ : ℝ} (hθ : 0 < θ) (hne : θ * e.d.me ≠ 1)
    (hg : Generic e.d θ) :
    Formula.neg (hat3 (e.d.col e.d.r, e.Tcomp (decide (θ * e.d.me < 1)))) ∉
      Modal.s203Lam (1 / 2) ℕ :=
  notMem_Lam_of ⟨_, central6 e θ⟩ (s226b_not_absent hwf hθ hne hg) (s226b_type hwf hθ hne hg)

end Modal.S226
