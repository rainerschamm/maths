import Maths.Random.S227CSize

/-!
# S227C: the limits along `n_k = ⌈θ k 2^k⌉`

* `exists_parC`: the constants `ε`, `η` from the genericity of `θ`;
* `muWo_close`: the mean of `|W_o|` is within `2` of `θ ω_W(o) k`;
* `boundBC_tendsto`: the bound of `lemmaBC` tends to `0`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Finset Filter Topology
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι}

/-! ## The constants -/

lemma exists_etaC {θ : ℝ} (hg : GenericC e θ) :
    ∃ η > 0, ∀ K M N, K.Nonempty → K ⊆ parts e.d → M ⊆ Pi e.d → η ≤ |delC e θ K M N - 1| := by
  classical
  set P := (univ : Finset (Finset (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool))).filter
    fun t => t.1.Nonempty ∧ t.1 ⊆ parts e.d ∧ t.2.1 ⊆ Pi e.d
  have hne : P.Nonempty := ⟨(parts e.d, ∅, ∅), mem_filter.2 ⟨mem_univ _,
    ⟨_, zero_mem_parts e.d⟩, subset_rfl, empty_subset _⟩⟩
  set f : Finset (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool) → ℝ :=
    fun t => |delC e θ t.1 t.2.1 t.2.2 - 1|
  obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image P f hne
  obtain ⟨h1, h2, h3⟩ := (mem_filter.1 ht₀).2
  refine ⟨f t₀, abs_pos.2 (sub_ne_zero.2 (hg _ _ _ h1 h2 h3)), fun K M N h1 h2 h3 => ?_⟩
  exact hmin (K, M, N) (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)

lemma exists_parC {θ : ℝ} (hθ : 0 < θ) (hg : GenericC e θ) :
    ∃ ε η, ParC e θ ε η ∧ η ≤ 1 := by
  obtain ⟨η, hη, hgen⟩ := exists_etaC hg
  have hq := parts_card_pos e.d
  set q : ℝ := ((parts e.d).card : ℝ)
  set NP : ℝ := ((Pi e.d).card : ℝ) + (2 : ℝ) ^ Fintype.card ι
  have hNP : 0 ≤ NP := by positivity
  set ε := min (min 1 (1 / (2 * q))) (min (θ / (2 * 4 ^ Fintype.card ι)) (η / 2 / (q + NP)))
  have hqN : 0 < q + NP := by linarith
  have hp : ParC e θ ε η := by
    refine ⟨hθ, ?_, ?_, ?_, ?_, ?_, hgen⟩
    · exact lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have : ε ≤ η / 2 / (q + NP) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hqN] at this
      simp only [q, NP] at this
      linarith
  exact ⟨ε, η, hp, eta_le_one hp.par.gen⟩

/-! ## The means of the classes `W_o` -/

lemma muWo_close {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, ∀ o, |muWo e (nk θ k) k o - θ * ww e o * k| ≤ 2 := by
  set s := Fintype.card ι
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hkt := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hc : Tendsto (fun k : ℕ => (θ + 1) * (k * (1 / 2 : ℝ) ^ k) + (s + 1) * (1 / 2) ^ k)
      atTop (𝓝 0) := by
    have := (hkt.const_mul (θ + 1)).add (ht.const_mul ((s : ℝ) + 1))
    simpa using this
  have e1 := hc.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have e2 : ∀ᶠ k : ℕ in atTop, k + s ≤ nk θ k := by
    have hk := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
      (2 / θ)
    filter_upwards [hk, eventually_ge_atTop s] with k h1 h2
    have h3 : 2 ≤ θ * 2 ^ k := by rw [div_le_iff₀ hθ] at h1; linarith
    have h5 : ((k + s : ℕ) : ℝ) ≤ 2 * k := by
      push_cast; have : (s : ℝ) ≤ k := by exact_mod_cast h2
      linarith
    have h6 : 2 * (k : ℝ) ≤ θ * k * 2 ^ k := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    have := nk_ge θ k
    exact_mod_cast (h5.trans (h6.trans this))
  filter_upwards [e1, e2] with k hk1 hk2 o
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl0 := lam_nonneg (d := e.d)
  have hl1 := lam_le_one (d := e.d)
  have hw0 := ww_nonneg (e := e) o
  have hw1 := ww_le (e := e) o
  have hpok : pok e.d k = 1 - t * e.d.lam := rfl
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hkt0 : 0 ≤ (k : ℝ) * t := by positivity
  have hpk : 1 / 2 ≤ pok e.d k := by
    rw [hpok]
    have : t * e.d.lam ≤ (θ + 1) * (k * t) + (s + 1) * t := by
      have : t * e.d.lam ≤ t := by nlinarith
      have : 0 ≤ (θ + 1) * (k * t) := by positivity
      nlinarith
    linarith
  have hA : ((nk θ k - (k + s) : ℕ) : ℝ) = nk θ k - k - s := by
    rw [Nat.cast_sub hk2]; push_cast; ring
  set A : ℝ := ((nk θ k - (k + s) : ℕ) : ℝ) * t
  have hn1 := nk_ge θ k
  have hn2 := nk_lt hθ.le k
  have htk : (2 : ℝ) ^ k * t = 1 := by simp only [t]; rw [← mul_pow]; norm_num
  have hA1 : θ * k - (k + s) * t ≤ A := by
    simp only [A]; rw [hA]
    have : θ * k = θ * k * 2 ^ k * t := by rw [mul_assoc (θ * k), htk, mul_one]
    nlinarith
  have hA2 : A ≤ θ * k + t := by
    simp only [A]; rw [hA]
    have : θ * k = θ * k * 2 ^ k * t := by rw [mul_assoc (θ * k), htk, mul_one]
    nlinarith
  have hmu : muWo e (nk θ k) k o = ww e o * ((1 - t) * (A / pok e.d k)) := by
    unfold muWo qWo; simp only [A, t]; ring
  rw [hmu]
  have hpos : 0 < pok e.d k := by linarith
  have key : |A / pok e.d k - θ * k| ≤ 1 := by
    rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_one hpos, hpok]
    have h1 : |A - θ * k * (1 - t * e.d.lam)| ≤ |A - θ * k| + θ * k * t := by
      have e' : A - θ * k * (1 - t * e.d.lam) = (A - θ * k) + θ * k * t * e.d.lam := by ring
      rw [e']
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (by positivity)]
      have : 0 ≤ θ * k * t := by positivity
      nlinarith
    have h2 : |A - θ * k| ≤ (k + s + 1) * t := by
      rw [abs_le]; constructor <;> nlinarith
    have : (k + s + 1) * t + θ * k * t ≤ 1 - t * e.d.lam := by
      have : t * e.d.lam ≤ t := by nlinarith
      nlinarith
    rw [show A - (1 - t * e.d.lam) * (θ * k) = A - θ * k * (1 - t * e.d.lam) by ring]
    linarith
  set X := A / pok e.d k
  have hX : X ≤ θ * k + 1 := by have := le_abs_self (X - θ * k); linarith
  have hX0 : -1 ≤ X := by
    have := neg_abs_le (X - θ * k)
    have : (0 : ℝ) ≤ θ * k := by positivity
    linarith
  have htX : |t * X| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht0]
    have h1 : |X| ≤ θ * k + 1 := by
      rw [abs_le]; constructor
      · have : (0 : ℝ) ≤ θ * k := by positivity
        linarith
      · exact hX
    have h2 : t * (θ * k + 1) ≤ 1 := by nlinarith
    calc t * |X| ≤ t * (θ * k + 1) := mul_le_mul_of_nonneg_left h1 ht0
      _ ≤ 1 := h2
  have h3 : |(1 - t) * X - θ * k| ≤ 2 := by
    have e' : (1 - t) * X - θ * k = (X - θ * k) + (-(t * X)) := by ring
    rw [e']
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  calc |ww e o * ((1 - t) * X) - θ * ww e o * k| = ww e o * |(1 - t) * X - θ * k| := by
        rw [← abs_of_nonneg hw0, ← abs_mul, abs_of_nonneg hw0]; ring_nf
    _ ≤ 1 * 2 := mul_le_mul hw1 h3 (abs_nonneg _) zero_le_one
    _ = 2 := by ring

/-! ## The bound tends to `0` -/

/-- The limit behind `boundBC_tendsto`, with abstract constants. -/
lemma genB_tendsto {θ η c₀ c₁ NP NT NB2 a0 : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hNP : 0 ≤ NP) (hNT : 0 ≤ NT) (hNB2 : 0 ≤ NB2) (s : ℕ) :
    Tendsto (fun k : ℕ => a0 * k * E2 (c₁ * k) +
      NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) *
        (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k)))) +
      (nk θ k : ℝ) * NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
        (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1))) +
      ((nk θ k - (k + s) : ℕ) : ℝ) * NB2 * (4 * E2 ((1 + η / 2) * k))) atTop (𝓝 0) := by
  set g := E2 (-(η / 2))
  have hg : 1 < g := one_lt_E2 (by linarith)
  have hgk := tendsto_pow_atTop_atTop_of_one_lt hg
  have t1 : Tendsto (fun k : ℕ => a0 * k * E2 (c₁ * k)) atTop (𝓝 0) :=
    (tendsto_poly_E2 hc₁ a0 0).congr fun k => by ring
  have e2 : ∀ᶠ k : ℕ in atTop, c₀ * θ * g ^ k ≥ 1 + c₀ * (2 + NP * (θ + 1)) :=
    (hgk.eventually_ge_atTop ((1 + c₀ * (2 + NP * (θ + 1))) / (c₀ * θ))).mono fun k hk => by
      rw [div_le_iff₀ (by positivity)] at hk; linarith
  have t2 : Tendsto (fun k : ℕ => NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) *
      (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k))))) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_nat 1 one_pos).const_mul NT
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hlim
    filter_upwards [e2, eventually_ge_atTop (max 1 s)] with k hk hks
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hks
    have hsk : (s : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hks
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hNT
    rcases X_ge (c := 0) (B := NP * ((θ + 1) * k)) (s := s) hθ.le hη1 (nk_ge θ k) with h | h
    · have h' : θ * k * g ^ k - (k + s + NP * ((θ + 1) * k)) ≤
          E2 ((1 - η / 2) * k) * (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k)) := by
        simpa using h
      have : (k : ℝ) ≤ c₀ * (θ * k * g ^ k - (k + s + NP * ((θ + 1) * k))) := by nlinarith
      nlinarith
    · exfalso; have : (0 : ℝ) ≤ NP * ((θ + 1) * k) := by positivity
      linarith
  have e3 : ∀ᶠ k : ℕ in atTop, c₀ / 2 * θ * g ^ k ≥ 2 + c₀ / 2 * (3 + NP * (θ + 1)) :=
    (hgk.eventually_ge_atTop ((2 + c₀ / 2 * (3 + NP * (θ + 1))) / (c₀ / 2 * θ))).mono
      fun k hk => by rw [div_le_iff₀ (by positivity)] at hk; linarith
  have t3 : Tendsto (fun k : ℕ => (nk θ k : ℝ) * NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
      (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1)))) atTop (𝓝 0) := by
    have hr : 2 * Real.exp (-2) < 1 := by
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      rw [Real.exp_neg]
      rw [mul_inv_lt_iff₀ (Real.exp_pos 2)]; linarith
    have hlim := ((tendsto_self_mul_const_pow_of_lt_one (by positivity) hr).const_mul (θ * NT)).add
      ((tendsto_exp_neg_nat 2 two_pos).const_mul NT)
    rw [mul_zero, mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hlim
    filter_upwards [e3, eventually_ge_atTop (max 1 s)] with k hk hks
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hks
    have hsk : (s : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hks
    have hX : Real.exp (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
        (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1))) ≤ Real.exp (-(2 * k)) := by
      refine Real.exp_le_exp.2 ?_
      rcases X_ge (c := 1) (B := NP * ((θ + 1) * k)) (s := s) hθ.le hη1 (nk_ge θ k) with h | h
      · have : 2 * (k : ℝ) ≤ c₀ / 2 * (θ * k * g ^ k - (k + s + NP * ((θ + 1) * k) + 1)) := by
          nlinarith
        nlinarith
      · exfalso; have : (0 : ℝ) ≤ NP * ((θ + 1) * k) := by positivity
        linarith
    have hn := nk_lt hθ.le k
    have e' : Real.exp (-(2 * k)) * 2 ^ k = (2 * Real.exp (-2)) ^ k := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_comm]; ring_nf
    calc (nk θ k : ℝ) * NT * Real.exp (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
          (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1)))
        ≤ (θ * k * 2 ^ k + 1) * NT * Real.exp (-(2 * k)) := by
          have := Real.exp_pos (-(c₀ * E2 ((1 - η / 2) * k) / 2 *
            (((nk θ k - (k + s) : ℕ) : ℝ) - NP * ((θ + 1) * k) - 1)))
          gcongr
      _ = θ * NT * (k * (2 * Real.exp (-2)) ^ k) + NT * Real.exp (-(2 * k)) := by
          rw [← e']; ring
  have t4 : Tendsto (fun k : ℕ => ((nk θ k - (k + s) : ℕ) : ℝ) * NB2 *
      (4 * E2 ((1 + η / 2) * k))) atTop (𝓝 0) := by
    set h := E2 (η / 2)
    have hh0 := (E2_pos (η / 2)).le
    have hh1 : h < 1 := E2_lt_one (by linarith)
    have hlim := ((tendsto_self_mul_const_pow_of_lt_one hh0 hh1).const_mul (4 * NB2 * θ)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hh0 hh1).const_mul (4 * NB2))
    rw [mul_zero, mul_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun k => by
      have := E2_pos ((1 + η / 2) * k); positivity) (Eventually.of_forall fun k => ?_) hlim
    have hn := nk_lt hθ.le k
    have hO := cast_sub_le (nk θ k) (k + s)
    have hE : E2 ((1 + η / 2) * k) = E2 k * h ^ k := by
      rw [show (1 + η / 2) * (k : ℝ) = k + η / 2 * k by ring, E2_add, E2_mul_nat]
    have hE1 : E2 k * 2 ^ k = 1 := E2_one_nat k
    have hEk : E2 k ≤ 1 := by
      have := E2_mono (Nat.cast_nonneg k : (0 : ℝ) ≤ k); unfold E2 at this ⊢; simpa using this
    have hEp := E2_pos (k : ℝ)
    have hhk : 0 ≤ h ^ k := pow_nonneg hh0 k
    calc ((nk θ k - (k + s) : ℕ) : ℝ) * NB2 * (4 * E2 ((1 + η / 2) * k))
        ≤ (θ * k * 2 ^ k + 1) * NB2 * (4 * (E2 k * h ^ k)) := by
          rw [hE]; gcongr; linarith
      _ = 4 * NB2 * θ * (k * h ^ k) * (E2 k * 2 ^ k) + 4 * NB2 * (E2 k * h ^ k) := by ring
      _ ≤ 4 * NB2 * θ * (k * h ^ k) * 1 + 4 * NB2 * (1 * h ^ k) := by
          rw [hE1]; gcongr
      _ = _ := by ring
  have := ((t1.add t2).add t3).add t4
  simpa only [add_zero] using this

/-- **The bound of `lemmaBC` tends to `0`.** -/
theorem boundBC_tendsto {θ ε η : ℝ} (hp : ParC e θ ε η) (hη1 : η ≤ 1) :
    Tendsto (fun k => BoundBC e θ ε η (nk θ k) k) atTop (𝓝 0) := by
  have hθ := hp.θpos
  have hε := hp.εpos
  have hη : 0 < η := by
    have h1 := hp.εη
    have : 0 < ((parts e.d).card + (Pi e.d).card + (2 : ℝ) ^ Fintype.card ι) * ε := by
      have := parts_card_pos e.d; positivity
    linarith
  set s := Fintype.card ι
  set NP : ℝ := ((Pi e.d).card : ℝ) + (2 : ℝ) ^ s
  have hNP : 0 ≤ NP := by positivity
  -- the Chebyshev part
  have tC0 : Tendsto (fun k : ℕ => ChebB e.d θ ε k) atTop (𝓝 0) := by
    have hB := boundB_tendsto hp.par hη1
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hB
    · unfold ChebB; positivity
    · unfold BoundB
      have : 0 ≤ Bexpr e.d θ (nk θ k) k (c1 e.d θ) ((Pi e.d).card * ((θ + 1) * k))
          ((1 - η / 2) * k) ((1 + η / 2) * k) := Bexpr_nonneg (by positivity)
      linarith
  have tC1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ s * ((θ + 1) * k / (ε * k / 2) ^ 2))
      atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat ((2 : ℝ) ^ s * (θ + 1) * 4 / ε ^ 2)
    refine h.congr' ((eventually_ge_atTop 1).mono fun k hk => ?_)
    have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
    field_simp
    ring
  have tG := genB_tendsto (θ := θ) (η := η) (c₀ := c0C ι / 2) (c₁ := c1 e.d θ) (NP := NP)
    (NT := ((TriC e θ).card : ℝ)) (NB2 := ((BadC e θ).card : ℝ))
    (a0 := NP * (θ + 1) * ((2 : ℝ) ^ s + (Pi e.d).card + 2 * (parts e.d).card))
    hθ hη hη1 (by have := c0C_pos (ι := ι); positivity) (c1_pos hθ) hNP
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) s
  have := (tC0.add tC1).add tG
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  have hE : ∀ a b x : ℝ, Real.exp (-(a * b / 2 * x)) = Real.exp (-(a / 2 * b * x)) :=
    fun a b x => by congr 1; ring
  have hE4 : ∀ a b x : ℝ, Real.exp (-(a * b / 4 * x)) = Real.exp (-(a / 2 * b / 2 * x)) :=
    fun a b x => by congr 1; ring
  unfold BoundBC BexprC ChebC BC
  rw [hE, hE4]
  simp only [NP, s]
  ring

end Modal.S227C
