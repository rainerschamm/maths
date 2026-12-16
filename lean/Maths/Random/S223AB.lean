import Maths.Random.S223Scheme
import Maths.Statements.S211

/-!
# S223: parts (a) and (b) of the criterion, and the consequences for the logics

For abstract data `d` with `WF d` and `τ = (col r, Tcomp small)`:

* `s223_sizes`: for any sizes `n_k` with `θ₁ k 2^k ≤ n_k ≤ θ₂ k 2^k` eventually,
  `P(𝒢_{n_k} realises τ) → 1`;
* `exists_window`: (H3) at `θ` and `θ m_e ≠ 1` give an interval `[θ₁, θ₂] ∋ θ` (interior) on which
  (H3) holds at the endpoints and `θ m_e` stays on the same side of `1`;
* `s223a`: along `n_k = ⌈θ k 2^k⌉`, `P(realises) → 1` (the book's (a));
* `s223b`: if the hypotheses hold on `[θ₁, θ₂]` with `θ₂ > 2θ₁`, `P(realises) → 1` along all `n`
  (the book's (b)).

`Pn_neg_hat3`: `P_n(¬τ̂) = P(𝒢_n does not realise τ)`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-- Realising `τ` on the random frame. -/
def RealisesE (τ : T3) {n : ℕ} (E : Config n) : Prop :=
  ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (rel E) V w = τ

lemma prob_not_realisesE (τ : T3) (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ¬ RealisesE τ E) =
      pr (1 / 2) (fun x : St n => ¬ RealisesX τ x) := by
  rw [prob_eq_pr]; rfl

/-- `P_n(¬τ̂)` is the probability that `𝒢_n` does not realise `τ`. -/
lemma Pn_neg_hat3 (τ : T3) (n : ℕ) :
    Pn (1 / 2) n (Formula.neg (hat3 τ)) = pr (1 / 2) (fun x : St n => ¬ RealisesX τ x) := by
  rw [← prob_not_realisesE]
  unfold Pn
  congr 1
  funext E
  simp only [RealisesE, ValidOn, sat_neg, sat_hat3, not_exists]

/-- **Sizes in the window.** -/
theorem s223_sizes (hwf : d.WF) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hf1 : 0 < fH3 d θ₁) (hf2 : 0 < fH3 d θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < d.me * θ₁) ∨ (small = true ∧ θ₂ * d.me < 1))
    (nk : ℕ → ℕ) (hnk : ∀ᶠ k : ℕ in atTop, θ₁ * k * 2 ^ k ≤ nk k ∧ (nk k : ℝ) ≤ θ₂ * k * 2 ^ k) :
    Tendsto (fun k => pr (1 / 2) (fun x : St (nk k) =>
      ¬ RealisesX (d.col d.r, d.Tcomp small) x)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hev⟩ := s223_window hwf h0 h12 hf1 hf2 hreg
  refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hg
  filter_upwards [hev, hnk] with k hk hn
  exact hk (nk k) hn.1 hn.2

/-- `fH3` is continuous at every `θ > 0`. -/
lemma fH3_continuousAt {θ : ℝ} (hθ : 0 < θ) : ContinuousAt (fH3 d) θ := by
  unfold fH3
  have := Real.continuousAt_log hθ.ne'
  fun_prop (disch := exact hθ.ne')

/-- **(H3) and (H2) at a point give a window.** -/
lemma exists_window {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ) (hme : 0 < d.me)
    (hne : θ * d.me ≠ 1) :
    ∃ θ₁ θ₂, 0 < θ₁ ∧ θ₁ < θ ∧ θ < θ₂ ∧ 0 < fH3 d θ₁ ∧ 0 < fH3 d θ₂ ∧
      (1 < θ * d.me → 1 < d.me * θ₁) ∧ (θ * d.me < 1 → θ₂ * d.me < 1) := by
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 (fH3_continuousAt (d := d) hθ) _ hf
  set ε := min (min η θ) (|θ * d.me - 1| / d.me) / 2 with hεdef
  have hgap : 0 < |θ * d.me - 1| := abs_pos.2 (sub_ne_zero.2 hne)
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεη : ε < η := by
    rw [hεdef]; have := min_le_left (min η θ) (|θ * d.me - 1| / d.me)
    have := min_le_left η θ; linarith
  have hεθ : ε < θ := by
    rw [hεdef]; have := min_le_left (min η θ) (|θ * d.me - 1| / d.me)
    have := min_le_right η θ; linarith
  have hεg : ε * d.me < |θ * d.me - 1| := by
    have h1 : ε ≤ |θ * d.me - 1| / d.me / 2 := by
      rw [hεdef]; have := min_le_right (min η θ) (|θ * d.me - 1| / d.me); linarith
    have : ε * d.me ≤ |θ * d.me - 1| / 2 := by
      calc ε * d.me ≤ |θ * d.me - 1| / d.me / 2 * d.me := mul_le_mul_of_nonneg_right h1 hme.le
        _ = |θ * d.me - 1| / 2 := by field_simp
    linarith
  have pos : ∀ y, |y - θ| < η → 0 < fH3 d y := fun y hy => by
    have := hball (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    have := neg_abs_le (fH3 d y - fH3 d θ)
    linarith
  refine ⟨θ - ε, θ + ε, by linarith, by linarith, by linarith,
    pos _ (by rw [show θ - ε - θ = -ε by ring, abs_neg, abs_of_pos hε]; exact hεη),
    pos _ (by rw [show θ + ε - θ = ε by ring, abs_of_pos hε]; exact hεη), fun h => ?_,
    fun h => ?_⟩
  · rw [abs_of_pos (by linarith)] at hεg; nlinarith
  · rw [abs_of_neg (by linarith)] at hεg; nlinarith

/-- **(a)**: along `n_k = ⌈θ k 2^k⌉`, `P(𝒢_{n_k} realises τ) → 1`, where `small` is `θ m_e < 1`. -/
theorem s223a (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ) (hne : θ * d.me ≠ 1) :
    Tendsto (fun k : ℕ => pr (1 / 2) (fun x : St ⌈θ * k * 2 ^ k⌉₊ =>
      ¬ RealisesX (d.col d.r, d.Tcomp (decide (θ * d.me < 1))) x)) atTop (𝓝 0) := by
  have hme : 0 < d.me := by
    rw [me_eq]; exact lt_of_lt_of_le (by positivity) (shareP_ge _ hwf.me_pos)
  obtain ⟨θ₁, θ₂, h0, h1, h2, hf1, hf2, hL, hS⟩ := exists_window (d := d) hθ hf hme hne
  have hreg : (decide (θ * d.me < 1) = false ∧ 1 < d.me * θ₁) ∨
      (decide (θ * d.me < 1) = true ∧ θ₂ * d.me < 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨by simpa using h, hS h⟩
    · exact Or.inl ⟨by simpa using h.le, hL h⟩
  refine s223_sizes hwf h0 (by linarith) hf1 hf2 hreg _ ?_
  -- the sizes lie in the window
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
      _ ≤ ⌈θ * k * 2 ^ k⌉₊ := Nat.le_ceil _
  · have hc : (⌈θ * k * 2 ^ k⌉₊ : ℝ) < θ * k * 2 ^ k + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ (θ₂ - θ) * (k * 2 ^ k) := by
      rw [div_le_iff₀ (by linarith)] at hk1; linarith
    nlinarith

/-- **(b)**: if the hypotheses hold on `[θ₁, θ₂]` with `θ₂ > 2θ₁`, `P(𝒢_n realises τ) → 1`. -/
theorem s223b (hwf : d.WF) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hf1 : 0 < fH3 d θ₁) (hf2 : 0 < fH3 d θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < d.me * θ₁) ∨ (small = true ∧ θ₂ * d.me < 1)) :
    Tendsto (fun n : ℕ => pr (1 / 2) (fun x : St n =>
      ¬ RealisesX (d.col d.r, d.Tcomp small) x)) atTop (𝓝 0) := by
  classical
  obtain ⟨g, hg, hev⟩ := s223_window hwf h0 (by linarith) hf1 hf2 hreg
  -- `k(n)`: the largest `k ≤ n` with `θ₁ k 2^k ≤ n`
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
  -- the upper end of the window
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
    -- `k(n) + 1` fails
    have hlt : (n : ℝ) < θ₁ * (kn n + 1) * 2 ^ (kn n + 1) := by
      by_contra hc
      push_neg at hc
      by_cases hkn : kn n + 1 ≤ n
      · have := kn_ge hkn (by push_cast; exact hc)
        omega
      · -- `k(n) = n`
        have hk : kn n = n := le_antisymm (Nat.findGreatest_le n) (by omega)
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

end Modal.S223
