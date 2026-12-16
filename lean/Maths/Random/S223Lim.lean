import Maths.Random.S223Rest

/-!
# S223: the ratio bound as a function of `k` alone, and its limit

`Rmaj s N₂ θ₁ θ₂ δ k` bounds `E[Y²]/E[Y]²` for every `n` in the window
`θ₁ k 2^k ≤ n ≤ θ₂ k 2^k` once `k` is large (`CondR`), and `Rmaj → 1` (`Rmaj_tendsto`).
Here `δ > 0` is such that `f(θ) = 1 + ln θ - λθ - N₂ ln 2 ≥ 2δ` on `[θ₁, θ₂]` (the book's (H3)).
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-- The majorant of the ratio. -/
noncomputable def Rmaj (s N2 : ℕ) (θ₁ θ₂ δ : ℝ) (k : ℕ) : ℝ :=
  (exp (4 * θ₂ * k * (1 / 2) ^ k) * (1 + 2 ^ (s + 2) * (1 / 2) ^ k / θ₁) ^ s +
    exp (4 * θ₂) * 2 ^ (s + 1) * (2 * (2 ^ s * (4 / (θ₁ * k)))) +
    2 * (exp 1 * 2 ^ s * Kc s θ₁ ^ s * θ₂ ^ N2 * ((k : ℝ) ^ (1 + s + N2) * exp (-δ) ^ k))) /
  (1 - 2 * (k + s) * (1 / 2) ^ k)

/-- The conditions on `k` (all hold for large `k`). -/
structure CondR (s : ℕ) (θ₁ θ₂ δ : ℝ) (k : ℕ) : Prop where
  c : 2 ^ (s + 2) ≤ θ₁ * k ^ 2
  x : 2 ^ s * (4 / (θ₁ * k)) ≤ 1 / 2
  y : 8 * θ₂ * k ^ 4 * (1 / 2 : ℝ) ^ k ≤ 1 / 2
  t1 : (1 / 2 : ℝ) ^ k ≤ 1 / 4
  t2 : (1 / 2 : ℝ) ^ k ≤ θ₁ / 2
  t3 : (2 / θ₁ + 4 * θ₂) * (1 / 2) ^ k ≤ δ
  b : 2 * (k + s) * (1 / 2 : ℝ) ^ k ≤ 1 / 2

variable {n k : ℕ} {θ₁ θ₂ δ : ℝ}

/-- **The ratio at one size.** -/
theorem Rr_le (hw : Win (ι := ι) θ₁ θ₂ n k)
    (hf : ∀ θ, θ₁ ≤ θ → θ ≤ θ₂ → 2 * δ ≤ fH3 d θ)
    (hc : CondR (Fintype.card ι) θ₁ θ₂ δ k) :
    Rr d n k ≤ Rmaj (Fintype.card ι) d.N2 θ₁ θ₂ δ k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hks : ((k + s : ℕ) : ℝ) ≤ 2 * k := hw.ks_le
  have hθ₂ : 0 ≤ θ₂ := by
    have := hw.low; have := hw.up; have := hw.pos
    have : 0 ≤ θ₁ * k := by positivity
    nlinarith
  -- the condition `y`
  have hy : ((k + s : ℕ) : ℝ) * n * ((1 / 2 : ℝ) ^ k) ^ 2 * 2 ^ LL k ≤ 1 / 2 := by
    have hL : (2 : ℝ) ^ LL k ≤ 4 * k ^ 2 := LL_le hw.k1
    have hup := hw.up
    calc ((k + s : ℕ) : ℝ) * n * t ^ 2 * 2 ^ LL k = ((k + s : ℕ) : ℝ) * (n * t) * t * 2 ^ LL k :=
          by ring
      _ ≤ (2 * k) * (θ₂ * k) * t * (4 * k ^ 2) := by gcongr
      _ = 8 * θ₂ * k ^ 4 * t := by ring
      _ ≤ 1 / 2 := hc.y
  have hsum := sumTm_le (d := d) hw hc.c hc.x hy
  have hR := Rest_le (d := d) hw hf hc.t1 hc.t2 hc.t3
  have hpow : ((k + s : ℕ) : ℝ) ^ s ≤ (2 * k) ^ s := pow_le_pow_left₀ (by positivity) hks s
  have hK0 : 0 ≤ Kc s θ₁ := by unfold Kc; have := hw.pos; positivity
  have hR' : Rest d θ₁ n k ≤ exp 1 * 2 ^ s * Kc s θ₁ ^ s * θ₂ ^ d.N2 *
      ((k : ℝ) ^ (1 + s + d.N2) * exp (-δ) ^ k) := by
    refine hR.trans ?_
    have e : exp (-(δ * k)) = exp (-δ) ^ k := by rw [← Real.exp_nat_mul]; ring_nf
    rw [e]
    calc exp 1 * k * ((k + s : ℕ) : ℝ) ^ s * Kc s θ₁ ^ s * (θ₂ * k) ^ d.N2 * exp (-δ) ^ k
        ≤ exp 1 * k * (2 * k) ^ s * Kc s θ₁ ^ s * (θ₂ * k) ^ d.N2 * exp (-δ) ^ k := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  -- the denominator
  have hpok : 1 - t ≤ pok d k := by
    have := mul_le_of_le_one_right ht0.le (lam_le_one (d := d))
    unfold pok; linarith
  have hden : 1 - 2 * (k + s) * t ≤ pok d k ^ (2 * (k + s)) := by
    have h1 : 1 + ((2 * (k + s) : ℕ) : ℝ) * (-t) ≤ (1 + -t) ^ (2 * (k + s)) :=
      one_add_mul_le_pow (by linarith [hc.t1]) _
    have h2 : (1 - t) ^ (2 * (k + s)) ≤ pok d k ^ (2 * (k + s)) :=
      pow_le_pow_left₀ (by linarith [hc.t1]) hpok _
    push_cast at h1
    rw [← sub_eq_add_neg] at h1
    linarith
  have hden0 : 0 < 1 - 2 * (k + s) * t := by linarith [hc.b]
  have hnum0 : 0 ≤ ∑ i ∈ range (k + 1), Tm d n k i :=
    Finset.sum_nonneg fun i _ => Tm_nonneg n k i hw.k1
  unfold Rr Rmaj
  calc (∑ i ∈ range (k + 1), Tm d n k i) / pok d k ^ (2 * (k + s))
      ≤ (∑ i ∈ range (k + 1), Tm d n k i) / (1 - 2 * (k + s) * t) :=
        div_le_div_of_nonneg_left hnum0 hden0 hden
    _ ≤ _ := by
        gcongr
        linarith

/-! ## The limit -/

lemma tendsto_t : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma tendsto_kt (m : ℕ) : Tendsto (fun k : ℕ => (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by rw [abs_of_pos (by norm_num)]; norm_num)

lemma tendsto_inv_k (c : ℝ) : Tendsto (fun k : ℕ => c / k) atTop (𝓝 0) := by
  have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul c
  rw [mul_zero] at this
  exact this.congr fun k => by ring

lemma Rmaj_tendsto (s N2 : ℕ) {θ₁ θ₂ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (Rmaj s N2 θ₁ θ₂ δ) atTop (𝓝 1) := by
  have h1 := tendsto_kt 1
  simp only [pow_one] at h1
  have ht := tendsto_t
  -- first term → 1
  have hA : Tendsto (fun k : ℕ => exp (4 * θ₂ * k * (1 / 2) ^ k) *
      (1 + 2 ^ (s + 2) * (1 / 2) ^ k / θ₁) ^ s) atTop (𝓝 1) := by
    have e1 : Tendsto (fun k : ℕ => exp (4 * θ₂ * k * (1 / 2) ^ k)) atTop (𝓝 1) := by
      have := (h1.const_mul (4 * θ₂))
      rw [mul_zero] at this
      have h := (continuous_exp.tendsto 0).comp this
      rw [exp_zero] at h
      exact h.congr fun k => by simp only [Function.comp]; ring_nf
    have e2 : Tendsto (fun k : ℕ => (1 + 2 ^ (s + 2) * (1 / 2) ^ k / θ₁) ^ s) atTop (𝓝 1) := by
      have := ((ht.const_mul (2 ^ (s + 2))).div_const θ₁).const_add 1
      rw [mul_zero, zero_div, add_zero] at this
      have h := this.pow s
      rw [one_pow] at h
      exact h.congr fun k => by ring
    simpa using e1.mul e2
  -- second term → 0
  have hB : Tendsto (fun k : ℕ => exp (4 * θ₂) * 2 ^ (s + 1) *
      (2 * (2 ^ s * (4 / (θ₁ * k))))) atTop (𝓝 0) := by
    have := (tendsto_inv_k (4 / θ₁)).const_mul (exp (4 * θ₂) * 2 ^ (s + 1) * (2 * 2 ^ s))
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    by_cases hk : (k : ℝ) = 0
    · simp [hk]
    by_cases hθ : θ₁ = 0
    · simp [hθ]
    field_simp
  -- third term → 0
  have hC : Tendsto (fun k : ℕ => 2 * (exp 1 * 2 ^ s * Kc s θ₁ ^ s * θ₂ ^ N2 *
      ((k : ℝ) ^ (1 + s + N2) * exp (-δ) ^ k))) atTop (𝓝 0) := by
    have hr : |exp (-δ)| < 1 := by
      rw [abs_of_pos (exp_pos _)]; exact by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (1 + s + N2) hr).const_mul
      (2 * (exp 1 * 2 ^ s * Kc s θ₁ ^ s * θ₂ ^ N2))
    rw [mul_zero] at this
    exact this.congr fun k => by ring
  -- the denominator → 1
  have hD : Tendsto (fun k : ℕ => 1 - 2 * ((k : ℝ) + s) * (1 / 2) ^ k) atTop (𝓝 1) := by
    have := ((h1.const_mul 2).add (ht.const_mul (2 * (s : ℝ))))
    rw [mul_zero, mul_zero, add_zero] at this
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    rw [sub_zero] at h
    exact h.congr fun k => by ring
  have := ((hA.add hB).add hC).div hD one_ne_zero
  rw [add_zero, add_zero, div_one] at this
  exact this.congr fun k => rfl

/-- The conditions hold for large `k`. -/
lemma condR_eventually (s : ℕ) {θ₁ θ₂ δ : ℝ} (hθ₁ : 0 < θ₁) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, CondR s θ₁ θ₂ δ k := by
  have ht := tendsto_t
  have h1 := tendsto_kt 1
  simp only [pow_one] at h1
  have h4 := tendsto_kt 4
  have hk := tendsto_natCast_atTop_atTop (R := ℝ)
  have e1 : ∀ᶠ k : ℕ in atTop, max 1 (2 ^ (s + 2) / θ₁) ≤ (k : ℝ) := hk.eventually_ge_atTop _
  have e2 : ∀ᶠ k : ℕ in atTop, 2 ^ s * 4 / θ₁ / k ≤ 1 / 2 :=
    (tendsto_inv_k (2 ^ s * 4 / θ₁)).eventually (ge_mem_nhds (by norm_num))
  have e3 : ∀ᶠ k : ℕ in atTop, 8 * θ₂ * ((k : ℝ) ^ 4 * (1 / 2) ^ k) ≤ 1 / 2 := by
    have := h4.const_mul (8 * θ₂)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have e4 : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k ≤ min (1 / 4) (θ₁ / 2) :=
    ht.eventually (ge_mem_nhds (by positivity))
  have e5 : ∀ᶠ k : ℕ in atTop, (2 / θ₁ + 4 * θ₂) * (1 / 2 : ℝ) ^ k ≤ δ := by
    have := ht.const_mul (2 / θ₁ + 4 * θ₂)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds hδ)
  have e6 : ∀ᶠ k : ℕ in atTop, 2 * ((k : ℝ) * (1 / 2) ^ k) + 2 * s * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    have := (h1.const_mul 2).add (ht.const_mul (2 * (s : ℝ)))
    rw [mul_zero, mul_zero, add_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [e1, e2, e3, e4, e5, e6] with k hk1 hk2 hk3 hk4 hk5 hk6
  have hkk1 : (1 : ℝ) ≤ k := le_trans (le_max_left _ _) hk1
  have hkk2 : 2 ^ (s + 2) / θ₁ ≤ (k : ℝ) := le_trans (le_max_right _ _) hk1
  refine ⟨?_, ?_, ?_, le_trans hk4 (min_le_left _ _), le_trans hk4 (min_le_right _ _), hk5, ?_⟩
  · rw [div_le_iff₀ hθ₁] at hkk2
    have : (k : ℝ) * θ₁ ≤ k * θ₁ * k := le_mul_of_one_le_right (by positivity) hkk1
    nlinarith
  · have hk0 : (0 : ℝ) < k := by linarith
    calc (2 : ℝ) ^ s * (4 / (θ₁ * k)) = 2 ^ s * 4 / θ₁ / k := by field_simp
      _ ≤ 1 / 2 := hk2
  · linarith
  · linarith

end Modal.S223
