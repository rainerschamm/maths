import Maths.Random.S224B2

/-!
# S224: the constants and the limits along `n_k = ⌈θ k 2^k⌉`

* `exists_eta`, `exists_par`: genericity gives a margin `η > 0`, and a suitable `ε`;
* `muN_close`: the means of the classes are within `1` of `θ ω'(π) k`;
* `boundB_tendsto`: the bound of Lemma B tends to `0` along `n_k`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset Filter Topology
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-- The sizes `⌈θ k 2^k⌉`. -/
noncomputable def nk (θ : ℝ) (k : ℕ) : ℕ := ⌈θ * k * 2 ^ k⌉₊

lemma nk_ge (θ : ℝ) (k : ℕ) : θ * k * 2 ^ k ≤ nk θ k := Nat.le_ceil _

lemma nk_lt {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) : (nk θ k : ℝ) < θ * k * 2 ^ k + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-! ## The constants -/

lemma exists_eta {θ : ℝ} (hg : Generic d θ) :
    ∃ η > 0, ∀ K M, K.Nonempty → K ⊆ parts d → M ⊆ Pi d → η ≤ |del d θ K M - 1| := by
  classical
  set P := (univ : Finset (Finset (ι → Bool) × Finset (ι → Bool))).filter
    fun KM => KM.1.Nonempty ∧ KM.1 ⊆ parts d ∧ KM.2 ⊆ Pi d
  have hne : P.Nonempty := ⟨(parts d, ∅), mem_filter.2 ⟨mem_univ _,
    ⟨_, zero_mem_parts d⟩, subset_rfl, empty_subset _⟩⟩
  set f : Finset (ι → Bool) × Finset (ι → Bool) → ℝ := fun KM => |del d θ KM.1 KM.2 - 1|
  obtain ⟨KM₀, hKM₀, hmin⟩ := Finset.exists_min_image P f hne
  obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hKM₀).2
  refine ⟨f KM₀, abs_pos.2 (sub_ne_zero.2 (hg _ _ h1 h2 h3)), fun K M h1 h2 h3 => ?_⟩
  exact hmin (K, M) (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)

lemma eta_le_one {θ η : ℝ}
    (h : ∀ K M, K.Nonempty → K ⊆ parts d → M ⊆ Pi d → η ≤ |del d θ K M - 1|) : η ≤ 1 := by
  have := h (parts d) ∅ ⟨_, zero_mem_parts d⟩ subset_rfl (empty_subset _)
  have hq := parts_card_pos d
  simp only [del, wM_empty, mul_zero, add_zero, div_self hq.ne'] at this
  simpa using this

lemma exists_par {θ : ℝ} (hθ : 0 < θ) (hg : Generic d θ) :
    ∃ ε η, Par d θ ε η ∧ η ≤ 1 := by
  obtain ⟨η, hη, hgen⟩ := exists_eta hg
  have hq := parts_card_pos d
  set q : ℝ := ((parts d).card : ℝ)
  set NP : ℝ := ((Pi d).card : ℝ)
  have hNP : 0 ≤ NP := Nat.cast_nonneg _
  set ε := min (min 1 (1 / (2 * q))) (min (θ / (2 * 4 ^ Fintype.card ι)) (η / 2 / (q + NP)))
  have hqN : 0 < q + NP := by linarith
  refine ⟨ε, η, ⟨hθ, ?_, ?_, ?_, ?_, ?_, hgen⟩, eta_le_one hgen⟩
  · exact lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · have : ε ≤ η / 2 / (q + NP) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hqN] at this; linarith

/-! ## Elementary limits -/

lemma E2_add (a b : ℝ) : E2 (a + b) = E2 a * E2 b := by
  unfold E2; rw [← Real.exp_add]; ring_nf

lemma E2_mul_nat (c : ℝ) (k : ℕ) : E2 (c * k) = E2 c ^ k := by
  unfold E2; rw [← Real.exp_natCast_mul]; ring_nf

lemma E2_lt_one {c : ℝ} (hc : 0 < c) : E2 c < 1 := by
  unfold E2
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  calc Real.exp (-(c * Real.log 2)) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

lemma one_lt_E2 {c : ℝ} (hc : c < 0) : 1 < E2 c := by
  unfold E2
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ < Real.exp (-(c * Real.log 2)) := Real.exp_lt_exp.2 (by nlinarith)

lemma E2_one_nat (k : ℕ) : E2 k * 2 ^ k = 1 := by
  rw [← half_pow_eq, ← mul_pow]; norm_num

lemma tendsto_poly_E2 {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    Tendsto (fun k : ℕ => (a * k + b) * E2 (c * k)) atTop (𝓝 0) := by
  have h0 := (E2_pos c).le
  have h1 := E2_lt_one hc
  have t1 := (tendsto_self_mul_const_pow_of_lt_one h0 h1).const_mul a
  have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b
  have := t1.add t2
  simp only [mul_zero, add_zero] at this
  refine this.congr fun k => ?_
  rw [E2_mul_nat]; ring

/-! ## The means of the classes -/

lemma muN_close {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, ∀ π, |muN d (nk θ k) k π - θ * w d π * k| ≤ 1 := by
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
  filter_upwards [e1, e2] with k hk1 hk2 π
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl0 := lam_nonneg (d := d)
  have hl1 := lam_le_one (d := d)
  have hw0 := w_nonneg (d := d) π
  have hw1 := w_le (d := d) π
  have hpok : pok d k = 1 - t * d.lam := rfl
  have hpk : 1 / 2 ≤ pok d k := by
    rw [hpok]
    have : t * d.lam ≤ (θ + 1) * (k * t) + (s + 1) * t := by
      have : t * d.lam ≤ t := by nlinarith
      have : 0 ≤ (θ + 1) * (k * t) := by positivity
      nlinarith
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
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
  have hmu : muN d (nk θ k) k π = w d π * (A / pok d k) := by
    unfold muN; simp only [A, t]; ring
  rw [hmu]
  have hpos : 0 < pok d k := by linarith
  have key : |A / pok d k - θ * k| ≤ 1 := by
    rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_one hpos, hpok]
    have h1 : |A - θ * k * (1 - t * d.lam)| ≤ |A - θ * k| + θ * k * t := by
      have e : A - θ * k * (1 - t * d.lam) = (A - θ * k) + θ * k * t * d.lam := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (by positivity)]
      have : 0 ≤ θ * k * t := by positivity
      nlinarith
    have h2 : |A - θ * k| ≤ (k + s + 1) * t := by
      rw [abs_le]; constructor <;> nlinarith
    have : (k + s + 1) * t + θ * k * t ≤ 1 - t * d.lam := by
      have : t * d.lam ≤ t := by nlinarith
      nlinarith
    rw [show A - (1 - t * d.lam) * (θ * k) = A - θ * k * (1 - t * d.lam) by ring]
    linarith
  calc |w d π * (A / pok d k) - θ * w d π * k| = w d π * |A / pok d k - θ * k| := by
        rw [← abs_of_nonneg hw0, ← abs_mul, abs_of_nonneg hw0]; ring_nf
    _ ≤ 1 * 1 := mul_le_mul hw1 key (abs_nonneg _) zero_le_one
    _ = 1 := by ring

end Modal.S224
