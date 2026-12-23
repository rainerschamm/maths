import Maths.Random.S185Good

/-!
# S185P, part 1: Theorem 185 in all regimes, the sizes

Monograph chapter 6 (`\stno{185}`, Theorem 6.51), statement file
`185-determined-schemes-with-leaf-groups.md`.

The frame `𝓕̂` (every leaf group merged into one leaf, as in `S185`) has a plain scheme `sc`; the
point `t` of `𝓕̂` stands for `r t ≥ 1` points of `𝓕`. With `L = log₂ n` and `G = log₂ L`
(`s185pG`):

* a critical point `t` gets the size of Theorem 184, `s184kc (a t) n`;
* a leaf `t` with source `Y` gets `⌈r_t (L + G)⌉` points if `β_Y(n) L < r_t (L + G)`, and
  `⌊β_Y(n) L⌋` otherwise (`s185pk`).

The book takes `⌈r L⌉` when `β_Y < r` and `⌊β_Y L⌋` otherwise. The extra `r G = r log₂ L` points
make every part of a group have at least `L + G - 2` points, so that the part requirements fail
with probability `O(r/L) → 0` (instead of the book's constant factor `e^{-4r}`); then the
second moment of Theorem 184 applies unchanged. The extra points cost only `O(log L)` in the
exponent, which is absorbed in the error term.

The exponent with leaf groups (`s185pPhi`): the book's `Φ` with `ℓ(β_Y)` replaced by
`ℓ_r(β_Y) = r (1 + ln(β_Y / r)) - β_Y` for `β_Y < r` and `0` otherwise (`s185pell`). The bounds of
the overlap constant (`s185pκ`): `1` for critical points, `max(r_t, 2^{a_Y + 1})` for a leaf `t`
with source `Y` (the book's `κ_X = max(r, 2^{a_Y+1})`).

`s185p_facts`: the facts about the sizes for large `n` (the analogue of `s184_facts`).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- `G = log₂ L`. -/
noncomputable def s185pG (n : ℕ) : ℝ := Real.logb 2 (s059L n)

/-- **The sizes**: Theorem 184's for critical points; `⌈r (L + G)⌉` or `⌊β_Y L⌋` for a leaf. -/
noncomputable def s185pk (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ) (n : ℕ)
    (t : Fin m) : ℕ :=
  if sc.Crit t then s184kc (a t) n
  else if s184β a (sc.par t) n * s059L n < (r t : ℝ) * (s059L n + s185pG n)
    then ⌈(r t : ℝ) * (s059L n + s185pG n)⌉₊
    else ⌊s184β a (sc.par t) n * s059L n⌋₊

/-- The bounds of the overlap constant: `1` for a critical point, `max(r_t, 2^{a_Y+1})` for a
leaf `t` with source `Y`. -/
noncomputable def s185pκ (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ) (t : Fin m) : ℝ :=
  if sc.Crit t then 1 else max (r t : ℝ) ((2 : ℝ) ^ (a (sc.par t) + 1))

/-- `ℓ_r(β) = r (1 + ln(β/r)) - β` for `β < r`, `0` otherwise. -/
noncomputable def s185pell (r : ℕ) (β : ℝ) : ℝ :=
  if β < r then r * (1 + Real.log (β / r)) - β else 0

/-- **The exponent with leaf groups.** -/
noncomputable def s185pPhi (sc : S184Scheme m) (r : Fin m → ℕ) (β : Fin m → ℝ) : ℝ :=
  (1 + Real.log (β sc.s)) +
    ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
    ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then s185pell (r t) (β (sc.par t)) else 0) -
    ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0)

/-- `R̄ = ∑ r_g` (at least every `r_g`). -/
noncomputable def s185pR (r : Fin m → ℕ) : ℝ := ∑ g, (r g : ℝ)

/-- The constant of the size bound: `k_t ≤ Kk (L + 1)`. -/
noncomputable def s185pKk (a : Fin m → ℝ) (r : Fin m → ℕ) : ℝ :=
  2 * (s185pR r + (2 : ℝ) ^ s184Aa a)

lemma s185p_r_le_R (r : Fin m → ℕ) (g : Fin m) : (r g : ℝ) ≤ s185pR r := by
  unfold s185pR
  exact Finset.single_le_sum (f := fun g => (r g : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (mem_univ g)

lemma s185p_R_nonneg (r : Fin m → ℕ) : 0 ≤ s185pR r :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- The facts about the sizes at one `n`. -/
structure S185PFacts (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ) (n : ℕ) : Prop where
  n1 : 1 ≤ n
  L2 : 2 ≤ s059L n
  hG0 : 0 ≤ s185pG n
  hGL : s185pG n + 1 ≤ s059L n / 2
  k1 : ∀ t, 1 ≤ s185pk sc a r n t
  kκ : ∀ t, (s185pk sc a r n t : ℝ) ≤ s185pκ sc a r t * (s059L n + s185pG n + 1)
  kK : ∀ t, (s185pk sc a r n t : ℝ) ≤ s185pKk a r * (s059L n + 1)
  nx : ∀ t, (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t ≤
    ((2 : ℝ) ^ (s184Aa a + 1) + 2) * s059L n
  k2n : ∀ t, 2 * s185pk sc a r n t ^ 2 ≤ n
  crit_k : ∀ t, sc.Crit t → s185pk sc a r n t = s184kc (a t) n
  crit_β : ∀ t, sc.Crit t → (2 : ℝ) ^ a t < s184β a t n ∧ s184β a t n ≤ (2 : ℝ) ^ (a t + 1)
  crit_L : ∀ t, sc.Crit t → (s185pk sc a r n t : ℝ) ≤ s059L n ∧
    s059L n - s185pk sc a r n t ≤ Real.logb 2 (s059L n) + s184Aa a
  crit_nx : ∀ t, sc.Crit t → (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t = s184β a t n * s059L n
  leaf_nx : ∀ t, ¬ sc.Crit t → (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t ≤ 2
  leafA : ∀ t, ¬ sc.Crit t →
    s184β a (sc.par t) n * s059L n < (r t : ℝ) * (s059L n + s185pG n) →
    (r t : ℝ) * (s059L n + s185pG n) ≤ s185pk sc a r n t ∧
      (s185pk sc a r n t : ℝ) < (r t : ℝ) * (s059L n + s185pG n) + 1
  leafB : ∀ t, ¬ sc.Crit t →
    (r t : ℝ) * (s059L n + s185pG n) ≤ s184β a (sc.par t) n * s059L n →
    (s185pk sc a r n t : ℝ) ≤ s184β a (sc.par t) n * s059L n ∧
      s184β a (sc.par t) n * s059L n - 1 ≤ s185pk sc a r n t

/-- **The sizes for large `n`.** -/
theorem s185p_facts (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ) (hr1 : ∀ g, 1 ≤ r g) :
    ∀ᶠ n in atTop, S185PFacts sc a r n := by
  set A := s184Aa a with hA
  have hA1 : 1 ≤ A := s184_A_pos a
  set Kk := s185pKk a r with hKk
  have hw : ∀ᶠ n in atTop, ∀ t, 1 ≤ n ∧ 1 ≤ s184kc (a t) n ∧
      (s184kc (a t) n : ℝ) ≤ s059L n ∧
      s059L n - Real.logb 2 (s059L n) - a t - 1 ≤ s184kc (a t) n ∧
      (2 : ℝ) ^ a t * s059L n < n * (1 / 2 : ℝ) ^ s184kc (a t) n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s184kc (a t) n ≤ (2 : ℝ) ^ (a t + 1) * s059L n :=
    Filter.eventually_all.2 fun t => s184_window (a t)
  have hsm := s062_ev_small 2 (b := 1) one_pos (8 * Kk ^ 2) (c := 1) one_pos
  filter_upwards [hw, hsm, s059_tendsto_L.eventually_ge_atTop 2, eventually_ge_atTop 1,
    s184_ev_logb 1] with n hwn hsmn hL2 hn hGLe
  set L := s059L n with hL
  set G := s185pG n with hG
  have hL0 : 0 < L := by linarith
  have hG0 : 0 ≤ G := Real.logb_nonneg (by norm_num) (by linarith)
  have hGL' : G + 1 ≤ L / 2 := hGLe.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hhalf : ∀ x : ℝ, (n : ℝ) * (1 / 2 : ℝ) ^ x = (2 : ℝ) ^ (L - x) := fun x => by
    rw [s059_half_rpow, hnL, ← Real.rpow_add (by norm_num)]; ring_nf
  have hhalfN : ∀ k : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (L - k) := fun k => by
    rw [← hhalf, ← Real.rpow_natCast]
  have h2A : ∀ c, (2 : ℝ) ^ (a c + 1) ≤ (2 : ℝ) ^ A := fun c =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [s184_abs_le_A a c, le_abs_self (a c)])
  have h2A1 : (1 : ℝ) ≤ (2 : ℝ) ^ A := Real.one_le_rpow (by norm_num) (by linarith)
  have hAK : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (A + 1) + 2 := by
    have : (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (A + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hR0 := s185p_R_nonneg r
  have hcrit : ∀ t, sc.Crit t → s185pk sc a r n t = s184kc (a t) n := fun t h => by
    simp [s185pk, h]
  have hβdef : ∀ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184kc (a t) n = s184β a t n * L := fun t => by
    unfold s184β; rw [← hL]; field_simp
  have hβw : ∀ t, (2 : ℝ) ^ a t < s184β a t n ∧ s184β a t n ≤ (2 : ℝ) ^ (a t + 1) := by
    intro t
    obtain ⟨-, -, -, -, h1, h2⟩ := hwn t
    rw [hβdef] at h1 h2
    exact ⟨lt_of_mul_lt_mul_right h1 hL0.le, le_of_mul_le_mul_right h2 hL0⟩
  have hleafA : ∀ t, ¬ sc.Crit t → s184β a (sc.par t) n * L < (r t : ℝ) * (L + G) →
      s185pk sc a r n t = ⌈(r t : ℝ) * (L + G)⌉₊ :=
    fun t h hb => by simp only [s185pk, h, ↓reduceIte]; exact ite_eq_left hb
  have hleafB : ∀ t, ¬ sc.Crit t → (r t : ℝ) * (L + G) ≤ s184β a (sc.par t) n * L →
      s185pk sc a r n t = ⌊s184β a (sc.par t) n * L⌋₊ :=
    fun t h hb => by simp only [s185pk, h, ↓reduceIte]; exact ite_eq_right (not_lt.2 hb)
  have hκA : ∀ t, s185pκ sc a r t ≤ s185pR r + (2 : ℝ) ^ A := fun t => by
    unfold s185pκ; split_ifs
    · linarith
    · exact max_le (by linarith [s185p_r_le_R r t]) (by linarith [h2A (sc.par t)])
  -- facts for every point, without `2 k² ≤ n`
  have main : ∀ t, 1 ≤ s185pk sc a r n t ∧
      (s185pk sc a r n t : ℝ) ≤ s185pκ sc a r t * (L + G + 1) ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t ≤ ((2 : ℝ) ^ (A + 1) + 2) * L ∧
      (¬ sc.Crit t → (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t ≤ 2) := by
    intro t
    by_cases hc : sc.Crit t
    · obtain ⟨-, hk1, hkL, -, -, h2⟩ := hwn t
      rw [hcrit t hc]
      refine ⟨hk1, ?_, ?_, fun h => absurd hc h⟩
      · have : s185pκ sc a r t = 1 := by simp [s185pκ, hc]
        rw [this]; linarith
      · refine h2.trans ?_
        exact mul_le_mul_of_nonneg_right ((h2A t).trans hAK) hL0.le
    · have hκ : s185pκ sc a r t = max (r t : ℝ) ((2 : ℝ) ^ (a (sc.par t) + 1)) := by
        simp [s185pκ, hc]
      have hr : (1 : ℝ) ≤ r t := by exact_mod_cast hr1 t
      have hκr := le_max_left (r t : ℝ) ((2 : ℝ) ^ (a (sc.par t) + 1))
      have hκ2 := le_max_right (r t : ℝ) ((2 : ℝ) ^ (a (sc.par t) + 1))
      have hrLG : L ≤ (r t : ℝ) * (L + G) := by nlinarith
      have hK2 : (2 : ℝ) ≤ ((2 : ℝ) ^ (A + 1) + 2) * L := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 1) := by positivity
        nlinarith
      by_cases hb : s184β a (sc.par t) n * L < (r t : ℝ) * (L + G)
      · rw [hleafA t hc hb]
        have hc1 := Nat.le_ceil ((r t : ℝ) * (L + G))
        have hc2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (r t : ℝ) * (L + G))
        have hnx : (n : ℝ) * (1 / 2 : ℝ) ^ ⌈(r t : ℝ) * (L + G)⌉₊ ≤ 1 := by
          rw [hhalfN]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        refine ⟨Nat.one_le_iff_ne_zero.2 fun h => by rw [h] at hc1; push_cast at hc1; linarith,
          ?_, by linarith, fun _ => by linarith⟩
        rw [hκ]
        have : (r t : ℝ) * (L + G) + 1 ≤ (r t : ℝ) * (L + G + 1) := by nlinarith
        nlinarith
      · push Not at hb
        rw [hleafB t hc hb]
        set β := s184β a (sc.par t) n
        have hf1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ β * L)
        have hf2 := Nat.lt_floor_add_one (β * L)
        have hnx : (n : ℝ) * (1 / 2 : ℝ) ^ ⌊β * L⌋₊ ≤ 2 := by
          rw [hhalfN]
          have : (2 : ℝ) ^ (L - (⌊β * L⌋₊ : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rwa [Real.rpow_one] at this
        refine ⟨Nat.one_le_iff_ne_zero.2 fun h => by rw [h] at hf2; push_cast at hf2; linarith,
          ?_, by linarith, fun _ => hnx⟩
        rw [hκ]
        have := (hβw (sc.par t)).2
        have h3 : β * L ≤ (2 : ℝ) ^ (a (sc.par t) + 1) * (L + G + 1) := by
          have h4 : β * L ≤ (2 : ℝ) ^ (a (sc.par t) + 1) * L :=
            mul_le_mul_of_nonneg_right this hL0.le
          have h5 : (2 : ℝ) ^ (a (sc.par t) + 1) * L ≤
              (2 : ℝ) ^ (a (sc.par t) + 1) * (L + G + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        nlinarith
  have hkK : ∀ t, (s185pk sc a r n t : ℝ) ≤ Kk * (L + 1) := fun t => by
    have h1 := (main t).2.1
    have h2 := hκA t
    have hκ0 : 0 ≤ s185pκ sc a r t := by
      unfold s185pκ; split_ifs
      · norm_num
      · exact le_trans (Nat.cast_nonneg _) (le_max_left _ _)
    have h3 : s185pκ sc a r t * (L + G + 1) ≤ (s185pR r + (2 : ℝ) ^ A) * (2 * (L + 1)) :=
      mul_le_mul h2 (by linarith) (by linarith) (by positivity)
    rw [hKk, s185pKk]; nlinarith
  refine ⟨hn, hL2, hG0, hGL', fun t => (main t).1, fun t => (main t).2.1, hkK,
    fun t => (main t).2.2.1, fun t => ?_, hcrit, fun t _ => hβw t, fun t hc => ?_,
    fun t hc => ?_, fun t hc => (main t).2.2.2 hc, fun t hc hb => ?_, fun t hc hb => ?_⟩
  · -- `2 k² ≤ n`
    have h1 := hkK t
    have hk0 : (0 : ℝ) ≤ s185pk sc a r n t := Nat.cast_nonneg _
    have hKk0 : 0 ≤ Kk := by rw [hKk, s185pKk]; positivity
    have h2 : (2 * s185pk sc a r n t ^ 2 : ℝ) ≤ 8 * Kk ^ 2 * L ^ 2 := by
      have : (s185pk sc a r n t : ℝ) ^ 2 ≤ (Kk * (L + 1)) ^ 2 :=
        pow_le_pow_left₀ hk0 h1 2
      have hL1 : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have : Kk ^ 2 * (L + 1) ^ 2 ≤ Kk ^ 2 * (4 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      nlinarith
    have h3 : 8 * Kk ^ 2 * L ^ 2 ≤ n := by
      have : 8 * Kk ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) ≤ 1 := hsmn
      have e2 : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
      rw [e2] at this
      have : 8 * Kk ^ 2 * L ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rwa [mul_inv_le_iff₀ hn0, one_mul] at this
    have : ((2 * s185pk sc a r n t ^ 2 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · obtain ⟨-, -, hkL, hlo, -, -⟩ := hwn t
    rw [hcrit t hc, ← hL]
    refine ⟨hkL, ?_⟩
    have := s184_abs_le_A a t
    have := le_abs_self (a t)
    linarith
  · rw [hcrit t hc, ← hL]; exact hβdef t
  · rw [hleafA t hc hb]
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by
      have : (1 : ℝ) ≤ r t := by exact_mod_cast hr1 t
      positivity)⟩
  · rw [hleafB t hc hb]
    have hβL : 0 ≤ s184β a (sc.par t) n * L := by
      have : (0 : ℝ) ≤ (r t : ℝ) * (L + G) := by positivity
      linarith
    have := Nat.lt_floor_add_one (s184β a (sc.par t) n * L)
    exact ⟨Nat.floor_le hβL, by linarith⟩

end Modal.Random
