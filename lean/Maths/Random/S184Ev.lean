import Maths.Random.S184Clu

/-!
# S184, part 7: the sizes for large `n`

With `A = 1 + ∑ |a_c|`, `B = 2 + A`, `K = 2^{A+1} + 2`, eventually every size is at least `1`,
at most `κ_t (L + 1)`, `n 2^{-k_t} ≤ K L`, `2 k_t² ≤ n`; a critical point has its window
(`β_t ∈ (2^{a_t}, 2^{a_t+1}]`, `L - log₂ L - A ≤ k_t ≤ L`), and a leaf has `⌈L⌉` or `⌊β_Y L⌋`
points (section 1 of the book's proof).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- The constant `A = 1 + ∑ |a_c|`. -/
noncomputable def s184Aa (a : Fin m → ℝ) : ℝ := 1 + ∑ c, |a c|

lemma s184_abs_le_A (a : Fin m → ℝ) (c : Fin m) : |a c| + 1 ≤ s184Aa a := by
  unfold s184Aa
  have := Finset.single_le_sum (f := fun c => |a c|) (fun c _ => abs_nonneg _) (mem_univ c)
  linarith

lemma s184_A_pos (a : Fin m → ℝ) : 1 ≤ s184Aa a := by
  unfold s184Aa; have := Finset.sum_nonneg fun c (_ : c ∈ univ) => abs_nonneg (a c); linarith

/-- The facts about the sizes at one `n`. -/
structure S184Facts (sc : S184Scheme m) (a : Fin m → ℝ) (n : ℕ) : Prop where
  n1 : 1 ≤ n
  L2 : 2 ≤ s059L n
  k1 : ∀ t, 1 ≤ s184k sc a n t
  kκ : ∀ t, (s184k sc a n t : ℝ) ≤ s184κ sc a t * (s059L n + 1)
  kK : ∀ t, (s184k sc a n t : ℝ) ≤ (2 : ℝ) ^ s184Aa a * (s059L n + 1)
  nx : ∀ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤ ((2 : ℝ) ^ (s184Aa a + 1) + 2) * s059L n
  k2n : ∀ t, 2 * s184k sc a n t ^ 2 ≤ n
  crit_k : ∀ t, sc.Crit t → s184k sc a n t = s184kc (a t) n
  crit_β : ∀ t, sc.Crit t → (2 : ℝ) ^ a t < s184β a t n ∧ s184β a t n ≤ (2 : ℝ) ^ (a t + 1)
  crit_L : ∀ t, sc.Crit t → (s184k sc a n t : ℝ) ≤ s059L n ∧
    s059L n - s184k sc a n t ≤ Real.logb 2 (s059L n) + s184Aa a
  crit_nx : ∀ t, sc.Crit t → (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t = s184β a t n * s059L n
  leaf_nx : ∀ t, ¬ sc.Crit t → (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤ 2
  leaf1 : ∀ t, ¬ sc.Crit t → s184β a (sc.par t) n < 1 →
    s059L n ≤ s184k sc a n t ∧ (s184k sc a n t : ℝ) < s059L n + 1
  leaf2 : ∀ t, ¬ sc.Crit t → 1 ≤ s184β a (sc.par t) n →
    (s184k sc a n t : ℝ) ≤ s184β a (sc.par t) n * s059L n ∧
      s184β a (sc.par t) n * s059L n - 1 ≤ s184k sc a n t

/-- The source of a leaf is critical. -/
lemma s184_crit_par {sc : S184Scheme m} {t : Fin m} (ht : ¬ sc.Crit t) : t ≠ sc.s ∧
    sc.Crit (sc.par t) := by
  have h1 : t ≠ sc.s := fun h => ht (Or.inl h)
  exact ⟨h1, Or.inr ⟨t, h1, rfl⟩⟩

lemma s184_β_pos {a : Fin m → ℝ} {t : Fin m} {n : ℕ} (h : (2 : ℝ) ^ a t < s184β a t n) :
    0 < s184β a t n := lt_of_le_of_lt (by positivity) h

/-- **The sizes for large `n`.** -/
theorem s184_facts (sc : S184Scheme m) (a : Fin m → ℝ) : ∀ᶠ n in atTop, S184Facts sc a n := by
  set A := s184Aa a with hA
  have hA1 : 1 ≤ A := s184_A_pos a
  have hw : ∀ᶠ n in atTop, ∀ t, 1 ≤ n ∧ 1 ≤ s184kc (a t) n ∧
      (s184kc (a t) n : ℝ) ≤ s059L n ∧
      s059L n - Real.logb 2 (s059L n) - a t - 1 ≤ s184kc (a t) n ∧
      (2 : ℝ) ^ a t * s059L n < n * (1 / 2 : ℝ) ^ s184kc (a t) n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s184kc (a t) n ≤ (2 : ℝ) ^ (a t + 1) * s059L n :=
    Filter.eventually_all.2 fun t => s184_window (a t)
  have hsm := s062_ev_small 2 (b := 1) one_pos (8 * (2 : ℝ) ^ (2 * A)) (c := 1) one_pos
  filter_upwards [hw, hsm, s059_tendsto_L.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n hwn hsmn hL2 hn
  set L := s059L n with hL
  have hL0 : 0 < L := by linarith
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
  -- critical points
  have hcrit : ∀ t, sc.Crit t → s184k sc a n t = s184kc (a t) n := fun t h => by
    simp [s184k, h]
  have hβdef : ∀ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184kc (a t) n = s184β a t n * L := fun t => by
    unfold s184β; rw [← hL]; field_simp
  have hβw : ∀ t, (2 : ℝ) ^ a t < s184β a t n ∧ s184β a t n ≤ (2 : ℝ) ^ (a t + 1) := by
    intro t
    obtain ⟨-, -, -, -, h1, h2⟩ := hwn t
    rw [hβdef] at h1 h2
    exact ⟨lt_of_mul_lt_mul_right h1 hL0.le, le_of_mul_le_mul_right h2 hL0⟩
  -- the leaf sizes
  have hleaf1 : ∀ t, ¬ sc.Crit t → s184β a (sc.par t) n < 1 → s184k sc a n t = ⌈L⌉₊ :=
    fun t h hb => by simp [s184k, h, hb, hL]
  have hleaf2 : ∀ t, ¬ sc.Crit t → 1 ≤ s184β a (sc.par t) n →
      s184k sc a n t = ⌊s184β a (sc.par t) n * L⌋₊ :=
    fun t h hb => by simp [s184k, h, not_lt.2 hb, hL]
  have hκ1 : ∀ t, 1 ≤ s184κ sc a t := fun t => by
    unfold s184κ; split_ifs
    · exact le_refl _
    · exact le_max_left _ _
  have hκA : ∀ t, s184κ sc a t ≤ (2 : ℝ) ^ A := fun t => by
    unfold s184κ; split_ifs
    · exact h2A1
    · exact max_le h2A1 (h2A _)
  -- facts for every point, without `2 k² ≤ n`
  have main : ∀ t, 1 ≤ s184k sc a n t ∧
      (s184k sc a n t : ℝ) ≤ s184κ sc a t * (L + 1) ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤ ((2 : ℝ) ^ (A + 1) + 2) * L ∧
      (¬ sc.Crit t → (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤ 2) := by
    intro t
    by_cases hc : sc.Crit t
    · obtain ⟨-, hk1, hkL, -, -, h2⟩ := hwn t
      rw [hcrit t hc]
      refine ⟨hk1, ?_, ?_, fun h => absurd hc h⟩
      · have : s184κ sc a t = 1 := by simp [s184κ, hc]
        rw [this]; linarith
      · refine h2.trans ?_
        exact mul_le_mul_of_nonneg_right ((h2A t).trans hAK) hL0.le
    · obtain ⟨-, hY⟩ := s184_crit_par hc
      have hκ : s184κ sc a t = max 1 ((2 : ℝ) ^ (a (sc.par t) + 1)) := by simp [s184κ, hc]
      by_cases hb : s184β a (sc.par t) n < 1
      · rw [hleaf1 t hc hb]
        have hc1 := Nat.le_ceil L
        have hc2 := Nat.ceil_lt_add_one hL0.le
        have hnx : (n : ℝ) * (1 / 2 : ℝ) ^ ⌈L⌉₊ ≤ 1 := by
          rw [hhalfN]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        refine ⟨Nat.one_le_iff_ne_zero.2 fun h => by rw [h] at hc1; push_cast at hc1; linarith,
          ?_, ?_, fun _ => by linarith⟩
        · rw [hκ]; nlinarith [le_max_left (1 : ℝ) ((2 : ℝ) ^ (a (sc.par t) + 1))]
        · have : (1 : ℝ) ≤ ((2 : ℝ) ^ (A + 1) + 2) * L := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 1) := by positivity
            nlinarith
          linarith
      · push Not at hb
        rw [hleaf2 t hc hb]
        set β := s184β a (sc.par t) n
        have hβL : 2 ≤ β * L := by nlinarith
        have hf1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ β * L)
        have hf2 := Nat.lt_floor_add_one (β * L)
        have hnx : (n : ℝ) * (1 / 2 : ℝ) ^ ⌊β * L⌋₊ ≤ 2 := by
          rw [hhalfN]
          have : (2 : ℝ) ^ (L - (⌊β * L⌋₊ : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          rwa [Real.rpow_one] at this
        refine ⟨Nat.one_le_iff_ne_zero.2 fun h => by rw [h] at hf2; push_cast at hf2; linarith,
          ?_, ?_, fun _ => hnx⟩
        · rw [hκ]
          have := (hβw (sc.par t)).2
          have h3 : β * L ≤ (2 : ℝ) ^ (a (sc.par t) + 1) * (L + 1) := by nlinarith
          have h4 := le_max_right (1 : ℝ) ((2 : ℝ) ^ (a (sc.par t) + 1))
          nlinarith
        · have : (2 : ℝ) ≤ ((2 : ℝ) ^ (A + 1) + 2) * L := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 1) := by positivity
            nlinarith
          linarith
  have hkK : ∀ t, (s184k sc a n t : ℝ) ≤ (2 : ℝ) ^ A * (L + 1) := fun t =>
    (main t).2.1.trans (mul_le_mul_of_nonneg_right (hκA t) (by linarith))
  refine ⟨hn, hL2, fun t => (main t).1, fun t => (main t).2.1, hkK, fun t => (main t).2.2.1,
    fun t => ?_, hcrit, fun t _ => hβw t, fun t hc => ?_, fun t hc => ?_,
    fun t hc => (main t).2.2.2 hc, fun t hc hb => ?_, fun t hc hb => ?_⟩
  · -- `2 k² ≤ n`
    have h1 := hkK t
    have hk0 : (0 : ℝ) ≤ s184k sc a n t := Nat.cast_nonneg _
    have h2 : (2 * s184k sc a n t ^ 2 : ℝ) ≤ 8 * ((2 : ℝ) ^ A) ^ 2 * L ^ 2 := by
      have : (s184k sc a n t : ℝ) ^ 2 ≤ ((2 : ℝ) ^ A * (L + 1)) ^ 2 :=
        pow_le_pow_left₀ hk0 h1 2
      have hL1 : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have : ((2 : ℝ) ^ A) ^ 2 * (L + 1) ^ 2 ≤ ((2 : ℝ) ^ A) ^ 2 * (4 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      nlinarith
    have h3 : 8 * ((2 : ℝ) ^ A) ^ 2 * L ^ 2 ≤ n := by
      have e : ((2 : ℝ) ^ A) ^ 2 = (2 : ℝ) ^ (2 * A) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
      rw [e]
      have : 8 * (2 : ℝ) ^ (2 * A) * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) ≤ 1 := hsmn
      have e2 : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
      rw [e2] at this
      have : 8 * (2 : ℝ) ^ (2 * A) * L ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rwa [mul_inv_le_iff₀ hn0, one_mul] at this
    have : ((2 * s184k sc a n t ^ 2 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · -- the window bounds of a critical point
    obtain ⟨-, -, hkL, hlo, -, -⟩ := hwn t
    rw [hcrit t hc, ← hL]
    refine ⟨hkL, ?_⟩
    have := s184_abs_le_A a t
    have := le_abs_self (a t)
    linarith
  · rw [hcrit t hc, ← hL]; exact hβdef t
  · rw [hleaf1 t hc hb, ← hL]
    exact ⟨Nat.le_ceil L, Nat.ceil_lt_add_one hL0.le⟩
  · rw [hleaf2 t hc hb, ← hL]
    have hβL : 0 ≤ s184β a (sc.par t) n * L := by nlinarith
    have := Nat.lt_floor_add_one (s184β a (sc.par t) n * L)
    exact ⟨Nat.floor_le hβL, by linarith⟩

end Modal.Random
