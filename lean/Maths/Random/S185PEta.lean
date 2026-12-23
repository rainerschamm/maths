import Maths.Random.S185PFirst

/-!
# S185P, part 3: the parts of a group are large

Monograph chapter 6 (`\stno{185}`), statement file `185-determined-schemes-with-leaf-groups.md`.

For the sizes `s185pk` every group `g` (`r_g ≥ 2`, a leaf) has at least `r_g (L + G) - 1`
points, so every part has at least `L + G - 2` points and
`η = n ∑_g r_g 2^{-⌊k_g / r_g⌋} ≤ 4 R̄ 2^{-G} = 4 R̄ / L → 0` (`s185p_eta_tendsto`); and every
cluster has at least `r_g` points (`s185p_r_le_k`). (The book's size `⌈r L⌉` gives parts of
`L - 2` points and only `η = O(r)`; see `S185PDefs`.)
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- A group has at least `r (L + G) - 1` points. -/
lemma s185p_group_ge {sc : S184Scheme m} {a : Fin m → ℝ} {r : Fin m → ℕ} {n : ℕ}
    (F : S185PFacts sc a r n) {g : Fin m} (hc : ¬ sc.Crit g) :
    (r g : ℝ) * (s059L n + s185pG n) - 1 ≤ s185pk sc a r n g := by
  by_cases hb : s184β a (sc.par g) n * s059L n < (r g : ℝ) * (s059L n + s185pG n)
  · have := (F.leafA g hc hb).1; linarith
  · push Not at hb
    have := (F.leafB g hc hb).2; linarith

/-- **`η → 0`** for the sizes `s185pk`. -/
theorem s185p_eta_tendsto (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ)
    (hr1 : ∀ g, 1 ≤ r g) (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g) :
    Tendsto (fun n => s185η (1 - 1 / 2) r (s185pk sc a r n) n) atTop (𝓝 0) := by
  have hLinv : Tendsto (fun n : ℕ => 4 * s185pR r * (s059L n)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp s059_tendsto_L).const_mul (4 * s185pR r)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLinv
    (Eventually.of_forall fun n => s185_η_nonneg (by norm_num) _ _ _) ?_
  filter_upwards [s185p_facts sc a r hr1] with n F
  set L := s059L n with hL
  set G := s185pG n with hG
  have hL0 : 0 < L := by linarith [F.L2]
  have hn1 := F.n1
  -- `n 2^{-(L + G - 2)} = 4 / L`
  have hkey : (n : ℝ) * (2 : ℝ) ^ (-(L + G - 2)) = 4 * L⁻¹ := by
    rw [← s059_two_pow_L hn1, ← Real.rpow_add (by norm_num)]
    have e : L + -(L + G - 2) = 2 - G := by ring
    rw [← hL, e, Real.rpow_sub (by norm_num), hG, s185pG, Real.rpow_logb (by norm_num)
      (by norm_num) hL0]
    norm_num; ring
  unfold s185η
  calc ∑ g, (if 2 ≤ r g then (n : ℝ) * r g * (1 - 1 / 2 : ℝ) ^ (s185pk sc a r n g / r g)
        else 0)
      ≤ ∑ g, (r g : ℝ) * (4 * L⁻¹) := by
        refine Finset.sum_le_sum fun g _ => ?_
        split_ifs with h2
        · have hc := hr g h2
          set K := s185pk sc a r n g
          set N := K / r g
          set R : ℝ := ((r g : ℕ) : ℝ) with hR
          have hR2 : (2 : ℝ) ≤ R := by rw [hR]; exact_mod_cast h2
          have hKN : (K : ℝ) ≤ R * (N + 1) := by
            have h := Nat.div_add_mod K (r g)
            have hm := Nat.mod_lt K (show 0 < r g by omega)
            have : K ≤ r g * (N + 1) := by
              change K ≤ r g * (K / r g + 1)
              rw [Nat.mul_add, Nat.mul_one]
              omega
            rw [hR]; exact_mod_cast this
          have hK := s185p_group_ge F hc
          have hN : L + G - 2 ≤ (N : ℝ) := by
            have h1 : R * (L + G) - 1 ≤ R * (N + 1) := by rw [hR]; linarith
            have h2 : R * (L + G - 2) ≤ R * N := by nlinarith
            exact le_of_mul_le_mul_left h2 (by linarith)
          have hpow : (1 - 1 / 2 : ℝ) ^ N ≤ (2 : ℝ) ^ (-(L + G - 2)) := s062_half_pow_le hN
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          calc (n : ℝ) * (r g : ℝ) * (1 - 1 / 2 : ℝ) ^ N
              = (r g : ℝ) * ((n : ℝ) * (1 - 1 / 2 : ℝ) ^ N) := by ring
            _ ≤ (r g : ℝ) * ((n : ℝ) * (2 : ℝ) ^ (-(L + G - 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hn0)
                  (Nat.cast_nonneg _)
            _ = _ := by rw [hkey]
        · have : (0 : ℝ) ≤ (r g : ℝ) * (4 * L⁻¹) := by positivity
          exact this
    _ = 4 * s185pR r * L⁻¹ := by
        rw [← Finset.sum_mul, s185pR]; ring

/-- Eventually every cluster of `𝓕̂` has at least `r` points. -/
lemma s185p_r_le_k (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ) (hr1 : ∀ g, 1 ≤ r g)
    (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g) :
    ∀ᶠ n in atTop, ∀ g, r g ≤ s185pk sc a r n g := by
  filter_upwards [s185p_facts sc a r hr1] with n F g
  by_cases h2 : 2 ≤ r g
  · have hK := s185p_group_ge F (hr g h2)
    have hL := F.L2
    have hG := F.hG0
    have hR : (2 : ℝ) ≤ r g := by exact_mod_cast h2
    have : (r g : ℝ) ≤ s185pk sc a r n g := by nlinarith
    exact_mod_cast this
  · have := F.k1 g
    have := hr1 g
    omega

end Modal.Random
