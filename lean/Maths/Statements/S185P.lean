import Maths.Random.S185PEta
import Maths.Statements.S185

/-!
# S185P (monograph chapter 6, `\stno{185}`, Theorem 6.51): leaf groups in every regime

Statement file `185-determined-schemes-with-leaf-groups.md`.

**Theorem 185** (book). Let `p = 1/2`. Suppose `𝓕` has a determined scheme with leaf groups and
window starts with `Φ_min > 0` (exponent with leaf groups) and overlap constant `τ < 1` (with
each group as one cluster). Then the probability that a random frame has an `𝓕`-partition
tends to `1`.

## The Lean statement (`S185P`)

As `S185`, the scheme with leaf groups of `𝓕` (`RF'` on `Option (Fin m')`) is given through the
frame `𝓕̂` (`RF` on `Option (Fin m)`) with every group merged into one leaf, which has a plain
scheme `sc`; `π`, `idx`, `r` describe the blow-up (`r g` points of `𝓕` for the point `g` of
`𝓕̂`, twins with all arrows among them and loops). Now **without the restriction
`2^{a_Y} > r`** of `S185`:

* `hr`: a point standing for `r g ≥ 2` points is a leaf (a group);
* `hΦ`: eventually `φ₀ ≤ Φ_r(β(n))` (`s185pPhi`), the book's exponent with leaf groups, the
  Poisson term `ℓ_r(β_Y) = r(1 + ln(β_Y/r)) - β_Y` for `β_Y < r` and `0` otherwise
  (`s185pell`) once per group;
* `hτ`: the overlap constant of `𝓕̂` with the book's `κ_X = max(r, 2^{a_Y+1})` for a group
  (`s185pκ`; `1` for critical points, `max(1, 2^{a_Y+1})` for a single leaf).

Conclusion: `Modal.Present (1 / 2) RF'`. Limit only; no rate; no large points (`G = ∅`).

## Approach and differences from the book

The configurations are those of Theorem 184 for `𝓕̂`, the group being one cluster, with the
sizes `s185pk`: Theorem 184's for critical points, and for a leaf `t` with source `Y`
`⌈r_t (L + log₂ L)⌉` if `β_Y L < r_t (L + log₂ L)`, `⌊β_Y L⌋` otherwise. **This differs from
the book's `⌈r L⌉`** (for `β_Y < r`) by `r log₂ L` points: then every part of the group (by rank
mod `r`, `s185part`) has at least `L + log₂ L - 2` points, the part requirements cost
`1 - η` with `η ≤ 4 R̄ / L → 0` (Harris, `s185_pr_good_ge`; `s185p_eta_tendsto`), and the second
moment of Theorem 184 (`s184_present_half`, the far pairs by the overlap certificate with
`|P_X| ≤ κ_X (L + log₂ L + 1)`) applies unchanged. In the book the parts have about `L` points
and cost a constant factor `e^{-4r}`, and Lemmas C, D are redone with the part requirements;
here that is avoided. The first moment (`s185p_Elow_Phi`): the cluster of a group contributes
`C(n, k) 2^{-k k_Y} ≥ e^{k(1 + ln(β L / k)) - O(log L)}`, at least
`e^{L(r(1 + ln(β/r))) - O(log L)}` for `β < r` by the tangent inequality (`s185p_tangent`), so the extra points cost
`O(log L)` in the exponent and the exponent is the book's (Lemma B with `ℓ_r`, `s185p_regroup`). The
hypotheses are the book's: `Φ_min > 0` with `ℓ_r`, `τ < 1` with `κ_X = max(r, 2^{a_Y+1})`.

## Applications (`Maths/Random/S185PApp.lean`)

The four seven-point classes that `S185` leaves for the Poisson regime are present:
`s185p_present4294965183`, `s185p_present4294965245`, `s185p_present33621539775`,
`s185p_present33621539837` (window starts `A/8`, `Φ_r ≥ φ₀` at the 16 breakpoints by the
rational bound of `S185PRat`, which uses that `w ↦ ℓ_r(2^w)` is concave on the whole line;
overlap certificates by `decide`). Not covered: the three classes of Theorem 186 and the four of
Theorem 191 whose group is in the Poisson regime (`S186B`, `S191B_groups` have their own second
moments with the restriction `r < 2^{a_Y}`).

This contains `S185` (where `2^{a_Y} > r` makes `ℓ_r = 0`, though `S185` uses the sizes of
Theorem 184). Verified 22 December 2026 (AI session), not reviewed by a person; no `sorry`,
only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {m m' : ℕ}

/-- `L ≥ 0`. -/
lemma s185p_L_nonneg (n : ℕ) : 0 ≤ s059L n := by
  unfold s059L
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- **Theorem 185** (with `G = ∅`), in all regimes. -/
theorem S185P (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (a : Fin m → ℝ)
    (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s185pPhi sc r (fun t => s184β a t n)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hτ : S184Overlap RF sc.s (s185pκ sc a r) τ) :
    Modal.Present (1 / 2) RF' := by
  classical
  set A := s184Aa a with hAdef
  have hA1 : 1 ≤ A := s184_A_pos a
  set Kk := s185pKk a r with hKk
  have hKk0 : 0 ≤ Kk := by
    rw [hKk, s185pKk]; have := s185p_R_nonneg r; positivity
  set K₀ : ℝ := (m + 1) * ((2 : ℝ) ^ (A + 1) + 2 * Kk) + 2 with hK₀
  have h2A : (0 : ℝ) < (2 : ℝ) ^ (A + 1) := by positivity
  have hK₀0 : 0 < K₀ := by positivity
  set k : ℕ → Fin m → ℕ := fun n => s185pk sc a r n with hk
  set T : ℕ → ℕ := fun n => ∑ t, k n t with hT
  set R := s184R sc
  set ε : ℕ → ℝ := fun n => K₀ * s059L n / n with hε
  set ι₀ : ℕ → ℝ := fun n => (1 - ε n) ^ (R * T n) * (1 - ((R * T n : ℕ) : ℝ) * ε n) with hι₀
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set c : ℝ := (1 + τ) / 2 with hc
  set i₁ : ℕ → ℕ := fun n => ⌊ε₁ * s059L n⌋₊ with hi₁
  set i₂ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₂
  set D := fun n => s185D RF sc r n (k n) with hD
  set α : ℕ → ℕ := fun n => ∑ t, k n t * k n (sc.Y t) with hα
  have hF := s185p_facts sc a r hr1
  -- the total size
  have hTK : ∀ᶠ n in atTop, (T n : ℝ) ≤ K₀ * s059L n := by
    filter_upwards [hF] with n F
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have h1 : ∀ t, (k n t : ℝ) ≤ 2 * Kk * s059L n := fun t => by
      have h := F.kK t
      have : Kk * (s059L n + 1) ≤ Kk * (2 * s059L n) :=
        mul_le_mul_of_nonneg_left (by linarith) hKk0
      have e : (k n t : ℝ) = (s185pk sc a r n t : ℝ) := rfl
      rw [e]; linarith
    have : (T n : ℝ) ≤ m * (2 * Kk * s059L n) := by
      simp only [hT]; push_cast
      calc ∑ t, (k n t : ℝ) ≤ ∑ _t : Fin m, 2 * Kk * s059L n :=
            Finset.sum_le_sum fun t _ => h1 t
        _ = _ := by simp
    have hL0 : 0 ≤ s059L n := by linarith
    have hK : (m : ℝ) * (2 * Kk) ≤ K₀ := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 1) := by positivity
      rw [hK₀]; nlinarith
    have : (m : ℝ) * (2 * Kk * s059L n) ≤ K₀ * s059L n := by
      calc (m : ℝ) * (2 * Kk * s059L n) = (m * (2 * Kk)) * s059L n := by ring
        _ ≤ K₀ * s059L n := mul_le_mul_of_nonneg_right hK hL0
    linarith
  -- the requirements
  have hεr : ∀ᶠ n in atTop, ∀ t, (1 - 1 / 2 : ℝ) ^ k n t ≤ ε n := by
    filter_upwards [hF] with n F t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have h := F.nx t
    have hL0 : 0 ≤ s059L n := by linarith [F.L2]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hε]
    simp only
    rw [le_div_iff₀ hn0, mul_comm]
    have : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
      refine mul_le_mul_of_nonneg_right ?_ hL0
      have : (0 : ℝ) ≤ m * ((2 : ℝ) ^ (A + 1) + 2 * Kk) := by positivity
      rw [hK₀]; nlinarith
    exact h.trans this
  -- `R T ε → 0`
  have hRTε : Tendsto (fun n => ((R * T n : ℕ) : ℝ) * ε n) atTop (𝓝 0) := by
    have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos (R * K₀ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      have := s185p_L_nonneg n
      simp only [hε]; positivity
    · filter_upwards [hTK, eventually_ge_atTop 1] with n hTn hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
      rw [e2]
      simp only [hε]
      push_cast
      have hL0 := s185p_L_nonneg n
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have : (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) ≤ R * (K₀ * s059L n) * (K₀ * s059L n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTn hR0) (by positivity)
      calc (R : ℝ) * (T n : ℝ) * (K₀ * s059L n / n)
          = (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) * (n : ℝ)⁻¹ := by ring
        _ ≤ R * (K₀ * s059L n) * (K₀ * s059L n) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = R * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by ring
  have hε0 : ∀ n, 0 ≤ ε n := fun n => by
    have := s185p_L_nonneg n
    simp only [hε]; positivity
  have hεsmall : ∀ᶠ n in atTop, ε n ≤ 1 / 2 := by
    have hlim := s062_tendsto_L_pow 1 (b := 1) one_pos K₀
    filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hn hn1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn1]
    rw [e2, pow_one] at hn
    simp only [hε]
    calc K₀ * s059L n / n = K₀ * (s059L n * (n : ℝ)⁻¹) := by ring
      _ ≤ 1 / 2 := hn
  -- `ι → 1`
  have hι₀bd : ∀ᶠ n in atTop, (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2 ≤ ι₀ n ∧ ι₀ n ≤ 1 := by
    filter_upwards [hRTε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hεsmall]
      with n hn hεn
    have h0 : 0 ≤ 1 - ((R * T n : ℕ) : ℝ) * ε n := by linarith
    have h1 := one_sub_pow_ge (x := ε n) (by linarith) (R * T n)
    have h2 : (1 - ε n) ^ (R * T n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hε0 n])
    have h4 : 1 - ((R * T n : ℕ) : ℝ) * ε n ≤ 1 := by
      have : 0 ≤ ((R * T n : ℕ) : ℝ) * ε n := mul_nonneg (Nat.cast_nonneg _) (hε0 n)
      linarith
    simp only [hι₀]
    push_cast at h1 h0 h4 ⊢
    constructor
    · rw [sq]; exact mul_le_mul_of_nonneg_right h1 h0
    · calc (1 - ε n) ^ (R * T n) * (1 - (R : ℝ) * (T n : ℝ) * ε n) ≤ 1 * 1 :=
            mul_le_mul h2 h4 h0 zero_le_one
        _ = 1 := one_mul 1
  have hι₀lim : Tendsto ι₀ atTop (𝓝 1) := by
    have hlo : Tendsto (fun n => (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hRTε).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hι₀bd] with n h; exact h.1
    · filter_upwards [hι₀bd] with n h; exact h.2
  -- the cost of the part requirements: `ι = ι₀ (1 - η)`
  set η : ℕ → ℝ := fun n => s185η (1 - 1 / 2) r (k n) n with hη
  have hηlim : Tendsto η atTop (𝓝 0) := s185p_eta_tendsto sc a r hr1 hr
  set ι : ℕ → ℝ := fun n => ι₀ n * (1 - η n) with hι
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have := hι₀lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim)
    simpa using this
  have hιh : ∀ᶠ n in atTop, 1 / 2 ≤ ι n := hιlim.eventually (le_mem_nhds (by norm_num))
  have hT2 : ∀ᶠ n in atTop, ((T n : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (2 * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hTK, hlim, eventually_ge_atTop 1] with n hTn hs hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
    rw [e2] at hs
    have hb : 2 * K₀ ^ 2 * s059L n ^ 2 ≤ n := by
      have : 2 * K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rwa [mul_inv_le_iff₀ hn0, one_mul] at this
    have hT0 : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
    have : ((T n : ℕ) : ℝ) ^ 2 ≤ (K₀ * s059L n) ^ 2 := pow_le_pow_left₀ hT0 hTn 2
    nlinarith
  have hsmall : ∀ᶠ n : ℕ in atTop,
      4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2 ≤ 1 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (4 * m * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hF, hlim, hεr] with n F hs hrq
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2] at hs
    have hL0 := s185p_L_nonneg n
    have h1 : ∀ t, (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2 ≤
        K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ := by
      intro t
      have hx : (n : ℝ) * (1 / 2 : ℝ) ^ k n t ≤ K₀ * s059L n := by
        have := hrq t
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hε] at this
        simp only at this
        rw [le_div_iff₀ hn0] at this
        linarith
      have hx0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k n t := by positivity
      have : ((n : ℝ) * (1 / 2 : ℝ) ^ k n t) ^ 2 ≤ (K₀ * s059L n) ^ 2 :=
        pow_le_pow_left₀ hx0 hx 2
      calc (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2
          = ((n : ℝ) * (1 / 2 : ℝ) ^ k n t) ^ 2 * (n : ℝ)⁻¹ := by
            field_simp
        _ ≤ (K₀ * s059L n) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2
        ≤ 4 * ∑ _t : Fin m, K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h1 t) (by norm_num)
      _ = 4 * m * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by simp; ring
      _ ≤ 1 := hs
  -- `err ≤ φ L`
  have herr : ∀ φ : ℝ, 0 < φ → ∀ c₀ : ℝ, ∀ᶠ n in atTop,
      c₀ + m * s185perr a r (s059L n) ≤ φ * s059L n := by
    intro φ hφ c₀
    filter_upwards [s184_ev_sqrt (c₀ + m * (s184Aa a * s184Bb a + s184Bb a + 3 +
        2 * s185pR r * (2 : ℝ) ^ s184Aa a + Real.log (s185pKk a r + 1)))
      (m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a) +
        3 * s185pR r * (2 * s185pR r * (2 : ℝ) ^ s184Aa a))) hφ,
      s059_tendsto_L.eventually_ge_atTop 1] with n h hL1
    have := s185p_err_le a r hL1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  -- the first moment
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  have hE : Tendsto Elow atTop atTop := by
    have hlim : Tendsto (fun n : ℕ => 1 / 4 * Real.exp (φ₀ / 2 * s059L n)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp
        (s059_tendsto_L.const_mul_atTop (by positivity)))
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [hF, hιh, hT2, hsmall, hΦ, herr (φ₀ / 2) (by positivity) (2 * m + 1)]
      with n F hιn hTn hsn hΦn hen
    refine le_trans ?_ (s185p_Elow_Phi hsc hr1 F hιn hTn hsn)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hL0 := s185p_L_nonneg n
    have : φ₀ * s059L n ≤ s059L n * s185pPhi sc r (fun c => s184β a c n) := by nlinarith
    linarith
  have hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      Elow n ^ 2) atTop (𝓝 0) := by
    refine s184_Mid_tendsto (fun n => k n sc.s) i₁ i₂ Elow (c₁ := ε₁)
      (C := m * (s185pBb a r + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) hε₁0 (by
        have := s184_A_pos a
        have : 0 ≤ s185pBb a r := by
          unfold s185pBb s184Bb; have := s185p_R_nonneg r; positivity
        positivity) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with n F
      exact ⟨F.k1 _, (F.crit_L _ (Or.inl rfl)).1⟩
    · filter_upwards with n
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards with n
      exact (Nat.ceil_lt_add_one (by have := s185p_L_nonneg n; positivity)).le
    · filter_upwards [hF, hιh, hT2, hsmall, herr 1 one_pos 0] with n F hιn hTn hsn hen
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hen' : s185perr a r (s059L n) ≤ s059L n := by
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos sc.s
        have he0 : 0 ≤ s185perr a r (s059L n) := by
          unfold s185perr s184err
          have := s184_A_pos a
          have hR0 := s185p_R_nonneg r
          have hL1 : (1 : ℝ) ≤ s059L n := by linarith [F.L2]
          have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
          have : 0 ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (s059L n + 1) + 1)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ Real.exp 1 := by
                have := Real.add_one_le_exp (1 : ℝ); linarith
              have : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a * (s059L n + 1) := by positivity
              nlinarith)
          have : 0 ≤ Real.log (s185pKk a r + 1) := Real.log_nonneg (by
            unfold s185pKk; have : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a := by positivity
            nlinarith)
          unfold s184Bb; positivity
        nlinarith
      exact ⟨_, le_refl _, s185p_Elow_Tk hsc hr1 F hιn hTn hsn hen'⟩
  -- assemble
  refine s184_present_half RF' D (c := c) (by rw [hc]; linarith) (by rw [hc]; linarith)
    (fun n x => Deg (T n) x) α ι i₁ i₂ (K := K₀) hK₀0
    (Eventually.of_forall fun n => s185_valid hsc r n _)
    (Eventually.of_forall fun n ω hω => s184_card_A hsc hω) ?_ hιlim ?_ hTK ?_ ?_
    (Eventually.of_forall fun n => Nat.le_ceil _) hE hMid ?_ ?_
  · filter_upwards [hιh] with n h; linarith
  · -- the probability of one configuration
    filter_upwards [hεr, hεsmall, hηlim.eventually (ge_mem_nhds one_pos)]
      with n hrq hεn hηn ω hω
    have h := s184_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num) hω
      (ε := ε n) (fun r => hrq _) (hε0 n) (by linarith)
    rw [s184_card_A hsc hω] at h
    have h2 := s185_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num) r hω
    have hη1 : 0 ≤ 1 - η n := by linarith
    have h3 := (mul_le_mul_of_nonneg_left h hη1).trans h2
    refine le_trans (le_of_eq ?_) h3
    simp only [hι, hι₀, hη, hD, s185D]
    ring
  · filter_upwards [hεr] with n hrq r
    exact hrq _
  · -- the far pairs
    have hsq := s184_ev_sqrt τ (3 * τ) (φ := (1 - τ) / 4) (by linarith)
    filter_upwards [hF, hsq] with n F hsqn ω hω ω' hω' hi
    have hL0 := s185p_L_nonneg n
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    set M := s059L n + s185pG n + 1 with hM
    have hM0 : 0 < M := by have := F.hG0; rw [hM]; linarith
    have h := s184_card_AA_le hω hω' sc.s hτ hτ0 hM0 (fun t => F.kκ t)
    have hi' : ((ω sc.s ∩ ω' sc.s).card : ℝ) ≤ ε₁ * s059L n := by
      have : ((ω sc.s ∩ ω' sc.s).card : ℝ) ≤ (i₁ n : ℝ) := by exact_mod_cast hi
      exact this.trans (Nat.floor_le (by positivity))
    have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
    have hG3 : s185pG n ≤ 3 * Real.sqrt (s059L n) := s184_logb_le_sqrt hL1
    have hcoef : 2 * ((ω sc.s ∩ ω' sc.s).card : ℝ) + τ * M ≤ c * s059L n := by
      have h1 : τ * (s185pG n + 1) ≤ (1 - τ) / 4 * s059L n := by
        have : τ * s185pG n ≤ 3 * τ * Real.sqrt (s059L n) := by nlinarith
        linarith
      rw [hc, hM]; rw [hε₁] at hi'; nlinarith
    have hcard : (((D n).A ω ∩ (D n).A ω').card : ℝ) ≤
        c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hcoef hU0)
    unfold s184θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard
  · -- the partition
    filter_upwards [hF, hTK, s062_ev_small 1 (b := 1) one_pos (2 * K₀) (c := 1) one_pos,
      s185p_r_le_k sc a r hr1 hr] with n F hTn hs hkr x ω hω hG hDeg
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2, pow_one] at hs
    have hTn' : 2 * (T n : ℝ) ≤ n := by
      have : 2 * K₀ * s059L n * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rw [mul_inv_le_iff₀ hn0, one_mul] at this
      linarith
    have hTlt : T n < n := by
      have hT1 : 1 ≤ T n := by
        have := Finset.single_le_sum (f := fun t => k n t) (fun _ _ => Nat.zero_le _)
          (mem_univ sc.s)
        exact le_trans (F.k1 sc.s) this
      have : (T n : ℝ) < n := by
        have : (1 : ℝ) ≤ T n := by exact_mod_cast hT1
        linarith
      exact_mod_cast this
    have hU : (s062U ω).card = T n := s062_card_U hω
    refine s185_mapsOnto hsc π idx r hbl hidx hinj hsurj hr1 hω hG hkr ?_
      (s059_out_of_deg hTlt.le hDeg _ hU.le)
    · by_contra h
      push Not at h
      have : (univ : Finset (Fin n)) ⊆ s062U ω := fun v _ => h v
      have := card_le_card this
      rw [card_univ, Fintype.card_fin, hU] at this
      omega
  · -- the degree event
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s184_deg_tendsto K₀ hK₀0 T hTK) (Eventually.of_forall fun n =>
        pr_nonneg (by norm_num) (by norm_num) _) (Eventually.of_forall fun n => ?_)
    exact pr_not_deg_le (by norm_num) (by norm_num) (T n)

end Modal.Random
