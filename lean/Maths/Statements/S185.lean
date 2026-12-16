import Maths.Random.S185Good
import Maths.Statements.S184

/-!
# S185 (monograph chapter 6, `\stno{185}`): determined schemes with leaf groups

Statement file `185-determined-schemes-with-leaf-groups.md`.

**Theorem 185** (book). Let `p = 1/2`. Suppose `𝓕` has a determined scheme with leaf groups and
window starts with `Φ_min > 0` (exponent with leaf groups) and overlap constant `τ < 1` (with
each group as one cluster). Then the probability that a random frame has an `𝓕`-partition
tends to `1`.

## The Lean statement (`S185`)

A scheme with leaf groups of `𝓕` is given through the frame `𝓕̂` with every group merged into
one leaf (the book's `F̂` of the overlap bound), which then has a *plain* scheme:

* `RF'` on `Option (Fin m')` is `𝓕`; `RF` on `Option (Fin m)` is `𝓕̂`, with a plain scheme
  `sc` (`S184IsScheme RF sc`, decidable), all non-central points small (`G = ∅`, as in `S184`);
* `π : Fin m' → Fin m` and `idx` (`hbl`, `hidx`, `hinj`, `hsurj`, `hr1`): the point `g` of `𝓕̂`
  stands for the `r g ≥ 1` points `a` with `π a = g`, numbered `idx a < r g`, and
  `RF' a b ↔ RF (π a) (π b)` (with `π none = none`). So the points with the same image are
  twins with all arrows among them and loops (`g` is not the seed), as the book shows for the
  leaves of a group; `r g ≥ 2` exactly for the groups.
* `hr`: every group `g` is a leaf, and its source `Y` has window start with `r g < 2^{a_Y}`.
  **This is a restriction**: the book allows any window, with the Poisson term
  `ℓ_r(β_Y) = r(1 + ln(β_Y/r)) - β_Y` for `β_Y < r` and the size `⌈rL⌉`. Under `hr`,
  `β_Y > 2^{a_Y} > r`, so the book's sizes are those of Theorem 184 for `𝓕̂`
  (`k_X = ⌊β_Y L⌋`), its exponent with leaf groups is `s184Phi sc` (`ℓ_r(β_Y) = 0 = ℓ(β_Y)`),
  and its `κ_X = max(r, 2^{a_Y+1}) = 2^{a_Y+1}` is `s184κ`.
* `hΦ`, `hτ`: as in `S184` for `𝓕̂` (the book's overlap constant with each group as one
  cluster is exactly the overlap constant of `𝓕̂`).

Conclusion: `Modal.Present (1/2) RF'`. Limit only; no rate.

## Approach (option (1) of the brief: the Theorem 184 second moment unchanged)

The configurations are those of Theorem 184 for `𝓕̂`, a group being one cluster of
`k_X = ⌊β_Y L⌋` points; the parts are the classes of the ranks mod `r` (`s185part`). The good
event is the event of Theorem 184 *and* the part requirements (every point to which (R2) for
`X` applies sends an arrow into every part). It implies the old event, so validity, uniqueness
given the seed and every upper bound of the second moment (`s184_present_half`) are those of
Theorem 184 (`s185_valid`). From below, Harris's inequality gives
`Pr(G_ω ∧ parts) ≥ (1 - η) Pr(G_ω)` with `η = n ∑ r q^{⌊k_X/r⌋}` (`s185_pr_good_ge`), and since
every part has at least `(2^{a_Y}/r) L - 2` points with `2^{a_Y}/r > 1`, `η → 0`
(`s185_eta_tendsto`). So the factor `ι` of the first moment becomes `ι (1 - η) → 1` and the
proof of `S184` goes through verbatim. The partition: the `j`-th leaf of a group gets the
`j`-th part (`s185_mapsOnto`, Lemma 38).

Differences from the book: the restriction `hr` above (no Poisson regime `β_Y < r`; the frames
whose best windows need it, e.g. 4294965183 with a group of three at the seed, are not
covered); the parts are taken by rank mod `r` rather than consecutively (any split depending
only on `X` with parts of `≥ ⌊k_X/r⌋` points does); the part requirements are added to the
old event rather than replacing (R2) for `X` (same event); their cost is handled by Harris and
a union bound with parts of `≥ (1+δ)L` points, so `e^{-4r}` of the book's Lemma B becomes
`1 - o(1)` and the old second moment applies without the book's large-overlap remark.

Applications (`Maths/Random/S185App.lean`): 12 of the 21 seven-point classes that the statement
file lists as new for Theorem 185 are present (`s185_present17045520123`, …).

Not formalised: the rate; the Poisson regime `β_Y < r`; large points `G`. Verified 15 December
2026 (AI session), not reviewed by a person; no `sorry`, only the axioms `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {m m' : ℕ}

/-- **Theorem 185** (with `G = ∅` and group sources with `r < 2^{a_Y}`). -/
theorem S185 (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (a : Fin m → ℝ)
    (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g ∧ (r g : ℝ) < (2 : ℝ) ^ a (sc.par g))
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t => s184β a t n)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hτ : S184Overlap RF sc.s (s184κ sc a) τ) :
    Modal.Present (1 / 2) RF' := by
  classical
  set A := s184Aa a with hAdef
  have hA1 : 1 ≤ A := s184_A_pos a
  set K₀ : ℝ := (m + 1) * (2 : ℝ) ^ (A + 1) + 2 with hK₀
  have h2A : (0 : ℝ) < (2 : ℝ) ^ (A + 1) := by positivity
  have hK₀0 : 0 < K₀ := by positivity
  set T : ℕ → ℕ := fun n => ∑ t, s184k sc a n t with hT
  set R := s184R sc
  set ε : ℕ → ℝ := fun n => K₀ * s059L n / n with hε
  set ι₀ : ℕ → ℝ := fun n => (1 - ε n) ^ (R * T n) * (1 - ((R * T n : ℕ) : ℝ) * ε n) with hι₀
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set c : ℝ := (1 + τ) / 2 with hc
  set i₁ : ℕ → ℕ := fun n => ⌊ε₁ * s059L n⌋₊ with hi₁
  set i₂ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₂
  set D := fun n => s185D RF sc r n (s184k sc a n) with hD
  set α : ℕ → ℕ := fun n => ∑ t, s184k sc a n t * s184k sc a n (sc.Y t) with hα
  have hF := s184_facts sc a
  -- the total size
  have hTK : ∀ᶠ n in atTop, (T n : ℝ) ≤ K₀ * s059L n := by
    filter_upwards [hF] with n F
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have h1 : ∀ t, (s184k sc a n t : ℝ) ≤ (2 : ℝ) ^ (A + 1) * s059L n := fun t => by
      have := F.kK t
      have e : (2 : ℝ) ^ (A + 1) = 2 * (2 : ℝ) ^ A := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
      nlinarith
    have : (T n : ℝ) ≤ m * ((2 : ℝ) ^ (A + 1) * s059L n) := by
      simp only [hT]; push_cast
      calc ∑ t, (s184k sc a n t : ℝ) ≤ ∑ _t : Fin m, (2 : ℝ) ^ (A + 1) * s059L n :=
            Finset.sum_le_sum fun t _ => h1 t
        _ = _ := by simp
    have hL0 : 0 ≤ s059L n := by linarith
    nlinarith
  -- the requirements
  have hεr : ∀ᶠ n in atTop, ∀ t, (1 - 1 / 2 : ℝ) ^ s184k sc a n t ≤ ε n := by
    filter_upwards [hF] with n F t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have h := F.nx t
    have hL0 : 0 ≤ s059L n := by linarith [F.L2]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hε]
    simp only
    rw [le_div_iff₀ hn0, mul_comm]
    have : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
      refine mul_le_mul_of_nonneg_right ?_ hL0
      have : (0 : ℝ) ≤ m * (2 : ℝ) ^ (A + 1) := by positivity
      rw [hK₀]; nlinarith
    linarith
  -- `R T ε → 0`
  have hRTε : Tendsto (fun n => ((R * T n : ℕ) : ℝ) * ε n) atTop (𝓝 0) := by
    have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos (R * K₀ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      have := s184_L_nonneg n
      simp only [hε]; positivity
    · filter_upwards [hTK, eventually_ge_atTop 1] with n hTn hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
      rw [e2]
      simp only [hε]
      push_cast
      have hL0 : 0 ≤ s059L n := by
        unfold s059L; exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have : (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) ≤ R * (K₀ * s059L n) * (K₀ * s059L n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTn hR0) (by positivity)
      calc (R : ℝ) * (T n : ℝ) * (K₀ * s059L n / n)
          = (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) * (n : ℝ)⁻¹ := by ring
        _ ≤ R * (K₀ * s059L n) * (K₀ * s059L n) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = R * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by ring
  have hε0 : ∀ n, 0 ≤ ε n := fun n => by
    have := s184_L_nonneg n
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
    have h3 : 0 ≤ (1 - ε n) ^ (R * T n) := pow_nonneg (by linarith) _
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
  set η : ℕ → ℝ := fun n => s185η (1 - 1 / 2) r (s184k sc a n) n with hη
  have hηlim : Tendsto η atTop (𝓝 0) := s185_eta_tendsto sc a r hr
  set ι : ℕ → ℝ := fun n => ι₀ n * (1 - η n) with hι
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have := hι₀lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim)
    simpa using this
  -- eventually `ι ≥ 1/2`, `T² ≤ n/2`, the small term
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
      4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ 1 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (4 * m * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hF, hlim] with n F hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2] at hs
    have hL0 := s184_L_nonneg n
    have h1 : ∀ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤
        K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ := by
      intro t
      have hx := F.nx t
      have hK : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
        refine mul_le_mul_of_nonneg_right ?_ hL0
        have : (0 : ℝ) ≤ m * (2 : ℝ) ^ (A + 1) := by positivity
        rw [hK₀]; nlinarith
      have hx' : (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤ K₀ * s059L n := hx.trans hK
      have hx0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t := by positivity
      have : ((n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ (K₀ * s059L n) ^ 2 :=
        pow_le_pow_left₀ hx0 hx' 2
      calc (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2
          = ((n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 * (n : ℝ)⁻¹ := by
            field_simp
        _ ≤ (K₀ * s059L n) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2
        ≤ 4 * ∑ _t : Fin m, K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h1 t) (by norm_num)
      _ = 4 * m * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by simp; ring
      _ ≤ 1 := hs
  -- `err ≤ φ L`
  have herr : ∀ φ : ℝ, 0 < φ → ∀ c₀ : ℝ, ∀ᶠ n in atTop,
      c₀ + m * s184err a (s059L n) ≤ φ * s059L n := by
    intro φ hφ c₀
    filter_upwards [s184_ev_sqrt (c₀ + m * (s184Aa a * s184Bb a + s184Bb a + 3))
      (m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a))) hφ,
      s059_tendsto_L.eventually_ge_atTop 1] with n h hL1
    have := s184_err_le a hL1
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
    refine le_trans ?_ (s184_Elow_Phi hsc F hιn hTn hsn)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hL0 := s184_L_nonneg n
    have : φ₀ * s059L n ≤ s059L n * s184Phi sc (fun c => s184β a c n) := by nlinarith
    linarith
  have hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      Elow n ^ 2) atTop (𝓝 0) := by
    refine s184_Mid_tendsto (fun n => s184k sc a n sc.s) i₁ i₂ Elow (c₁ := ε₁)
      (C := m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) hε₁0 (by
        have := s184_A_pos a; unfold s184Bb; positivity) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with n F
      exact ⟨F.k1 _, (F.crit_L _ (Or.inl rfl)).1⟩
    · filter_upwards with n
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards with n
      exact (Nat.ceil_lt_add_one (by have := s184_L_nonneg n; positivity)).le
    · filter_upwards [hF, hιh, hT2, hsmall, herr 1 one_pos 0] with n F hιn hTn hsn hen
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hen' : s184err a (s059L n) ≤ s059L n := by
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos sc.s
        have he0 : 0 ≤ s184err a (s059L n) := by
          unfold s184err
          have := s184_A_pos a
          have hL1 : (1 : ℝ) ≤ s059L n := by linarith [F.L2]
          have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
          have : 0 ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (s059L n + 1) + 1)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ Real.exp 1 := by
                have := Real.add_one_le_exp (1 : ℝ); linarith
              have : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a * (s059L n + 1) := by positivity
              nlinarith)
          unfold s184Bb; positivity
        nlinarith
      exact ⟨_, le_refl _, s184_Elow_Tk hsc F hιn hTn hsn hen'⟩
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
    filter_upwards [hF, s059_tendsto_L.eventually_ge_atTop (4 * τ / (1 - τ) + 1)] with n F hLb
      ω hω ω' hω' hi
    have hL0 := s184_L_nonneg n
    have hM : (0 : ℝ) < s059L n + 1 := by linarith
    have h := s184_card_AA_le hω hω' sc.s hτ hτ0 hM (fun t => F.kκ t)
    have hi' : ((ω sc.s ∩ ω' sc.s).card : ℝ) ≤ ε₁ * s059L n := by
      have : ((ω sc.s ∩ ω' sc.s).card : ℝ) ≤ (i₁ n : ℝ) := by exact_mod_cast hi
      exact this.trans (Nat.floor_le (by positivity))
    have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
    have hcoef : 2 * ((ω sc.s ∩ ω' sc.s).card : ℝ) + τ * (s059L n + 1) ≤ c * s059L n := by
      have h1 : τ ≤ (1 - τ) / 4 * s059L n := by
        have : 4 * τ / (1 - τ) ≤ s059L n := by linarith
        rw [div_le_iff₀ (by linarith)] at this
        nlinarith
      rw [hc]; rw [hε₁] at hi'; nlinarith
    have hcard : (((D n).A ω ∩ (D n).A ω').card : ℝ) ≤
        c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hcoef hU0)
    unfold s184θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard
  · -- the partition
    filter_upwards [hF, hTK, s062_ev_small 1 (b := 1) one_pos (2 * K₀) (c := 1) one_pos,
      s185_r_le_k sc a r hr1 hr] with n F hTn hs hk x ω hω hG hDeg
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2, pow_one] at hs
    have hTn' : 2 * (T n : ℝ) ≤ n := by
      have : 2 * K₀ * s059L n * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rw [mul_inv_le_iff₀ hn0, one_mul] at this
      linarith
    have hTlt : T n < n := by
      have hT1 : 1 ≤ T n := by
        have := Finset.single_le_sum (f := fun t => s184k sc a n t) (fun _ _ => Nat.zero_le _)
          (mem_univ sc.s)
        exact le_trans (F.k1 sc.s) this
      have : (T n : ℝ) < n := by
        have : (1 : ℝ) ≤ T n := by exact_mod_cast hT1
        linarith
      exact_mod_cast this
    have hU : (s062U ω).card = T n := s062_card_U hω
    refine s185_mapsOnto hsc π idx r hbl hidx hinj hsurj hr1 hω hG hk ?_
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
