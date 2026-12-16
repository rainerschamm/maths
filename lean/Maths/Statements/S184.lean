import Maths.Random.S184Glue

/-!
# S184 (monograph chapter 6, `\stno{184}`): plain determined schemes, a presence criterion

Statement file `184-plain-determined-schemes.md`.

**Theorem 184** (book). Let `p = 1/2`. Suppose `𝓕` has a plain determined scheme and window
starts with `Φ_min > 0` and overlap constant `τ < 1`. Then the probability that a random frame
has an `𝓕`-partition tends to `1`.

## The Lean statement (`S184`)

* The frame `RF` is on `Option (Fin m)`, central point `none`, and **all non-central points are
  small** (`K = Fin m`, `G = ∅`). This is a restriction: the book allows large points `G`
  (complete among themselves and with `K`). All 51 seven-point classes of the statement file,
  and frames 215, 30639, 16239, have schemes with `G = ∅`.
* `S184IsScheme RF sc`: (S1)–(S4), decidable; the scheme `sc` is a seed `s`, kinds `zk`, sources
  `par`, and a depth `dep` witnessing that following the sources leads to `s`.
* Window starts `a : Fin m → ℝ` (used at the critical points); the sizes `s184k` as in the book.
* `hΦ`: eventually `φ₀ ≤ Φ(β(n))` for some `φ₀ > 0` (`s184Phi` is the book's `Φ`; the book's
  hypothesis `Φ_min = inf_n Φ(β(n)) > 0` implies this).
* `hτ`: `S184Overlap RF s κ τ` with `0 ≤ τ < 1`, the book's overlap constant with the book's `κ`.

Conclusion: `Modal.Present (1/2) RF`. Limit only; no rate.

## Approach

The generic second moment of determined configurations (`S062Data`, `s062_ex_W_sq_le`) with the
parameter of the far pairs `θ = 2^{cL}`, `c = (1+τ)/2` (`s184_present_half`, a copy of
`s062_present_half`, which has `c = 4/5`); `i₁ = ⌊(1-τ)L/8⌋`, `i₂ = ⌈3L/5⌉`.
* Lemma A(a) (`s184_uniq`, by induction on the depth), (b) (`s184_mapsOnto`, Lemma 38 via
  `s059_mapsOnto_toF`) on the degree event `Deg t`.
* Formula (2): `s184_pr_good_ge` (the inner requirements by a union bound, independent of the
  rest).
* Lemma B: `s184_card_A`, `s184_Elow_ge`, the Poisson bounds per cluster (`s184_G_ge`), the
  regrouping `s184_regroup` (the identity `∑ h_t - ∑ β_crit - ∑ β_D = Φ`).
* Lemma C, absent arrows: `s184_card_AA` and `s184_card_AA_le`
  (`|A ∩ A'| ≤ (2i + τ(L+1))|U ∩ U'|`); the outside points as in Lemma 48 (generic part).
* Lemma D and section 7: the close range by the generic cost arrows (`s062_close_le_two`), the
  middle ranges by `B_i ≤ 1` (`s184_Mid_tendsto`).

Differences from the book: Chebyshev's inequality on the degree event in place of Chernoff and
blocks (with `G = ∅` only the central cluster is large); the second moment is the generic one
of S62 (the far pairs need `2^{|A∩A'|} ≤ θ^{|U∩U'|}`, which the overlap constant gives with
`c = (1+τ)/2`; the book's large overlaps are absorbed by `θ'`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {m : ℕ}

lemma s184_L_nonneg (n : ℕ) : 0 ≤ s059L n := by
  unfold s059L
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- **Theorem 184** (with `G = ∅`). -/
theorem S184 (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (a : Fin m → ℝ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t => s184β a t n)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hτ : S184Overlap RF sc.s (s184κ sc a) τ) :
    Modal.Present (1 / 2) RF := by
  classical
  set A := s184Aa a with hAdef
  have hA1 : 1 ≤ A := s184_A_pos a
  set K₀ : ℝ := (m + 1) * (2 : ℝ) ^ (A + 1) + 2 with hK₀
  have h2A : (0 : ℝ) < (2 : ℝ) ^ (A + 1) := by positivity
  have hK₀0 : 0 < K₀ := by positivity
  set T : ℕ → ℕ := fun n => ∑ t, s184k sc a n t with hT
  set R := s184R sc
  set ε : ℕ → ℝ := fun n => K₀ * s059L n / n with hε
  set ι : ℕ → ℝ := fun n => (1 - ε n) ^ (R * T n) * (1 - ((R * T n : ℕ) : ℝ) * ε n) with hι
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set c : ℝ := (1 + τ) / 2 with hc
  set i₁ : ℕ → ℕ := fun n => ⌊ε₁ * s059L n⌋₊ with hi₁
  set i₂ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₂
  set D := fun n => s184D RF sc n (s184k sc a n) with hD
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
  have hιbd : ∀ᶠ n in atTop, (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2 ≤ ι n ∧ ι n ≤ 1 := by
    filter_upwards [hRTε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hεsmall]
      with n hn hεn
    have h0 : 0 ≤ 1 - ((R * T n : ℕ) : ℝ) * ε n := by linarith
    have h1 := one_sub_pow_ge (x := ε n) (by linarith) (R * T n)
    have h2 : (1 - ε n) ^ (R * T n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hε0 n])
    have h3 : 0 ≤ (1 - ε n) ^ (R * T n) := pow_nonneg (by linarith) _
    have h4 : 1 - ((R * T n : ℕ) : ℝ) * ε n ≤ 1 := by
      have : 0 ≤ ((R * T n : ℕ) : ℝ) * ε n := mul_nonneg (Nat.cast_nonneg _) (hε0 n)
      linarith
    simp only [hι]
    push_cast at h1 h0 h4 ⊢
    constructor
    · rw [sq]; exact mul_le_mul_of_nonneg_right h1 h0
    · calc (1 - ε n) ^ (R * T n) * (1 - (R : ℝ) * (T n : ℝ) * ε n) ≤ 1 * 1 :=
            mul_le_mul h2 h4 h0 zero_le_one
        _ = 1 := one_mul 1
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have hlo : Tendsto (fun n => (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hRTε).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hιbd] with n h; exact h.1
    · filter_upwards [hιbd] with n h; exact h.2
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
  refine s184_present_half RF D (c := c) (by rw [hc]; linarith) (by rw [hc]; linarith)
    (fun n x => Deg (T n) x) α ι i₁ i₂ (K := K₀) hK₀0
    (Eventually.of_forall fun n => s184_valid hsc n _)
    (Eventually.of_forall fun n ω hω => s184_card_A hsc hω) ?_ hιlim ?_ hTK ?_ ?_
    (Eventually.of_forall fun n => Nat.le_ceil _) hE hMid ?_ ?_
  · filter_upwards [hιh] with n h; linarith
  · -- the probability of one configuration
    filter_upwards [hεr, hεsmall] with n hr hεn ω hω
    have h := s184_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num) hω
      (ε := ε n) (fun r => hr _) (hε0 n) (by linarith)
    rw [s184_card_A hsc hω] at h
    exact h
  · filter_upwards [hεr] with n hr r
    exact hr _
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
    filter_upwards [hF, hTK, s062_ev_small 1 (b := 1) one_pos (2 * K₀) (c := 1) one_pos]
      with n F hTn hs x ω hω hG hDeg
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
    refine s184_mapsOnto hsc hω hG (fun t => ?_) ?_ (s059_out_of_deg hTlt.le hDeg _ hU.le)
    · rw [← Finset.card_pos, (s062_mem_cfg.1 hω).1 t]; exact F.k1 t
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
