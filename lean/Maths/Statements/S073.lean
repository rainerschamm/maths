import Maths.Random.S073Asym
import Maths.Random.S073Part

/-!
# S73 = Theorem 73 (`thm:present-at-exceptional-sizes`, monograph Theorem 8.5), and S74

Source: `thesis/statements/073-present-at-exceptional-sizes.md`, monograph chapter 8.

**Statement** (`S073`): at `p = 1/2`, for a frame with the hypotheses (O1)–(O3)
(`S073Hyp RF x y h s c`, `Maths/Statements/S071.lean`), `s073Concl RF`: for every `K > 0` and
every strictly increasing sequence of sizes `n_i` such that for each `i` some integer `k` has
`|n_i 2^{-k} - 2 log₂ n_i| ≤ K √(log₂ n_i)`, the probability of an `ℱ`-partition tends to `1`.
This is exactly the statement already formalised in `S071.lean`; it is now proved.

**Corollary 74, unconditionally** (`S074_uncond`, `S074_four_oscillating`): the four frames
`13111`, `14139`, `15159`, `30077` are oscillating at `p = 1/2` (`π_n → 0` along a set of sizes
of density `1`, `π_n → 1` along the sizes `n_k`, no limit).

## Proof (`Maths/Random/S073*.lean`), and how it differs from the book's

The configurations are the book's: `ω = (S, D, v)` with `|S| = k`, `D = C ∪ {v}` disjoint from
`S`, `v ∈ D`; `Q_ω` is (h1)–(h3) (`s073Q`), a conjunction over rows. Differences:

* **(h4) and the event `E_*` are moved into a failure event** (`s073Fail`: some point sends no
  arrow into `C`, or none to the points outside `T⁺` that miss `v`, or none to those that see
  `v`). It reads only arrows that `Q_ω` does not read, so `Pr(Q_ω ∧ Fail) = Pr(Q_ω) Pr(Fail)`
  and `Pr(Fail) ≤ n 2^{-|C|} + 2n(3/4)^{n-|T⁺|}`. For this to be small the window of class sizes
  is shifted: `|C| ∈ [⌈L⌉ + g, ⌈L⌉ + 2g)`, `g = ⌊√L/2⌋` (the book: `|C| ∈ [L, L + √L]`). It still
  has about `√L/2` sizes, each with `|c - λ| = O(√L)`, so `E[Y] ≥ g e^{-C_K}` with
  `C_K = 2(K+3)² + 5` (Stirling and `r(1 + log(λ/r)) ≥ λ - (r-λ)²/λ`; `s073_EY_ge`).
* **Second moment** (`s073_second_moment`): `E[Y²] ≤ E[Y] (A Γ_K Γ_D E[Y] + B)` with
  `A, Γ_K, Γ_D → 1` and `B → 1`. Range I (`|S ∩ S'| ≤ ⌊k/2⌋`): the row-by-row pair bound
  `Pr ≤ Pr(Q_ω) Pr(Q_ω') (2^{|S⁺ ∩ S'⁺|})^{|T⁺ ∩ T'⁺|} …` (the book's (3)–(4)), summed with
  one `ρ = 2^{⌊k/2⌋+2}` for all overlaps (no large-overlap case). Ranges II and III together
  (`|S ∩ S'| > ⌊k/2⌋`): since `D' = Z(S') \ S'`, the sum over `(D', v')` is at most the sum over
  `v' ∉ S'` of `Pr(Q_ω ∧ (S'∪{v'}) has the pattern of a configuration ∧ G)`; regrouped by
  `T' = S' ∪ {v'}` and `μ = |T' \ S⁺|`: `μ = 0` gives the diagonal and, for `v' ∈ S`, the
  book's event `G_x` (factor `(1 - 2^{-(k+1)})^{n-|T⁺|}`); `μ ≥ 1` gives a geometric series in
  `r = (k+1)(M + nθ) 2^{-(⌊k/2⌋+1)} → 0`. The frame enters only through the values `b`, `ℓ`
  of the pattern, so **no separate argument for frame 13111 is needed**: the bound with the
  pattern of `S'⁺` on the rows of `S'⁺` (rather than "`S'` independent") already absorbs the
  factor `2^{2i+a₃+1}` of the book's (8).
* Chebyshev's second-moment inequality as in S55/S59 (`s073_reduction`), and the partition by
  Lemma 38 (`s073_partition`, `s059_mapsOnto`).

Not formalised: nothing of the statement; the explicit rate `O(1/√log n)` is not stated
(only the limit). Verified 14 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Real Topology

/-! ## The sizes for large `n` -/

lemma s073_tendsto_g : Tendsto s073g atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (s059L n) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp s059_tendsto_L).atTop_div_const (by norm_num)
  exact (tendsto_nat_floor_atTop).comp h1

lemma s073_eventually_log : ∀ᶠ L : ℝ in atTop, Real.logb 2 (3 * L) ≤ Real.sqrt L / 2 := by
  have h := (s059_tendsto_pow_two 2 (a := 1) one_pos).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 12 by norm_num))
  have hy : Tendsto (fun L : ℝ => Real.sqrt L / 2) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num)
  filter_upwards [hy.eventually h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  set y := Real.sqrt L / 2 with hydef
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have h3L : 3 * L = 12 * y ^ 2 := by rw [hydef, div_pow, hsq]; ring
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), h3L]
  have hpos : 0 < (2 : ℝ) ^ (-(1 * y)) := Real.rpow_pos_of_pos (by norm_num) _
  have e : (2 : ℝ) ^ y * (2 : ℝ) ^ (-(1 * y)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have : y ^ 2 * (2 : ℝ) ^ (-(1 * y)) ≤ 1 / 12 := hL
  have h2 : 12 * y ^ 2 * (2 : ℝ) ^ (-(1 * y)) ≤ (2 : ℝ) ^ y * (2 : ℝ) ^ (-(1 * y)) := by
    rw [e]; linarith
  exact le_of_mul_le_mul_right h2 hpos

/-- **All the size conditions of `s073_det` hold for large `n`.** -/
theorem s073_eventually {K δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    1 ≤ n ∧ 64 ≤ s059L n ∧ K ^ 2 ≤ s059L n ∧
    Real.logb 2 (3 * s059L n) ≤ Real.sqrt (s059L n) / 2 ∧
    s059L n ^ 4 / Real.sqrt n ≤ δ / 1000 ∧
    s059L n * Real.exp (-(s059L n / 4)) ≤ δ / 4 ∧
    (1 / 2 : ℝ) ^ s073g n ≤ δ / 2 ∧
    2 / δ ≤ (s073g n : ℝ) * Real.exp (-(2 * (K + 3) ^ 2 + 5)) ∧
    (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n ≤ (δ / 4) ^ 2 := by
  have hL := s059_tendsto_L
  have h4 : Tendsto (fun n : ℕ => s059L n ^ 4 / Real.sqrt n) atTop (𝓝 0) := by
    have := s200_tendsto_L_div_sqrt (p := 1 / 2) (by norm_num) (by norm_num) 4
    have e : ∀ n : ℕ, coverL (1 / 2) n = s059L n := fun n => by unfold coverL s059L; norm_num
    simpa only [e] using this
  have hexp : Tendsto (fun n : ℕ => s059L n * Real.exp (-(s059L n / 4))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hL.atTop_div_const (show (0 : ℝ) < 4 by norm_num))
    have h' := h.const_mul 4
    rw [mul_zero] at h'
    refine h'.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, pow_one]; ring_nf
  have hg := s073_tendsto_g
  have hg1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ s073g n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hg
  have hg2 : Tendsto (fun n : ℕ => (s073g n : ℝ) * Real.exp (-(2 * (K + 3) ^ 2 + 5))) atTop
      atTop :=
    (tendsto_natCast_atTop_atTop.comp hg).atTop_mul_const (Real.exp_pos _)
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rw [abs_of_pos (by norm_num)]; norm_num)
  filter_upwards [eventually_ge_atTop 1, hL.eventually_ge_atTop 64,
    hL.eventually_ge_atTop (K ^ 2), hL.eventually s073_eventually_log,
    h4.eventually (ge_mem_nhds (show (0 : ℝ) < δ / 1000 by positivity)),
    hexp.eventually (ge_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)),
    hg1.eventually (ge_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)),
    hg2.eventually_ge_atTop (2 / δ),
    hn2.eventually (ge_mem_nhds (show (0 : ℝ) < (δ / 4) ^ 2 by positivity))]
    with n h1 h2 h3 h4' h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9⟩

/-! ## Theorem 73 -/

/-- **Theorem 73** (`thm:present-at-exceptional-sizes`): at `p = 1/2`, a frame with the
hypotheses (O1)–(O3) has a partition with probability tending to `1` along every increasing
sequence of exceptional sizes. -/
theorem S073 {X : Type*} {RF : X → X → Prop} {x y h s c : X} (H : S073Hyp RF x y h s c) :
    s073Concl RF := by
  classical
  intro K hK u hu hk
  set b : Bool := decide (RF s y) with hbdef
  set ℓ : Bool := decide (RF y y) with hℓdef
  have hb : RF s y ↔ b = true := by rw [hbdef, decide_eq_true_iff]
  have hℓ : RF y y ↔ ℓ = true := by rw [hℓdef, decide_eq_true_iff]
  -- `π_n = 1 - Pr(no partition)`
  have hpi : ∀ n, s071pi (1 / 2) RF n = 1 - pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u w : Fin n => xs (u, w) = true) RF) := by
    intro n
    unfold s071pi
    rw [prob_eq_pr]
    have := pr_add_not (p := (1 / 2 : ℝ)) (fun xs : Fin n × Fin n → Bool =>
      MapsOnto (fun u w : Fin n => xs (u, w) = true) RF)
    have e : pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
        MapsOnto (rel (fun u w => xs (u, w))) RF) = pr (1 / 2 : ℝ)
          (fun xs : Fin n × Fin n → Bool => MapsOnto (fun u w : Fin n => xs (u, w) = true) RF) :=
      rfl
    linarith
  simp only [hpi]
  suffices hz : Tendsto (fun i => pr (1 / 2 : ℝ) (fun xs : Fin (u i) × Fin (u i) → Bool =>
      ¬ MapsOnto (fun u' w : Fin (u i) => xs (u', w) = true) RF)) atTop (𝓝 0) by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  -- `Pr(no partition) → 0` along the sequence
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun i => lt_of_lt_of_le ha
    (pr_nonneg (by norm_num) (by norm_num) _), fun a ha => ?_⟩
  set δ := min (1 / 10 : ℝ) (a / 18) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
  have hδa : 9 * δ < a := by
    have : δ ≤ a / 18 := min_le_right _ _
    linarith
  have hev := hu.tendsto_atTop.eventually (s073_eventually (K := K) hδ0)
  filter_upwards [hev] with i hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi
  obtain ⟨k, hki⟩ := hk i
  obtain ⟨-, -, -, -, hk1, -⟩ := s073_kfacts h1 hK h2 h3 h4 hki
  refine lt_of_le_of_lt (s073_det hK hδ0 hδ1 h1 h2 h3 h4 h5 h6 h7 h8 h9 hki b ℓ _ ?_) hδa
  intro xs S D v hv hQ hF
  obtain ⟨hS, hD, hvD, hDW⟩ := hv
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hD2 : 2 ≤ D.card := by
    rw [s073W, Finset.mem_Ico] at hDW
    have : 1 ≤ ⌈s059L (u i)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    have : 2 ≤ s073a (u i) := by unfold s073a; omega
    omega
  exact s073_partition H hb hℓ hSne hD hvD hD2 hQ hF

/-! ## Corollary 74, unconditionally -/

/-- **Corollary 74** for a frame with the hypotheses of Theorems 71 and 73. -/
theorem S074_uncond {X : Type*} {RF : X → X → Prop} {s c y x' y' h' s' c' : X}
    (H : S071Hyp RF s c y) (H73 : S073Hyp RF x' y' h' s' c') :
    Tendsto (s071pi (1 / 2) RF) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) ∧
      Tendsto (fun i => s071pi (1 / 2) RF (s074u i)) atTop (𝓝 1) ∧
      s071Oscillating (1 / 2) RF :=
  S074 H (S073 H73)

/-- **Corollary 74** (`cor:oscillating-at-half`): the four frames `13111`, `14139`, `15159`,
`30077` are oscillating at `p = 1/2`. -/
theorem S074_four_oscillating :
    s071Oscillating (1 / 2) (s017codeFrame 4 13111) ∧
    s071Oscillating (1 / 2) (s017codeFrame 4 14139) ∧
    s071Oscillating (1 / 2) (s017codeFrame 4 15159) ∧
    s071Oscillating (1 / 2) (s017codeFrame 4 30077) := by
  obtain ⟨h1, h2, h3, h4⟩ := S074_hyp73
  exact S074_four (S073 h1) (S073 h2) (S073 h3) (S073 h4)

/-- `liminf = 0` and `limsup = 1` for the four frames, unconditionally. -/
theorem S074_four_frequently (ε : ℝ) (hε : 0 < ε) :
    ((∃ᶠ n in atTop, s071pi (1 / 2) (s017codeFrame 4 13111) n < ε) ∧
      (∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) (s017codeFrame 4 13111) n)) ∧
    ((∃ᶠ n in atTop, s071pi (1 / 2) (s017codeFrame 4 14139) n < ε) ∧
      (∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) (s017codeFrame 4 14139) n)) ∧
    ((∃ᶠ n in atTop, s071pi (1 / 2) (s017codeFrame 4 15159) n < ε) ∧
      (∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) (s017codeFrame 4 15159) n)) ∧
    ((∃ᶠ n in atTop, s071pi (1 / 2) (s017codeFrame 4 30077) n < ε) ∧
      (∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) (s017codeFrame 4 30077) n)) := by
  obtain ⟨k1, k2, k3, k4⟩ := S074_hyp71
  obtain ⟨h1, h2, h3, h4⟩ := S074_hyp73
  exact ⟨S074_frequently k1 (S073 h1) ε hε, S074_frequently k2 (S073 h2) ε hε,
    S074_frequently k3 (S073 h3) ε hε, S074_frequently k4 (S073 h4) ε hε⟩

end Modal.Random
