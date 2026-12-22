import Maths.Random.S054Window

/-!
# S54 = Corollary 8.1 (frames of type E oscillate for `0.0491 < q < 0.2514`), with
# S52(b) = Theorem 6.12(b) in a window form

Source: `thesis/statements/054-type-e-oscillating.md`, `052-type-e.md`; the monograph, chapters 6
and 8, labels `st:52`, `st:54`. Notation: `q = 1 - p`, `L = log_{1/q} n` (`coverL p n`), the
lattice `Λ_n = {n q^k / L : k}`, `Φ₁(γ) = 2 + 2 log γ - γ` (`s054Φ1`),
`Φ₂(β) = 1 + log β - 2 β` (`s054Φ2`), `π_n` (`s071pi p (typeE r)`) the probability that the
random frame of size `n` has a partition for the frame of type E with `r` complete points.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **The half `lim inf = 0`, for every `r` and every `q ≤ 0.2514`** (`S054_liminf_eq`;
  `S054_liminf`: `π_n < ε` for infinitely many `n`; `S054_not_present`). No lower bound on `q`
  is needed for this half.
* `S054_tendsto_zero`: `π_n → 0` along the sizes whose lattice has a point in
  `[0.9273, 0.9274]`, for `q ≤ 0.2514`. It is `S052b_window`
  (`Maths/Random/S054Window.lean`), Theorem 52(b) along the sizes at one position, with the
  exponents checked by exact bounds on logarithms (`s054_hyp`).
* The closed form of the other half: `s054v q = 3 log 3 - 3 log (1 + 2q) + log q` equals
  `Φ₁(γ) + Φ₂(q γ)` at `γ = 3/(1 + 2q)` (`s054_v_eq`), and for `0 < q < 1` it is positive
  exactly for `q > q₀ = (3 √3 - 5)/4` (`s054_v_pos_iff`), the root of `(1 + 2q)³ = 27 q` in
  `(0, 1)` (`s054q0_root`); `0.04903 < q₀ < 0.04904` (`s054q0_bounds`).
* **The half `lim sup = 1`, conditional**: `S054_limsup_of_52a`, under the hypothesis
  `S052aWindow p r`, which is Theorem 52(a) for the sequences of sizes with a lattice point
  `γ` in an interval on which `Φ₁(γ) + Φ₂(q γ) ≥ δ > 0` and `q γ ≤ 1`. `S054_of_52a`: under
  it, for `q₀ < q ≤ 0.2514`: `lim inf = 0`, `lim sup = 1`, not present, not absent, no limit.

## Not verified

* Theorem 52(a) for `p ≠ 1/2` (the second moment of the triples `(S, C, P)` for general `q`):
  it is the hypothesis `S052aWindow`. So `lim sup = 1` is **not** proved here.
* Theorem 52(b) in the book's form `E Y_n ≤ exp (L Ψ(n) + O(log² L))` for all `n`.
* The value `q* = 0.2514976` and the function `K(q)`; nothing is proved for
  `0.2514 < q < 0.2515`.

## How the proof differs from the book's

* The book takes the position `γ_t = 2 ℓ q/(1-q)`, which depends on `q`, and reads `K(q) < 0`
  off a floating-point grid. Here one position is used for all `q ≤ 0.2514`: a lattice point
  in `[0.9273, 0.9274]` (`γ_t(0.2514) = 0.92736`). For a fixed lattice point every exponent
  that occurs is monotone in `q`, so it is enough to check `q = 0.2514`, with
  `log 0.9273`, `log 0.9274`, `log 0.2514` enclosed by series. This replaces the grid by a
  proof (and shows that the grid is not needed).
* The first moment is cut down: for `k > m` only the number of independent sets, for
  `k ≤ m - 2` only `D ≤ n q^c` with the exact sum over `c`, and the full argument (two
  Chernoff bounds, `P` with `(1-ε) L` points) for `k ∈ {m-1, m}` only; the error is
  `L² exp (O(log L))`, not `exp (O(log² L))`. Two further conditions appear, which hold with
  room (`e c₂ q < 1` and the exponent `hζ` of `S052b_window`).
* The sizes come from `s056_sizes`, not from equidistribution.
-/

namespace Modal.S054

open Modal.Random Finset Filter Topology

/-! ## Three logarithms -/

lemma s054_log_9273 : Real.log (0.9273 : ℝ) ≤ -0.07547 := by
  have hx : |(0.0727 : ℝ)| = 0.0727 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := (0.0727 : ℝ)) (by rw [hx]; norm_num) 4
  rw [hx] at h
  have h2 := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  have e : (1 : ℝ) - 0.0727 = 0.9273 := by norm_num
  rw [e] at h2
  have e2 : (0.0727 : ℝ) ^ (4 + 1) / 0.9273 ≤ 0.0000022 := by norm_num
  norm_num at h2 e2 ⊢
  linarith

lemma s054_log_9274 : Real.log (0.9274 : ℝ) ≤ -0.07536 := by
  have hx : |(0.0726 : ℝ)| = 0.0726 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := (0.0726 : ℝ)) (by rw [hx]; norm_num) 4
  rw [hx] at h
  have h2 := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  have e : (1 : ℝ) - 0.0726 = 0.9274 := by norm_num
  rw [e] at h2
  norm_num at h2 ⊢
  linarith

lemma s054_log_2514 : -1.38072 ≤ Real.log (0.2514 : ℝ) ∧ Real.log (0.2514 : ℝ) ≤ -1.38070 := by
  have hx : |(-0.0056 : ℝ)| = 0.0056 := by rw [abs_of_neg (by norm_num)]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le (x := (-0.0056 : ℝ)) (by rw [hx]; norm_num) 2
  rw [hx] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  have e : (1 : ℝ) - -0.0056 = 1.0056 := by norm_num
  rw [e] at h1 h2
  have e4 : Real.log (0.2514 : ℝ) = Real.log 1.0056 - 2 * Real.log 2 := by
    have : (0.2514 : ℝ) = 1.0056 / 2 ^ 2 := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  rw [e4]
  norm_num at h1 h2 l1 l2 ⊢
  constructor <;> linarith

/-! ## The exponents at a lattice point in `[0.9273, 0.9274]`, for `q ≤ 0.2514` -/

lemma s054Φ2e_zero (β : ℝ) : s054Φ2e 0 β = s054Φ2 β := by
  unfold s054Φ2e s054Φ2
  simp

/-- The hypotheses of `S052b_window` for `c₁ = 0.9273`, `c₂ = 0.9274` and `0 < q ≤ 0.2514`. -/
lemma s054_hyp {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 0.2514) :
    Real.exp 1 * 0.9274 * q < 1 ∧
    1 + Real.log (0.9273 / q ^ 2) - Real.log q - (1 - q) * (0.9273 / q ^ 2) < 0 ∧
    1 + Real.log (0.9274 / q) - 0.9273 / q < 0 ∧
    max (s054Φ1 0.9274) (s054Φ1 (0.9273 / q)) +
      max (s054Φ2 0.9273) (s054Φ2 (0.9274 * q)) < 0 := by
  have hq1 : q < 1 := by linarith
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hinv : -Real.log q ≤ 1 / q - 1 := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hq0)
    rwa [one_div, Real.log_inv, ← one_div] at this
  obtain ⟨y1, y2⟩ := s054_log_2514
  have x1 := s054_log_9273
  have x2 := s054_log_9274
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 * 0.9274 * q ≤ 2.7182818286 * 0.9274 * 0.2514 := by
      have : Real.exp 1 * 0.9274 ≤ 2.7182818286 * 0.9274 := by linarith
      exact mul_le_mul this hq hq0.le (by norm_num)
    have : (2.7182818286 : ℝ) * 0.9274 * 0.2514 < 1 := by norm_num
    linarith
  · have e1 : Real.log (0.9273 / q ^ 2) = Real.log 0.9273 - 2 * Real.log q := by
      rw [Real.log_div (by norm_num) (pow_pos hq0 2).ne', Real.log_pow]; norm_num
    rw [e1]
    have key : 3 * q - 2 * q ^ 2 - 0.9273 * (1 - q) < 0 := by nlinarith
    have e2 : 1 + 3 * (1 / q - 1) - (1 - q) * (0.9273 / q ^ 2) =
        (3 * q - 2 * q ^ 2 - 0.9273 * (1 - q)) / q ^ 2 := by
      field_simp; ring
    have h3 : (3 * q - 2 * q ^ 2 - 0.9273 * (1 - q)) / q ^ 2 < 0 :=
      div_neg_of_neg_of_pos key (pow_pos hq0 2)
    linarith
  · have e1 : Real.log (0.9274 / q) = Real.log 0.9274 - Real.log q := by
      rw [Real.log_div (by norm_num) hq0.ne']
    rw [e1]
    -- `log (1/q) ≤ 1/(2q) - 1 + log 2`
    have h1 : -Real.log q ≤ 1 / q / 2 - 1 + Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / q / 2 by positivity)
      rw [Real.log_div (by positivity) (by norm_num), one_div, Real.log_inv] at h
      rw [one_div]
      linarith
    have h2 : (0.4273 : ℝ) / 0.2514 ≤ 0.4273 / q :=
      div_le_div_of_nonneg_left (by norm_num) hq0 hq
    have h3 : 0.9273 / q = 0.4273 / q + 1 / q / 2 := by field_simp; norm_num
    have l2 := Real.log_two_lt_d9
    have h4 : (1.69 : ℝ) ≤ 0.4273 / 0.2514 := by norm_num
    linarith
  · have a1 : s054Φ1 0.9274 ≤ 0.9220 := by
      unfold s054Φ1; linarith
    have a2 : s054Φ1 (0.9273 / q) ≤ 0.9220 := by
      have hmono : s054Φ1 (0.9273 / q) ≤ s054Φ1 (0.9273 / 0.2514) :=
        s054Φ1_anti (by norm_num) (div_le_div_of_nonneg_left (by norm_num) hq0 hq)
      refine hmono.trans ?_
      unfold s054Φ1
      rw [Real.log_div (by norm_num) (by norm_num)]
      have : (3.68854 : ℝ) ≤ 0.9273 / 0.2514 := by norm_num
      linarith
    have b1 : s054Φ2 0.9273 ≤ -0.9223 := by
      unfold s054Φ2; linarith
    have b2 : s054Φ2 (0.9274 * q) ≤ -0.9223 := by
      have hmono : s054Φ2e 0 (0.9274 * q) ≤ s054Φ2e 0 (0.9274 * 0.2514) :=
        s054Φ2e_mono (by positivity) (by linarith) (by norm_num)
      rw [s054Φ2e_zero, s054Φ2e_zero] at hmono
      refine hmono.trans ?_
      unfold s054Φ2
      rw [Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have := max_le a1 a2
    have := max_le b1 b2
    linarith

/-! ## The half `lim inf = 0` -/

/-- **Theorem 52(b) at the position of Corollary 54.** For `q = 1 - p ≤ 0.2514` and every
frame of type E, the probability of a partition tends to `0` along the sizes `n` whose lattice
`{n q^m / L}` has a point in `[0.9273, 0.9274]`. -/
theorem S054_tendsto_zero {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514) (r : ℕ) :
    Tendsto (s071pi p (S052.typeE r))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ m : ℕ, 0.9273 * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ m ≤ 0.9274 * coverL p n}) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := s054_hyp hq0 hq
  have e : 1 - (1 - p) = p := by ring
  rw [e] at h2
  exact S052b_window hp0 hp1 r (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by linarith) h1 (by nlinarith) h2 h3 h4

/-- For `q ≤ 0.2514` the probability of a partition is below any `ε > 0` at infinitely many
sizes. -/
theorem S054_liminf {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514) (r : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop, s071pi p (S052.typeE r) n < ε := by
  have hp0 : 0 < p := by linarith
  have hev := (S054_tendsto_zero hp1 hq r).eventually (gt_mem_nhds hε)
  rw [eventually_inf_principal] at hev
  have hfr : ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | ∃ m : ℕ,
      0.9273 * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ m ≤ 0.9274 * coverL p n} := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, k, h1, h2⟩ := s056_sizes hp0 hp1 (c₁ := 0.9273) (c₂ := 0.9274)
      (by norm_num) (by norm_num) N
    exact ⟨n, hn, k, h1, h2⟩
  exact hfr.mp hev

/-- **Corollary 54, the half `lim inf = 0`**, for every frame of type E and every
`q = 1 - p ≤ 0.2514`. -/
theorem S054_liminf_eq {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514) (r : ℕ) :
    Filter.liminf (s071pi p (S052.typeE r)) atTop = 0 := by
  have hp0 : 0 < p := by linarith
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (s071pi p (S052.typeE r)) :=
    isBoundedUnder_of ⟨0, fun n => s054_pi_nonneg hp0 hp1 r n⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (s071pi p (S052.typeE r)) :=
    (isBoundedUnder_of ⟨1, fun n => s054_pi_le_one hp0 hp1 r n⟩ :
      IsBoundedUnder (· ≤ ·) atTop (s071pi p (S052.typeE r))).isCoboundedUnder_flip
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := S054_liminf hp1 hq r hε
    have := Filter.liminf_le_of_frequently_le (h.mono fun n hn => hn.le) hbdd
    linarith
  · exact Filter.le_liminf_of_le hcobdd
      (Eventually.of_forall fun n => s054_pi_nonneg hp0 hp1 r n)

/-- For `q ≤ 0.2514` no frame of type E is present. -/
theorem S054_not_present {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514) (r : ℕ) :
    ¬ Modal.Present p (S052.typeE r) := by
  intro h
  have h1 : ∀ᶠ n in atTop, 1 / 2 < s071pi p (S052.typeE r) n :=
    h.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := ((S054_liminf hp1 hq r (ε := 1 / 2) (by norm_num)).and_eventually
    h1).exists
  linarith

/-! ## The closed form for the half `lim sup = 1` -/

/-- `v(q) = 3 log 3 - 3 log (1 + 2q) + log q`. -/
noncomputable def s054v (q : ℝ) : ℝ := 3 * Real.log 3 - 3 * Real.log (1 + 2 * q) + Real.log q

/-- `q₀ = (3 √3 - 5)/4 = 0.0490381…`. -/
noncomputable def s054q0 : ℝ := (3 * Real.sqrt 3 - 5) / 4

/-- `v(q) = Φ₁(γ) + Φ₂(q γ)` at `γ = 3/(1 + 2q)`. -/
lemma s054_v_eq {q : ℝ} (hq0 : 0 < q) :
    s054Φ1 (3 / (1 + 2 * q)) + s054Φ2 (3 / (1 + 2 * q) * q) = s054v q := by
  have h1 : (0 : ℝ) < 1 + 2 * q := by linarith
  unfold s054Φ1 s054Φ2 s054v
  rw [Real.log_mul (by positivity) hq0.ne', Real.log_div (by norm_num) h1.ne']
  have e : 3 / (1 + 2 * q) + 2 * (3 / (1 + 2 * q) * q) = 3 := by field_simp
  linarith

lemma s054_sqrt3 : (1.7320508 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma s054q0_bounds : (0.04903 : ℝ) < s054q0 ∧ s054q0 < 0.04904 := by
  obtain ⟨h1, h2⟩ := s054_sqrt3
  unfold s054q0
  constructor <;> linarith

/-- `q₀` is a root of `(1 + 2q)³ = 27 q`. -/
lemma s054q0_root : (1 + 2 * s054q0) ^ 3 = 27 * s054q0 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold s054q0
  have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h]
  ring_nf
  rw [h3, h]
  ring

/-- For `0 < q < 1`: `v(q) > 0` iff `q > q₀`. -/
lemma s054_v_pos_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < s054v q ↔ s054q0 < q := by
  have h12 : (0 : ℝ) < 1 + 2 * q := by linarith
  have hlog : s054v q = Real.log (27 * q) - Real.log ((1 + 2 * q) ^ 3) := by
    unfold s054v
    rw [Real.log_mul (by norm_num) hq0.ne', Real.log_pow,
      show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨s1, s2⟩ := s054_sqrt3
  -- `27 q - (1 + 2q)³ = 8 (1 - q) (q - q₀) (q + (5 + 3 √3)/4)`
  have hfac : 27 * q - (1 + 2 * q) ^ 3 =
      8 * (1 - q) * (q - s054q0) * (q + (5 + 3 * Real.sqrt 3) / 4) := by
    unfold s054q0
    have : (q - (3 * Real.sqrt 3 - 5) / 4) * (q + (5 + 3 * Real.sqrt 3) / 4) =
        q ^ 2 + 5 / 2 * q + (25 - 9 * Real.sqrt 3 ^ 2) / 16 := by ring
    rw [mul_assoc, this, hs]; ring
  have hpos : 0 < 8 * (1 - q) * (q + (5 + 3 * Real.sqrt 3) / 4) := by
    have : 0 < q + (5 + 3 * Real.sqrt 3) / 4 := by linarith
    have : 0 < 1 - q := by linarith
    positivity
  rw [hlog, sub_pos, Real.log_lt_log_iff (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : 27 * q - (1 + 2 * q) ^ 3 ≤ 0 := by
      rw [hfac]
      have : (q - s054q0) * (8 * (1 - q) * (q + (5 + 3 * Real.sqrt 3) / 4)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
      nlinarith
    linarith
  · intro h
    have h1 : 0 < 27 * q - (1 + 2 * q) ^ 3 := by
      rw [hfac]
      have : 0 < (q - s054q0) * (8 * (1 - q) * (q + (5 + 3 * Real.sqrt 3) / 4)) :=
        mul_pos (by linarith) hpos
      nlinarith
    linarith

/-! ## The half `lim sup = 1`, conditional on Theorem 52(a) -/

/-- **Theorem 52(a) along the sizes of a window** (a hypothesis here; proved in the Lean
project only for `p = 1/2`, as `S052_present_half`, in the limit over all `n`): if on
`[c₁, c₂]` one has `q γ ≤ 1` and `Φ₁(γ) + Φ₂(q γ) ≥ δ > 0` (so that `Ψ⁻(n) ≥ δ` for every `n`
whose lattice has a point in `[c₁, c₂]`), then the probability of a partition tends to `1`
along the sizes with a lattice point in `[c₁, c₂]`. -/
def S052aWindow (p : ℝ) (r : ℕ) : Prop :=
  ∀ c1 c2 δ : ℝ, 0 < c1 → c1 < c2 → 0 < δ → c2 * (1 - p) ≤ 1 →
    (∀ γ : ℝ, c1 ≤ γ → γ ≤ c2 → δ ≤ s054Φ1 γ + s054Φ2 (γ * (1 - p))) →
    Tendsto (s071pi p (S052.typeE r))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ k : ℕ, c1 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧
        (n : ℝ) * (1 - p) ^ k ≤ c2 * coverL p n}) (𝓝 1)

/-- If Theorem 52(a) holds along windows, then for `q > q₀` the probability of a partition
exceeds `1 - ε` at infinitely many sizes. -/
theorem S054_limsup_of_52a {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ)
    (h52 : S052aWindow p r) (hq : s054q0 < 1 - p) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, 1 - ε < s071pi p (S052.typeE r) n := by
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 1 - p := ⟨_, rfl⟩
  unfold S052aWindow at h52
  rw [← hqdef] at hq h52
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hv : 0 < s054v q := (s054_v_pos_iff hq0 hq1).2 hq
  have h12 : (0 : ℝ) < 1 + 2 * q := by linarith
  obtain ⟨γ0, hγ0⟩ : ∃ γ0 : ℝ, γ0 = 3 / (1 + 2 * q) := ⟨_, rfl⟩
  have hγpos : 0 < γ0 := by rw [hγ0]; positivity
  have hveq : s054Φ1 γ0 + s054Φ2 (γ0 * q) = s054v q := by rw [hγ0]; exact s054_v_eq hq0
  have hexp : Real.exp (-(s054v q / 6)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hc1 : 0 < γ0 * Real.exp (-(s054v q / 6)) := by positivity
  have hc12 : γ0 * Real.exp (-(s054v q / 6)) < γ0 := by
    have := mul_lt_mul_of_pos_left hexp hγpos
    linarith
  have hc2q : γ0 * q ≤ 1 := by
    rw [hγ0, div_mul_eq_mul_div, div_le_one h12]; linarith
  have hT := h52 (γ0 * Real.exp (-(s054v q / 6))) γ0 (s054v q / 2) hc1 hc12 (by linarith) hc2q
    (by
      intro γ hγ1 hγ2
      have hγ : 0 < γ := lt_of_lt_of_le hc1 hγ1
      have hl1 : Real.log γ0 - s054v q / 6 ≤ Real.log γ := by
        have := Real.log_le_log hc1 hγ1
        rwa [Real.log_mul hγpos.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg]
          at this
      have hq2 : 0 ≤ 1 + 2 * q := h12.le
      have hm : (1 + 2 * q) * γ ≤ (1 + 2 * q) * γ0 := mul_le_mul_of_nonneg_left hγ2 hq2
      unfold s054Φ1 s054Φ2 at hveq ⊢
      rw [Real.log_mul hγpos.ne' hq0.ne'] at hveq
      rw [Real.log_mul hγ.ne' hq0.ne']
      nlinarith)
  have hev := hT.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  rw [eventually_inf_principal] at hev
  have hfr : ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | ∃ k : ℕ,
      γ0 * Real.exp (-(s054v q / 6)) * coverL p n ≤ (n : ℝ) * q ^ k ∧
        (n : ℝ) * q ^ k ≤ γ0 * coverL p n} := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, k, h1, h2⟩ := s056_sizes hp0 hp1 hc1 hc12 N
    rw [← hqdef] at h1 h2
    exact ⟨n, hn, k, h1, h2⟩
  exact hfr.mp hev

/-- **Corollary 54, conditional on Theorem 52(a)** (`S052aWindow`). For every frame of type E
and `q₀ < q ≤ 0.2514`, `q = 1 - p`, `q₀ = (3 √3 - 5)/4 = 0.04903…` (so in particular for
`0.0491 < q < 0.2514`): `lim inf π_n = 0` (proved without the hypothesis, `S054_liminf_eq`),
`lim sup π_n = 1`, and the frame is not present, not absent, and `π_n` has no limit. -/
theorem S054_of_52a {p : ℝ} (hp1 : p < 1) (r : ℕ) (h52 : S052aWindow p r)
    (hq : s054q0 < 1 - p) (hq' : 1 - p ≤ 0.2514) :
    Filter.liminf (s071pi p (S052.typeE r)) atTop = 0 ∧
    Filter.limsup (s071pi p (S052.typeE r)) atTop = 1 ∧
    ¬ Modal.Present p (S052.typeE r) ∧ ¬ Absent p (S052.typeE r) ∧
    s071Oscillating p (S052.typeE r) := by
  have hp0 : 0 < p := by linarith
  have hhi : ∀ {ε : ℝ}, 0 < ε → ∃ᶠ n in atTop, 1 - ε < s071pi p (S052.typeE r) n :=
    fun hε => S054_limsup_of_52a hp0 hp1 r h52 hq hε
  have hlo : ∀ {ε : ℝ}, 0 < ε → ∃ᶠ n in atTop, s071pi p (S052.typeE r) n < ε :=
    fun hε => S054_liminf hp1 hq' r hε
  refine ⟨S054_liminf_eq hp1 hq' r, ?_, S054_not_present hp1 hq' r, ?_, ?_⟩
  · have hbdd : IsBoundedUnder (· ≤ ·) atTop (s071pi p (S052.typeE r)) :=
      isBoundedUnder_of ⟨1, fun n => s054_pi_le_one hp0 hp1 r n⟩
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (s071pi p (S052.typeE r)) :=
      (isBoundedUnder_of ⟨0, fun n => s054_pi_nonneg hp0 hp1 r n⟩ :
        IsBoundedUnder (· ≥ ·) atTop (s071pi p (S052.typeE r))).isCoboundedUnder_flip
    refine le_antisymm ?_ ?_
    · exact Filter.limsup_le_of_le hcobdd
        (Eventually.of_forall fun n => s054_pi_le_one hp0 hp1 r n)
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h := hhi (half_pos hε)
      have := Filter.le_limsup_of_frequently_le (h.mono fun n hn => hn.le) hbdd
      linarith
  · intro h
    have h1 : ∀ᶠ n in atTop, s071pi p (S052.typeE r) n < 1 / 2 :=
      h.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := ((hhi (ε := 1 / 2) (by norm_num)).and_eventually h1).exists
    linarith
  · rintro ⟨l, hl⟩
    by_cases hl2 : l < 1 / 2
    · have h1 : ∀ᶠ n in atTop, s071pi p (S052.typeE r) n < 1 / 2 :=
        hl.eventually (gt_mem_nhds hl2)
      obtain ⟨n, hn1, hn2⟩ := ((hhi (ε := 1 / 2) (by norm_num)).and_eventually h1).exists
      linarith
    · push Not at hl2
      have h1 : ∀ᶠ n in atTop, 1 / 4 < s071pi p (S052.typeE r) n :=
        hl.eventually (lt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := ((hlo (ε := 1 / 4) (by norm_num)).and_eventually h1).exists
      linarith

end Modal.S054
