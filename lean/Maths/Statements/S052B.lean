import Maths.Random.S052BFirst
import Maths.Statements.S054

/-!
# S52(a) = Theorem 6.12(a) for every `p` (frames of type E, the second moment),
# with S53 for `p ≤ 1/2` and S54 = Corollary 8.1 without hypotheses

Source: `thesis/statements/052-type-e.md` (section "Proof of (a): the second moment"),
`053-type-e-present.md`, `054-type-e-oscillating.md`; the monograph, chapters 6 and 8, labels
`st:52`, `st:53`, `st:54`. Notation: `q = 1 - p`, `L = log_{1/q} n` (`coverL p n`),
`Φ₁(γ) = 2 + 2 log γ - γ`, `Φ₂(β) = 1 + log β - 2β` (`Modal.S054.s054Φ1`, `s054Φ2`),
`π_n = s071pi p (typeE r) n` the probability that the random frame of size `n` has a partition
for the frame of type E with `r` complete points.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **Theorem 52(a), for every `0 < p < 1`, every `r` and every `δ > 0`** (`S052a`): `π_n → 1`
  along the sizes `n` in `s052bPsiSet p δ`, the set of `n` for which there are `k, c : ℕ` with
  `n q^c ≤ L` and `Φ₁(n q^k / L) + Φ₂(n q^c / L) ≥ δ`. This set is `{n : Ψ⁻(n) ≥ δ}` of the
  book (`Ψ⁻(n)` is a maximum over the lattice points `γ = n q^k / L` and `β = n q^c / L ≤ 1`,
  which is attained; lattice points with negative exponent are `≥ n/L` and play no role; the
  equivalence with a formal `Ψ⁻` is not stated in Lean). `S052a_seq`: the book's form with an
  increasing sequence of sizes.
* `S052a_window`: `Modal.S054.S052aWindow p r` for every `0 < p < 1` and `r` (the lattice point
  `γ ∈ [c₁, c₂]` for `k` and `β = q γ` for `c = k + 1`); `S052a_window'`: the same without
  the hypotheses `c₁ < c₂` and `c₂ q ≤ 1`, which are not used.
* `s052b_core`: the common form (two windows `[c₁, c₂]` for `γ`, `[b₁, b₂]` for `β`, and
  `k ≤ c`); `s052b_window_at`: the bound at a single size, with an explicit function of `L`.
* **Corollary 53 for `p ≤ 1/2`** (`S053_present_le_half`): every frame of type E is present,
  by the book's hand argument (a lattice point in `(√2, 2√2]` and one in
  `(1/(2√2), 1/√2]`); `S053_chi_le_half`: `χ_ℱ ∉ ML^as` there.
* **Corollary 54 in full** (`S054_full`): for every `r` and `q₀ < q ≤ 0.2514`
  (`q₀ = (3√3 - 5)/4 = 0.04903…`): `lim inf π_n = 0`, `lim sup π_n = 1`, not present, not
  absent, no limit. `S054_limsup`: `π_n > 1 - ε` infinitely often for every `q > q₀` (no upper
  bound on `q`); `S054_not_absent`.

## Not verified

* Corollary 53 for `1/2 < p < 0.7485` (in the book a floating-point computation); the value
  `q* = 0.2514976`; nothing for `0.2514 < q < 1/2` beyond Theorem 52(a) itself.
* A formal definition of `Ψ⁻` as a maximum over the lattice `Λ_n` (see above).

## How the proof differs from the book's

* The book lists the changes to the proof of Theorem 45; here the Lean analysis of S045
  (`Facts … bound_le`, `EW_ge_P`, `EW_ge_exp`) is redone with `2` replaced by `Z = 1/q` and the
  constant `3` by a constant `M` (`Maths/Random/S052BFacts.lean`, `S052BFirst.lean`,
  `S052BReal.lean`). The combinatorial part (`EW2`, `prob_not_typeE_le`) is S045's and S052's,
  which were already proved for every `p`. Thresholds `ℓ₁ = ⌊L/3⌋`, `ℓ₂ = ⌊L/2⌋`,
  `ℓ₃ = ⌊L/4⌋`, `θ = Z^{ℓ₁}`, `θ' = Z^{ℓ₃}`, `j = ⌈L⌉`, as in S045 (the book defines a large
  overlap with `2 log_{1/q} L`; S045's reorganisation of Lemma 48 does not need it).
* The windows are arbitrary: the constants depend on `c₁, c₂, b₁, b₂, q` through
  `M = 1 + |c₂| + 1/c₁ + 1/b₁` and `A = 1 + |log c₁| + |log c₂| + |log b₁| + |log b₂|`; the
  first moment is `E W ≥ exp (δ L - (2A/ℓ + 3) log (L+1) - C)`, `ℓ = log (1/q)`. For `S052a`
  the a-priori bounds are `e^{-1} ≤ γ* ≤ 6` and `e^{-1}/4 ≤ β* ≤ 1` (`s052b_apriori`; the book
  has `3/4 ≤ γ* ≤ 4.2`), and `β* < γ*`, i.e. `k < c`, which the Lean analysis uses as `k ≤ c`
  (through S045's `min k (min c j) = k`; it follows from `Φ₁(γ) + Φ₂(β) > 0`, `β ≤ 1`).
* No error was found. The book's list of changes was not checked item by item against the
  book's own proof of Theorem 45: the Lean proof follows S045's reorganisation of that proof.

By an AI session (22 December 2026), not reviewed by a person.
-/

namespace Modal.S052B

open Modal.Random Modal.S045 Modal.S052 Modal.S054 Finset Filter Topology

/-! ## The sizes of two windows satisfy the facts -/

/-- What is needed of `L` (all of it holds for large `L`). -/
def s052bLarge (Z M L : ℝ) : Prop :=
  (16 ≤ L ∧ 8 * M * L ≤ Z ^ L ∧ 2 * (3 * L + 3) ^ 2 ≤ Z ^ L ∧ L ≤ Z ^ (L / 3) ∧
      s052bH Z M L ≤ 1 / 2 ∧ 8 * M ^ 2 * L ^ 2 ≤ Z ^ L ∧ M * L ≤ Z ^ (L / 2)) ∧
    s052bGam Z M L ≤ 1 ∧ s052bBet Z M L ≤ 1

lemma s052b_large_eventually {Z : ℝ} (hZ : 1 < Z) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, s052bLarge Z M L := by
  have hg := (s052b_tendsto_gam hZ M).eventually (ge_mem_nhds one_pos)
  filter_upwards [s052b_ev_real hZ M, hg, s052b_ev_bet_le hZ M,
    eventually_ge_atTop (0 : ℝ)] with L h1 h3 h4 h5
  exact ⟨h1, h3, h4.trans (Real.rpow_le_one_of_one_le_of_nonpos hZ.le (by linarith))⟩

/-- **The sizes of two windows satisfy the facts**: `c₁ L ≤ n q^k ≤ c₂ L`, `b₁ L ≤ n q^c`,
`k ≤ c`, `j = ⌈L⌉`, `ℓ₁ = ⌊L/3⌋`, `ℓ₂ = ⌊L/2⌋`, `ℓ₃ = ⌊L/4⌋`. -/
theorem s052b_facts_at {q M c1 c2 b1 L : ℝ} {n k c : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc1 : 0 < c1) (hb1 : 0 < b1) (hM1 : 1 ≤ M) (hMc : c2 ≤ M) (hM1c : 1 / c1 ≤ M)
    (hM1b : 1 / b1 ≤ M) (hn : (n : ℝ) = q⁻¹ ^ L) (hLg : s052bLarge q⁻¹ M L)
    (hcL : 1 ≤ c1 * L) (hbL : 1 ≤ b1 * L) (hkc : k ≤ c)
    (hW1 : c1 * L ≤ n * q ^ k) (hW2 : n * q ^ k ≤ c2 * L) (hV1 : b1 * L ≤ n * q ^ c) :
    S052BFacts q M n k c ⌈L⌉₊ ⌊L / 3⌋₊ ⌊L / 2⌋₊ ⌊L / 4⌋₊ L := by
  obtain ⟨⟨h16, h8, hbig, hcube, hsm, -, hML⟩, -, -⟩ := hLg
  have hZ1 : 1 < q⁻¹ := (one_lt_inv₀ hq0).2 hq1
  have hZ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := by linarith
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact Real.rpow_pos_of_pos hZ0 _
  set U : ℝ := n * q ^ k with hU
  set V : ℝ := n * q ^ c with hV
  have hU0 : 0 < U := by positivity
  have hV0 : 0 < V := by positivity
  have hU1 : 1 ≤ U := hcL.trans hW1
  have hV1' : 1 ≤ V := hbL.trans hV1
  have hZkU : q⁻¹ ^ k * U = n := by
    rw [hU, inv_pow]; field_simp
  have hZcV : q⁻¹ ^ c * V = n := by
    rw [hV, inv_pow]; field_simp
  have hZk0 : 0 < q⁻¹ ^ k := by positivity
  have hZc0 : 0 < q⁻¹ ^ c := by positivity
  have hsplit : q⁻¹ ^ (L / 2) * q⁻¹ ^ (L / 2) = n := by
    rw [← Real.rpow_add hZ0, hn]; congr 1; ring
  have hUM : U ≤ q⁻¹ ^ (L / 2) := by
    calc U ≤ c2 * L := hW2
      _ ≤ M * L := by gcongr
      _ ≤ _ := hML
  have hkge : L / 2 ≤ k := by
    have h1 : q⁻¹ ^ (L / 2) * U ≤ q⁻¹ ^ k * U := by
      rw [hZkU, ← hsplit]
      exact mul_le_mul_of_nonneg_left hUM (Real.rpow_pos_of_pos hZ0 _).le
    have h2 := le_of_mul_le_mul_right h1 hU0
    rw [← Real.rpow_natCast] at h2
    exact (Real.rpow_le_rpow_left_iff hZ1).1 h2
  have hkL : (k : ℝ) ≤ L := by
    have h1 : q⁻¹ ^ k ≤ q⁻¹ ^ L := by
      rw [← hn, ← hZkU]; exact le_mul_of_one_le_right hZk0.le hU1
    rw [← Real.rpow_natCast] at h1
    exact (Real.rpow_le_rpow_left_iff hZ1).1 h1
  have hcLe : (c : ℝ) ≤ L := by
    have h1 : q⁻¹ ^ c ≤ q⁻¹ ^ L := by
      rw [← hn, ← hZcV]; exact le_mul_of_one_le_right hZc0.le hV1'
    rw [← Real.rpow_natCast] at h1
    exact (Real.rpow_le_rpow_left_iff hZ1).1 h1
  have hj : L ≤ ⌈L⌉₊ ∧ (⌈L⌉₊ : ℝ) < L + 1 := ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hL0.le⟩
  have hl : ∀ r : ℝ, 0 < r → (⌊L / r⌋₊ : ℝ) ≤ L / r ∧ L / r - 1 ≤ ⌊L / r⌋₊ := fun r hr =>
    ⟨Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (L / r)]⟩
  obtain ⟨hl1a, hl1b⟩ := hl 3 (by norm_num)
  obtain ⟨hl2a, hl2b⟩ := hl 2 (by norm_num)
  obtain ⟨hl3a, hl3b⟩ := hl 4 (by norm_num)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have ht : ((k + c + ⌈L⌉₊ : ℕ) : ℝ) ≤ 3 * L + 3 := by
    push_cast; linarith [hj.2]
  have hak : q ^ k ≤ M * L / n := by
    rw [le_div_iff₀ hn0, mul_comm]
    calc U ≤ c2 * L := hW2
      _ ≤ M * L := by gcongr
  have hML1 : 1 ≤ M * L := by nlinarith
  have hqj : q ^ ⌈L⌉₊ ≤ 1 / n := by
    have e : q ^ ⌈L⌉₊ = (q⁻¹ ^ ⌈L⌉₊)⁻¹ := by rw [inv_pow, inv_inv]
    rw [e, one_div]
    refine inv_anti₀ hn0 ?_
    rw [hn, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hZ1.le hj.1
  have hZc1 : q⁻¹ ^ k * (c1 * L) ≤ n := by
    rw [← hZkU]; exact mul_le_mul_of_nonneg_left hW1 hZk0.le
  have hZb1 : q⁻¹ ^ c * (b1 * L) ≤ n := by
    rw [← hZcV]; exact mul_le_mul_of_nonneg_left hV1 hZc0.le
  refine
    { hq0 := hq0
      hq1 := hq1
      hM := hM1
      hL := h16
      hn := hn
      hk := hk1
      hkc := hkc
      hkj := by
        have : (k : ℝ) ≤ ⌈L⌉₊ := hkL.trans hj.1
        exact_mod_cast this
      ht := ht
      hnt := by
        have h2 : (2 * (k + c + ⌈L⌉₊ : ℕ) : ℝ) ≤ n := by
          rw [hn]; nlinarith
        exact_mod_cast h2
      ak := hak
      ac := by
        refine le_trans ?_ hak
        exact pow_le_pow_of_le_one hq0.le hq1.le hkc
      aj := by
        refine hqj.trans ?_
        exact div_le_div_of_nonneg_right hML1 hn0.le
      c2 := by
        rw [le_div_iff₀ hL0]
        calc q⁻¹ ^ c * L = q⁻¹ ^ c * (b1 * L) * (1 / b1) := by field_simp
          _ ≤ n * M := mul_le_mul hZb1 hM1b (by positivity) hn0.le
          _ = M * n := mul_comm _ _
      l12 := Nat.floor_le_floor (by linarith)
      l1le := hl1a
      l1ge := hl1b
      l2le := hl2a
      l2ge := hl2b
      l3le := hl3a
      l3ge := hl3b
      l1c := by
        have h1 : q⁻¹ ^ (2 * ⌊L / 3⌋₊) ≤ q⁻¹ ^ (2 * L / 3) := s052b_rpow_nat_le hZ1.le (by
          push_cast; linarith)
        refine h1.trans ?_
        rw [le_div_iff₀ hL0]
        have h2 : (n : ℝ) = q⁻¹ ^ (2 * L / 3) * q⁻¹ ^ (L / 3) := by
          rw [← Real.rpow_add hZ0, hn]; congr 1; ring
        have h3 : 0 < q⁻¹ ^ (2 * L / 3) := Real.rpow_pos_of_pos hZ0 _
        calc q⁻¹ ^ (2 * L / 3) * L ≤ q⁻¹ ^ (2 * L / 3) * q⁻¹ ^ (L / 3) :=
              mul_le_mul_of_nonneg_left hcube h3.le
          _ = n := h2.symm
          _ ≤ M * n := le_mul_of_one_le_left hn0.le hM1
      eps := by rw [hn]; exact h8
      hkL := hkL
      k2 := by
        rw [le_div_iff₀ hL0]
        calc q⁻¹ ^ k * L = q⁻¹ ^ k * (c1 * L) * (1 / c1) := by field_simp
          _ ≤ n * M := mul_le_mul hZc1 hM1c (by positivity) hn0.le
          _ = M * n := mul_comm _ _
      hc1 := by linarith
      big := by rw [hn]; exact hbig
      hsmall := hsm
      kge := hkge }

/-! ## The first moment -/

/-- The constant `A = 1 + |log c₁| + |log c₂| + |log b₁| + |log b₂|`. -/
noncomputable def s052bA (c1 c2 b1 b2 : ℝ) : ℝ :=
  1 + |Real.log c1| + |Real.log c2| + |Real.log b1| + |Real.log b2|

/-- The lower bound for the expected number of good triples, as a function of `L`. -/
noncomputable def s052bE (q c1 c2 b1 b2 δ : ℝ) (L : ℝ) : ℝ :=
  Real.exp (δ * L - (2 * s052bA c1 c2 b1 b2 / Real.log q⁻¹ + 3) * Real.log (L + 1) -
    ((2 * |Real.log c2| / Real.log q⁻¹ + 2) * s052bA c1 c2 b1 b2 + 11))

lemma s052b_tendsto_E (q c1 c2 b1 b2 : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (s052bE q c1 c2 b1 b2 δ) atTop atTop :=
  s052b_tendsto_exp_lower hδ _ _

/-- `|1 + log x| ≤ 1 + |log a| + |log b|` for `a ≤ x ≤ b`. -/
lemma s052b_abs_log {a b x : ℝ} (ha : 0 < a) (h1 : a ≤ x) (h2 : x ≤ b) :
    |1 + Real.log x| ≤ 1 + |Real.log a| + |Real.log b| := by
  have hx : 0 < x := lt_of_lt_of_le ha h1
  have hlg1 : Real.log a ≤ Real.log x := Real.log_le_log ha h1
  have hlg2 : Real.log x ≤ Real.log b := Real.log_le_log hx h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

/-- **The first moment at one size** (the book's Lemma 46 for `q`). -/
theorem s052b_EW_at {q M c1 c2 b1 b2 δ L : ℝ} {n k c : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc1 : 0 < c1) (hb1 : 0 < b1) (hM1 : 1 ≤ M) (hMc : c2 ≤ M) (hM1c : 1 / c1 ≤ M)
    (hM1b : 1 / b1 ≤ M) (hn : (n : ℝ) = q⁻¹ ^ L) (hLg : s052bLarge q⁻¹ M L)
    (hcL : 1 ≤ c1 * L) (hbL : 1 ≤ b1 * L) (hkc : k ≤ c)
    (hW1 : c1 * L ≤ n * q ^ k) (hW2 : n * q ^ k ≤ c2 * L) (hV1 : b1 * L ≤ n * q ^ c)
    (hV2 : n * q ^ c ≤ b2 * L)
    (hδ : δ ≤ s054Φ1 (n * q ^ k / L) + s054Φ2 (n * q ^ c / L)) :
    s052bE q c1 c2 b1 b2 δ L ≤ s052bEW q n k c ⌈L⌉₊ := by
  have F := s052b_facts_at hq0 hq1 hc1 hb1 hM1 hMc hM1c hM1b hn hLg hcL hbL hkc hW1 hW2 hV1
  obtain ⟨⟨h16, -, -, -, -, hsq, -⟩, -, -⟩ := hLg
  have hZ1 : 1 < q⁻¹ := (one_lt_inv₀ hq0).2 hq1
  have hZ0 : 0 < q⁻¹ := inv_pos.2 hq0
  have hℓ : 0 < Real.log q⁻¹ := Real.log_pos hZ1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := F.npos
  have hc2 : 0 < c2 := by
    have : c1 * L ≤ c2 * L := hW1.trans hW2
    have := le_of_mul_le_mul_right this hL0
    linarith
  have hU0 : 0 < (n : ℝ) * q ^ k := by positivity
  have hV0 : 0 < (n : ℝ) * q ^ c := by positivity
  unfold s054Φ1 s054Φ2 at hδ
  set γ := (n : ℝ) * q ^ k / L with hγ
  set β := (n : ℝ) * q ^ c / L with hβ
  have hγ0 : 0 < γ := by positivity
  have hβ0 : 0 < β := by positivity
  have hγ1 : c1 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; exact hW1
  have hγ2 : γ ≤ c2 := by rw [hγ, div_le_iff₀ hL0]; exact hW2
  have hβ1 : b1 ≤ β := by rw [hβ, le_div_iff₀ hL0]; exact hV1
  have hβ2 : β ≤ b2 := by rw [hβ, div_le_iff₀ hL0]; exact hV2
  have hAγ : |1 + Real.log γ| ≤ s052bA c1 c2 b1 b2 := by
    have := s052b_abs_log hc1 hγ1 hγ2
    unfold s052bA
    linarith [abs_nonneg (Real.log b1), abs_nonneg (Real.log b2)]
  have hAβ : |1 + Real.log β| ≤ s052bA c1 c2 b1 b2 := by
    have := s052b_abs_log hb1 hβ1 hβ2
    unfold s052bA
    linarith [abs_nonneg (Real.log c1), abs_nonneg (Real.log c2)]
  set y := (|Real.log c2| + Real.log (L + 1)) / Real.log q⁻¹ with hy
  have hy0 : 0 ≤ y := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L + 1)
    rw [hy]; positivity
  have hZy : (n : ℝ) * q ^ k ≤ q⁻¹ ^ y := by
    rw [s052b_rpow_eq hZ0, hy, mul_div_cancel₀ _ hℓ.ne', Real.exp_add,
      Real.exp_log (by linarith)]
    have h1 : c2 ≤ Real.exp |Real.log c2| := by
      calc c2 = Real.exp (Real.log c2) := (Real.exp_log hc2).symm
        _ ≤ _ := Real.exp_le_exp.2 (le_abs_self _)
    calc (n : ℝ) * q ^ k ≤ c2 * L := hW2
      _ ≤ Real.exp |Real.log c2| * (L + 1) :=
          mul_le_mul h1 (by linarith) hL0.le (Real.exp_pos _).le
  have hZkU : q⁻¹ ^ k * ((n : ℝ) * q ^ k) = n := by
    rw [inv_pow]; field_simp
  have hky : L - y ≤ k := by
    have h1 : q⁻¹ ^ (L - y) * q⁻¹ ^ y ≤ q⁻¹ ^ k * q⁻¹ ^ y := by
      rw [← Real.rpow_add hZ0, sub_add_cancel, ← hn]
      nth_rewrite 1 [← hZkU]
      exact mul_le_mul_of_nonneg_left hZy (by positivity)
    have h2 := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hZ0 _)
    rw [← Real.rpow_natCast] at h2
    exact (Real.rpow_le_rpow_left_iff hZ1).1 h2
  have hcy : L - y ≤ c := by
    have : (k : ℝ) ≤ c := by exact_mod_cast hkc
    linarith
  have hj1 : (n : ℝ) * q ^ ⌈L⌉₊ ≤ 1 := by
    have e : q ^ ⌈L⌉₊ = (q⁻¹ ^ ⌈L⌉₊)⁻¹ := by rw [inv_pow, inv_inv]
    have h1 : (n : ℝ) ≤ q⁻¹ ^ ⌈L⌉₊ := by
      rw [hn, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hZ1.le (Nat.le_ceil _)
    rw [e, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h1
  have hmain := s052b_EW_ge_exp F (by rw [hn]; exact hsq) hj1 (γ := γ) (β := β)
    (A := s052bA c1 c2 b1 b2) (y := y) (δ := δ)
    (by rw [hγ, div_mul_cancel₀ _ hL0.ne']) (by rw [hβ, div_mul_cancel₀ _ hL0.ne']) hγ0 hβ0
    hAγ hAβ hy0 hky hcy (Nat.le_ceil _) (Nat.ceil_lt_add_one hL0.le).le hδ
  refine le_trans (le_of_eq ?_) hmain
  unfold s052bE
  congr 1
  rw [hy]
  field_simp
  ring

/-! ## The bound at one size -/

/-- **Theorem 52(a) at one size**: for `c₁ L ≤ n q^k ≤ c₂ L`, `b₁ L ≤ n q^c ≤ b₂ L`, `k ≤ c`,
`Φ₁(n q^k / L) + Φ₂(n q^c / L) ≥ δ` and `L` large, `1 - π_n` is at most a function of `L` that
tends to `0`, plus the block term. -/
theorem s052b_window_at {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {c1 c2 b1 b2 δ M : ℝ}
    (hc1 : 0 < c1) (hb1 : 0 < b1) (hM1 : 1 ≤ M) (hMc : c2 ≤ M) (hM1c : 1 / c1 ≤ M)
    (hM1b : 1 / b1 ≤ M) {n k c : ℕ} (hLg : s052bLarge (1 - p)⁻¹ M (coverL p n))
    (hcL : 1 ≤ c1 * coverL p n) (hbL : 1 ≤ b1 * coverL p n) (hkc : k ≤ c)
    (hW1 : c1 * coverL p n ≤ n * (1 - p) ^ k) (hW2 : (n : ℝ) * (1 - p) ^ k ≤ c2 * coverL p n)
    (hV1 : b1 * coverL p n ≤ n * (1 - p) ^ c) (hV2 : (n : ℝ) * (1 - p) ^ c ≤ b2 * coverL p n)
    (hδ : δ ≤ s054Φ1 (n * (1 - p) ^ k / coverL p n) + s054Φ2 (n * (1 - p) ^ c / coverL p n)) :
    1 - s071pi p (typeE r) n ≤
      s052bR (1 - p)⁻¹ M (s052bE (1 - p) c1 c2 b1 b2 δ) (coverL p n) +
        n * (r + 1) * n.choose (k + c + ⌈coverL p n⌉₊) *
          (1 - p) ^ (n / (r + 1) - (k + c + ⌈coverL p n⌉₊)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hZ1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ hq0).2 hq1
  have hZ0 : 0 < (1 - p)⁻¹ := inv_pos.2 hq0
  have hL16 : 16 ≤ coverL p n := hLg.1.1
  have hnpos : 0 < n := pos_of_coverL (by linarith)
  have hn : (n : ℝ) = (1 - p)⁻¹ ^ coverL p n := by
    rw [coverL, one_div, Real.rpow_logb hZ0 hZ1.ne' (by exact_mod_cast hnpos)]
  set L := coverL p n with hLdef
  have F := s052b_facts_at hq0 hq1 hc1 hb1 hM1 hMc hM1c hM1b hn hLg hcL hbL hkc hW1 hW2 hV1
  have hE := s052b_EW_at hq0 hq1 hc1 hb1 hM1 hMc hM1c hM1b hn hLg hcL hbL hkc hW1 hW2 hV1 hV2
    hδ
  have hE0 : 0 < s052bE (1 - p) c1 c2 b1 b2 δ L := Real.exp_pos _
  have hEW : 0 < s052bEW (1 - p) n k c ⌈L⌉₊ := lt_of_lt_of_le hE0 hE
  have hb := F.bound_le hLg.2.1 hLg.2.2 hEW
  simp only [sub_sub_cancel] at hb
  have hL1 := F.L1
  have hM0 := F.M0
  have hred := prob_not_typeE_le (n := n) (r := r) (l1 := ⌊L / 3⌋₊) (l2 := ⌊L / 2⌋₊)
    (l3 := ⌊L / 4⌋₊) (θ := (1 - p)⁻¹ ^ ⌊L / 3⌋₊) (θ' := (1 - p)⁻¹ ^ ⌊L / 4⌋₊) hp0 hp1
    (one_le_pow₀ hZ1.le) (one_le_pow₀ hZ1.le) F.hk (F.hk.trans F.hkc) (F.hk.trans F.hkj)
    (by have := F.hnt; have := F.hk; omega)
  have hg0 : 0 ≤ s052bGam (1 - p)⁻¹ M L := by unfold s052bGam; positivity
  have hb0 : 0 ≤ s052bBet (1 - p)⁻¹ M L := by unfold s052bBet; positivity
  have h1 : (1 + (L + 2) * (2 * Real.exp 1 * s052bGam (1 - p)⁻¹ M L)) /
      s052bEW (1 - p) n k c ⌈L⌉₊ ≤
      (1 + (L + 2) * (2 * Real.exp 1 * s052bGam (1 - p)⁻¹ M L)) /
        s052bE (1 - p) c1 c2 b1 b2 δ L :=
    div_le_div_of_nonneg_left (by positivity) hE0 hE
  have h2 : (L + 2) * (Real.exp (M * L) * s052bBet (1 - p)⁻¹ M L ^ ⌊L / 4⌋₊) /
      s052bEW (1 - p) n k c ⌈L⌉₊ ^ 2 ≤
      (L + 2) * (Real.exp (M * L) * s052bBet (1 - p)⁻¹ M L ^ ⌊L / 4⌋₊) /
        s052bE (1 - p) c1 c2 b1 b2 δ L ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hE0.le hE 2)
  unfold s071pi s052bR
  linarith

/-! ## Theorem 52(a) along a set of sizes -/

/-- **Theorem 52(a), the common form.** If for all large `n` in a set `S` there are sizes
`k ≤ c` with `c₁ L ≤ n q^k ≤ c₂ L`, `b₁ L ≤ n q^c ≤ b₂ L` and
`Φ₁(n q^k / L) + Φ₂(n q^c / L) ≥ δ > 0`, then the probability of a partition for the frame of
type E tends to `1` along `S`. -/
theorem s052b_core {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {c1 c2 b1 b2 δ : ℝ}
    (hc1 : 0 < c1) (hb1 : 0 < b1) (hδ : 0 < δ) (S : Set ℕ)
    (hS : ∀ᶠ n : ℕ in atTop, n ∈ S → ∃ k c : ℕ, k ≤ c ∧
      (c1 * coverL p n ≤ n * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ c2 * coverL p n) ∧
      (b1 * coverL p n ≤ n * (1 - p) ^ c ∧ (n : ℝ) * (1 - p) ^ c ≤ b2 * coverL p n) ∧
      δ ≤ s054Φ1 (n * (1 - p) ^ k / coverL p n) + s054Φ2 (n * (1 - p) ^ c / coverL p n)) :
    Tendsto (s071pi p (typeE r)) (atTop ⊓ 𝓟 S) (𝓝 1) := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hZ1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ hq0).2 hq1
  have hZ0 : 0 < (1 - p)⁻¹ := inv_pos.2 hq0
  set M : ℝ := 1 + |c2| + 1 / c1 + 1 / b1 with hM
  have hi1 : 0 ≤ 1 / c1 := by positivity
  have hi2 : 0 ≤ 1 / b1 := by positivity
  have hM1c : 1 / c1 ≤ M := by rw [hM]; linarith [abs_nonneg c2]
  have hM1b : 1 / b1 ≤ M := by rw [hM]; linarith [abs_nonneg c2]
  have hM1 : 1 ≤ M := by rw [hM]; linarith [abs_nonneg c2]
  have hMc : c2 ≤ M := by rw [hM]; linarith [le_abs_self c2]
  set P : ℕ → ℕ × ℕ → Prop := fun n kc => kc.1 ≤ kc.2 ∧
      (c1 * coverL p n ≤ n * (1 - p) ^ kc.1 ∧ (n : ℝ) * (1 - p) ^ kc.1 ≤ c2 * coverL p n) ∧
      (b1 * coverL p n ≤ n * (1 - p) ^ kc.2 ∧ (n : ℝ) * (1 - p) ^ kc.2 ≤ b2 * coverL p n) ∧
      δ ≤ s054Φ1 (n * (1 - p) ^ kc.1 / coverL p n) +
        s054Φ2 (n * (1 - p) ^ kc.2 / coverL p n) with hP
  set kc : ℕ → ℕ × ℕ := fun n => if h : ∃ x, P n x then Classical.choose h else (0, 0)
    with hkc
  have hkcP : ∀ n, (∃ x, P n x) → P n (kc n) := by
    intro n h
    have e : kc n = Classical.choose h := by simp only [hkc, h, ↓reduceDIte]
    rw [e]
    exact Classical.choose_spec h
  set tf : ℕ → ℕ := fun n => (kc n).1 + (kc n).2 + ⌈coverL p n⌉₊ with htf
  have hLt := tendsto_coverL hp0 hp1
  have hLarge := hLt.eventually ((s052b_large_eventually hZ1 M).and
    ((eventually_ge_atTop (1 / c1)).and (eventually_ge_atTop (1 / b1))))
  have hLarge' : ∀ᶠ n : ℕ in atTop, s052bLarge (1 - p)⁻¹ M (coverL p n) ∧
      1 ≤ c1 * coverL p n ∧ 1 ≤ b1 * coverL p n := by
    filter_upwards [hLarge] with n hn
    refine ⟨hn.1, ?_, ?_⟩
    · have := hn.2.1; rw [div_le_iff₀ hc1] at this; linarith
    · have := hn.2.2; rw [div_le_iff₀ hb1] at this; linarith
  -- the block term
  have hℓ : 0 < Real.log (1 / (1 - p)) := by
    rw [one_div]; exact Real.log_pos hZ1
  have hblk := blockterm_tendsto r hq0 hq1 tf (A := 3 / Real.log (1 / (1 - p))) (B := 3)
    (by positivity) (by norm_num) (by
      filter_upwards [hLarge'] with n hn
      have hL16 : 16 ≤ coverL p n := hn.1.1.1
      have hnpos : 0 < n := pos_of_coverL (by linarith)
      have hnL : (n : ℝ) = (1 - p)⁻¹ ^ coverL p n := by
        rw [coverL, one_div, Real.rpow_logb hZ0 hZ1.ne' (by exact_mod_cast hnpos)]
      have hk : ((kc n).1 : ℝ) ≤ coverL p n ∧ ((kc n).2 : ℝ) ≤ coverL p n + 1 := by
        by_cases h : ∃ x, P n x
        · obtain ⟨h0, ⟨h1, h2⟩, ⟨h3, -⟩, -⟩ := hkcP n h
          have F := s052b_facts_at hq0 hq1 hc1 hb1 hM1 hMc hM1c hM1b hnL hn.1 hn.2.1 hn.2.2
            h0 h1 h2 h3
          exact ⟨F.hkL, F.hc1⟩
        · have e : kc n = (0, 0) := by simp only [hkc, h, ↓reduceDIte]
          rw [e]; push_cast; constructor <;> linarith
      have hj := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ coverL p n)
      have e : coverL p n = Real.log n / Real.log (1 / (1 - p)) := rfl
      calc ((tf n : ℕ) : ℝ) ≤ 3 * coverL p n + 3 := by
            simp only [htf]; push_cast; linarith [hk.1, hk.2]
        _ = 3 / Real.log (1 / (1 - p)) * Real.log n + 3 := by rw [e]; ring)
  -- the main term
  have hR := (s052b_tendsto_R hZ1 M (s052b_tendsto_E (1 - p) c1 c2 b1 b2 hδ)).comp hLt
  have hsum := hR.add hblk
  rw [add_zero] at hsum
  have hlim1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsum).mono_left
    (inf_le_left (b := 𝓟 S))
  rw [sub_zero] at hlim1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one hp0.le hp1.le _)
  rw [eventually_inf_principal]
  filter_upwards [hLarge', hS] with n hn hSn hmem
  obtain ⟨k, c, hx⟩ := hSn hmem
  obtain ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hkcP n ⟨(k, c), hx⟩
  have := s052b_window_at hp0 hp1 r hc1 hb1 hM1 hMc hM1c hM1b hn.1 hn.2.1 hn.2.2 h0 h1 h2 h3 h4
    h5
  simp only [Function.comp, htf]
  linarith

/-! ## The window form (`c = k + 1`) -/

/-- **Theorem 52(a) along the sizes of a window, for every `p`** (without the hypotheses
`c₁ < c₂` and `c₂ q ≤ 1`): if `Φ₁(γ) + Φ₂(q γ) ≥ δ > 0` for all `γ ∈ [c₁, c₂]`, then the
probability of a partition for the frame of type E tends to `1` along the sizes `n` with
`c₁ L ≤ n q^k ≤ c₂ L` for some `k`. -/
theorem S052a_window' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {c1 c2 δ : ℝ}
    (hc1 : 0 < c1) (hδ : 0 < δ)
    (hΦ : ∀ γ : ℝ, c1 ≤ γ → γ ≤ c2 → δ ≤ s054Φ1 γ + s054Φ2 (γ * (1 - p))) :
    Tendsto (s071pi p (typeE r))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ k : ℕ, c1 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧
        (n : ℝ) * (1 - p) ^ k ≤ c2 * coverL p n}) (𝓝 1) := by
  have hq0 : 0 < 1 - p := by linarith
  refine s052b_core hp0 hp1 r (c1 := c1) (c2 := c2) (b1 := c1 * (1 - p)) (b2 := c2 * (1 - p))
    hc1 (by positivity) hδ _ ?_
  filter_upwards [(tendsto_coverL hp0 hp1).eventually_ge_atTop 1] with n hL hmem
  obtain ⟨k, h1, h2⟩ := hmem
  have hL0 : 0 < coverL p n := by linarith
  have e : (n : ℝ) * (1 - p) ^ (k + 1) = n * (1 - p) ^ k * (1 - p) := by rw [pow_succ]; ring
  refine ⟨k, k + 1, Nat.le_succ k, ⟨h1, h2⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [e]
    calc c1 * (1 - p) * coverL p n = c1 * coverL p n * (1 - p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hq0.le
  · rw [e]
    calc (n : ℝ) * (1 - p) ^ k * (1 - p) ≤ c2 * coverL p n * (1 - p) :=
          mul_le_mul_of_nonneg_right h2 hq0.le
      _ = c2 * (1 - p) * coverL p n := by ring
  · have := hΦ (n * (1 - p) ^ k / coverL p n) (by rw [le_div_iff₀ hL0]; exact h1)
      (by rw [div_le_iff₀ hL0]; exact h2)
    have e2 : (n : ℝ) * (1 - p) ^ (k + 1) / coverL p n =
        n * (1 - p) ^ k / coverL p n * (1 - p) := by rw [e]; ring
    rw [e2]
    exact this

/-- **Theorem 52(a) along the sizes of a window, for every `0 < p < 1` and every `r`**: the
hypothesis `Modal.S054.S052aWindow` of `Modal.S054.S054_of_52a` holds. -/
theorem S052a_window {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    Modal.S054.S052aWindow p r := by
  intro c1 c2 δ hc1 _ hδ _ hΦ
  exact S052a_window' hp0 hp1 r hc1 hδ hΦ

/-! ## Theorem 52(a) in the book's form -/

/-- The sizes with `Ψ⁻(n) ≥ δ`: there are lattice points `γ = n q^k / L` and
`β = n q^c / L ≤ 1` with `Φ₁(γ) + Φ₂(β) ≥ δ`. -/
def s052bPsiSet (p δ : ℝ) : Set ℕ :=
  {n : ℕ | ∃ k c : ℕ, (n : ℝ) * (1 - p) ^ c ≤ coverL p n ∧
    δ ≤ s054Φ1 (n * (1 - p) ^ k / coverL p n) + s054Φ2 (n * (1 - p) ^ c / coverL p n)}

/-- A-priori bounds: if `Φ₁(γ) + Φ₂(β) ≥ δ > 0` with `0 < β ≤ 1`, then
`e^{-1} ≤ γ ≤ 6`, `e^{-1}/4 ≤ β` and `β < γ`. -/
lemma s052b_apriori {γ β δ : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    (h : δ ≤ s054Φ1 γ + s054Φ2 β) :
    Real.exp (-1) ≤ γ ∧ γ ≤ 6 ∧ Real.exp (-1 - 2 * Real.log 2) ≤ β ∧ β < γ := by
  have hmono : γ ≤ β → s054Φ1 γ ≤ s054Φ1 β := fun hc => s054Φ1_mono hγ hc (by linarith)
  unfold s054Φ1 s054Φ2 at h
  unfold s054Φ1 at hmono
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have h2β : Real.log β ≤ 2 * β - 1 - Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (x := 2 * β) (by positivity)
    rw [Real.log_mul two_ne_zero hβ.ne'] at this; linarith
  have hγ2 : Real.log γ ≤ γ / 2 - 1 + Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (x := γ / 2) (by positivity)
    rw [Real.log_div hγ.ne' two_ne_zero] at this; linarith
  have hγ4 : Real.log γ ≤ γ / 4 - 1 + 2 * Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (x := γ / 4) (by positivity)
    rw [Real.log_div hγ.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      at this
    push_cast at this; linarith
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have h1 : -1 ≤ Real.log γ := by linarith
    calc Real.exp (-1) ≤ Real.exp (Real.log γ) := Real.exp_le_exp.2 h1
      _ = γ := Real.exp_log hγ
  · have h1 : -1 - 2 * Real.log 2 ≤ Real.log β := by linarith
    calc Real.exp (-1 - 2 * Real.log 2) ≤ Real.exp (Real.log β) := Real.exp_le_exp.2 h1
      _ = β := Real.exp_log hβ
  · by_contra hcon
    push Not at hcon
    have h1 := hmono hcon
    have h2 := Real.log_le_sub_one_of_pos hβ
    linarith

/-- **Theorem 52(a)** (`thm:type-E`, part (a)), for every `0 < p < 1`, every frame of type E
and every `δ > 0`: the probability of a partition tends to `1` along the sizes `n` with
`Ψ⁻(n) ≥ δ` (`s052bPsiSet p δ`). -/
theorem S052a {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (s071pi p (typeE r)) (atTop ⊓ 𝓟 (s052bPsiSet p δ)) (𝓝 1) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  refine s052b_core hp0 hp1 r (c1 := Real.exp (-1)) (c2 := 6)
    (b1 := Real.exp (-1 - 2 * Real.log 2)) (b2 := 1) (Real.exp_pos _) (Real.exp_pos _) hδ _ ?_
  filter_upwards [(tendsto_coverL hp0 hp1).eventually_ge_atTop 1] with n hL hmem
  obtain ⟨k, c, hc1, hΦ⟩ := hmem
  have hL0 : 0 < coverL p n := by linarith
  have hnpos : 0 < n := pos_of_coverL hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hγ0 : 0 < (n : ℝ) * (1 - p) ^ k / coverL p n := by positivity
  have hβ0 : 0 < (n : ℝ) * (1 - p) ^ c / coverL p n := by positivity
  have hβ1 : (n : ℝ) * (1 - p) ^ c / coverL p n ≤ 1 := by rw [div_le_one hL0]; exact hc1
  obtain ⟨a1, a2, a3, a4⟩ := s052b_apriori hγ0 hβ0 hβ1 hδ hΦ
  rw [le_div_iff₀ hL0] at a1 a3
  rw [div_le_iff₀ hL0] at a2
  refine ⟨k, c, ?_, ⟨a1, a2⟩, ⟨a3, by linarith⟩, hΦ⟩
  by_contra hcon
  push Not at hcon
  have h1 : (1 - p) ^ k ≤ (1 - p) ^ c := pow_le_pow_of_le_one hq0.le hq1.le hcon.le
  have h2 : (n : ℝ) * (1 - p) ^ k / coverL p n ≤ (n : ℝ) * (1 - p) ^ c / coverL p n := by
    gcongr
  linarith

/-- **Theorem 52(a), the book's form with a sequence of sizes**: if `(n_i)` is increasing and
`Ψ⁻(n_i) ≥ δ > 0` for all `i`, then the probability that a random frame of size `n_i` has a
partition for the frame of type E tends to `1`. -/
theorem S052a_seq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (ns : ℕ → ℕ) (hns : StrictMono ns) (h : ∀ i, ns i ∈ s052bPsiSet p δ) :
    Tendsto (fun i => s071pi p (typeE r) (ns i)) atTop (𝓝 1) :=
  (S052a hp0 hp1 r hδ).comp
    (tendsto_inf.2 ⟨hns.tendsto_atTop, tendsto_principal.2 (Eventually.of_forall h)⟩)

/-! ## Corollary 53 for `p ≤ 1/2` -/

/-- A lattice of ratio `q` has a point in `(q x, x]`. -/
lemma s052b_lattice {q x : ℝ} {n : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    (hn : x < n) : ∃ k : ℕ, q * x < n * q ^ k ∧ (n : ℝ) * q ^ k ≤ x := by
  classical
  have hn0 : (0 : ℝ) < n := hx.trans hn
  have hex : ∃ k : ℕ, (n : ℝ) * q ^ k ≤ x := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hx hn0) hq1
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀ hn0] at hk; linarith
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, mul_one] at hspec
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hmin := Nat.find_min hex (m := m) (by omega)
  push Not at hmin
  refine ⟨Nat.find hex, ?_, hspec⟩
  rw [hm, Nat.succ_eq_add_one, pow_succ]
  nlinarith

/-- `Φ₁ ≥ 1.25` on `[√2, 2√2]`. -/
lemma s052b_Φ1_ge {γ : ℝ} (h1 : √2 ≤ γ) (h2 : γ ≤ 2 * √2) : 1.25 ≤ s054Φ1 γ := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq' : 1.41421 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hlo := Real.log_two_gt_d9
  have ha : s054Φ1 √2 = 2 + Real.log 2 - √2 := by
    unfold s054Φ1; rw [Real.log_sqrt (by norm_num)]; ring
  have hb : s054Φ1 (2 * √2) = 2 + 3 * Real.log 2 - 2 * √2 := by
    unfold s054Φ1
    rw [Real.log_mul two_ne_zero hs2.ne', Real.log_sqrt (by norm_num)]; ring
  rcases le_total γ 2 with h | h
  · have := s054Φ1_mono hs2 h1 h
    linarith
  · have := s054Φ1_anti h h2
    linarith

/-- `Φ₂ ≥ -1.11` on `[√2/4, √2/2]`. -/
lemma s052b_Φ2_ge {β : ℝ} (h1 : √2 / 4 ≤ β) (h2 : β ≤ √2 / 2) : -1.11 ≤ s054Φ2 β := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hhi := Real.log_two_lt_d9
  have hβ : 0 < β := by linarith
  unfold s054Φ2
  rcases le_total β (1 / 2) with h | h
  · have h3 : Real.log (√2 / 4) ≤ Real.log β := Real.log_le_log (by positivity) h1
    rw [Real.log_div hs2.ne' (by norm_num), Real.log_sqrt (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h3
    push_cast at h3
    linarith
  · have h3 : Real.log (1 / 2) ≤ Real.log β := Real.log_le_log (by norm_num) h
    rw [one_div, Real.log_inv] at h3
    linarith

/-- **Corollary 53 for `p ≤ 1/2`** (`cor:type-E-present`, the range proved by hand in the
book): every frame of type E is present. -/
theorem S053_present_le_half {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (r : ℕ) :
    Present p (typeE r) := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hZ1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ hq0).2 hq1
  have hZ0 : 0 < (1 - p)⁻¹ := inv_pos.2 hq0
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hT := S052a hp0 hp1 r (δ := 0.1) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, n ∈ s052bPsiSet p 0.1 := by
    filter_upwards [(tendsto_coverL hp0 hp1).eventually (s052b_ev_real hZ1 1)] with n hn
    obtain ⟨h16, h8, -⟩ := hn
    have hnpos : 0 < n := pos_of_coverL (by linarith)
    have hnL : (n : ℝ) = (1 - p)⁻¹ ^ coverL p n := by
      rw [coverL, one_div, Real.rpow_logb hZ0 hZ1.ne' (by exact_mod_cast hnpos)]
    rw [← hnL] at h8
    set L := coverL p n with hL
    have hL0 : 0 < L := by linarith
    obtain ⟨k, hk1, hk2⟩ := s052b_lattice (x := 2 * √2 * L) (n := n) hq0 hq1 (by positivity)
      (by nlinarith)
    obtain ⟨c, hc1, hc2⟩ := s052b_lattice (x := √2 / 2 * L) (n := n) hq0 hq1 (by positivity)
      (by nlinarith)
    refine ⟨k, c, by nlinarith, ?_⟩
    have hγ := s052b_Φ1_ge (γ := n * (1 - p) ^ k / L)
      (by rw [le_div_iff₀ hL0]; nlinarith) (by rw [div_le_iff₀ hL0]; linarith)
    have hβ := s052b_Φ2_ge (β := n * (1 - p) ^ c / L)
      (by rw [le_div_iff₀ hL0]; nlinarith) (by rw [div_le_iff₀ hL0]; linarith)
    linarith
  exact hT.mono_left (le_inf le_rfl (le_principal_iff.2 hev))

/-- `χ_ℱ ∉ ML^as` for every frame `ℱ` of type E and `p ≤ 1/2`. -/
theorem S053_chi_le_half {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (r : ℕ) :
    chi (typeE r) ∉ MLas p (EPt r) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent hp0 (by linarith) (typeE r)).1 h
  have := tendsto_nhds_unique hab (S053_present_le_half hp0 hp r)
  norm_num at this

/-! ## Corollary 54 without hypotheses -/

/-- For `q > q₀ = (3√3 - 5)/4` the probability of a partition for a frame of type E exceeds
`1 - ε` at infinitely many sizes. -/
theorem S054_limsup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) (hq : s054q0 < 1 - p)
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n in atTop, 1 - ε < s071pi p (typeE r) n :=
  S054_limsup_of_52a hp0 hp1 r (S052a_window hp0 hp1 r) hq hε

/-- For `q > q₀` no frame of type E is absent. -/
theorem S054_not_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) (hq : s054q0 < 1 - p) :
    ¬ Absent p (typeE r) := by
  intro h
  have h1 : ∀ᶠ n in atTop, s071pi p (typeE r) n < 1 / 2 :=
    h.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ :=
    ((S054_limsup hp0 hp1 r hq (ε := 1 / 2) (by norm_num)).and_eventually h1).exists
  linarith

/-- **Corollary 54** (`cor:type-E-oscillating`). For every frame of type E and
`q₀ < q ≤ 0.2514`, `q = 1 - p`, `q₀ = (3√3 - 5)/4 = 0.04903…` (in particular for
`0.0491 < q < 0.2514`): `lim inf π_n = 0`, `lim sup π_n = 1`, and the frame is not present,
not absent, and `π_n` has no limit. -/
theorem S054_full {p : ℝ} (hp1 : p < 1) (r : ℕ) (hq : s054q0 < 1 - p) (hq' : 1 - p ≤ 0.2514) :
    Filter.liminf (s071pi p (typeE r)) atTop = 0 ∧
    Filter.limsup (s071pi p (typeE r)) atTop = 1 ∧
    ¬ Modal.Present p (typeE r) ∧ ¬ Absent p (typeE r) ∧
    s071Oscillating p (typeE r) :=
  S054_of_52a hp1 r (S052a_window (by linarith) hp1 r) hq hq'

end Modal.S052B
