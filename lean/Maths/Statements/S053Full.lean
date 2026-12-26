import Maths.Statements.S052B
import Maths.Random.S053Real

/-!
# Corollary 53 = Corollary 6.14 in full: frames of type E are present for `q > 0.2515`

Source: `thesis/statements/053-type-e-present.md`; the monograph, chapter 6, label `st:53`
(`cor:type-E-present`): *let `q > 0.2515`, that is `p < 0.7485`; then every frame of type E is
present.* The book proves `q ≥ 1/2` by hand and rests `0.2515 < q < 1/2` on a floating-point
evaluation of `min Ψ⁻` at the kinks on a grid of `q` with step `10⁻⁴`, saying that the values
between grid points are not covered, "so for `0.2515 < q < 1/2` the corollary is a computation,
not a proof".

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `S053_present_gt_half`: for `1/2 < p ≤ 1 - 0.2514977` (that is `0.2514977 ≤ q < 1/2`) and every
  `r`, the frame of type E with `r` complete points is present; more precisely `Ψ⁻(n) ≥ 3 · 10⁻⁷`
  for all large `n` (`s053_psi_ev`, in the form `s052bPsiSet p (3 · 10⁻⁷)` of `S052a`).
* **`S053`, the book's statement**: for `0 < p < 0.7485` every frame of type E is present
  (with the Lean `S053_present_le_half` for `p ≤ 1/2`).
* `S053_sharp`: the same for `0 < p ≤ 1 - 0.2514977 = 0.7485023`, slightly beyond the book.
* `S053_chi`: `χ_ℱ ∉ ML^as` in the same range.

## How the proof differs from the book's

The grid is replaced by a proof (`Maths/Random/S053Real.lean`): with `ℓ = log (1/q)` and
`u = log γ`, the exponent `Φ₁(γ) + Φ₂(γ q^j)` is `3 + 3u - jℓ - e^u - 2e^{u-jℓ}`, jointly concave
in `(u, ℓ)`. Two quadrilaterals of the `(u, ℓ)`-plane cover a window of length `ℓ` of positions
for every `ℓ ∈ [0.69314718, 1.38032145]` (`j = 1` on one, `j = 2` on the other), so seven vertex
values (proved `≥ 3 · 10⁻⁷` with Taylor bounds for `exp`) bound `Ψ⁻` from below at every position
and every `q` at once. No kinks, no monotonicity of `K`, no continuity in `q` are needed.

## Findings

* The book's claim holds, and the book's doubt (continuity between grid points) is removed.
* The bound holds up to `q = 0.2514977`, so it confirms the positive side of `q* = 0.2514976`
  to the 7th digit: `min Ψ⁻ > 0` for every `q ∈ [0.2514977, 1/2)`. The negative side (that
  `π_n` has no limit just below `q*`) is in `Maths/Statements/S054Qstar.lean`
  (`Modal.S054S.S053_qstar`, for `q₀ < q ≤ 0.2514975`).

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S053F

open Modal.Random Modal.S045 Modal.S052 Modal.S054 Modal.S052B Modal.S053R Finset Filter
  Topology

/-- The exponent at a lattice point `γ` and `β = γ q^j` in the variables `u = log γ`,
`ℓ = log (1/q)`. -/
lemma s053_phi_eq {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q) (j : ℕ) :
    s054Φ1 γ + s054Φ2 (γ * q ^ j) = s053f j (Real.log γ) (-Real.log q) := by
  have hl : Real.log (γ * q ^ j) = Real.log γ - j * -Real.log q := by
    rw [Real.log_mul hγ.ne' (pow_pos hq j).ne', Real.log_pow]; ring
  have e1 : Real.exp (Real.log γ - j * -Real.log q) = γ * q ^ j := by
    rw [← hl, Real.exp_log (by positivity)]
  unfold s054Φ1 s054Φ2 s053f
  rw [hl, e1, Real.exp_log hγ]
  ring

/-- For `0.2514977 ≤ q < 1/2`: `Ψ⁻(n) ≥ 3 · 10⁻⁷` for all large `n`. -/
theorem s053_psi_ev {p : ℝ} (hp : 1 / 2 < p) (hp' : p ≤ 1 - 0.2514977) :
    ∀ᶠ n : ℕ in atTop, n ∈ s052bPsiSet p s053δ := by
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hZ1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ hq0).2 hq1
  have hZ0 : 0 < (1 - p)⁻¹ := inv_pos.2 hq0
  set q := 1 - p with hqdef
  set ℓ := -Real.log q with hℓdef
  -- the strip
  have hl1 : s053la ≤ ℓ := by
    have h2 : Real.log 2 < Real.log (1 / q) :=
      Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hq0]; linarith)
    rw [one_div, Real.log_inv] at h2
    have := Real.log_two_gt_d9
    unfold s053la; linarith
  have hl2 : ℓ ≤ s053lb := by
    have h2 : Real.log (1 / q) ≤ Real.log (1 / 0.2514977) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith))
    rw [one_div, Real.log_inv] at h2
    exact h2.trans s053_ell_le
  have hqe : q = Real.exp (-ℓ) := by rw [hℓdef, neg_neg, Real.exp_log hq0]
  have ht0 : 0 ≤ s053t ℓ := div_nonneg (by linarith) (by unfold s053la s053lb; norm_num)
  have ht1 : s053t ℓ ≤ 1 :=
    (div_le_one (by unfold s053la s053lb; norm_num)).2 (by linarith)
  have hAl : s053A ℓ + ℓ ≤ 2 := by
    have hl := s053_ell ℓ
    have e : s053A ℓ + ℓ =
        (1 - s053t ℓ) * (s053Aa + s053la) + s053t ℓ * (s053Ab + s053lb) := by
      unfold s053A; linear_combination hl
    rw [e]; unfold s053Aa s053Ab s053la s053lb; nlinarith
  have hX : Real.exp (s053A ℓ + ℓ) < 8 := by
    have h1 := Real.exp_le_exp.2 hAl
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos 1
    nlinarith
  filter_upwards [(tendsto_coverL hp0 hp1).eventually (s052b_ev_real hZ1 1)] with n hn
  obtain ⟨h16, h8, -⟩ := hn
  have hnpos : 0 < n := pos_of_coverL (by linarith)
  have hnL : (n : ℝ) = (1 - p)⁻¹ ^ coverL p n := by
    rw [coverL, one_div, Real.rpow_logb hZ0 hZ1.ne' (by exact_mod_cast hnpos)]
  rw [← hnL] at h8
  set L := coverL p n with hL
  have hL0 : 0 < L := by linarith
  set x := Real.exp (s053A ℓ + ℓ) * L with hx
  have hx0 : 0 < x := by positivity
  have hxn : x < n := by
    have : x < 8 * L := by rw [hx]; exact mul_lt_mul_of_pos_right hX hL0
    linarith
  obtain ⟨k, hk1, hk2⟩ := s052b_lattice (x := x) (n := n) hq0 hq1 hx0 hxn
  set γ := (n : ℝ) * q ^ k / L with hγ
  have hγ0 : 0 < γ := by
    have : (0 : ℝ) < n := by exact_mod_cast hnpos
    positivity
  have hu2 : Real.log γ ≤ s053A ℓ + ℓ := by
    rw [Real.log_le_iff_le_exp hγ0, hγ, div_le_iff₀ hL0]; exact hk2
  have hu1 : s053A ℓ < Real.log γ := by
    rw [Real.lt_log_iff_exp_lt hγ0, hγ, lt_div_iff₀ hL0]
    have e : Real.exp (s053A ℓ) * L = q * x := by
      rw [hx, hqe, ← mul_assoc, ← Real.exp_add]; ring_nf
    rw [e]; exact hk1
  obtain ⟨j, -, hj0, hjδ⟩ := s053_core hl1 hl2 hu1 hu2
  refine ⟨k, k + j, ?_, ?_⟩
  · have h1 : Real.exp (Real.log γ - j * ℓ) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 hj0
    have e : Real.exp (Real.log γ - j * ℓ) = γ * q ^ j := by
      rw [hℓdef, Real.exp_sub, Real.exp_log hγ0, mul_neg, ← Real.log_pow, Real.exp_neg,
        Real.exp_log (pow_pos hq0 j)]
      field_simp
    rw [e, hγ, div_mul_eq_mul_div, div_le_one hL0, mul_assoc, ← pow_add] at h1
    exact h1
  · have e : (n : ℝ) * q ^ (k + j) / L = γ * q ^ j := by rw [hγ, pow_add]; ring
    rw [e, s053_phi_eq hγ0 hq0 j]
    exact hjδ

/-- **Corollary 53 for `1/2 < p ≤ 1 - 0.2514977`**: every frame of type E is present. -/
theorem S053_present_gt_half {p : ℝ} (hp : 1 / 2 < p) (hp' : p ≤ 1 - 0.2514977) (r : ℕ) :
    Present p (typeE r) := by
  have hT := S052a (by linarith) (by linarith) r (δ := s053δ) (by unfold s053δ; norm_num)
  exact hT.mono_left (le_inf le_rfl (le_principal_iff.2 (s053_psi_ev hp hp')))

/-- **Corollary 53, slightly sharpened**: for `0 < p ≤ 0.7485023` (`q ≥ 0.2514977`) every frame
of type E is present. -/
theorem S053_sharp {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 - 0.2514977) (r : ℕ) :
    Present p (typeE r) := by
  rcases le_or_gt p (1 / 2) with h | h
  · exact S053_present_le_half hp0 h r
  · exact S053_present_gt_half h hp r

/-- **Corollary 53** (`cor:type-E-present`, book 6.14): for `q > 0.2515`, that is
`0 < p < 0.7485`, every frame of type E is present. -/
theorem S053 {p : ℝ} (hp0 : 0 < p) (hp : p < 0.7485) (r : ℕ) : Present p (typeE r) :=
  S053_sharp hp0 (by norm_num; linarith) r

/-- `χ_ℱ ∉ ML^as` for every frame `ℱ` of type E and `0 < p ≤ 0.7485023`. -/
theorem S053_chi {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 - 0.2514977) (r : ℕ) :
    chi (typeE r) ∉ MLas p (EPt r) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent hp0 (by linarith) (typeE r)).1 h
  have := tendsto_nhds_unique hab (S053_sharp hp0 hp r)
  norm_num at this

end Modal.S053F
