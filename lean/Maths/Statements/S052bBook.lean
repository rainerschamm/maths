import Maths.Random.S052bbMoment
import Maths.Statements.S052Psi

/-!
# Theorem 52(b) (book Theorem 6.12(b)) in the book's form

Source: the monograph, chapter 6, `thm:type-E` (`st:52`), part (b), and its proof
"Proof of (b): the first moment" (Steps 0 to 5). Let `ℱ` be a frame of type E, `q = 1 - p`,
`L = log_{1/q} n`, `Λ_n = {n q^i / L : i ∈ ℤ}` and `Ψ(n) = max_{γ ∈ Λ_n} Φ₁(γ) + max_{β ∈ Λ_n} G(β)`
(`Modal.S052P.s052Psi`, the book's definition, from `S052Psi`). The book states:
if `Ψ(n_i) ≤ -δ < 0` along an increasing sequence then `Pr(G_{n_i} ↠ ℱ) → 0`; more precisely,
for all `n`, `Pr(G_n ↠ ℱ) ≤ E Y_n ≤ exp (L Ψ(n) + O(log² L))`.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

For every `0 < p < 1`, every `r` (the frame `typeE r`) and every `δ > 0`:
* `S052b_book`: `π_n → 0` along `atTop ⊓ 𝓟 {n | Ψ(n) ≤ -δ}`;
* `S052b_book_seq`: the book's sequence form (`StrictMono ns`, `Ψ(ns i) ≤ -δ` for all `i`);
* `S052b_book_bound` ("more precisely"): there is `K` (depending on `p` only) with
  `π_n ≤ E Y_n ≤ exp (L Ψ(n) + K (log L)²)` for all large `n` (`E Y_n` is `s054EY (1 - p) n`,
  the sum of Proposition 30; `π_n ≤ E Y_n` is Lemma 51 with Proposition 30, `s054_pi_le`);
* `s052b_EY_le`: for every `C ≥ 0`, for all large `n`,
  `E Y_n ≤ exp (L Ψ(n) + K₀ (log L)²) + exp (-C L)` with `K₀ = 25/(4ℓ) + 3`, `ℓ = log (1/q)`;
* `s052b_pair_le_psi`, `s052b_psi_ge`: `Φ₁(n q^k/L) + G(n q^c/L) ≤ Ψ(n)` for all natural `k, c`,
  and `Ψ(n) ≥ 2 log (2q) + log (q/2)` (the book's "Ψ is bounded below by a constant").

This replaces the window form `Modal.S054.S052b_window` (which needs a lattice point in a window
inside `[1/2, 1)` and extra exponent conditions): here every position of the lattice is covered,
e.g. `q = 0.03` with `0.4 ∈ Λ_n`.

## How the proof differs from the book's

The first moment is bounded at one size in `Maths/Random/S052bbMoment.lean` (`s052bb_EY_le`) from
the one-term bounds of `Maths/Random/S052bTerms.lean`, and the asymptotics are done here
(`s052bb_ev`). Differences from the book's Steps 0 to 5:
* one comparison `h(r; M) ≤ h(L; M) + (L - r)(log L - log M)` serves for `h(k; U_k)`,
  `h(c; U_k)` and `h(j; μ_c)`; with `log U_k = ℓ (L - k)` it gives
  `a_k ≤ exp (h(L; U_k) + (log L)²/(4ℓ))` for every `k`, so the book's Steps 2 and 3
  (`U_k > L³`, `μ_c > L³`) are not needed as separate cases;
* the main range of `c` is `L - X < c ≤ L` with `X = 3 log L / ℓ` (the book: `L - λ ≤ c ≤ L + 1`,
  `λ = 3 log_{1/q} L`, the same width); `c ≤ L - X` is negligible since `μ_c ≥ L³`;
* in `D_{k,c}` one Chernoff cut at `j₀ = ⌈L - X⌉` (classes `P` with fewer points have
  probability `≤ exp (-L²)`) instead of the book's three bullets; `G(β) = -β` (`β ≥ 1`) and the
  case `μ_c ≥ j₀` use `D ≤ 1` and `-β L ≤ L G(β) + 2X²/L`;
* `c > L` (the book's Step 4 with `c > L + 1` and `γ ≤ 6` / `γ > 6`): one bound for all `k` and
  `c`, `h(L; U) + h(c; U) - U ≤ L (1 + log 2) + (c - L)/2`, with a Chernoff cut at `⌈L/2⌉` in
  `D` giving `exp (-(L/2) log (L/2) + O(L) - (c - L))`, summed as a geometric series;
* `k > L` (the book's Step 1): `a_k ≤ (e/L)^k`, summed as a geometric series;
* the error is explicit: `K₀ (log L)²` with `K₀ = 25/(4ℓ) + 3`, and the negligible part is at
  most `exp (-C L)` for any `C`, which `Ψ ≥ 2 log (2q) + log (q/2)` absorbs.

## Not formalised

* "for all `n`" in the bound is "for all large `n`" here (the book's `O(log² L)` is asymptotic);
  no explicit threshold for `n`.
* The table of the smallest and largest values of `Ψ` and the concavity remarks after the
  theorem.

No error found in the book's statement or proof of (b).

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S052bB

open Modal.Random Modal.S052 Modal.S054 Modal.S052P Finset Filter Topology

/-! ## Eventual inequalities in `L` -/

lemma s052bb_ev_sq_le_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, L ^ 2 ≤ a * Real.exp (b * L) := by
  have h := s055_tendsto_pow_exp 2 hb
  filter_upwards [h.eventually (ge_mem_nhds ha)] with L hL
  calc L ^ 2 = L ^ 2 * Real.exp (-b * L) * Real.exp (b * L) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ a * Real.exp (b * L) := mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le

lemma s052bb_ev_logsq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Real.log L ^ 2 ≤ ε * L := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  filter_upwards [h.eventually (ge_mem_nhds hε), eventually_gt_atTop 0] with L hL hL0
  rwa [div_le_iff₀ hL0] at hL

lemma s052bb_ev_log_ge (a : ℝ) : ∀ᶠ L : ℝ in atTop, a ≤ Real.log L :=
  Real.tendsto_log_atTop.eventually_ge_atTop a

lemma s052bb_ev_log_half_ge (a : ℝ) : ∀ᶠ L : ℝ in atTop, a ≤ Real.log (L / 2) := by
  filter_upwards [s052bb_ev_log_ge (a + Real.log 2), eventually_gt_atTop 0] with L h hL
  rw [Real.log_div hL.ne' two_ne_zero]; linarith

lemma s052bb_mul_exp {L g D : ℝ} (h : L + g ≤ -D * L) :
    L * Real.exp g ≤ Real.exp (-D * L) := by
  have h1 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc L * Real.exp g ≤ Real.exp L * Real.exp g :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (L + g) := by rw [Real.exp_add]
    _ ≤ Real.exp (-D * L) := Real.exp_le_exp.2 h

/-- The width `X = 3 log L / ℓ` of the main range of `c`. -/
noncomputable def s052bX (q L : ℝ) : ℝ := 3 * Real.log L / (-Real.log q)

/-- The constant of the error term: `K = 25/(4ℓ) + 3`. -/
noncomputable def s052bK (q : ℝ) : ℝ := 25 / (4 * -Real.log q) + 3

/-! ### The six small pieces, as standalone real inequalities -/

lemma s052bb_p1 {ℓ L D : ℝ} (hD : 0 < D) (hLa : ℓ + D + 1 ≤ L) (hL1 : 1 ≤ L) :
    L * (Real.exp (ℓ * L ^ 2) * Real.exp (-(L ^ 3))) ≤ Real.exp (-D * L) := by
  rw [← Real.exp_add]
  refine s052bb_mul_exp ?_
  have h1 : (ℓ + D + 1) * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hLa (sq_nonneg L)
  have h2 : L ≤ L ^ 2 := by nlinarith
  have e : L * L ^ 2 = L ^ 3 := by ring
  have h4 : (D + 1) * L ≤ (D + 1) * L ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma s052bb_p2 {ℓ L D : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D) (hL1 : 1 ≤ L)
    (e1 : L ^ 2 ≤ Real.exp (-ℓ) / (2 * (ℓ + D + 1)) * Real.exp (ℓ / 2 * L)) :
    L * (Real.exp (ℓ * L ^ 2) * Real.exp (-(1 / 2 * Real.exp (ℓ * (L / 2 - 1))))) ≤
      Real.exp (-D * L) := by
  rw [← Real.exp_add]
  refine s052bb_mul_exp ?_
  have e : Real.exp (ℓ * (L / 2 - 1)) = Real.exp (-ℓ) * Real.exp (ℓ / 2 * L) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : (0 : ℝ) < 2 * (ℓ + D + 1) := by linarith
  have h2 := mul_le_mul_of_nonneg_left e1 hpos.le
  have e2 : 2 * (ℓ + D + 1) * (Real.exp (-ℓ) / (2 * (ℓ + D + 1)) *
      Real.exp (ℓ / 2 * L)) = Real.exp (-ℓ) * Real.exp (ℓ / 2 * L) := by field_simp
  rw [e2] at h2
  rw [e]
  have h3 : L ≤ L ^ 2 := by nlinarith
  have h4 : (D + 1) * L ≤ (D + 1) * L ^ 2 := mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

lemma s052bb_p3 {ℓ L D N : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D) (hL1 : 1 ≤ L)
    (hN : N = Real.exp (ℓ * L))
    (e2 : L ^ 2 ≤ ℓ / (2 * (2 * ℓ + D + 1)) * Real.exp (ℓ * L)) :
    L * (Real.exp (ℓ * L ^ 2) * Real.exp (ℓ * (L - N / 2))) ≤ Real.exp (-D * L) := by
  rw [← Real.exp_add, hN]
  refine s052bb_mul_exp ?_
  have hpos : (0 : ℝ) < 2 * (2 * ℓ + D + 1) := by linarith
  have h2 := mul_le_mul_of_nonneg_left e2 hpos.le
  have e3 : 2 * (2 * ℓ + D + 1) * (ℓ / (2 * (2 * ℓ + D + 1)) * Real.exp (ℓ * L)) =
      ℓ * Real.exp (ℓ * L) := by field_simp
  rw [e3] at h2
  have h3 : L ≤ L ^ 2 := by nlinarith
  have h4 : (D + 1) * L ≤ (D + 1) * L ^ 2 := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : ℓ * L ≤ ℓ * L ^ 2 := mul_le_mul_of_nonneg_left h3 hℓ.le
  have e4 : ℓ * L ^ 2 + ℓ * (L - Real.exp (ℓ * L) / 2) =
      ℓ * L ^ 2 + ℓ * L - ℓ * Real.exp (ℓ * L) / 2 := by ring
  rw [e4]
  nlinarith

lemma s052bb_p4 {L D X E : ℝ} (hL1 : 1 ≤ L) (hLb : D + 5 ≤ L) (hXL : X + 1 ≤ L)
    (hEL : E ≤ L) (hlog2 : Real.log 2 ≤ 1) :
    L * ((X + 1) * Real.exp (2 * Real.log 2 * L + E - L ^ 2)) ≤ Real.exp (-D * L) := by
  have h1 : (X + 1) * Real.exp (2 * Real.log 2 * L + E - L ^ 2) ≤
      Real.exp (L + (2 * Real.log 2 * L + E - L ^ 2)) := by
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp L]
  have hL0 : 0 ≤ L := by linarith
  refine (mul_le_mul_of_nonneg_left h1 hL0).trans (s052bb_mul_exp ?_)
  have h2 : 2 * Real.log 2 * L ≤ 2 * L := by nlinarith
  have h3 : (D + 5) * L ≤ L * L := mul_le_mul_of_nonneg_right hLb hL0
  nlinarith

lemma s052bb_p5 {L D B : ℝ} (hL1 : 1 ≤ L) (hB : L + B ≤ -D * L - L) :
    L * (2 * Real.exp B) ≤ Real.exp (-D * L) := by
  have h1 : 2 * Real.exp B ≤ Real.exp (L + B) := by
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp L]
  refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (s052bb_mul_exp ?_)
  linarith

lemma s052bb_p6 {L D : ℝ} (hL1 : 1 ≤ L) (hg : D + 2 ≤ Real.log L) :
    2 * Real.exp (L * (1 - Real.log L)) ≤ Real.exp (-D * L) := by
  have h1 : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc 2 * Real.exp (L * (1 - Real.log L)) ≤ Real.exp L * Real.exp (L * (1 - Real.log L)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (L + L * (1 - Real.log L)) := by rw [Real.exp_add]
    _ ≤ Real.exp (-D * L) := by
        refine Real.exp_le_exp.2 ?_
        have : (D + 2) * L ≤ Real.log L * L := mul_le_mul_of_nonneg_right hg (by linarith)
        nlinarith

lemma s052bb_six {L C : ℝ} (hL2 : 2 ≤ L) :
    6 * Real.exp (-(C + 3) * L) ≤ Real.exp (-C * L) := by
  have e : Real.exp (-C * L) = Real.exp (-(C + 3) * L) * Real.exp (3 * L) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have : 6 ≤ Real.exp (3 * L) := by linarith [Real.add_one_le_exp (3 * L)]
  have := Real.exp_pos (-(C + 3) * L)
  nlinarith

/-- The `B` piece: `L + B ≤ -D L - L`. -/
lemma s052bb_B_le {ℓ L D : ℝ} (hℓ : 0 < ℓ) (hL1 : 1 ≤ L)
    (hE : 25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ ≤ L) (hlog2 : Real.log 2 ≤ 1)
    (hh : 2 * (D + 6) ≤ Real.log (L / 2)) :
    L + (L * (1 + Real.log 2) + Real.log L ^ 2 / (4 * ℓ) + 1 / ℓ +
      L / 2 * (1 - Real.log (L / 2))) ≤ -D * L - L := by
  have h1 : Real.log L ^ 2 / (4 * ℓ) ≤ 25 / (4 * ℓ) * Real.log L ^ 2 := by
    rw [div_eq_mul_inv, mul_comm, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : 0 < (4 * ℓ)⁻¹ := by positivity
    linarith
  have h2 : L * (D + 6) ≤ L / 2 * Real.log (L / 2) := by nlinarith
  have h3 : L * Real.log 2 ≤ L := by nlinarith
  nlinarith

/-- The main term: `L (X + 1) exp (L P + E) ≤ exp (L P + K (log L)²)`. -/
lemma s052bb_main_le {ℓ L X P : ℝ} (hL1 : 1 ≤ L) (hXL : X + 1 ≤ L)
    (hg2 : 1 ≤ Real.log L) (hg3 : 1 / ℓ ≤ Real.log L) :
    L * ((X + 1) * Real.exp (L * P + (25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ))) ≤
      Real.exp (L * P + (25 / (4 * ℓ) + 3) * Real.log L ^ 2) := by
  have hL0 : 0 < L := by linarith
  have h1 : L * ((X + 1) * Real.exp (L * P + (25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ))) ≤
      L * L * Real.exp (L * P + (25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    exact mul_le_mul_of_nonneg_right hXL (Real.exp_pos _).le
  have h2 : L * L * Real.exp (L * P + (25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ)) =
      Real.exp (Real.log L + Real.log L +
        (L * P + (25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ))) := by
    rw [show Real.exp (Real.log L + Real.log L + (L * P + (25 / (4 * ℓ) * Real.log L ^ 2 +
      1 / ℓ))) = Real.exp (Real.log L) * Real.exp (Real.log L) * Real.exp (L * P +
      (25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ)) by rw [Real.exp_add, Real.exp_add],
      Real.exp_log hL0]
  rw [h2] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h3 : 1 / ℓ ≤ Real.log L ^ 2 := by nlinarith
  have h4 : Real.log L ≤ Real.log L ^ 2 := by nlinarith
  nlinarith

/-- The side conditions in `L` for `X = 3 log L / ℓ`. -/
lemma s052bb_X_facts {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL2 : 2 ≤ L) (hLc : 6 / ℓ ≤ L)
    (hg4 : ℓ / 3 ≤ Real.log L) (hlogL : Real.log L ≤ ℓ / 6 * L) :
    1 ≤ 3 * Real.log L / ℓ ∧ 2 * (3 * Real.log L / ℓ) ≤ L ∧
      3 * Real.log L / ℓ + 1 ≤ L ∧
      2 * (3 * Real.log L / ℓ) ≤ L * Real.log L := by
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hX2 : 2 * (3 * Real.log L / ℓ) ≤ L := by
    rw [mul_div_assoc', div_le_iff₀ hℓ]; nlinarith
  refine ⟨by rw [le_div_iff₀ hℓ]; linarith, hX2, by linarith, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hℓ]
  have : 6 ≤ L * ℓ := by rw [div_le_iff₀ hℓ] at hLc; linarith
  nlinarith

/-- `E = 25/(4ℓ) (log L)² + 1/ℓ` for `X = 3 log L / ℓ`. -/
lemma s052bb_E_eq {q L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    s052bbE q L (s052bX q L) = 25 / (4 * -Real.log q) * Real.log L ^ 2 + 1 / (-Real.log q) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  unfold s052bbE s052bX
  field_simp
  ring

/-- **The asymptotic analysis of the bound of `s052bb_EY_le`.** For large `L`, with
`X = 3 log L / ℓ`, the hypotheses of `s052bb_EY_le` hold, and the bound is at most
`exp (L P + K (log L)²) + exp (-C L)` for every `P`. -/
lemma s052bb_ev {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      (1 ≤ L ∧ 1 ≤ s052bX q L ∧ 2 * s052bX q L ≤ L ∧
        2 * s052bX q L ≤ L * Real.log L ∧
        2 * L ^ 2 ≤ Real.exp (-Real.log q * (s052bX q L - 1)) ∧
        2 * L ≤ Real.exp (-Real.log q * L) ∧ 1 ≤ Real.log (L / 2) ∧
        3 ≤ L * -Real.log q ∧
        2 * Real.exp 1 ≤ L) ∧
      ∀ (n : ℕ) (P : ℝ), (n : ℝ) = Real.exp (-Real.log q * L) →
        L * (Real.exp (-Real.log q * L ^ 2) * s052bbZ q L (s052bX q L) n +
          (s052bX q L + 1) * s052bbM q L (s052bX q L) P + 2 * Real.exp (s052bbB q L)) +
          2 * Real.exp (L * (1 - Real.log L)) ≤
        Real.exp (L * P + s052bK q * Real.log L ^ 2) + Real.exp (-C * L) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = -Real.log q := ⟨_, rfl⟩
  rw [← hℓ] at hl
  have hD0 : 0 < C + 3 := by linarith
  have hexpℓ : Real.exp (-ℓ) = q := by rw [hℓ, neg_neg, Real.exp_log hq0]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (ℓ + (C + 3) + 1),
    eventually_ge_atTop ((C + 3) + 5), eventually_ge_atTop (6 / ℓ),
    eventually_ge_atTop (2 / ℓ), eventually_ge_atTop (3 / ℓ),
    eventually_ge_atTop (2 * Real.exp 1), eventually_ge_atTop (2 * Real.exp ℓ),
    s052bb_ev_log_ge ((C + 3) + 2), s052bb_ev_log_ge 1, s052bb_ev_log_ge (1 / ℓ),
    s052bb_ev_log_ge (ℓ / 3),
    s052bb_ev_log_half_ge 1, s052bb_ev_log_half_ge (2 * ((C + 3) + 6)),
    s052bb_ev_logsq (ε := 2 * ℓ / 25) (by positivity),
    s056_log_le_eventually (c := ℓ / 6) (by positivity),
    s052bb_ev_sq_le_exp (a := Real.exp (-ℓ) / (2 * (ℓ + (C + 3) + 1))) (b := ℓ / 2)
      (by positivity) (by positivity),
    s052bb_ev_sq_le_exp (a := ℓ / (2 * (2 * ℓ + (C + 3) + 1))) (b := ℓ) (by positivity) hl,
    s052bb_ev_sq_le_exp (a := 1 / 2) (b := ℓ) (by norm_num) hl]
    with L hL2 hLa hLb hLc hLd hLe hLf hLg hg1 hg2 hg3 hg4 hh1 hh2 hsq hlogL e1 e2 e3
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hXe : s052bX q L = 3 * Real.log L / ℓ := by unfold s052bX; rw [hℓ]
  obtain ⟨hX1, hX2, hXL, hXlog⟩ := s052bb_X_facts hl hL2 hLc hg4 hlogL
  rw [← hXe] at hX1 hX2 hXL hXlog
  have hℓX : ℓ * s052bX q L = 3 * Real.log L := by rw [hXe]; field_simp
  have hL3 : Real.exp (3 * Real.log L) = L ^ 3 := by
    rw [show (3 : ℝ) * Real.log L = ((3 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_natCast_mul, Real.exp_log hL0]
  have hEe := s052bb_E_eq (L := L) hq0 hq1
  rw [← hℓ] at hEe
  have h1ℓ : 1 / ℓ ≤ L / 2 := by
    rw [div_le_iff₀ hl]; rw [div_le_iff₀ hl] at hLd; linarith
  have hsq' : 25 / (4 * ℓ) * Real.log L ^ 2 ≤ L / 2 := by
    have h1 : 25 / (4 * ℓ) * Real.log L ^ 2 ≤ 25 / (4 * ℓ) * (2 * ℓ / 25 * L) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e : 25 / (4 * ℓ) * (2 * ℓ / 25 * L) = L / 2 := by field_simp; ring
    linarith
  have hEL' : 25 / (4 * ℓ) * Real.log L ^ 2 + 1 / ℓ ≤ L := by linarith
  refine ⟨⟨hL1, hX1, hX2, hXlog, ?_, ?_, hh1, ?_, hLf⟩, ?_⟩
  · -- `2 L² ≤ exp (ℓ (X - 1)) = q L³`
    rw [← hℓ]
    have e : Real.exp (ℓ * (s052bX q L - 1)) = L ^ 3 * Real.exp (-ℓ) := by
      rw [mul_sub, hℓX, mul_one, sub_eq_add_neg, Real.exp_add, hL3]
    rw [e]
    have h1 : 2 ≤ L * Real.exp (-ℓ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos ℓ)]; linarith
    have h2 : 2 * L ^ 2 ≤ L * Real.exp (-ℓ) * L ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
    have e2 : L * Real.exp (-ℓ) * L ^ 2 = L ^ 3 * Real.exp (-ℓ) := by ring
    linarith
  · rw [← hℓ]
    have : L ≤ L ^ 2 := by nlinarith
    linarith
  · rw [← hℓ]; rw [div_le_iff₀ hl] at hLe; linarith
  intro n P hn
  rw [← hℓ] at hn ⊢
  have hp1 := s052bb_p1 (ℓ := ℓ) (D := C + 3) hD0 hLa hL1
  rw [← hL3, ← hℓX] at hp1
  have hp2 := s052bb_p2 hl hD0 hL1 e1
  have hp3 := s052bb_p3 hl hD0 hL1 hn e2
  have hEL : s052bbE q L (s052bX q L) ≤ L := by rw [hEe]; exact hEL'
  have hp4 := s052bb_p4 hL1 hLb hXL hEL hlog2
  have hp5 := s052bb_p5 (D := C + 3) (B := s052bbB q L) hL1 (by
    unfold s052bbB; rw [← hℓ]; exact s052bb_B_le hl hL1 hEL' hlog2 hh2)
  have hp6 := s052bb_p6 (D := C + 3) hL1 hg1
  have hsix := s052bb_six (C := C) hL2
  have hmain := s052bb_main_le (ℓ := ℓ) (P := P) hL1 hXL hg2 hg3
  rw [← hEe] at hmain
  have hK : s052bK q = 25 / (4 * ℓ) + 3 := by unfold s052bK; rw [hℓ]
  rw [hK]
  unfold s052bbZ s052bbM
  rw [← hℓ]
  set E := s052bbE q L (s052bX q L) with hE
  set X := s052bX q L with hX
  set A1 := Real.exp (-Real.exp (ℓ * X))
  set A2 := Real.exp (-(1 / 2 * Real.exp (ℓ * (L / 2 - 1))))
  set A3 := Real.exp (ℓ * (L - (n : ℝ) / 2))
  set Y := Real.exp (ℓ * L ^ 2)
  set M1 := Real.exp (L * P + E)
  set M2 := Real.exp (2 * Real.log 2 * L + E - L ^ 2)
  set B := Real.exp (s052bbB q L)
  have e : L * (Y * (A1 + A2 + A3) + (X + 1) * (M1 + M2) + 2 * B) +
      2 * Real.exp (L * (1 - Real.log L)) =
      L * (Y * A1) + L * (Y * A2) + L * (Y * A3) + L * ((X + 1) * M1) + L * ((X + 1) * M2) +
      L * (2 * B) + 2 * Real.exp (L * (1 - Real.log L)) := by ring
  rw [e]
  linarith [hp1, hp2, hp3, hp4, hp5, hp6, hsix, hmain]

/-! ## `Ψ(n)` bounds every lattice pair, and is bounded below -/

lemma s052bbG_eq : s052bbG = s052G := by
  funext β; unfold s052bbG s052G; rfl

/-- `Φ₁(n q^k / L) + G(n q^c / L) ≤ Ψ(n)` for all natural `k, c`. -/
lemma s052b_pair_le_psi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n)
    (hL : 0 < coverL p n) (k c : ℕ) :
    s054Φ1 ((n : ℝ) * (1 - p) ^ k / coverL p n) +
      s052bbG ((n : ℝ) * (1 - p) ^ c / coverL p n) ≤ s052Psi p n := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hx : 0 < (n : ℝ) / coverL p n := div_pos (by exact_mod_cast hn) hL
  obtain ⟨_, -, -, -, hG1⟩ := s052_isGreatest_Φ1 hx hq0 hq1
  obtain ⟨_, -, -, -, hG2⟩ := s052_isGreatest_G hx hq0 hq1
  rw [s052bbG_eq]
  unfold s052Psi
  exact add_le_add (le_csSup hG1.bddAbove ⟨_, s052_lat_nat k, rfl⟩)
    (le_csSup hG2.bddAbove ⟨_, s052_lat_nat c, rfl⟩)

/-- `Ψ(n) ≥ 2 log (2q) + log (q/2)`: the lattice has points in `(2q, 2]` and in `(q/2, 1/2]`. -/
lemma s052b_psi_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n)
    (hL : 0 < coverL p n) :
    2 * Real.log (2 * (1 - p)) + Real.log ((1 - p) / 2) ≤ s052Psi p n := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hx : 0 < (n : ℝ) / coverL p n := div_pos (by exact_mod_cast hn) hL
  obtain ⟨γ0, hγ0, hγ1, hγ2, hG1⟩ := s052_isGreatest_Φ1 hx hq0 hq1
  obtain ⟨β0, hβ0, hβ1, hβ2, hG2⟩ := s052_isGreatest_G hx hq0 hq1
  unfold s052Psi
  have h1 := le_csSup hG1.bddAbove ⟨γ0, hγ0, rfl⟩
  have h2 := le_csSup hG2.bddAbove ⟨β0, hβ0, rfl⟩
  have h3 : 2 * Real.log (2 * (1 - p)) ≤ s054Φ1 γ0 := by
    unfold s054Φ1
    have := Real.log_le_log (by positivity) hγ1.le
    linarith
  have h4 : Real.log ((1 - p) / 2) ≤ s052G β0 := by
    unfold s052G
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by linarith : β0 ≤ 1))]
    unfold s054Φ2
    have := Real.log_le_log (by positivity) hβ1.le
    linarith
  unfold s052Lat at *
  linarith

/-! ## Theorem 52(b) -/

/-- **The first moment in the book's form**, with an explicit error and the negligible terms
kept apart: for every `C ≥ 0`, for all large `n`,
`E Y_n ≤ exp (L Ψ(n) + K (log L)²) + exp (-C L)`, `L = log_{1/q} n`, `K = 25/(4ℓ) + 3`. -/
theorem s052b_EY_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, s054EY (1 - p) n ≤
      Real.exp (coverL p n * s052Psi p n + s052bK (1 - p) * Real.log (coverL p n) ^ 2) +
        Real.exp (-C * coverL p n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  filter_upwards [(tendsto_coverL hp0 hp1).eventually (s052bb_ev hq0 hq1 hC),
    eventually_ge_atTop 1] with n hev hn
  obtain ⟨⟨hL1, hX1, hX2, hXlog, hj, hn2, hLe, hLl, hLe2⟩, hb⟩ := hev
  have hnL := s054_n_eq hp0 hp1 hn
  have hL0 : 0 < coverL p n := by linarith
  refine (s052bb_EY_le hq0 hq1 hnL hn hL1 hX1 hX2 hXlog hj (by rw [hnL]; exact hn2) hLe hLl
    hLe2 (P := s052Psi p n) fun k c => s052b_pair_le_psi hp0 hp1 hn hL0 k c).trans ?_
  exact hb n _ hnL

/-- **Theorem 52(b), the limit, in the book's form**: for every `0 < p < 1`, every frame of
type E and every `δ > 0`, the probability of a partition tends to `0` along the sizes with
`Ψ(n) ≤ -δ`. -/
theorem S052b_book {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (s071pi p (typeE r)) (atTop ⊓ 𝓟 {n : ℕ | s052Psi p n ≤ -δ}) (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hl : 0 < -Real.log (1 - p) := by linarith [Real.log_neg hq0 hq1]
  have hK : 0 < s052bK (1 - p) := by unfold s052bK; positivity
  have hcov := tendsto_coverL hp0 hp1
  -- the bound `exp (-(δ/2) L) + exp (-L)` tends to `0`
  have hu : Tendsto (fun L : ℝ => Real.exp (-(δ / 2) * L) + Real.exp (-1 * L)) atTop
      (𝓝 0) := by
    have h1 := s055_tendsto_pow_exp 0 (b := δ / 2) (by linarith)
    have h2 := s055_tendsto_pow_exp 0 (b := 1) one_pos
    simp only [pow_zero, one_mul] at h1 h2
    simpa using h1.add h2
  have hlim := (hu.comp hcov).mono_left (inf_le_left (b := 𝓟 {n : ℕ | s052Psi p n ≤ -δ}))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => s054_pi_nonneg hp0 hp1 r n) ?_
  rw [eventually_inf_principal]
  filter_upwards [s052b_EY_le hp0 hp1 zero_le_one,
    hcov.eventually (s052bb_ev_logsq (ε := δ / (2 * s052bK (1 - p))) (by positivity)),
    hcov.eventually_ge_atTop 0] with n hEY hsq hL0 hΨ
  simp only [Function.comp]
  refine (s054_pi_le hp0 hp1 r n).trans (hEY.trans (add_le_add (Real.exp_le_exp.2 ?_)
    (le_of_eq (by ring_nf))))
  set L := coverL p n
  have h1 : L * s052Psi p n ≤ L * -δ := mul_le_mul_of_nonneg_left hΨ hL0
  have h2 : s052bK (1 - p) * Real.log L ^ 2 ≤ s052bK (1 - p) * (δ / (2 * s052bK (1 - p)) * L) :=
    mul_le_mul_of_nonneg_left hsq hK.le
  have e : s052bK (1 - p) * (δ / (2 * s052bK (1 - p)) * L) = δ / 2 * L := by
    field_simp
  linarith

/-- **Theorem 52(b)**, the book's statement: if `(n_i)` is increasing and `Ψ(n_i) ≤ -δ < 0` for
all `i`, then `Pr(G_{n_i} ↠ ℱ) → 0`. -/
theorem S052b_book_seq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (ns : ℕ → ℕ) (hns : StrictMono ns) (h : ∀ i, s052Psi p (ns i) ≤ -δ) :
    Tendsto (fun i => s071pi p (typeE r) (ns i)) atTop (𝓝 0) :=
  (S052b_book hp0 hp1 r hδ).comp
    (tendsto_inf.2 ⟨hns.tendsto_atTop, tendsto_principal.2 (Eventually.of_forall h)⟩)

/-- **Theorem 52(b), "more precisely"**: there is a constant `K` (depending on `p` only) such
that for all large `n`, `Pr(G_n ↠ ℱ) ≤ E Y_n ≤ exp (L Ψ(n) + K (log L)²)`. -/
theorem S052b_book_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, s071pi p (typeE r) n ≤ s054EY (1 - p) n ∧
      s054EY (1 - p) n ≤ Real.exp (coverL p n * s052Psi p n + K * Real.log (coverL p n) ^ 2) := by
  set C := |2 * Real.log (2 * (1 - p)) + Real.log ((1 - p) / 2)| with hC
  refine ⟨s052bK (1 - p) + 1, ?_⟩
  have hcov := tendsto_coverL hp0 hp1
  filter_upwards [s052b_EY_le hp0 hp1 (abs_nonneg _ : (0 : ℝ) ≤ C),
    hcov.eventually (s052bb_ev_log_ge 1), hcov.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hEY hlog hL1 hn
  refine ⟨s054_pi_le hp0 hp1 r n, hEY.trans ?_⟩
  set L := coverL p n
  have hL0 : 0 < L := by linarith
  have hΨ := s052b_psi_ge hp0 hp1 hn hL0
  have h1 : -C ≤ s052Psi p n := by
    have := neg_abs_le (2 * Real.log (2 * (1 - p)) + Real.log ((1 - p) / 2))
    linarith
  have h2 : Real.exp (-C * L) ≤ Real.exp (L * s052Psi p n + s052bK (1 - p) * Real.log L ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have h3 : 0 ≤ s052bK (1 - p) * Real.log L ^ 2 := by
      have : 0 < -Real.log (1 - p) := by
        linarith [Real.log_neg (by linarith : (0 : ℝ) < 1 - p) (by linarith : 1 - p < 1)]
      unfold s052bK; positivity
    nlinarith
  have h4 : Real.exp (L * s052Psi p n + s052bK (1 - p) * Real.log L ^ 2) * 2 ≤
      Real.exp (L * s052Psi p n + (s052bK (1 - p) + 1) * Real.log L ^ 2) := by
    have e : L * s052Psi p n + (s052bK (1 - p) + 1) * Real.log L ^ 2 =
        L * s052Psi p n + s052bK (1 - p) * Real.log L ^ 2 + Real.log L ^ 2 := by ring
    rw [e, Real.exp_add (L * s052Psi p n + s052bK (1 - p) * Real.log L ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h5 : 1 ≤ Real.log L ^ 2 := by nlinarith
    linarith [Real.add_one_le_exp (Real.log L ^ 2)]
  linarith

end Modal.S052bB
