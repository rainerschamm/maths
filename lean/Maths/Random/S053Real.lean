import Mathlib

/-!
# Corollary 53 (book 6.14): the real-number part, a rigorous replacement of the grid

For `ℓ = log (1/q)` and a position `u = log γ` of a lattice point `γ = n q^k / L`, the exponent
`Φ₁(γ) + Φ₂(γ q^j)` of Theorem 52 is
`f_j(u, ℓ) = 3 + 3u - jℓ - e^u - 2 e^{u - jℓ}` (`s053f`), which is **jointly concave** in
`(u, ℓ)`. So on a quadrilateral its minimum is attained at a vertex.

The book (proof of Corollary 6.14) evaluates the minimum of `Ψ⁻` over the positions at the
kinks, in floating point, on a grid of `q` with step `10⁻⁴`, and notes that the values between
grid points are not covered. Here one quadrilateral pair in the `(u, ℓ)`-plane replaces the grid:

* the strip `0.69314718 ≤ ℓ ≤ 1.38032145` (that is `0.2514977 ≤ q < 1/2`, since
  `log 2 > 0.69314718`);
* the window `A(ℓ) < u ≤ A(ℓ) + ℓ` of length `ℓ` (every lattice has a point there), with
  `A` affine in `ℓ`, `A = 0.327` at the bottom and `A = -0.0751769` at the top;
* the split `S(ℓ)`, affine, `S = 0.327` at the bottom and `S = 1.2991717` at the top;
  `j = 1` (that is `β = γ q`) for `u ≤ S(ℓ)` and `j = 2` (`β = γ q²`) for `u > S(ℓ)`.

The seven vertex values are at least `3 · 10⁻⁷` (`s053_v1` … `s053_v7`), with the ten values
of `exp` bounded from above by a Taylor polynomial of degree 13 at `x/2` (`s053_exp_le`).
The narrowest margins, `3.1 · 10⁻⁷` and `4.1 · 10⁻⁷`, are at the top, next to the book's
`q* = 0.2514976`.

## Verified

* `s053_core`: for `0.69314718 ≤ ℓ ≤ 1.38032145` and `A(ℓ) < u ≤ A(ℓ) + ℓ` there is
  `j ∈ {1, 2}` with `u - jℓ ≤ 0` and `f_j(u, ℓ) ≥ 3 · 10⁻⁷`.
* `s053_ell_le`: `log (1 / 0.2514977) ≤ 1.38032145`.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S053R

open Real Finset

/-- `f_j(u, ℓ) = Φ₁(e^u) + Φ₂(e^{u - jℓ})`. -/
noncomputable def s053f (j : ℕ) (u ℓ : ℝ) : ℝ :=
  3 + 3 * u - j * ℓ - exp u - 2 * exp (u - j * ℓ)

/-- An upper bound for `exp x`, `|x| ≤ 2a ≤ 2`, by the Taylor polynomial of degree 13 at `x/2`. -/
lemma s053_exp_le {x a V : ℝ} (ha1 : a ≤ 1) (hx1 : -a ≤ x / 2) (hx2 : x / 2 ≤ a)
    (h : ((∑ i ∈ range 14, (x / 2) ^ i / (i.factorial : ℝ)) +
      a ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14))) ^ 2 ≤ V) :
    exp x ≤ V := by
  have hab : |x / 2| ≤ a := abs_le.2 ⟨hx1, hx2⟩
  have hb := Real.exp_bound (x := x / 2) (hab.trans ha1) (n := 14) (by norm_num)
  have h0 : 0 ≤ a := (abs_nonneg _).trans hab
  have hp : |x / 2| ^ 14 ≤ a ^ 14 := pow_le_pow_left₀ (abs_nonneg _) hab 14
  have hc : (0 : ℝ) ≤ (Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14) := by positivity
  have h1 := (abs_le.1 hb).2
  have h2 : exp (x / 2) ≤ (∑ i ∈ range 14, (x / 2) ^ i / (i.factorial : ℝ)) +
      a ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) := by
    have := mul_le_mul_of_nonneg_right hp hc
    push_cast at this h1 ⊢
    linarith
  have e : exp x = exp (x / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (exp_pos _).le h2 2).trans h

/-- A lower bound for `exp x` by the Taylor polynomial of degree 13 at `x/2`. -/
lemma s053_le_exp {x a V : ℝ} (ha1 : a ≤ 1) (hx1 : -a ≤ x / 2) (hx2 : x / 2 ≤ a)
        (h : V ≤ ((∑ i ∈ range 14, (x / 2) ^ i / (i.factorial : ℝ)) -
      a ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14))) ^ 2)
    (hpos : 0 ≤ (∑ i ∈ range 14, (x / 2) ^ i / (i.factorial : ℝ)) -
      a ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14))) :
    V ≤ exp x := by
  have hab : |x / 2| ≤ a := abs_le.2 ⟨hx1, hx2⟩
  have hb := Real.exp_bound (x := x / 2) (hab.trans ha1) (n := 14) (by norm_num)
  have hp : |x / 2| ^ 14 ≤ a ^ 14 := pow_le_pow_left₀ (abs_nonneg _) hab 14
  have hc : (0 : ℝ) ≤ (Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14) := by positivity
  have h1 := (abs_le.1 hb).1
  have h2 : (∑ i ∈ range 14, (x / 2) ^ i / (i.factorial : ℝ)) -
      a ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ exp (x / 2) := by
    have := mul_le_mul_of_nonneg_right hp hc
    push_cast at this h1 ⊢
    linarith
  have e : exp x = exp (x / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  exact h.trans (pow_le_pow_left₀ hpos h2 2)

/-- Convexity of `exp` along a segment. -/
lemma s053_exp_conv {x y s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    exp ((1 - s) * x + s * y) ≤ (1 - s) * exp x + s * exp y := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : (0 : ℝ) ≤ 1 - s)
    hs0 (by ring)
  simpa [smul_eq_mul] using h

/-- Convexity of `exp` on a quadrilateral (bilinear weights). -/
lemma s053_exp_conv4 {x1 x2 x3 x4 s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    exp ((1 - s) * ((1 - t) * x1 + t * x2) + s * ((1 - t) * x3 + t * x4)) ≤
      (1 - s) * ((1 - t) * exp x1 + t * exp x2) + s * ((1 - t) * exp x3 + t * exp x4) := by
  refine (s053_exp_conv hs0 hs1).trans ?_
  have h1 := s053_exp_conv (x := x1) (y := x2) ht0 ht1
  have h2 := s053_exp_conv (x := x3) (y := x4) ht0 ht1
  have hs' : 0 ≤ 1 - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hs', mul_le_mul_of_nonneg_left h2 hs0]

/-- **Joint concavity**: a lower bound at the four vertices of a quadrilateral holds inside. -/
lemma s053f_comb (j : ℕ) {u1 u2 u3 u4 l1 l2 s t δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : δ ≤ s053f j u1 l1) (h2 : δ ≤ s053f j u2 l2) (h3 : δ ≤ s053f j u3 l1)
    (h4 : δ ≤ s053f j u4 l2) :
    δ ≤ s053f j ((1 - s) * ((1 - t) * u1 + t * u2) + s * ((1 - t) * u3 + t * u4))
      ((1 - t) * l1 + t * l2) := by
  set w := (1 - s) * ((1 - t) * u1 + t * u2) + s * ((1 - t) * u3 + t * u4) with hw
  have E1 := s053_exp_conv4 (x1 := u1) (x2 := u2) (x3 := u3) (x4 := u4) hs0 hs1 ht0 ht1
  have E2 := s053_exp_conv4 (x1 := u1 - j * l1) (x2 := u2 - j * l2) (x3 := u3 - j * l1)
    (x4 := u4 - j * l2) hs0 hs1 ht0 ht1
  have ew : w - j * ((1 - t) * l1 + t * l2) =
      (1 - s) * ((1 - t) * (u1 - j * l1) + t * (u2 - j * l2)) +
        s * ((1 - t) * (u3 - j * l1) + t * (u4 - j * l2)) := by rw [hw]; ring
  rw [← hw] at E1
  rw [← ew] at E2
  have key : s053f j w ((1 - t) * l1 + t * l2) =
      (1 - s) * (1 - t) * s053f j u1 l1 + (1 - s) * t * s053f j u2 l2 +
        s * (1 - t) * s053f j u3 l1 + s * t * s053f j u4 l2 +
      (((1 - s) * ((1 - t) * exp u1 + t * exp u2) + s * ((1 - t) * exp u3 + t * exp u4)) -
        exp w) +
      2 * (((1 - s) * ((1 - t) * exp (u1 - j * l1) + t * exp (u2 - j * l2)) +
        s * ((1 - t) * exp (u3 - j * l1) + t * exp (u4 - j * l2))) -
        exp (w - j * ((1 - t) * l1 + t * l2))) := by
    unfold s053f; rw [hw]; ring
  rw [key]
  have w1 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have w2 : 0 ≤ (1 - s) * t := mul_nonneg (by linarith) ht0
  have w3 : 0 ≤ s * (1 - t) := mul_nonneg hs0 (by linarith)
  have w4 : 0 ≤ s * t := mul_nonneg hs0 ht0
  have k1 := mul_le_mul_of_nonneg_left h1 w1
  have k2 := mul_le_mul_of_nonneg_left h2 w2
  have k3 := mul_le_mul_of_nonneg_left h3 w3
  have k4 := mul_le_mul_of_nonneg_left h4 w4
  have hsum : (1 - s) * (1 - t) * δ + (1 - s) * t * δ + s * (1 - t) * δ + s * t * δ = δ := by
    ring
  linarith

/-- Reading off a vertex value from two upper bounds for `exp`. -/
lemma s053f_ge {j : ℕ} {u ℓ x V1 V2 δ : ℝ} (hx : u - j * ℓ = x) (h1 : exp u ≤ V1)
    (h2 : exp x ≤ V2) (h : δ ≤ 3 + 3 * u - j * ℓ - V1 - 2 * V2) : δ ≤ s053f j u ℓ := by
  unfold s053f; rw [hx]; linarith

/-! ## Ten values of `exp` -/

lemma s053_e1 : exp (0.327 : ℝ) ≤ 1.386801477181 :=
  s053_exp_le (a := 0.2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e2 : exp (-0.36614718 : ℝ) ≤ 0.693400738979 :=
  s053_exp_le (a := 0.2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e3 : exp (-1.05929436 : ℝ) ≤ 0.346700369684 :=
  s053_exp_le (a := 0.53) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e4 : exp (1.02014718 : ℝ) ≤ 2.773602952808 :=
  s053_exp_le (a := 0.52) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e5 : exp (-0.0751769 : ℝ) ≤ 0.927579383022 :=
  s053_exp_le (a := 0.04) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e6 : exp (-1.45549835 : ℝ) ≤ 0.233284077808 :=
  s053_exp_le (a := 0.73) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e7 : exp (1.2991717 : ℝ) ≤ 3.66625864756 :=
  s053_exp_le (a := 0.65) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e8 : exp (-0.08114975 : ℝ) ≤ 0.922055603279 :=
  s053_exp_le (a := 0.041) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e9 : exp (-1.4614712 : ℝ) ≤ 0.231894859929 :=
  s053_exp_le (a := 0.731) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

lemma s053_e10 : exp (1.30514455 : ℝ) ≤ 3.688222187692 :=
  s053_exp_le (a := 0.653) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-! ## The seven vertex values -/

/-- The bottom and top of the strip and the two affine functions at both ends. -/
def s053la : ℝ := 0.69314718
def s053lb : ℝ := 1.38032145
def s053Aa : ℝ := 0.327
def s053Ab : ℝ := -0.0751769
def s053Sb : ℝ := 1.2991717

/-- The margin `δ = 3 · 10⁻⁷`. -/
def s053δ : ℝ := 0.0000003

lemma s053_v1 : s053δ ≤ s053f 1 s053Aa s053la :=
  s053f_ge (x := -0.36614718) (by unfold s053Aa s053la; norm_num) s053_e1 s053_e2
    (by unfold s053δ s053Aa s053la; norm_num)

lemma s053_v2 : s053δ ≤ s053f 2 s053Aa s053la :=
  s053f_ge (x := -1.05929436) (by unfold s053Aa s053la; norm_num) s053_e1 s053_e3
    (by unfold s053δ s053Aa s053la; norm_num)

lemma s053_v3 : s053δ ≤ s053f 2 (s053Aa + s053la) s053la :=
  s053f_ge (x := -0.36614718) (V1 := 2.773602952808) (by unfold s053Aa s053la; norm_num)
    (by rw [show s053Aa + s053la = 1.02014718 by unfold s053Aa s053la; norm_num]
        exact s053_e4) s053_e2
    (by unfold s053δ s053Aa s053la; norm_num)

lemma s053_v4 : s053δ ≤ s053f 1 s053Ab s053lb :=
  s053f_ge (x := -1.45549835) (by unfold s053Ab s053lb; norm_num) s053_e5 s053_e6
    (by unfold s053δ s053Ab s053lb; norm_num)

lemma s053_v5 : s053δ ≤ s053f 1 s053Sb s053lb :=
  s053f_ge (x := -0.08114975) (by unfold s053Sb s053lb; norm_num) s053_e7 s053_e8
    (by unfold s053δ s053Sb s053lb; norm_num)

lemma s053_v6 : s053δ ≤ s053f 2 s053Sb s053lb :=
  s053f_ge (x := -1.4614712) (by unfold s053Sb s053lb; norm_num) s053_e7 s053_e9
    (by unfold s053δ s053Sb s053lb; norm_num)

lemma s053_v7 : s053δ ≤ s053f 2 (s053Ab + s053lb) s053lb :=
  s053f_ge (x := -1.45549835) (V1 := 3.688222187692) (by unfold s053Ab s053lb; norm_num)
    (by rw [show s053Ab + s053lb = 1.30514455 by unfold s053Ab s053lb; norm_num]
        exact s053_e10) s053_e6
    (by unfold s053δ s053Ab s053lb; norm_num)

/-! ## The strip -/

/-- The parameter `t ∈ [0, 1]` of `ℓ` in the strip. -/
noncomputable def s053t (ℓ : ℝ) : ℝ := (ℓ - s053la) / (s053lb - s053la)

/-- The lower end `A(ℓ)` of the window. -/
noncomputable def s053A (ℓ : ℝ) : ℝ := (1 - s053t ℓ) * s053Aa + s053t ℓ * s053Ab

/-- The split `S(ℓ)`. -/
noncomputable def s053S (ℓ : ℝ) : ℝ := (1 - s053t ℓ) * s053Aa + s053t ℓ * s053Sb

lemma s053_ell (ℓ : ℝ) : ℓ = (1 - s053t ℓ) * s053la + s053t ℓ * s053lb := by
  unfold s053t s053la s053lb; field_simp; ring

/-- **The core inequality**: in the strip, for a position `u` in the window `(A(ℓ), A(ℓ) + ℓ]`,
`j = 1` or `j = 2` gives `u - jℓ ≤ 0` and `f_j(u, ℓ) ≥ 3 · 10⁻⁷`. -/
theorem s053_core {ℓ u : ℝ} (hl1 : s053la ≤ ℓ) (hl2 : ℓ ≤ s053lb) (hu1 : s053A ℓ < u)
    (hu2 : u ≤ s053A ℓ + ℓ) :
    ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ u - j * ℓ ≤ 0 ∧ s053δ ≤ s053f j u ℓ := by
  have hd : (0 : ℝ) < s053lb - s053la := by unfold s053la s053lb; norm_num
  have ht0 : 0 ≤ s053t ℓ := div_nonneg (by linarith) hd.le
  have ht1 : s053t ℓ ≤ 1 := (div_le_one hd).2 (by linarith)
  have hl := s053_ell ℓ
  set t := s053t ℓ with htdef
  rcases le_or_gt u (s053S ℓ) with hS | hS
  · -- `j = 1`, the quadrilateral `A ≤ u ≤ S`
    refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · have e : s053S ℓ - ℓ = (1 - t) * (s053Aa - s053la) + t * (s053Sb - s053lb) := by
        unfold s053S; rw [← htdef]; linear_combination (-1 : ℝ) * hl
      have : s053S ℓ - ℓ ≤ 0 := by
        rw [e]; unfold s053Aa s053Sb s053la s053lb; nlinarith
      push_cast; linarith
    · have hpos : 0 < s053S ℓ - s053A ℓ := by linarith
      set s := (u - s053A ℓ) / (s053S ℓ - s053A ℓ) with hs
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
      have hs1 : s ≤ 1 := (div_le_one hpos).2 (by linarith)
      have hu : u = (1 - s) * ((1 - t) * s053Aa + t * s053Ab) +
          s * ((1 - t) * s053Aa + t * s053Sb) := by
        have e : s * (s053S ℓ - s053A ℓ) = u - s053A ℓ := by
          rw [hs]; field_simp
        unfold s053S s053A at e; rw [← htdef] at e; linear_combination -e
      rw [hu, hl]
      exact s053f_comb 1 hs0 hs1 ht0 ht1 s053_v1 s053_v4 s053_v1 s053_v5
  · -- `j = 2`, the quadrilateral `S ≤ u ≤ A + ℓ`
    refine ⟨2, Or.inr rfl, ?_, ?_⟩
    · have e : s053A ℓ - ℓ = (1 - t) * (s053Aa - s053la) + t * (s053Ab - s053lb) := by
        unfold s053A; rw [← htdef]; linear_combination (-1 : ℝ) * hl
      have : s053A ℓ - ℓ ≤ 0 := by
        rw [e]; unfold s053Aa s053Ab s053la s053lb; nlinarith
      push_cast; linarith
    · have hpos : 0 < s053A ℓ + ℓ - s053S ℓ := by linarith
      set s := (u - s053S ℓ) / (s053A ℓ + ℓ - s053S ℓ) with hs
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
      have hs1 : s ≤ 1 := (div_le_one hpos).2 (by linarith)
      have hu : u = (1 - s) * ((1 - t) * s053Aa + t * s053Sb) +
          s * ((1 - t) * (s053Aa + s053la) + t * (s053Ab + s053lb)) := by
        have e : s * (s053A ℓ + ℓ - s053S ℓ) = u - s053S ℓ := by
          rw [hs]; field_simp
        unfold s053S s053A at e; rw [← htdef] at e
        have hl' : ℓ = (1 - t) * s053la + t * s053lb := hl
        rw [hl'] at e; linear_combination -e
      rw [hu, hl]
      exact s053f_comb 2 hs0 hs1 ht0 ht1 s053_v2 s053_v6 s053_v3 s053_v7

/-- `log (1 / 0.2514977) ≤ 1.38032145`, i.e. `q ≥ 0.2514977` gives `ℓ ≤ s053lb`. -/
lemma s053_ell_le : Real.log (1 / 0.2514977) ≤ s053lb := by
  have h : (3.97617953 : ℝ) ≤ exp 1.38032145 :=
    s053_le_exp (a := 0.6902) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  unfold s053lb
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have : (1 / 0.2514977 : ℝ) ≤ 3.97617953 := by norm_num
  linarith

end Modal.S053R
