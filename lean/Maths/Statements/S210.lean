import Maths.Statements.S208

/-!
# S210 (monograph chapter 12): sixteen frames of the kind of `𝓕_t` are present

Source: `thesis/statements/210-sixteen-frames-by-an-independent-set.md` and the monograph,
chapter 12. `p = 1/2`.

**The frames** `F(E, λ, α, g)` (`RF P` of `Maths/Random/S208Defs.lean`, `P = (aE, λ, α, g)`,
`aE = false` for `E = x₀₀`, `aE = true` for `E = x₁₀`): the central point `x = o 1 1 1` and ten
non-central points `w, j, u₁, u₀`, the two points of `{x₁₀, x₀₁, x₀₀}` other than `E`, and
`y₁₁, y₁₀, y₀₁, y₀₀`; `w` sees the points `x_{ab}` and `x`, itself iff `λ`, `j` iff `g`; `j` sees
the points `x_{ab}, y_{ab}, x`, and `w` iff `α`; every other point sees all points but `w, j`,
sees `w` iff it is `u₁` or its first index is `1`, and `j` iff it is `u₁, u₀` or its second index
is `1`.

## Statements

* `S210_central`: `x` is central in each frame; `S210_absent_count`: the number of absent arrows
  among the non-central points is `19 - λ - α - g` for `E = x₀₀` and `20 - λ - α - g` for
  `E = x₁₀` (the book's count; by `decide`); `S210_Ft`: `F(x₀₀, 0, 0, 0) ≅ 𝓕_t`.
* **(a)** `S210a`: each of the sixteen frames is present at `p = 1/2`.
* **(b)** `S210b`: every p-morphic image of one of them is present (Lemma 9).

## Proof

As the book: the proof of Theorems 207 and 208 with the prescription of the arrows inside `S`
(`pres`) and, for `E = x₁₀`, the other excluded combination (`excl`). All of it is done for a
general parameter in `Maths/Random/S208*.lean` (`s208_tendsto P`): `P(D) = 2^{-k²} β^{n-k}` for
every parameter (`pr_Dg`), the pair bound `P(D_σ ∧ D_σ') ≤ b(i)` of Theorem 207 in all cases with
one common `γ_i` (`pr_pairG_le`; the book's case analysis, including the impossible case `w ∈ J'`
for `E = x₁₀`, is covered because both exclusions together prescribe the `2k - i` arrows from `v`
into `S ∪ S'`), the marked sets with `m_k = k` or `k(k-1)` markings (`marks`, `ex_YG_eq`,
`ex_YG2_le`), the lemma (`partition`), and `P(H | D) → 1` (`pr_badH_le`). Only the limit.

## Not formalised

The counts of (b) (610 classes of images, 80 seven-point classes left open before Theorem 208) and
the Remarks.
-/

namespace Modal.S208

open Modal.Random Finset

/-- The sixteen parameters. -/
def pars : Finset Par := (univ : Finset (Bool × Bool × Bool × Bool)).image
  fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩

lemma pars_card : pars.card = 16 := by decide

/-- The central point `x = x₁₁`. -/
def xc (P : Par) : FPt P := ⟨.o true true true, by cases P; simp [Par.ex]⟩

/-- `x` is central. -/
theorem S210_central (P : Par) : IsCentral (RF P) (xc P) := by
  obtain ⟨aE, lam, al, g⟩ := P
  unfold IsCentral
  revert aE lam al g
  decide

/-- The number of absent arrows among the non-central points. -/
def absentCount (P : Par) : ℕ :=
  ((univ : Finset (FPt P × FPt P)).filter fun q =>
    q.1 ≠ xc P ∧ q.2 ≠ xc P ∧ ¬ RF P q.1 q.2).card

/-- The book's count: `19 - λ - α - g` for `E = x₀₀`, `20 - λ - α - g` for `E = x₁₀`. -/
theorem S210_absent_count (P : Par) :
    absentCount P + P.lam.toNat + P.al.toNat + P.g.toNat = if P.aE then 20 else 19 := by
  obtain ⟨aE, lam, al, g⟩ := P
  revert aE lam al g
  decide

/-- `F(x₀₀, 0, 0, 0)` is `𝓕_t`. -/
theorem S210_Ft : FrameIso (RF P0) Ft ftIso := ftIso_frameIso

/-- **Theorem 210(a)**: each of the sixteen frames is present at `p = 1/2`. -/
theorem S210a (P : Par) : Present (1 / 2) (RF P) := present_RF P

/-- **Theorem 210(b)**: every p-morphic image of one of them is present at `p = 1/2`. -/
theorem S210b (P : Par) {G : Type*} {RG : G → G → Prop} (h : MapsOnto (RF P) RG) :
    Present (1 / 2) RG :=
  s205_present_image (by norm_num) (by norm_num) (present_RF P) h

end Modal.S208
