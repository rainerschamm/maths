import Maths.Random.S118Lim
import Maths.Statements.S112

/-!
# S118 = Theorem 118 (`\stno{118}`, monograph Theorem A.55, appendix A1)

**Statement.** Let `p = 1/2`. A frame `F` with central point `x`, non-central points `r`, `q'`,
`t` and the further points `Y` (all others), all with loops, such that

* (M1) there are no arrows between `r` and `q'`, and none from `t` to `q'`;
* (M2) every other absent arrow joins `t` and a point of `Y` (in one direction or both);
* (M3) some `f ∈ Y` has `f ↛ t` and `t → f`,

is present.

**What is verified.** `S118`: the general theorem, for every frame `RF` on `Option (Fin m)` with
central point `none` satisfying `S118Hyp RF P` (`Maths/Random/S118Frame.lean`: (M1)–(M3) with
all loops, (M2) spelled out as the list of present arrows among `r, q', t` and between `{r, q'}`
and `Y` and inside `Y`; `P = (r, q', t, f)` and the type bits `[u → t]`, `[t → u]`).
`S118_chi`: for coded frames, `χ_F ∉ ML^as(1/2)`. The book's examples, each checked against
`S118Hyp` by `decide`: frame 46973 (`m = 4`, the case `Y = {f}`) and the four six-point classes
24625023 (types Z, N), 24625019 (Z, Z; Theorem 115), 20905711 (Z, D; Theorem 117) and
**20445039** (Z, B; open before) (`S118_46973`, `S118_six`, `S118_six_chi`). Only the axioms
`propext`, `Classical.choice`, `Quot.sound`.

Not verified: the remarks after the theorem (that the statement fails without (M3) for frame
38893, why `t = 0.4L`, the exact expected numbers, the classifier `mutualPairTyped` and the claim
that these are all the classes with at most six points satisfying (M1)–(M3)).

**How the proof differs from the book's.** The outline is the book's: triples `(R, Q, T)` with
the event `G_ω` ((f), (d1), (d2)), the second moment of `W''`, and in step 3 pools cut out of
blocks by their arrows to and from `T`, with Lemma 38 for the partition. The changes:

* **Sizes.** `|Q| = k`, `|R| = c` are frame 30639's (`n 2^{-k} ∈ [√2 L, 2√2 L]`,
  `n 2^{-c} ∈ [L/√2, √2 L]`, so `c = k + 1`: the book's `r`, `q = r - 1`, `ρ`, `ς = 2ρ`, as in the
  Lean proof of Theorem 79); `|T| = ⌊2L/5⌋` (the book's `t = ⌊0.4 L⌋`); `M = ⌈L⌉`.
* **The counted event** is `G_ω` together with the book's stage 0 (every point of `R ∪ Q ∪ T`
  sends an arrow into `T`), which depends on other arrows than `G_ω`; so
  `Pr = Pr(G_ω) (1 - 2^{-b})^{|R ∪ Q ∪ T|}` and the factor goes into `ι → 1`. The second moment
  is bounded through `G_ω` alone (`E[W²] ≤ E[W''²]`, as in the book).
* **First moment.** `E ≥ e^{L/5 - 13 ln L - 31}` (`s118_Elow_ge`): the book's three factors, but
  with the windows of `β = n 2^{-c}/L` and `γ = n 2^{-k}/L` bounded separately and `L/b ≥ 2`
  (the book: `≥ 2.5`), so the constant is `0.23` instead of `0.325`.
* **Second moment.** Theorem 79's verified generic `s079_present_half`
  (`θ = 2^{(31/32)(L+1)}`), with the configurations written as Theorem 79's 4-tuples
  `(Q, R, T, ∅)`: the far pairs by `s079_far_Lam` (Lemma 80 with `V = ∅`, as the book says), the
  near and swapped pairs by S79's device and sums (`s079_card_KA`, `s079_sum_RQ` with `|V| = 0`),
  giving `E[W²]/E[W]² ≤ G(n) → 1`.
* **Step 3** is not done by conditioning on `G_ω`: Theorem 132's event `s132Ev` (for every
  `b`-set `T`, every point `u`, every block and every pair of type bits, `u` has more than
  `|R| + |Q|` successors in the block with the pool condition) is bounded by S132's union bound
  over `T` (`s118_notEv_tendsto`), instead of the book's `|Π_u| ≥ n^{0.19}` given `G_ω`.
* **Blocks and clusters** are Theorem 132's (reused as they stand, `S132Frame.lean`): fixed
  index blocks `[j w, (j+1) w)` with `w = ⌊n/(m+1)⌋`; each further point `u ≠ f` gets its whole
  pool (the book: the first `⌈2L⌉` points for types B, D, N); `P_f` is the set of points outside
  `R ∪ Q ∪ T` without an arrow into `T` minus the pools (the book's `P_{f₁}`, with `f` the
  distinguished point of type Z), `A` those with one minus the pools.

Files: `Maths/Random/S118Frame.lean` (the frames, the clusters, the partition),
`S118Core.lean` (the triples, `G_ω`, stage 0, uniqueness, the close pairs), `S118Size.lean` (the
sizes, `ι`, the first moment), `S118Ev.lean` (the event of step 3), `S118Lim.lean` (the
assembly). Verified 24 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

/-- **Theorem 118** (general): a frame with (M1)–(M3) is present at `p = 1/2`. -/
theorem S118 {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S118D m}
    (H : S118Hyp RF P) : Modal.Present (1 / 2) RF :=
  s118_present H

/-- **Theorem 118** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S118_chi {m code : ℕ} {P : S118D m} (H : S118Hyp (s017codeFrame m code) P) :
    Modal.chi (s017codeFrame m code) ∉ MLas (1 / 2) (Option (Fin m)) :=
  s112_chi_notMem (S118 H)

/-! ## The examples -/

/-- The data `(r, q', t, f)` for a coded frame, with the type bits read off the code. -/
def s118Dc (m code : ℕ) (r q t f : Fin m) : S118D m where
  r := r
  q := q
  t := t
  f := f
  rt := fun u => s017codeB m code (some u) (some t)
  tr := fun u => s017codeB m code (some t) (some u)

/-- Frame 46973: `r, q', t, f = y₃, y₄, y₂, y₁`. -/
lemma s118_hyp_46973 : S118Hyp (s017codeFrame 4 46973) (s118Dc 4 46973 2 3 1 0) := by
  constructor <;> decide

/-- Class 24625023 (types Z, N): `r, q', t, f = y₄, y₅, y₃, y₂`. -/
lemma s118_hyp_24625023 :
    S118Hyp (s017codeFrame 5 24625023) (s118Dc 5 24625023 3 4 2 1) := by
  constructor <;> decide

/-- Class 24625019 (types Z, Z; Theorem 115): `r, q', t, f = y₄, y₅, y₃, y₁`. -/
lemma s118_hyp_24625019 :
    S118Hyp (s017codeFrame 5 24625019) (s118Dc 5 24625019 3 4 2 0) := by
  constructor <;> decide

/-- Class 20905711 (types Z, D; Theorem 117): `r, q', t, f = y₂, y₄, y₅, y₁`. -/
lemma s118_hyp_20905711 :
    S118Hyp (s017codeFrame 5 20905711) (s118Dc 5 20905711 1 3 4 0) := by
  constructor <;> decide

/-- Class 20445039 (types Z, B): `r, q', t, f = y₂, y₃, y₅, y₁`. -/
lemma s118_hyp_20445039 :
    S118Hyp (s017codeFrame 5 20445039) (s118Dc 5 20445039 1 2 4 0) := by
  constructor <;> decide

/-- Frame 46973 is present (Theorem 79, type A, by Theorem 118's construction). -/
theorem S118_46973 : Modal.Present (1 / 2) (s017codeFrame 4 46973) := S118 s118_hyp_46973

/-- **Theorem 118, the four six-point classes**: 24625023, 24625019, 20905711 and 20445039 are
present at `p = 1/2`. -/
theorem S118_six :
    Modal.Present (1 / 2) (s017codeFrame 5 24625023) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 24625019) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20905711) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20445039) :=
  ⟨S118 s118_hyp_24625023, S118 s118_hyp_24625019, S118 s118_hyp_20905711,
    S118 s118_hyp_20445039⟩

/-- Their characteristic formulae are not in `ML^as` at `p = 1/2`. -/
theorem S118_six_chi :
    Modal.chi (s017codeFrame 5 24625023) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 24625019) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 20905711) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 20445039) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S118_chi s118_hyp_24625023, S118_chi s118_hyp_24625019, S118_chi s118_hyp_20905711,
    S118_chi s118_hyp_20445039⟩

end Modal.Random
