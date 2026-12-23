import Maths.Random.S130Asm
import Maths.Statements.S112

/-!
# S130 = Theorem 130 (`thm:seed-split-class`, monograph Theorem A.4, appendix A1)

**Statement.** Let `p = 1/2`. A frame `F` with a central point `x` and non-central points `s`,
the class points `K` and the further points `Y` (all others) with

* (S1) `s ↛ s`, and the points other than `s` with no arrow to `s` are exactly those of
  `K ≠ ∅`;
* (S2) every point of `K` has a loop, all arrows between points of `K` are present, `s → c` for
  `c ∈ K`;
* (S3) every point of `Y` has a loop, all arrows between different points of `Y` are present,
  and `s` has an arrow to every point of `Y` except possibly one, `r` (with arrows to and from
  every point of `K`);
* (S4) there are `θ_c > 0` (`c ∈ K`) with `χ = Σ θ_c ∈ [0.4, 2.5]` such that `θ(P) ≠ 1` for
  every `P ⊆ K`, every non-empty `P ⊆ K` with `θ(P) < 1` has a free point (a further point
  `f ≠ r` with `P_f = P` and `R_f = ∅`), and `θ(P_u) + θ(R_u) < 1` for every further point
  `u ≠ r` (`P_u`: the `c ∈ K` with `u ↛ c`; `R_u`: the `c ∈ K` with `c ↛ u`)

is present.

**What is verified.** `S130`: the theorem for the frames **without a point `r`** (`s` has an
arrow to every further point), for every frame `RF` on `Option (Fin m)` with central point
`none` satisfying `S130Hyp RF P` ((S1)–(S4) as above with real weights `P.θ`, the free points
given by a function `P.fr`). `S130_chi`: for coded frames, `χ_F ∉ ML^as(1/2)`. `S130_six`,
`S130_six_chi`: the two six-point classes that the book lists as new, 16236283 (`s = y5`,
`K = {y3, y4}`, `θ = 0.6, 0.6`) and 16113143 (`s = y5`, `K = {y2, y4}`, `θ = 1.05, 0.05`), both
without `r`, each checked against (S1)–(S4) by `decide` (with the weights in hundredths,
`S130Nat`, `s130_hyp_of_nat`), are present, and their characteristic formulae are not in
`ML^as`. Only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**Not verified.** The case with a point `r` (stage 1 of the book: `R_S`, `P_r = R_S`, the
window `(1.6, 3.2]`); no six-point class of the book needs it. The remarks after the theorem
(the reduction to Theorem 112 for `|K| = 1`, the examples with five and four points and frame
219, the grid computation of the bracket).

**How the proof differs from the book's.** The outline is the book's (a seed `S`, independent
with a class `C = Z(S) \ S` of `c₀ = Σ ⌊θ_c L⌋` points, cut in the order of its points into
parts `C_c` of `⌊θ_c L⌋` points (`s130part`, via `orderEmbOfFin`); the pattern of a point; pools
in blocks; the clusters of the free points are all remaining points with their pattern; `A` the
remaining points with pattern `∅`; Lemma 38; the second moment of `W''`), with these changes:

* Sizes: `k` with `(7/10)(1+χ)L < n 2^{-k} ≤ (7/5)(1+χ)L` (the book: `γ ∈ (a, 2a]` with
  `a = max(χ, 1)`). The bracket `1 + ln γ + χ(1 + ln(γ/χ)) − γ` is `≥ 1/4` there for every
  `χ ∈ [2/5, 5/2]` (`s130_bracket`, from `ln x ≥ 1 − 1/x`; the book: a grid of step `0.01`).
* The first moment: `s130_EW_tendsto`, a copy of the verified `s200_EW_tendsto` (Step 1 of
  Theorem 55(a)) for a class of up to `3L` points (error terms `26 L²/n` and `3`), as the book
  remarks; the second moment is the verified `s200_second_moment` with `K = 5`.
* Blocks: fixed index blocks `W_u` for every further point and a big block `W_0` as in the Lean
  proof of Theorem 112, the clusters of the first kind are the whole pools (the book: the first
  `⌈2L⌉` points of each pool). The pool of `u` requires pattern exactly `P_u` and no arrow from
  `C_c`, `c ∈ R_u`.
* Probability: Chebyshev in place of the book's Chernoff bounds, the gaps `δ`, `ζ`, `g` taken
  as minima over the finitely many sets; the deviation events are those of the numbers of points
  of a block that miss `CX(P)` (deviation `μ/2`) and that miss `CX(P ∪ {c})` (absolute deviation
  `μ/(8m)`), which give at least `μ/4` points of pattern exactly `P` (`s130_pat_ge`, using
  `2^{-⌊θ_c L⌋} ≤ 1/(8m)`); then the pools given the patterns (Chebyshev), then the required
  arrows. The stages of conditioning (`s059_stage`): the arrows into `C`, then also the arrows
  from `CX(R_u)` into the block of `u`. The failure bound is
  `m|S ∪ C| e₀ + 2^m n 2^{-b} + ((m + 2^m)(4 + 64m³) + 16m)/M + (m + 2^m) n 2^{-M/8}` with
  `e₀ = 2^{1-δL}`, `b = (1 + g/2)L`, `M = 2^{ζL}/(200(m+1))` (`s130_pr_fail`).
* The reduction to the second moment is the verified `s059_present_of_W''`.

Files: `Maths/Random/S130Frame.lean` (the construction and the failure event), `S130Map.lean`
(the hypotheses and the partition), `S130Prob.lean` (the failure event is unlikely),
`S130EW.lean` (the first moment for `c ≤ 3L`), `S130Lim.lean` (sizes, bracket, moments),
`S130Asm.lean` (exact patterns, blocks, means, assembly).
-/

namespace Modal.Random

open Finset

/-- **Theorem 130** (general, without a point `r`): a frame with (S1)–(S4) is present at
`p = 1/2`. -/
theorem S130 {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}
    (H : S130Hyp RF P) : Modal.Present (1 / 2) RF :=
  s130_present H

/-- **Theorem 130** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S130_chi {m code : ℕ} {P : S130D m} (H : S130Hyp (s017codeFrame m code) P) :
    Modal.chi (s017codeFrame m code) ∉ MLas (1 / 2) (Option (Fin m)) :=
  s112_chi_notMem (S130 H)

/-! ## Weights in hundredths -/

/-- (S1)–(S4) with the weights `θ_c = t_c/100`, in whole numbers (decidable). -/
structure S130Nat {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop) (P : S130D m)
    (t : Fin m → ℕ) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  arr_iff : ∀ i j, P.arr i j = true ↔ RF (some i) (some j)
  Kne : P.K.Nonempty
  sK : P.s ∉ P.K
  s1s : ¬ RF (some P.s) (some P.s)
  s1K : ∀ c ∈ P.K, ¬ RF (some c) (some P.s)
  s1Y : ∀ u ∈ P.Y, RF (some u) (some P.s)
  s2 : ∀ c ∈ P.K, ∀ d ∈ P.K, RF (some c) (some d)
  s2s : ∀ c ∈ P.K, RF (some P.s) (some c)
  s3 : ∀ u ∈ P.Y, ∀ v ∈ P.Y, RF (some u) (some v)
  s3s : ∀ u ∈ P.Y, RF (some P.s) (some u)
  tpos : ∀ c ∈ P.K, 0 < t c
  lo : 40 ≤ ∑ c ∈ P.K, t c
  hi : ∑ c ∈ P.K, t c ≤ 250
  ne : ∀ X ∈ P.K.powerset, ∑ c ∈ X, t c ≠ 100
  free : ∀ X ∈ P.K.powerset, X.Nonempty → ∑ c ∈ X, t c < 100 →
    P.fr X ∈ P.Y ∧ P.pat (P.fr X) = X ∧ P.rpat (P.fr X) = ∅
  sum : ∀ u ∈ P.Y, ∑ c ∈ P.pat u, t c + ∑ c ∈ P.rpat u, t c < 100

lemma s130_hyp_of_nat {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}
    {t : Fin m → ℕ} (hθ : ∀ c, P.θ c = (t c : ℝ) / 100) (N : S130Nat RF P t) :
    S130Hyp RF P := by
  have hth : ∀ X : Finset (Fin m), P.th X = ((∑ c ∈ X, t c : ℕ) : ℝ) / 100 := by
    intro X
    unfold S130D.th
    simp only [hθ]
    push_cast
    rw [sum_div]
  refine ⟨N.cen_out, N.cen_in, N.arr_iff, N.Kne, N.sK, N.s1s, N.s1K, N.s1Y, N.s2, N.s2s, N.s3,
    N.s3s, fun c hc => ?_, ?_, ?_, fun X hX => ?_, fun X hX hne hlt => ?_, fun u hu => ?_⟩
  · rw [hθ]
    have : (0 : ℝ) < t c := by exact_mod_cast N.tpos c hc
    positivity
  · rw [hth]
    have : (40 : ℝ) ≤ ((∑ c ∈ P.K, t c : ℕ) : ℝ) := by exact_mod_cast N.lo
    linarith
  · rw [hth]
    have : ((∑ c ∈ P.K, t c : ℕ) : ℝ) ≤ 250 := by exact_mod_cast N.hi
    linarith
  · rw [hth]
    intro h
    refine N.ne X (mem_powerset.2 hX) ?_
    have : ((∑ c ∈ X, t c : ℕ) : ℝ) = 100 := by
      rw [div_eq_iff (by norm_num)] at h; linarith
    exact_mod_cast this
  · rw [hth] at hlt
    refine N.free X (mem_powerset.2 hX) hne ?_
    have : ((∑ c ∈ X, t c : ℕ) : ℝ) < 100 := by
      rw [div_lt_one (by norm_num)] at hlt; exact hlt
    exact_mod_cast this
  · rw [hth, hth, ← add_div, div_lt_one (by norm_num)]
    have := N.sum u hu
    exact_mod_cast this

/-! ## The two six-point classes -/

/-- The data for a coded frame, with the weights in hundredths. -/
noncomputable def s130Dc (m code : ℕ) (s : Fin m) (K : Finset (Fin m)) (t : Fin m → ℕ)
    (fr : Finset (Fin m) → Fin m) : S130D m where
  s := s
  K := K
  θ := fun c => (t c : ℝ) / 100
  fr := fr
  arr := fun i j => s017codeB m code (some i) (some j)

/-- 16236283 (absent arrows 13 24 35 45 55): `s = y5`, `K = {y3, y4}`, `θ = 0.6, 0.6`;
`y1` is free for `{y3}`, `y2` for `{y4}`. -/
lemma s130_nat_16236283 :
    S130Nat (s017codeFrame 5 16236283)
      (s130Dc 5 16236283 4 {2, 3} ![0, 0, 60, 60, 0] fun X => if X = {2} then 0 else 1)
      ![0, 0, 60, 60, 0] := by
  constructor <;> decide

/-- 16113143 (absent arrows 14 25 34 43 45 55): `s = y5`, `K = {y2, y4}`, `θ = 1.05, 0.05`;
`y1` is free for `{y4}`, `y3` has the pattern `{y4}` and `R = {y4}`. -/
lemma s130_nat_16113143 :
    S130Nat (s017codeFrame 5 16113143)
      (s130Dc 5 16113143 4 {1, 3} ![0, 105, 0, 5, 0] fun _ => 0)
      ![0, 105, 0, 5, 0] := by
  constructor <;> decide

lemma s130_hyp_16236283 :
    S130Hyp (s017codeFrame 5 16236283)
      (s130Dc 5 16236283 4 {2, 3} ![0, 0, 60, 60, 0] fun X => if X = {2} then 0 else 1) :=
  s130_hyp_of_nat (fun _ => rfl) s130_nat_16236283

lemma s130_hyp_16113143 :
    S130Hyp (s017codeFrame 5 16113143)
      (s130Dc 5 16113143 4 {1, 3} ![0, 105, 0, 5, 0] fun _ => 0) :=
  s130_hyp_of_nat (fun _ => rfl) s130_nat_16113143

/-- **Theorem 130, the two new six-point classes** are present at `p = 1/2`. -/
theorem S130_six :
    Modal.Present (1 / 2) (s017codeFrame 5 16236283) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113143) :=
  ⟨S130 s130_hyp_16236283, S130 s130_hyp_16113143⟩

/-- The characteristic formulae of the two classes are not in `ML^as(1/2)`. -/
theorem S130_six_chi :
    Modal.chi (s017codeFrame 5 16236283) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113143) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S130_chi s130_hyp_16236283, S130_chi s130_hyp_16113143⟩

end Modal.Random
