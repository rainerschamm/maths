import Maths.Random.S070Lim
import Maths.Statements.S017

/-!
# S70 = Theorem 70 (monograph chapter 4, `thm:cut-off-chain`): a chain whose last cluster is
cut off

Source: `thesis/statements/070-cut-off-chain.md` and the monograph, chapter 4 (`\stno{70}`).

**Book.** Let `p = 1/2` and let `ℱ` have distinct non-central points `s, c, y` with `s` without a
loop and `N_s = {s, c}`, `N_c = {y}`, and `s ↛ y` or `c ↛ y` (`N_v` = the points without an
arrow to `v`). Then the probability of an `ℱ`-partition is at most `(3+o(1))/L`.

**Formalised** (`S070`): under the hypotheses `S070Hyp RF s c y` (distinct `s, c, y`,
`¬ RF t s ↔ t ∈ {s, c}`, `¬ RF t c ↔ t = y`, `¬ RF s y ∨ ¬ RF c y`; "`s` has no loop" follows
from the first), `ℱ` is absent at `p = 1/2`: `Pr(𝒢_n ↠ ℱ) → 0`. **Limit only**: the rate
`(3+o(1))/L` is not verified (the proof here gives `O(1/√log n)`). The central point and the
other points of `ℱ` are not used; `ℱ` may be any frame. `S070_chi`: `χ_ℱ ∈ ML^as \ ML^r` when
`ℱ` is finite with a central point. `S070_frames`: the six frames of the source's table
(15739, 15675, 14715, 30141, 13655, 13783) satisfy the hypotheses (`decide`) and are absent.

**Route** (the book's, with simplifications; `Maths/Random/S070*.lean`):
* `S070Prob`: the structure of a partition (`S` independent, `Z(S) \ S = C`, `Y = Z(C)`, the cut)
  and the union bound over triples `(S, C, Y)`: for sizes `k, c, y`, at most
  `2^{-k²} 2^{-kc} (1-2^{-k})^{n-k-c} · 2^{-cy} (1-2^{-c})^{n-y} · W`,
  `W = 2^{-ky}(1-2^{-y})^c + 2^{-cy}(1-2^{-y})^k` (both cases of the cut);
* `S070Bin`: `A_k P_{k,c} ≤ e 2^{k+c} π(k+c; U_k)` for `k + c ≤ 2^k` (the book's
  `a_k P(X=c) 2^{-k-c} ≤ C(k+c,k) 2^{-(k+c)} Pois(k+c; U_k)`, using only `C(k+c,k) ≤ 2^{k+c}`),
  and the sum over `y` split as `y = 1`, `y = 2` (with the book's factor `(3/4)^{m'}`), `y ≥ 3`;
* `S070Lat`: lattice sums over `μ_c = n 2^{-c}` and the Poisson sum over `k` by Lemma 2 (S2,
  `Maths/Random/S002Poisson.lean`) applied to `n 2^c`, which gives the `1/√L` peak bound;
* `S070Reg`: the ranges `k > ℓ` and `U_k ≥ 2^a`, `a = 2 log₂ ℓ + 16` (the book's `U_k > L³`),
  with a Chernoff bound for `c < U/4`;
* `S070Main`, `S070R3`: the main range `ℓ - a < k ≤ ℓ`, `c ≤ (a+2)ℓ` (`c` larger is crude);
* `S070Lim`: the bound `s070H n → 0`.

**Differences from the book.** Only the limit. The book's main term `9/(2π L)` uses both
`C(k+c,k) 2^{-(k+c)} = O(1/√L)` and the Poisson peak `O(1/√L)`; here the first factor is bounded
by `1`, which is enough for `→ 0`. The ranges are cut at different places (`U_k ≥ 2^a` instead
of `U_k > L³`; no separate range `c < L - 2 log₂ L`, which is covered by the lattice sums). No
error was found in the source.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **Theorem 70** (`thm:cut-off-chain`): at `p = 1/2`, `ℱ` is absent (limit only). -/
theorem S070 {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S070Hyp RF s c y) :
    Absent (1 / 2 : ℝ) RF :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s070_sum_tendsto
    (fun n => prob_nonneg (by norm_num) (by norm_num) _) fun n => s070_prob_le H n

/-- **Theorem 70**, logic form: `χ_ℱ ∈ ML^as \ ML^r` at `p = 1/2`. -/
theorem S070_chi {X : Type*} [Fintype X] {RF : X → X → Prop} {x s c y : X}
    (hx : IsCentral RF x) (H : S070Hyp RF s c y) :
    chi RF ∈ MLas (1 / 2 : ℝ) X ∧ chi RF ∉ MLr X :=
  ⟨(chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S070 H),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

/-- The six frames of Theorem 70 satisfy its hypotheses (`(s, c, y)` from the source's table;
`some i` is `y_{i+1}`). -/
theorem S070_frames_hyp :
    S070Hyp (s017codeFrame 4 15739) (some 3) (some 1) (some 2) ∧
    S070Hyp (s017codeFrame 4 15675) (some 3) (some 1) (some 2) ∧
    S070Hyp (s017codeFrame 4 14715) (some 3) (some 1) (some 2) ∧
    S070Hyp (s017codeFrame 4 30141) (some 3) (some 2) (some 1) ∧
    S070Hyp (s017codeFrame 4 13655) (some 1) (some 2) (some 3) ∧
    S070Hyp (s017codeFrame 4 13783) (some 1) (some 2) (some 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Corollary**: the six frames are absent at `p = 1/2`. -/
theorem S070_frames :
    ∀ code ∈ ({15739, 15675, 14715, 30141, 13655, 13783} : Finset ℕ),
      Absent (1 / 2 : ℝ) (s017codeFrame 4 code) := by
  intro code hcode
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := S070_frames_hyp
  simp only [mem_insert, mem_singleton] at hcode
  rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl
  · exact S070 h1
  · exact S070 h2
  · exact S070 h3
  · exact S070 h4
  · exact S070 h5
  · exact S070 h6

end Modal.Random
