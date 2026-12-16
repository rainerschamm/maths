import Maths.Random.S187Uniform
import Maths.Statements.S191

/-!
# S187 = Theorem 187 (a tiny hosted point in a determined scheme), monograph chapter 6

Source: `thesis/statements/187-tiny-hosted-points.md`, monograph chapter 6 (`\stno{187}`),
checker `thesis/scripts/thm187_check.py`.

**Status: partial.** Theorem 187 says: at `p = 1/2`, if `ℱ` has a tiny-hosted point `t` and
`ℱ \ t` satisfies Theorem 185 or 186 with a scheme compatible with `t`, then `ℱ` is present.
Theorems 184 to 186 are not in Lean (Theorem 184 is being formalised separately), so the
theorem itself is not verified. Verified here:

* the definition of a tiny-hosted point (`s187TinyHosted`, decidable): every point other than
  `t` that misses `t` is a host of `t` (`s017IsHost`), there is at least one host, and `t` misses
  at most one non-central point other than itself (its source `Y`);
* **the uniform property, first half** (`S187_uniform`): with `j = ⌈2 log₂ L⌉`, with probability
  tending to `1`, every set `P` of `j` points has `½ n 2^{-j} ≤ |Z(P)| ≤ 2 n 2^{-j}`
  (exponential-moment tails with `z = 1/2` instead of Chernoff, and the union over the
  `C(n, j) ≤ n^j` sets; any `j` with `1 ≤ j ≤ L` and `2^j ≤ 2L²` will do, `s187_uniform`);
* the 32 seven-point classes of the statement: for each, its code has the absent arrows the
  checker lists, the named point is tiny-hosted, its hosts and its source are as listed
  (`S187_classes`, `decide`); 22 of them have no source and 7 have two hosts, as the statement's
  remark says (`S187_counts`); the worked example 16976437215 (`S187_example`).

**Not verified:** the second half of the uniform property (every point has `L²` successors in
each part of `Z(P) \ D`), the configurations and the reserved set `R`, the partition with the
hosts' clusters, the changes to the first and second moments (Lemmas C, D, E), the
compatibility of the schemes of `ℱ \ t` (which needs Theorems 185 and 186), and hence the
presence of the 32 classes.
Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-- A tiny-hosted point `t` of a frame on `Option (Fin m)` with central `none`. -/
def s187TinyHosted {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop) (t : Fin m) : Prop :=
  (∃ h : Fin m, s017IsHost RF none (some h) (some t)) ∧
  (∀ u : Fin m, u ≠ t → ¬ RF (some u) (some t) → s017IsHost RF none (some u) (some t)) ∧
  (∀ u v : Fin m, u ≠ t → v ≠ t → ¬ RF (some t) (some u) → ¬ RF (some t) (some v) → u = v)

instance s187_decHost {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (x c j : Option (Fin m)) : Decidable (s017IsHost RF x c j) := by
  unfold s017IsHost; infer_instance

instance {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (t : Fin m) :
    Decidable (s187TinyHosted RF t) := by
  unfold s187TinyHosted
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  infer_instance

/-- The hosts of `t`. -/
def s187Hosts {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (t : Fin m) : Finset (Fin m) :=
  univ.filter fun h => s017IsHost RF none (some h) (some t)

/-- The source of `t`: the non-central points other than `t` that `t` misses. -/
def s187Src {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (t : Fin m) : Finset (Fin m) :=
  univ.filter fun u => u ≠ t ∧ ¬ RF (some t) (some u)

/-- **The uniform property, first half**, with the book's `j = ⌈2 log₂ L⌉`. -/
theorem S187_uniform :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ∃ P ∈ powersetCard ⌈2 * Real.logb 2 (s059L n)⌉₊ (univ : Finset (Fin n)),
        ((s187Z x P).card : ℝ) < n * (1 / 2 : ℝ) ^ ⌈2 * Real.logb 2 (s059L n)⌉₊ / 2 ∨
        2 * n * (1 / 2 : ℝ) ^ ⌈2 * Real.logb 2 (s059L n)⌉₊ < ((s187Z x P).card : ℝ)))
      atTop (𝓝 0) :=
  s187_uniform_book

/-- The 32 seven-point classes of Theorem 187: code, absent arrows among the non-central points
(`i` is `y_{i+1}`), the tiny-hosted point, its hosts and its source, from `thm187_check.py` on the
unsettled list of commit `a4c74ae`. -/
def s187Classes : List (ℕ × Finset (Fin 6 × Fin 6) × Fin 6 × Finset (Fin 6) × Option (Fin 6)) := [
  ⟨16975921119, {(0, 5), (3, 1), (3, 3), (4, 2), (4, 3), (5, 4), (5, 5)},
    5, {0}, some 4⟩,
  ⟨16976437215, {(0, 5), (2, 1), (3, 3), (4, 2), (4, 3), (5, 4), (5, 5)},
    5, {0}, some 4⟩,
  ⟨16976443359, {(0, 5), (1, 5), (3, 3), (4, 2), (4, 3), (5, 4), (5, 5)},
    5, {0, 1}, some 4⟩,
  ⟨16976443387, {(0, 2), (1, 5), (3, 3), (4, 2), (4, 3), (5, 4), (5, 5)},
    5, {1}, some 4⟩,
  ⟨16978018143, {(0, 5), (1, 1), (3, 1), (4, 2), (4, 3), (5, 4), (5, 5)},
    5, {0}, some 4⟩,
  ⟨17045519229, {(0, 1), (1, 1), (1, 4), (2, 5), (4, 3), (5, 4), (5, 5)},
    1, {0}, some 4⟩,
  ⟨17045519741, {(0, 1), (1, 1), (1, 3), (2, 5), (4, 3), (5, 4), (5, 5)},
    1, {0}, some 3⟩,
  ⟨17045520253, {(0, 1), (1, 1), (2, 5), (4, 3), (5, 4), (5, 5)},
    1, {0}, none⟩,
  ⟨17170431613, {(0, 1), (1, 1), (1, 2), (3, 2), (3, 5), (5, 4), (5, 5)},
    1, {0}, some 2⟩,
  ⟨17170431869, {(0, 1), (1, 1), (3, 2), (3, 5), (5, 4), (5, 5)},
    1, {0}, none⟩,
  ⟨17170431935, {(1, 0), (3, 2), (3, 5), (5, 4), (5, 5)},
    0, {1}, none⟩,
  ⟨17171348414, {(0, 0), (1, 0), (1, 4), (2, 5), (3, 5), (5, 4), (5, 5)},
    5, {2, 3}, some 4⟩,
  ⟨17171406782, {(0, 0), (1, 0), (2, 1), (2, 4), (3, 5), (5, 4), (5, 5)},
    5, {3}, some 4⟩,
  ⟨17171414909, {(0, 1), (1, 1), (2, 4), (3, 5), (5, 4), (5, 5)},
    1, {0}, none⟩,
  ⟨17171447677, {(0, 1), (1, 1), (2, 3), (3, 5), (5, 4), (5, 5)},
    1, {0}, none⟩,
  ⟨17171447743, {(1, 0), (2, 3), (3, 5), (5, 4), (5, 5)},
    0, {1}, none⟩,
  ⟨17171463931, {(0, 2), (1, 2), (2, 2), (3, 5), (5, 4), (5, 5)},
    2, {0, 1}, none⟩,
  ⟨33687601021, {(0, 1), (1, 1), (3, 2), (4, 3), (4, 5), (5, 5)},
    1, {0}, none⟩,
  ⟨33687601087, {(1, 0), (3, 2), (4, 3), (4, 5), (5, 5)},
    0, {1}, none⟩,
  ⟨33688518525, {(0, 1), (1, 1), (2, 5), (4, 3), (4, 5), (5, 5)},
    1, {0}, none⟩,
  ⟨33688584061, {(0, 1), (1, 1), (2, 4), (4, 3), (4, 5), (5, 5)},
    1, {0}, none⟩,
  ⟨33688616829, {(0, 1), (1, 1), (2, 3), (4, 3), (4, 5), (5, 5)},
    1, {0}, none⟩,
  ⟨33688616895, {(1, 0), (2, 3), (4, 3), (4, 5), (5, 5)},
    0, {1}, none⟩,
  ⟨33688633083, {(0, 2), (1, 2), (2, 2), (4, 3), (4, 5), (5, 5)},
    2, {0, 1}, none⟩,
  ⟨33688641533, {(0, 1), (2, 1), (4, 3), (4, 5), (5, 5)},
    1, {0, 2}, none⟩,
  ⟨33814462205, {(0, 1), (1, 2), (2, 2), (3, 5), (4, 5), (5, 5)},
    5, {3, 4}, none⟩,
  ⟨33817624445, {(0, 1), (1, 1), (3, 2), (3, 4), (4, 5), (5, 5)},
    1, {0}, none⟩,
  ⟨33817624511, {(1, 0), (3, 2), (3, 4), (4, 5), (5, 5)},
    0, {1}, none⟩,
  ⟨33818607485, {(0, 1), (1, 1), (2, 4), (3, 4), (4, 5), (5, 5)},
    1, {0}, none⟩,
  ⟨33818640253, {(0, 1), (1, 1), (2, 3), (3, 4), (4, 5), (5, 5)},
    1, {0}, none⟩,
  ⟨33818640319, {(1, 0), (2, 3), (3, 4), (4, 5), (5, 5)},
    0, {1}, none⟩,
  ⟨33818664957, {(0, 1), (2, 1), (3, 4), (4, 5), (5, 5)},
    1, {0, 2}, none⟩]

lemma s187Classes_length : s187Classes.length = 32 := by decide

/-- **The 32 classes**: the code has the listed absent arrows, the point is tiny-hosted, and its
hosts and source are as listed. -/
theorem S187_classes : ∀ e ∈ s187Classes,
    s191AbsentSet 6 e.1 = e.2.1 ∧ s187TinyHosted (s017codeFrame 6 e.1) e.2.2.1 ∧
    s187Hosts (s017codeFrame 6 e.1) e.2.2.1 = e.2.2.2.1 ∧
    s187Src (s017codeFrame 6 e.1) e.2.2.1 = (match e.2.2.2.2 with
      | none => ∅
      | some Y => {Y}) := by
  decide

/-- 22 of the 32 classes have no source, and 7 have two hosts (the statement's remark). -/
theorem S187_counts : (s187Classes.filter fun e => e.2.2.2.2 = none).length = 22 ∧
    (s187Classes.filter fun e => e.2.2.2.1.card = 2).length = 7 := by
  decide

/-- The worked example: class `16 32 44 53 54 65 66` (code 16976437215) has the tiny-hosted
point `y₆` with host `y₁` and source `y₅`. -/
theorem S187_example : s191AbsentSet 6 16976437215 =
      {(0, 5), (2, 1), (3, 3), (4, 2), (4, 3), (5, 4), (5, 5)} ∧
    s187TinyHosted (s017codeFrame 6 16976437215) 5 ∧
    s187Hosts (s017codeFrame 6 16976437215) 5 = {0} ∧
    s187Src (s017codeFrame 6 16976437215) 5 = {4} := by
  decide

end Modal.Random
