import Maths.Random.S044BLim
import Maths.Statements.S041
import Maths.Statements.S171.Paths

/-!
# S44 = monograph Theorem 7.10 (one link of precise size): frame `48623`

**The book.** Suppose (C1) and (C2) of Theorem 42 hold, and (C3) holds for all points except
two, `r` and `t`, where `r` is a root with a loop and `t` its only child, and `t` has exactly
one child `c`. Then the frame is present, for every `0 < p < 1`.

**Verified here** (every `0 < p < 1`, the limit only): the theorem for the only frame the
source names, `48623` (`s017codeFrame 4 48623`: the arrows `y₂ → y₁`, `y₃ → y₂`, `y₄ → y₃` are
absent; `r = y₁`, `t = y₂`, `c = y₃`, and the leaf `d = y₄` under `c`).

* `S044_48623_hyp`: frame `48623` satisfies the hypotheses of the theorem (`decide`).
* `S044_48623`: frame `48623` is present, **by the book's proof**: `M = ⌊n^{ω'}⌋` disjoint
  candidates `S^j` of `k_r` points; the first successful one is the cluster of `r`; `T = Z(S)`
  has exactly `k*` points; `C = Z(T)`; `D = Z(C)`; the rest goes to the central point.
* `S044_48623_chi`: `P_n(χ_ℱ) → 0`.
* `s044b_book_candidate` (in `Maths/Random/S044BLim.lean`): the book's bound for one candidate,
  `Pr(S^j successful) ≥ n^{-ω}/(4√L)` for all large `n`, with the book's
  `ω = 1 - (1-q)/ln(1/q)` (here `s044b_s p = (1-q)/ln(1/q)`).
* `S044_48623_of_paths`: the same conclusion from an **earlier theorem**: frame `48623` is
  isomorphic to the path frame `P_4` (reverse the order of the points), which is present by
  `Pk_present` (Theorem 85(a) for paths). So for this frame Theorem 44 is not needed; what the
  files here add is the verification of the book's new step (many disjoint candidates, each
  hitting an exact size with a point probability of a binomial).

* `s044b_front_le` (in `Maths/Random/S044BFixed.lean`): the **front end for any frame**: the
  candidates, `T = Z(S)` of exact size and the window for `C = Z(T)`, with any back end that
  looks only at arrows ending outside `V* ∪ T`. Frame `48623` is the instance with the back end
  `s044b_Good2` (the leaf under `c` and the central cluster).

**Not verified:** the general theorem (other seed points, with or without loops, other inner
classes, several children of `c`). By `s044b_front_le` it needs only a back end: the
construction of Lemma 43 for the frame without `r` and `t`, in which `c` is a seed point with
a loop whose cluster `C` is given (of `(2/5)qL` to `(19/20)L` points, not the common size of
the Lean proof of Lemma 43), no cluster other than `S` uses its points in `V*` to receive
arrows, and the points of `S ∪ T` send an arrow into every cluster; and, for seed points
without loops, the second moment of Theorem 42 around it.

## How the proof differs from the book's

* The candidates are the first `M` blocks of `k_r` consecutive points, `V*` their union.
* The cluster `D` of the leaf is all of `Z(C)` outside `S ∪ T ∪ C`, with its points in `V*`;
  the requirement "every point sends an arrow into `D`" is asked of the part of `D` outside
  `V*` only (as in the book), and the requirement for the central cluster of its part outside
  `V*`. Their sizes are controlled by Chebyshev's inequality (the book: Chernoff), both for
  `|C|` (within `1/20` of its mean) and for `|D|` (within `1/2` of its mean).
* The window for `|C|` is `[⌈(2/5) q L⌉, ⌊(19/20) L⌋]` as in the book.
* The staged exposure: the first successful candidate and `T` are functions of the arrows that
  end in `V*`; `C` of those that end in `T`; `D` of those that end in `C` (`s059_stage` three
  times). No stage looks at an arrow that ends in `V*` again.
* The point probability: the book's `1 - o(1)` factors are explicit
  (`s044b_point`: `(1 - k d)(1 - 2kπ)`), and a candidate is successful with probability at
  least `(4/5)(q e^{1-q})^{k*}/(e√k*)` (`s044b_pr_succ_ge'`).
-/

namespace Modal.S044B

open Modal Modal.Random Modal.S041 Filter Topology

variable {p : ℝ}

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 800000 in
-- the `Decidable` instance of the long conjunction over `Option (Fin 4)` (as for S42)
/-- Frame `48623` satisfies the hypotheses of Theorem 44 with `r = y₁`, `t = y₂`, `c = y₃`:
(C1) every point has at most one parent, and the child relation has no cycle (a rank);
(C2) every non-central point has a loop; `r` is a root, `t` is its only child, `c` is the only
child of `t`; (C3) holds at every point other than `r` and `t`; and it fails at `r` and `t`. -/
theorem S044_48623_hyp :
    (∀ a t t', Child (s017codeFrame 4 48623) none a t → Child (s017codeFrame 4 48623) none a t' →
      t = t') ∧
    (∀ a t : Option (Fin 4), Child (s017codeFrame 4 48623) none a t →
      (t.elim 0 fun i => i.val) < (a.elim 0 fun i => i.val)) ∧
    (∀ y : Option (Fin 4), y ≠ none → s017codeFrame 4 48623 y y) ∧
    (∀ t, ¬ Child (s017codeFrame 4 48623) none (some 0) t) ∧
    (∀ a, Child (s017codeFrame 4 48623) none a (some 0) ↔ a = some 1) ∧
    (∀ a, Child (s017codeFrame 4 48623) none a (some 1) ↔ a = some 2) ∧
    (∀ t a, t ≠ some 0 → t ≠ some 1 → Child (s017codeFrame 4 48623) none a t →
      ∃ l, Child (s017codeFrame 4 48623) none l t ∧
        ∀ d, ¬ Child (s017codeFrame 4 48623) none d l) ∧
    (∀ t, t = some 0 ∨ t = some 1 → ¬ ∃ l, Child (s017codeFrame 4 48623) none l t ∧
        ∀ d, ¬ Child (s017codeFrame 4 48623) none d l) := by
  unfold Child; decide

/-- For every `ε > 0`, eventually `Pr(𝒢_n has no 48623-partition) ≤ ε`. -/
theorem s044b_prob_eventually (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => ¬ MapsOnto (rel E) (s017codeFrame 4 48623)) ≤ ε := by
  filter_upwards [s044b_eventually hp0 hp1 hε] with n hn
  rw [prob_eq_pr]
  exact hn

/-- **S44 = Theorem 7.10 for frame `48623`**, by the book's proof: for every `0 < p < 1` the
frame is present. -/
theorem S044_48623 (hp0 : 0 < p) (hp1 : p < 1) : Present p (s017codeFrame 4 48623) := by
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [s044b_prob_eventually hp0 hp1 (by linarith : 0 < (1 - a) / 2)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) (s017codeFrame 4 48623))
  linarith

/-- `P_n(χ_ℱ) → 0` for frame `48623`. -/
theorem S044_48623_chi (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => Pn p n (chi (s017codeFrame 4 48623))) atTop (𝓝 0) :=
  S008.pn_chi_tendsto_zero hp0 hp1.le (S044_48623 hp0 hp1)

/-! ## The frame is a path frame -/

/-- The isomorphism `P_4 → 48623`: reverse the order of the non-central points. -/
def s044b_rev : Option (Fin 4) → Option (Fin 4)
  | none => none
  | some i => some (Fin.rev i)

/-- Frame `48623` is the path frame `P_4` with the points in reverse order. -/
theorem s044b_iso : ∀ a b : Option (Fin 4),
    Pk 4 a b ↔ s017codeFrame 4 48623 (s044b_rev a) (s044b_rev b) := by
  intro a b
  rcases a with _ | i <;> rcases b with _ | j
  · exact ⟨fun _ => by decide, fun _ => trivial⟩
  · exact ⟨fun h => by clear h; revert j; decide, fun _ => trivial⟩
  · exact ⟨fun h => by clear h; revert i; decide, fun _ => trivial⟩
  · change j.val ≠ i.val + 1 ↔ _
    revert i j; decide

/-- Frame `48623` is present by the theorem on path frames (Theorem 85(a) for paths): it was
covered before Theorem 44 was formalised. -/
theorem S044_48623_of_paths (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s017codeFrame 4 48623) := by
  have hon : MapsOnto (Pk 4) (s017codeFrame 4 48623) := by
    refine ⟨s044b_rev, ?_, fun u v h => (s044b_iso u v).1 h, fun u t h => ?_⟩
    · intro t
      rcases t with _ | i
      · exact ⟨none, rfl⟩
      · exact ⟨some (Fin.rev i), by simp [s044b_rev]⟩
    · have hsurj : ∃ v, s044b_rev v = t := by
        rcases t with _ | i
        · exact ⟨none, rfl⟩
        · exact ⟨some (Fin.rev i), by simp [s044b_rev]⟩
      obtain ⟨v, rfl⟩ := hsurj
      exact ⟨v, (s044b_iso u v).2 h, rfl⟩
  have h := Pk_present hp0 hp1 4 (by norm_num)
  unfold Present at h ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => prob_mono hp0.le hp1.le fun E h => MapsOnto.trans h hon)
    (fun n => prob_le_one hp0.le hp1.le _)

end Modal.S044B
