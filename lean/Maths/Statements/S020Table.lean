import Maths.Statements.S017
import Maths.Statements.S099

/-!
# The table before Corollary 20 (book 4.20) and the no-sink counts of Theorem 99, small rows

Source: the monograph, chapter 4, the table before `cor:eighteen-axioms` (`st:20`): with two and
three non-central points there are `10` and `104` classes of frames (up to relabelling), of which
`3` (`K₃`, `K₅`, `K₄`, codes `0`, `1`, `2`) and `71` satisfy (S1) and (S2); and remark
`rem:initial-components`: Theorem 99 (no sink) covers `1`, `6`, `70`, ... classes with
`1, 2, 3, ...` non-central points.

A class is represented by its smallest code: `c` is counted if no relabelling (an injective map
`f : Fin m → Fin m`) gives a smaller code `s020Perm m f c`. The code is that of `s017codeFrame`
(bit `m·i + j` is the arrow `yᵢ → yⱼ`). (S1) and (S2) are stated exactly as in `S020_hyp`.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`; `decide +kernel`,
no `native_decide`)

* `S020_table_two`: `10` classes with two non-central points; the classes with (S1) and (S2) are
  exactly the codes `0`, `1`, `2`.
* `S020_table_three`: `104` classes with three non-central points, `71` of them with (S1) and (S2);
  each of the eighteen codes of Corollary 20 is the smallest code of its class and satisfies
  (S1) and (S2).
* `S099_counts`: the classes without a sink (`IsSink` of `S099`) number `1`, `6`, `70` with
  `1`, `2`, `3` non-central points, as in remark `rem:initial-components`.

## Not formalised

* The row with four non-central points (`3044` classes, `2705` with (S1) and (S2), `361`): the
  same computation is feasible in principle (a kernel evaluation of `2048` codes took about 15 s,
  so about 8 minutes per count), not done. The column "of these, not absent by kernel or
  transfer" (`1`, `18`, `361`) records the classifier's earlier rules and is not formalised;
  `S020_axiom` (`SAxCheck`) proves more for the eighteen codes (they are axiom frames).
* The counts of Theorem 102 (`1`, `7`, `81`, `2535`, `256865`) and the counts for four and five
  points of Theorem 99 (`2340`, `248436`): the absent-graph reachability is not decidable as
  defined (`Relation.ReflTransGen`); a bounded-path version with an equivalence proof would be
  needed. Checked here only by a script (one to four points agree with the book, by the criterion
  "some point is not reachable from a sink in the absent graph"). Five points (`2^25` codes) are
  out of reach of `decide +kernel`.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal

open Finset

/-- The code of the frame with code `c` relabelled by `f`. -/
def s020Perm (m : ℕ) (f : Fin m → Fin m) (c : ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m,
    if Nat.testBit c (m * i.val + j.val) then 2 ^ (m * (f i).val + (f j).val) else 0

/-- `c` is the smallest code of its class. -/
def s020Canon (m c : ℕ) : Prop := ∀ f : Fin m → Fin m, Function.Injective f → c ≤ s020Perm m f c

/-- (S1) and (S2) of Theorem 17 for the frame with code `c`, as in `S020_hyp`. -/
def s020S1S2 (m c : ℕ) : Prop :=
  (univ.filter fun y : Option (Fin m) => y ≠ none).card + 1 ≤
      (((univ.filter fun y : Option (Fin m) => y ≠ none) ×ˢ
        (univ.filter fun y : Option (Fin m) => y ≠ none)).filter
          fun ab => ¬ s017codeFrame m c ab.1 ab.2).card ∧
    ∀ a b : Option (Fin m), ¬ s017IsHost (s017codeFrame m c) none a b

instance (m c : ℕ) : Decidable (s020Canon m c) := by unfold s020Canon; infer_instance

instance (m c : ℕ) : Decidable (s020S1S2 m c) := by
  unfold s020S1S2 s017IsHost; infer_instance

instance (m c : ℕ) : Decidable (∃ s, IsSink (s017codeFrame m c) none s) := by
  unfold IsSink; infer_instance

/-- Two non-central points: `10` classes; (S1) and (S2) exactly for codes `0`, `1`, `2`. -/
theorem S020_table_two :
    ((range 16).filter fun c => s020Canon 2 c).card = 10 ∧
      (range 16).filter (fun c => s020Canon 2 c ∧ s020S1S2 2 c) = {0, 1, 2} := by
  decide +kernel

/-- Three non-central points: `104` classes, `71` with (S1) and (S2), among them the eighteen
codes of Corollary 20. -/
theorem S020_table_three :
    ((range 512).filter fun c => s020Canon 3 c).card = 104 ∧
      ((range 512).filter fun c => s020Canon 3 c ∧ s020S1S2 3 c).card = 71 ∧
      ∀ c ∈ s020codes, c < 512 ∧ s020Canon 3 c ∧ s020S1S2 3 c := by
  decide +kernel

/-- Theorem 99 covers `1`, `6`, `70` classes with `1`, `2`, `3` non-central points. -/
theorem S099_counts :
    ((range 2).filter fun c => s020Canon 1 c ∧ ¬ ∃ s, IsSink (s017codeFrame 1 c) none s).card
        = 1 ∧
      ((range 16).filter fun c => s020Canon 2 c ∧
        ¬ ∃ s, IsSink (s017codeFrame 2 c) none s).card = 6 ∧
      ((range 512).filter fun c => s020Canon 3 c ∧
        ¬ ∃ s, IsSink (s017codeFrame 3 c) none s).card = 70 := by
  decide +kernel

end Modal
