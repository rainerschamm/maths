import Maths.Statements.S165Own
import Maths.Statements.S165L107
import Maths.Statements.S165L142
import Maths.Statements.S165T149
import Maths.Statements.S165T149B
import Maths.Statements.S165L150
import Maths.Statements.S165S104
import Maths.Statements.S165S121
import Maths.Statements.S165S123
import Maths.Statements.S165S126
import Maths.Statements.S165S127
import Maths.Statements.S165S128
import Maths.Statements.S165S129
import Maths.Statements.S165S131
import Maths.Statements.S165S133
import Maths.Statements.S165S136
import Maths.Statements.S165S138
import Maths.Statements.S165S141
import Maths.Statements.S165S143
import Maths.Statements.S165S153
import Maths.Statements.S165S155
import Maths.Statements.S165S158

/-!
# S165 = Corollary 7.48 (`cor:presence-complete-points`): the presence theorems with further
complete points, summary

**Statement (book).** Let `p = 1/2` and `r ≥ 1`. If `ℱ` is present by one of the statements of
the table, then `ℱ^{+r}` (`ℱ` with `r` further complete points, `Modal.s081Plus RF r`) is
present. Each theorem below is stated for every `r : ℕ` (so `r = 0` too).

**The table of the book and its Lean theorems.** The row class is the book's (S: Lemma 81 with
small non-central clusters; L: Lemma 163 beside an anchor; own: `ℱ^{+r}` satisfies the
hypotheses of the same theorem); where the Lean route differs, it is said.

* 100, 101 (joins; S): `Modal.S164a_plus` (`S100.lean`), `Modal.S101_16121823_plus`
  (`Maths/Random/S100T101.lean`), `Modal.S101B_16121789_plus`, `Modal.S101B_16244669_plus`
  (`S101B.lean`); these were verified before and are not imported here.
* 104 (S): `S165_104` (class 16119775).
* 107 (L): `S165_107` (frames with `S107Hyp`).
* 112, 114 (own): `S165_112`, `S165_114`.
* 115 (S in the book): `S165_115` below, through `S165_118` (own), since the Lean proof of
  class 24625019 is Theorem 118.
* 118 (own): `S165_118`.
* 121 (S): `S165_121` (class 25017853).
* 123 (S): `S165_123A`, `S165_123B`, `S165_123C`.
* 126 to 129 (S): `S165_126`, `S165_127`, `S165_128`, `S165_129`.
* 130 (own): `S165_130`, for the case of the Lean Theorem 130 (without a point `r`).
* 131 (S): `S165_131` (every frame with `S131Hyp`, any flags `a`, `l`; the Lean proof has one
  size of `V` for all of them, so the book's two cases need no separate treatment).
* 132 (own): `S165_132`.
* 133 (S): `S165_133`.
* 136 (S): `S165_136` (class 20971231).
* 138 (S): `S165_138A`, `S165_138B`, `S165_138C`, `S165_138D`.
* 139 (L): `S165_139`.
* 140 (L): `S165_140` (through `S165_142`, as in Lean).
* 141 (S): `S165_141`.
* 142 (L): `S165_142`.
* 143 (S): `S165_143` (every frame with `s143Hyp`).
* 149 (L): `S165_149_t1` (the case `t = 1`, class L with `V = T`) and `S165_149_t0` (the case
  `t = 0`, by class S: the Lean configuration has `|T| = ⌈2 log₂ L⌉ → ∞`).
* 150 (L): `S165_150`.
* 153 (S): `S165_153`.
* 155 (S): `S165_155` (class 20904703).
* 158 (S): `S165_158` (class 16121695).

**Not formalised.** Theorem 130 with a point `r` (not in Lean); for the rows of fixed classes
(104, 121, 123, 126 to 129, 136, 138, 155, 158) only the classes of the Lean theorems; the
book's remarks after the corollary (the classifier, the bounds on `n₀(r)`); the frames with
determined schemes (Theorems 184 to 187, 191), which the book treats without the table.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

/-- **Corollary 165, row 115**: class 24625019 (Theorem 115) with `r` further complete points
is present at `p = 1/2` (through `S165_118`). -/
theorem S165_115 (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 24625019) r) :=
  S165_118 s118_hyp_24625019 r

end Modal.Random
