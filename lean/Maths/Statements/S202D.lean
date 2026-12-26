import Maths.Statements.S202
import Maths.Statements.S041
import Maths.Statements.S053Full
import Maths.Statements.S081

/-!
# S202(d) (monograph Proposition 10.8(d), `prop:attached-sink`): the frames `ℋ + s` that are present

The book's part (d) is "an observation at `p = 1/2`, from the classifier": for `k = 3, 4, 5`,
`ℋ + s` is present iff `ℋ` is complete; for `k = 2` the complete frame and frame `7` (only the
loop at `y₂` absent, status MOMENT) give present frames; for `k = 1` both classes do (status
ANCHOR). Remark `rem:attached-sink`: "`ℋ + s` is present for the complete `ℋ` with `k ≤ 5`
(status SEED); for larger `k` and other `p` this is open here."

The "only if" half for `k ≥ 3` is `S202_notComplete` (`p = 1/2`) and
`S202_notComplete_every_p` in `Maths/Statements/S202.lean`. This file proves the "if" half.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`S202d_complete`**: if `ℋ` is complete (every arrow, loops included) and has a non-central
  point, then `ℋ + s` is present, **for every `k ≥ 1` and every `0 < p < 1`**. It is an out-seed
  frame of Theorem 41 (`S041`) with `t = s`: (B1) `s` has a loop and receives an arrow from every
  non-central point, (B2) `s` misses the points of `ℋ`, (B3) `ℋ` is complete. This settles the
  question the remark leaves open ("for larger `k` and other `p`").
* **`S202d_seven`**: frame `7 + s` (`k = 2`) is isomorphic to frame `215` (`typeE 0`: `s ↦ c`,
  `y₂ ↦ s`, `y₁ ↦ t`), so it is present for `0 < p ≤ 1 - 0.2514977` (`S053_sharp`), in
  particular at `p = 1/2`. (For `0.2514 < 1 - p ≤ 0.2514975` frame 215 oscillates,
  `S054s_full`; that is not transported here.)
* **`S202d_one`**: for `k = 1` both frames `ℋ + s` are the three-point frames `11` (`ℋ`
  complete) and `10` (`ℋ` without its loop) of S8, present for every `0 < p < 1` (anchor sets,
  `S008`).
* `S202d_two_complete`: the complete `k = 2` frame, the instance of `S202d_complete`.

## Not formalised

* The counts of (d) (`104`, `3,044`, `291,968` classes, the `11`, `73`, `647` present and `4`,
  `30` oscillating ones): a classifier run, not a statement checked here.
* Nothing else of (d): for `k = 2` the other eight classes (at least two absent arrows, or one
  absent arrow `u ↛ v` with `u ≠ v`) are absent for every `p` by `S202a` and `S202c_arrow`, so
  (d) for `k = 1, 2` and the "if" half for every `k` follow from the Lean statements; for
  `k = 3, 4, 5` the "only if" half is `S202_notComplete`.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S202D

open Modal Modal.Random Finset

variable {p : ℝ} {W : Type*}

/-- **S202(d), the complete frames**: if `ℋ` is complete and has a non-central point, `ℋ + s` is
present, for every `0 < p < 1` and every size. -/
theorem S202d_complete [Fintype W] [DecidableEq W] {RH : W → W → Prop} {x : W}
    (hp0 : 0 < p) (hp1 : p < 1) (hcomp : ∀ a b, RH a b) (hk : ∃ y, y ≠ x) :
    Present p (s202Plus RH x) := by
  classical
  have hx : IsCentral RH x := ⟨hcomp x x, fun u => ⟨hcomp x u, hcomp u x⟩⟩
  obtain ⟨y, hy⟩ := hk
  refine S041.S041 hp0 hp1 (s202_central hx) (t := none) (by simp) ⟨trivial, ?_⟩ ?_ ?_
  · intro u _; cases u <;> trivial
  · exact ⟨some y, by simpa using hy, by simpa [s202Plus] using hy⟩
  · intro u v _ _ hu hv
    cases u with
    | none => exact absurd rfl hu
    | some a => cases v with
      | none => exact absurd rfl hv
      | some b => exact hcomp a b

/-- The complete frame with two non-central points (code `15`) plus `s` is present. -/
theorem S202d_two_complete (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s202Plus (s017codeFrame 2 15) none) :=
  S202d_complete hp0 hp1 (by decide) ⟨some 0, by simp⟩

/-- The isomorphism `7 + s ≅ typeE 0`: `x ↦ x`, `s ↦ c`, `y₁ ↦ t`, `y₂ ↦ s`. -/
def s202dE : Option (Option (Fin 2)) ≃ S052.EPt 0 where
  toFun
    | none => .c
    | some none => .x
    | some (some i) => if i = 0 then .t else .s
  invFun
    | .x => some none
    | .t => some (some 0)
    | .c => none
    | .s => some (some 1)
    | .b i => i.elim0
  left_inv a := by
    rcases a with _ | _ | i
    · rfl
    · rfl
    · fin_cases i <;> rfl
  right_inv a := by
    cases a with
    | b i => exact i.elim0
    | _ => rfl

lemma s202d_iso7 : ∀ a b, s202Plus (s017codeFrame 2 7) none a b ↔
    S052.typeE 0 (s202dE a) (s202dE b) := by
  decide

/-- **S202(d), `k = 2`**: frame `7 + s` (`7`: only the loop at `y₂` absent) is present for
`0 < p ≤ 1 - 0.2514977`, in particular at `p = 1/2`. -/
theorem S202d_seven (hp0 : 0 < p) (hp : p ≤ 1 - 0.2514977) :
    Present p (s202Plus (s017codeFrame 2 7) none) :=
  s081_present_iso s202dE s202d_iso7 (S053F.S053_sharp hp0 hp 0)

/-- The isomorphism `ℋ + s ≅` a three-point frame, for `k = 1`: `x ↦ x`, `y ↦ y₁`, `s ↦ y₂`. -/
def s202dO : Option (Option (Fin 1)) ≃ Option (Fin 2) where
  toFun
    | none => some 1
    | some none => none
    | some (some _) => some 0
  invFun
    | none => some none
    | some i => if i = 0 then some (some 0) else none
  left_inv a := by
    rcases a with _ | _ | i
    · rfl
    · rfl
    · fin_cases i; rfl
  right_inv a := by
    rcases a with _ | i
    · rfl
    · fin_cases i <;> rfl

lemma s202d_iso1 : (∀ a b, s202Plus (s017codeFrame 1 1) none a b ↔
      s017codeFrame 2 11 (s202dO a) (s202dO b)) ∧
    (∀ a b, s202Plus (s017codeFrame 1 0) none a b ↔
      s017codeFrame 2 10 (s202dO a) (s202dO b)) := by
  decide

/-- **S202(d), `k = 1`**: for both frames `ℋ` with one non-central point (`1`: with its loop,
`0`: without), `ℋ + s` is present for every `0 < p < 1` (frames `11` and `10` of S8). -/
theorem S202d_one (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s202Plus (s017codeFrame 1 1) none) ∧
      Present p (s202Plus (s017codeFrame 1 0) none) :=
  ⟨s081_present_iso s202dO s202d_iso1.1 (S008.S008 hp0 hp1 11 (by decide)),
    s081_present_iso s202dO s202d_iso1.2 (S008.S008 hp0 hp1 10 (by decide))⟩

end Modal.S202D
