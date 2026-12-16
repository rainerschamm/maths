# lean

The Lean 4 / Mathlib project that referees the statements of this repository (`../thesis/statements`,
the monograph `../thesis/monograph`) one by one. Until 16 December 2026 it was a separate repository
(`/Users/rschamm/wip/maths`).

- `PLAN.md`: the plan (milestones M0 to M6, tiers A to D, the protocol for one statement).
- `STATUS.md`: what is verified, with the Lean names and files, and whether the author has read the
  Lean statement.
- `BRIEF.md`: the shared instructions for AI sessions that formalise statements here.
- `Maths/`: the sources (`Maths/Modal` the logic, `Maths/Random` the probability, `Maths/Statements`
  the statements); `Maths.lean` imports everything.
- `scripts/AxiomCheck.lean`: `#print axioms` for the main theorems.

Build with `lake build` in this directory (Lean v4.37.0-rc2, Mathlib pinned; the first build fetches
the Mathlib cache with `lake exe cache get`). Check the axioms with
`lake env lean scripts/AxiomCheck.lean`: only `propext`, `Classical.choice` and `Quot.sound` are
allowed, with no `sorry` and no `native_decide`. The build directory `.lake` is not tracked.
