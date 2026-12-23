# Brief for Lean refereeing sessions

The shared instructions for AI sessions that formalise statements of the enclosing repository (`..`) here (recreated on
15 December 2026 after the scratchpad copy was lost in a crash; not reviewed by a person).

Project: /Users/rschamm/wip/various/math/lean (Lean v4.37.0-rc2, Mathlib pinned). Read PLAN.md and STATUS.md first.
Statements: /Users/rschamm/wip/various/math/thesis/statements/NNN-*.md (proof, remarks, checks) and the
monograph /Users/rschamm/wip/various/math/thesis/monograph/chapters/*.tex (the book's version, often
tidier; its numbers are in the `.aux` files next to the chapters, e.g. `\newlabel{st:184}{{6.39}...}`).
Formalise the book's statement faithfully; if you must weaken or change it, say exactly how.

## Rules
- Write ONLY your own new files (named in your task). Do not modify existing files, including STATUS.md,
  Maths.lean and scripts/AxiomCheck.lean: the coordinating session integrates your work.
- Do not run `lake build` for the whole project; build only what you import (`lake build Maths.X.Y`) and
  compile your file with `lake env lean <file>`.
- No `sorry` in the final files; no `native_decide` (sole exception, agreed 23 Dec 2026: the computed
  certificate of Theorem 225(c), confined to its certificate files and flagged); no new axioms. `decide` (also `decide +kernel`) on
  closed finite goals is fine. Check `#print axioms` of your main theorems in a scratch file: only
  `propext`, `Classical.choice`, `Quot.sound`.
- Lines ≤ 100 characters; a module docstring with the statement, the book's number, what is and is not
  verified, and how the proof differs from the book's.
- Avoid name clashes: prefix helpers with your statement number (e.g. `s184_`).
- With many `set` abbreviations `linarith`/`rw` can hit whnf timeouts: use `clear_value`,
  `linarith only [...]`, small standalone real-number lemmas.
- Scratch files go in your own directory under the session scratchpad
  (`/private/tmp/claude-501/-Users-rschamm-wip-various-math/<session>/scratchpad/lean/<your stem>/`);
  run Python only from there, with `python3 -I` (the scratchpad root may hold files that shadow standard
  modules).
- Processes: run long compiles in the foreground or with `run_in_background` and wait for the
  notification. Never write `until ! pgrep -f "<name>"` loops (they match themselves and never end) and
  never run `cat > file` without input (it waits on stdin forever). Write files with the Write tool.

## Infrastructure (reuse; see STATUS.md for theorem names)
- Modal logic: Maths/Modal/Basic.lean (`Formula`, `Sat`, `ValidOn`, `IsPMorphism`, `MapsOnto`,
  `IsCentral`), Characteristic.lean (`chi`, `lemma_2_2`), Congruence.lean, Logic.lean (`Derives`),
  RandomFrame.lean (`MLr`). Logics: Maths/Random/AlmostSure.lean (`MLas`, `Absent`), S096 (`MLd`,
  `MLasA`), S097 (`s097LA` = L, `s097_ffp`), S203 (`s203Lam` = Λ, Jankov lemma), `Present`
  (Maths/Statements/S171/Main.lean).
- Probability: Maths/Random/Model.lean (`Config n`, `rel`, `prob`), Indep.lean (`pr`, `pr_and`,
  `pr_forall_finset`), Condition.lean (`pr_condition`), Cover.lean (`pr_eq_zero_le`), S055 (`s055_cheb`,
  `s055_second_moment`, `s055_sum_inter_le`), S081Tail (`s081_tail`), Lemma 2 (S002Poisson).
- Frames by code: `s017codeFrame m c` (Maths/Statements/S017.lean); hosts `s017IsHost`; Lemma 38
  (`S038`, `s059_mapsOnto`); anchors (`IsAnchorSet`, `S010`); out-forest stages (`stage_cover`,
  `stage_last`, Maths/Statements/S171/PathStages.lean).
- Second moments: the old machinery `S062Data`, `s062_present_half` (Maths/Random/S062*.lean), its
  variants S079Pair, S064Gen (present arrows), S184Asym (θ = 2^{cL}); Paley–Zygmund `s093_pz`.
- **General second-moment framework** (Maths/Random/GenSM*.lean, namespace `Modal.GenSM`; the guide is
  the module docstring of GenSM.lean): specifications `Spec`/`Req` (prescribed present/absent arrows,
  requirements into or from any set determined by the configuration), `gsm_pr_holds_ge`,
  `gsm_pr_pair_le`, `gsm_pr_pair_ratio`, close pairs by multiplicity (`gsm_close_le`,
  `gsm_mult_of_card`), `gsm_ex_W_sq`, `gsm_present_of_ratio`, `gsm_not_absent`.
  Worked example: frame 30191 (Maths/Statements/S077B.lean, Maths/Random/S077B*.lean): an own fixed-n
  bound `E[W²]/E[W]² ≤ Far + Close + Same`. Lesson from it: never bound all pairs with the same seed by
  one pair bound summed over everything (that reduction, `s186_present_of_bound`, is too lossy); split
  them (probability 0 when determined classes differ; uniqueness or the trivial bound for near pairs).
- Types with one variable: Maths/Random/S236Types.lean (`T1`/`T2`/`T3`, `tp3`, `hat3`); general types
  S218; the bridge Maths/Statements/Types.lean.

## Report at the end
Compiles?, axioms, the exact final statements, the approach and how it differs from the book's, what is
not verified, and any error or gap found in the source (a referee finding: be precise).
