# Refereeing the statements of the zero-one-law work in Lean

Agreed on 14 December 2026. The statements live in the enclosing repository (`..`)
(`thesis/statements/NNN-*.md`, monograph in `thesis/monograph/`). This repository holds their Lean proofs.

## Tiers

| tier | kind | examples | effort |
|---|---|---|---|
| A | logic and finite combinatorics | Lemma 2.2, S9 transfer, S11 independence, congruences = images, kernel iff onto K_2, S217(a),(c),(d) | small to medium |
| B | first-moment absence (Markov, union bound, a real estimate) | S1, S3, S217(b), S173, S220, S221 | medium |
| C | second-moment presence (Chebyshev, overlap lemmas) | S85(a), S45, appendix A1, S223, S229 | large |
| D | computer certificates | S225(c), classifier counts | needs a checker design |

## Milestones

- **M0 foundations.** Frames, modal formulae, Kripke semantics, p-morphisms, 2-step completeness, central
  points, delta_F and chi_F, the smallest normal logic over a set of formulae with soundness. First theorem:
  Lemma 2.2 of the monograph.
- **M1 tier A logic.** S9, quotients by congruences are the p-morphic images, kernel iff onto K_2, simple frames, S11.
- **M2 the countable random frame.** A construction satisfying all extension axioms; Theorem 2.3 and
  Corollary 2.4; ML^r and L defined faithfully.
- **M3 probability.** P_n(phi) for the random frame on `Fin n` with arrow probability p; ML^as is a normal logic;
  Markov and union bound; S1/S3 (the kernel frame is absent, kappa in ML^as).
- **M4 flagship.** S217 (Theorem 13.2): Conjecture 4.5 fails at p = 1/2, end to end.
- **M5** S171 (Conjecture 4.8): S173 (tier B) and S85(a) (tier C, the first second moment).
- **M6** S225 (certificate checker) and S237 (every p).
- Then thread by thread in the order of `thesis/statement-review.md`.

## Protocol for one statement

1. **Specification.** The statement file is translated into a Lean `theorem` with `sorry`. The author reads the
   Lean statement and confirms it says what the Markdown says (the one step that needs a person).
2. **Proof.** No `sorry`. `#print axioms` may show only `propext`, `Classical.choice`, `Quot.sound`.
   No `native_decide` unless agreed for a tier D certificate, and then flagged (agreed 23 Dec 2026 for
   the certificate of S225(c) only, for now; a kernel-checked replacement may follow).
3. **Record.** `STATUS.md` here; in the statements repository a line "Lean: verified (commit, file, theorem)" in
   the statement file, a column in the index, and a HISTORY step.
4. **Findings.** A proof that fails because the statement is wrong or lacks a hypothesis is a referee finding:
   the statement file is corrected with a dated note.

## Layout

- `Maths/Modal/` syntax, semantics, p-morphisms, characteristic formulae, logics
- `Maths/Random/` the random-frame model, moments, estimates
- `Maths/Statements/` one file per statement, named by its repository number where it has one
- `STATUS.md` what is verified, with the author's sign-off on each statement
