# The monograph, Part 1

*Almost sure frame validity: towards an axiomatisation of $ML^{as}$. Part 1.* A LaTeX monograph that sets out what is proved, organised as in [../outline.md](../outline.md). Part 2, to be written later, takes up the open questions. Drafted by AI sessions from the statement files; not reviewed by a person.

## Files

- `main.tex`: the book (`amsbook`, standard packages only). It has five Sections (LaTeX `\part`, with `\partname` "Section") and fifteen chapters, then appendices A1 to A5.
- `preamble.tex`: packages, theorem environments and macros. The important ones:
  - `\stno{171}` at the start of a result labels it `st:171` and prints the marker [S171], the number of `thesis/statements/171-*.md`.
  - `\Sref{171}` refers to that result by its number in the book.
  - `\evidence{...}` is the footnote on how a result was checked.
  - `\statementfigure{217}{caption}{label}` includes `figures/217.pdf`.
- `frontmatter.tex`, `bibliography.tex`.
- `chapters/NN-*.tex`, `appendices/aN-*.tex`: one file per chapter. Each starts with a comment giving its status (skeleton, first draft, refereed) and the plan from the outline.
- `figures/`: PDFs of the statement images used, made by `scripts/figures.py` from `thesis/statements/images/NNN.svg` with headless Chrome. A PDF is remade when its SVG is newer.
- `scripts/check.py`: the checks that need no TeX.
  - Every reference has a target; references to statements not yet written are listed as pending.
  - Every statement has exactly one home in the outline, and its `\stno` appears only there and at most once.
  - Every figure exists.
  - It also shows progress per chapter.
- `scripts/concordance.py`: writes appendix A4 (`appendices/a4-concordance.tex`) from the outline and the statement index; A4 is not edited by hand.

## Building

Build: `python3 scripts/figures.py`, then `latexmk -pdf main.tex` in this directory (TeX Live; BasicTeX needs `tlmgr install enumitem cleveref latexmk`). First compiled on 12 December 2026: about 700 pages, no errors, no undefined references, no overfull box of 5pt or more. `main.pdf` is a build product.

## Conventions

- **Numbering.** Results are numbered by chapter, Theorem 4.3 and so on. The repository number is shown as [S171] and mapped in the concordance (appendix A4).
- **Range of p.** Each chapter says at its start whether it is for every $p$ or for $p=\frac12$, and each result states its range.
- **Evidence.** Each result from the 2026 work has an `\evidence` footnote giving the number of independent AI referee checks (from the column "AI checks" of the statement index) and the computer checks.
- **Referees.** Each chapter is refereed by an independent AI session against the statement files before it counts as drafted.
