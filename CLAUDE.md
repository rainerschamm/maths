# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

This is an archive of LaTeX math documents from about 2001–2002, plus the Java experiments that went with the thesis (`java/`). Every `.TEX`/`.tex` file was produced by **Scientific Word 2.0/2.5** (TCI). The only build and tests are in `java/`.

- `thesis/`: the master's dissertation on **zero-one laws**: asymptotic probabilities of first-order, higher-order and modal properties on finite structures/frames. Main file `zeroone.TEX` (~2400 lines: Introduction → First-order logic → Beyond first-order logic → Conclusion → Appendix). `Summary.tex` is the one-page abstract. This is the **revised, post-examination version** (March 2002).
- `Thesis Submitted/` (and `Thesis Submitted.zip`): the **originally submitted** version (Feb 2002). Treat it as a historical snapshot. Make edits in `thesis/` unless told otherwise.
- `thesis/Corrections.txt`: a letter to the supervisor listing every change between the submitted and revised versions, by page/line of the new version. Use it to understand or audit the differences between the two thesis directories.
- `pi/PI.TEX`: a short essay on π. `Algebra/GALOIS.TEX`: an essay on Galois theory and polynomial solvability (uses `\part`).
- `java/`: the thesis's Java experiments as a Maven project (JDK 21, package `com.corbalab.thesis`). Build and test with `./mvnw verify`. Run one test class with `./mvnw test -Dtest=FrameTest`, and run a program with `./mvnw exec:java -Dexec.mainClass=com.corbalab.thesis.<Class>`. `java/README.md` describes each program and lists what was changed from the original 2001 sources. The original sources are outside this repo, in `CORBALab/source/com/corbalab/Thesis` on Google Drive. Keep the calculations faithful to the originals.
- `*.md` next to a `.TEX` file (`pi/PI.md`, `thesis/zeroone.md`, `thesis/Summary.md`) are Markdown conversions with `$`-math. If you edit the LaTeX, they will be out of date.
- `thesis/kernel-proof.md`, `thesis/one-loop-frame-proof.md`, `thesis/pattern-6-frame-proof.md`, `thesis/pattern-9-frame-proof.md`, `thesis/existence-proof.md`, `thesis/four-point-frames.md`, `thesis/frame-20-proof.md`: new proofs written in November 2026 as follow-ups to the thesis (not part of the 2002 text, not externally reviewed). "Pattern N" in them is the 4-bit code used by `GeneralMorphismFrame` for the arrows among $y_1,y_2$. `kernel-proof.md` has the status table for all sixteen 3-point frames; `four-point-frames.md` has the 4-point classification (from `CentralFrames`) and numerics (`FullSum`, `TruncatedSum`, `HybridSum`).
- `*.aux`, `*.log`, `*.toc`, `*.dvi`, `*.bak` are build artifacts from the original Windows build. `*.ps` files are figures or pre-rendered pages: `brandnewframes.ps` is the figure in the Conclusion, and `title.ps`/`page34.ps`/`page35.ps` are separately printed pages.

## Building

No TeX distribution is installed on this machine (`latex`/`pdflatex`/`dvips` are not on PATH). The originals were built with `latex zeroone.tex` (TeX 3.1415, LaTeX 2e of 1995), giving DVI output.

The sources depend on Scientific Word's private support files, which are **not in this repo**: `\usepackage{sw20jart}` and `\input tcilatex`. `zeroone.TEX` also uses the documentclass option `thmsa`. To compile with a modern TeX Live you must either supply `tcilatex.tex`/`sw20jart.sty` (they ship with Scientific Word/WorkPlace) or replace them with plain `amsmath`/`amsthm` and define the `theorem`-style environments yourself.

Other build quirks:
- The single figure is embedded as a Scientific Word `\special{language "Scientific Word";type "GRAPHIC";...}` with a hard-coded Windows path (`D:/rainer/tex/thesis/brandnewframes.ps`). Modern LaTeX ignores this. Swap it for `\includegraphics{brandnewframes.ps}` (or a converted PDF) if the figure is needed.
- Even the original build logged "Missing control sequence inserted" errors from tcilatex macros, so some errors are expected and not caused by later edits.

## Editing conventions

- Keep the existing Scientific Word header comments (`%TCIDATA{...}`) and markup style (`\emph`, `$...$`, `\[...\]`, `\QQQ{...}` in older files). Don't reformat whole files: the line wrapping comes from Scientific Word, and reflowing it makes diffs against `Thesis Submitted/` unreadable.
- File names are uppercase `.TEX` for the older files and mixed-case for others. Preserve them, since the `.log` files show `latex zeroone.tex` on a case-insensitive filesystem.
