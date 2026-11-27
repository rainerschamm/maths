# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

This is an archive of LaTeX math documents from about 2001–2002, plus the Java experiments that went with the thesis (`java/`). Every `.TEX`/`.tex` file was produced by **Scientific Word 2.0/2.5** (TCI). The only build and tests are in `java/`.

- `thesis/original/`: the 2002 files of the master's dissertation on **zero-one laws**: asymptotic probabilities of first-order, higher-order and modal properties on finite structures/frames. Main file `zeroone.TEX` (~2400 lines: Introduction → First-order logic → Beyond first-order logic → Conclusion → Appendix). `Summary.tex` is the one-page abstract. This is the **revised, post-examination version** (March 2002). Everything new (Markdown conversions, proofs, figures) is directly in `thesis/`.
- `thesis/original/Corrections.txt`: a letter to the supervisor listing every change between the submitted and revised versions, by page/line of the new version. Use it to understand or audit the differences from the originally submitted version (Feb 2002, not in this repo).
- `java/`: the thesis's Java experiments as a Maven project (JDK 21, package `com.corbalab.thesis`). Build and test with `./mvnw verify`. Run one test class with `./mvnw test -Dtest=FrameTest`, and run a program with `./mvnw exec:java -Dexec.mainClass=com.corbalab.thesis.<Class>`. `java/README.md` describes each program and lists what was changed from the original 2001 sources. The original sources are outside this repo, in `CORBALab/source/com/corbalab/Thesis` on Google Drive. Keep the calculations faithful to the originals.
- `thesis/zeroone.md` and `thesis/Summary.md` are Markdown conversions of the `.TEX` files in `thesis/original/` with `$`-math. If you edit the LaTeX, they will be out of date.
- `README.md`: the overview for outside readers: results with their status, the relation to the literature (Le Bars 2002, Goranko 2020), a retrospective and next steps. Keep it in step with the proof files.
- `thesis/scripts/`: `frame215_expected.py` (expected number of suitable sets for frame 215), `frame221_typical.py` (numerical check for the frame-221 proof), `pmorphic_images.py` (brute-force p-morphic images; checks the claims about Goranko 2020 Prop. 4.7 and the cycle frames) and `three_point_frames_svg.py <out.svg>` (generates `thesis/three-point-frames.svg`). Standard library only.
- `thesis/kernel-proof.md`, `thesis/one-loop-frame-proof.md`, `thesis/pattern-6-frame-proof.md`, `thesis/pattern-9-frame-proof.md`, `thesis/existence-proof.md`, `thesis/four-point-frames.md`, `thesis/frame-20-proof.md`, `thesis/cycle-frames-proof.md`, `thesis/sparse-frames-proof.md`, `thesis/host-frames-proof.md`, `thesis/critical-frames-proof.md`: new proofs written in November 2026 as follow-ups to the thesis (not part of the 2002 text, not externally reviewed). "Pattern N" in them is the 4-bit code used by `GeneralMorphismFrame` for the arrows among $y_1,y_2$. `kernel-proof.md` has the status table for all sixteen 3-point frames; `four-point-frames.md` has the 4-point classification (from `CentralFrames`) and numerics (`FullSum`, `TruncatedSum`, `HybridSum`). `sparse-frames-proof.md` has the most general absence result so far (`CentralFrames.sparse`), `host-frames-proof.md` settles frames 93 and 107 by merging clusters (`CentralFrames.merged`), and `critical-frames-proof.md` settles 311 and 371 (`CentralFrames.criticalCycle`); after these, 3 four-point classes (215, 221, 319) and 89 five-point classes were open. `thesis/open-frames.md` proves frames 319 and 221 present (221 for p < 1 - 1/e), with simulations by `OpenFrameSearch`; only 215 remains without proof. `thesis/frame-215.md` is the one note without a proof of its main claim: frame 215 is conjectured present on the basis of an exact reduction, an exact expectation (`thesis/scripts/frame215_expected.py`) and simulation (`Frame215Search`).
- The build artifacts of the original Windows build (`.aux`, `.log`, `.toc`, `.dvi`, `.bak`) were removed in November 2026; they are in git history. The `*.ps` files in `thesis/original/` are figures or pre-rendered pages: `brandnewframes.ps` is the figure in the Conclusion, and `title.ps`/`page34.ps`/`page35.ps` are separately printed pages.
- `thesis/original/page35-scan.png`: a scan of p. 35 (the sixteen 3-point frames), redrawn with pattern codes and classification as `thesis/three-point-frames.svg`.
- `thesis/original/zeroone_from_uj.pdf`: a copy of the thesis from UJ (50 pages, encrypted PDF). It is the only readable source for pages 34 and 35, which are not in `zeroone.TEX` (they were printed separately from `page34.ps`/`page35.ps`) and so are also missing from `zeroone.md`. Rendering pages needs poppler (`brew install poppler`), which is not installed.

## Building

No TeX distribution is installed on this machine (`latex`/`pdflatex`/`dvips` are not on PATH). The originals were built with `latex zeroone.tex` (TeX 3.1415, LaTeX 2e of 1995), giving DVI output.

The sources depend on Scientific Word's private support files, which are **not in this repo**: `\usepackage{sw20jart}` and `\input tcilatex`. `zeroone.TEX` also uses the documentclass option `thmsa`. To compile with a modern TeX Live you must either supply `tcilatex.tex`/`sw20jart.sty` (they ship with Scientific Word/WorkPlace) or replace them with plain `amsmath`/`amsthm` and define the `theorem`-style environments yourself.

Other build quirks:
- The single figure is embedded as a Scientific Word `\special{language "Scientific Word";type "GRAPHIC";...}` with a hard-coded Windows path (`D:/rainer/tex/thesis/brandnewframes.ps`). Modern LaTeX ignores this. Swap it for `\includegraphics{brandnewframes.ps}` (or a converted PDF) if the figure is needed.
- The original build logs (since removed) showed "Missing control sequence inserted" errors from tcilatex macros, so some errors are expected and not caused by later edits.

## Editing conventions

- Keep the existing Scientific Word header comments (`%TCIDATA{...}`) and markup style (`\emph`, `$...$`, `\[...\]`, `\QQQ{...}` in older files). Don't reformat whole files: the line wrapping comes from Scientific Word, and reflowing it makes diffs unreadable.
- File names are uppercase `.TEX` for the older files and mixed-case for others. Preserve them, since the original build ran `latex zeroone.tex` on a case-insensitive filesystem.
