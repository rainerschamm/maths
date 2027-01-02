# Outline of the monograph, Part 1 (draft, 12 December 2026)

*A plan for one cohesive document, written from the statement review ([statement-review.md](statement-review.md)), the index ([statements/README.md](statements/README.md)) and [logic.md](logic.md). It lists chapters, what each must prove or cite, and the home of every statement. Drafted by an AI session; not reviewed by a person. Nothing here is a new claim.*

## Decisions (12 December 2026)

- **Format: LaTeX.** One monograph, `amsbook` with standard packages only, as for the notes in `note/`, in a new directory `thesis/monograph/` with one file per chapter.
  - Figures are the SVGs of `statements/images/` converted to PDF. Headless Chrome is the one converter on this machine, so a small script does the conversion.
  - No TeX is installed here, so the source is written to compile elsewhere.
- **Part 1 and Part 2.** This monograph is **Part 1**: what is proved, organised as below. **Part 2**, to be written later, takes up the open questions: the types with $g_1$, the finite frame property beyond depth 3, decidability of absence, seven points, and the questions of chapter 15.
  - To avoid two meanings of "part", the five divisions of Part 1 are called **Sections I to V**. In LaTeX they are `\part` with `\partname` set to "Section".
- **Appendix A1 has only the six-point theorems that some class needs.** These are theorems without which a present six-point class would have no proof in Part 1, together with the lemmas and earlier theorems their proofs are written against.
  - A check computed this list. It ran `CentralFrames.classify(6)` and, for each of the 648 present classes, every presence rule of the main chapters, including 184 to 187, 190, 191 and 192. Of the 648, 113 are accepted by no main-chapter rule. Each of those 113 is accepted by at least one of the theorems listed under A1.
  - The other six-point theorems (103, 105, 116, 117, 119, 124, 134, 135) are left out of Part 1. Every class they settle has a proof in the main chapters. The concordance names that proof.

## Aim and spine

The goal of the work is an axiomatisation of $ML^{as}$, the modal logic of the formulae that are almost surely valid in finite frames (Goranko and Kapron; Goranko 2020). The document is organised around that goal. The frame classification is the engine, and the logic is the spine.

1. $ML^{as}$ lies between $L = ML^r \oplus \{\chi_F : F \text{ absent}\}$ and $\Lambda$, the logic of its finite frames (Proposition 203).
2. $ML^{as}$ is not finitely axiomatisable (Theorem 171, Goranko's Conjecture 4.8).
3. $L \ne ML^{as}$ for every $p$ (Theorems 216, 217, 237 with 225, Goranko's Conjecture 4.5), so the $\chi_F$ are not enough. Formulae that forbid a 3-type are a second kind of axiom.
4. Whether $ML^{as} = \Lambda$ (the finite frame property) is open. It is reduced to types (Proposition 218) and decided type by type at depth 3 with one variable, except for 344 normal forms, all of them with $g_1$.
5. To get there, one must decide which finite frames are absent. That is complete for frames of up to six points (the central point and five others), and closed but not complete at seven points. It needs a set of absence, presence and oscillation theorems, and it shows that a frame's formula can have no limiting probability.

**Proposed title:** *Almost sure frame validity: towards an axiomatisation of $ML^{as}$. Part 1.*

## Conventions for the document

- **Statement numbers.** The global numbers 1 to 255 are kept as labels; the document numbers its own results and gives the repository number in brackets at first mention. A concordance in an appendix maps one to the other.
- **Depth of treatment.** **Bold** numbers below are main results, proved in full. Plain numbers are steps, proved in full or sketched. Numbers marked (h) are historical steps superseded by a named later statement; they are cited in passing, with what superseded them. Numbers marked (A) are proved in appendix A1. Numbers marked (X) are left out of Part 1, because every class they settle is proved in the main chapters.
- **Range of p.** Each result states its range of $p$, and each chapter opens by saying whether it is for every $p$ or for $p = \tfrac12$.
- **Evidence.** Each result carries a footnote with its kind of evidence: proof refereed by AI sessions (with the count), computer-checked hypotheses (with the script), or numerics only. The front matter says plainly that no person has reviewed the 2026 work.
- **Figures.** Figures come from `statements/images/` (named below by statement number) and from the overview figures `three-point-frames.svg`, `four-point-frames.svg` and `five-point-frames.svg`.

## Section I. The question and the logics

### Chapter 1. Introduction

- **Purpose.** State the question and the answers in four pages.
- **Contents.**
  - Zero-one laws: first-order logic, and frame validity as a monadic second-order property (from the 2002 thesis).
  - $ML^r$, $ML^{as}$, and Goranko's Conjectures 4.5 and 4.8.
  - The headline results, with their range of $p$ and evidence:
    - 171 (Conjecture 4.8);
    - 237 (Conjecture 4.5 fails for every $p$; 217 is the one-page witness);
    - 225 ($L$ at depth 3);
    - 213/214 (no limiting probability at depth 3, one variable);
    - the classification up to six points;
    - 196 and 199 (counting the axiom frames).
  - What is open: the finite frame property, the types with $g_1$, seven points, and decidability of absence.
  - What came from the 2002 thesis (the sixteen 3-point frames, $K_4$) and what is new.
- **Figure.** The map of results (`figures/src/results-map.svg`, drawn by `scripts/book_figures.py`) (a new drawing: the chain $ML^r \subseteq L \subsetneq ML^{as} \subseteq \Lambda$ with the theorem at each step).

### Chapter 2. Frames, partitions and random frames

- **Purpose.** Set up the definitions every chapter uses.
- **Contents.**
  1. Frames, the central point, p-morphic images as partitions (kernel partitions), and $\chi_F$.
  2. Congruences and quotients (167).
  3. Transfer down (9).
  4. Independence of the $\chi_F$, and the minimal absent frames as the independent axioms (11, 12).
  5. A partition as a solution of set equations $Z(P_t) = \bigcup_{c \in N_t} P_c$ (38).
  6. Random frames $G(n,p)$, $q = 1-p$, $L = \log_{1/q} n$, and the lattice $\Lambda_n$.
  7. Absent, present, oscillating and almost absent frames.
  8. Integer codes and pattern codes; how frames are drawn (absent arrows in red).
  9. The probabilistic tools in one place: the first moment, the second moment over independent sets, coinciding-arrows lemmas and Poisson limits, and the warning that the expectation is not the probability (thread 7 of the review: remarks in 3, 6, 17, 30, 31, 45).
- **Homes:** 9, 11, 12, 38, 167.
- **Figures.** 009, 038, 167.

### Chapter 3. The almost sure logics

- **Purpose.** Place $ML^{as}$ precisely before any frame is classified.
- **Contents.**
  1. The finite frames of $ML^{as}$ are exactly the frames that are not absent (95).
  2. There are several almost sure logics: $ML^d$ and $ML^{as}_A$ along sets of sizes (96).
  3. $L \subseteq ML^{as} \subseteq \Lambda$, with a Jankov lemma over $ML^r$ (**203**); the finite frames of $ML^r$ are disjoint unions of frames with a central point.
  4. Absence, axiomatisability and the arithmetical hierarchy (98; note that 216/237 make the hypothesis of 98(d) false).
  5. First-order definable formulae: $ML^{as}$ and $ML^r$ agree (204).
  6. Depth 2: all four logics agree, so there is a zero-one law at depth 2; at depth 3 they differ (**205**).
  7. The finite frame property type by type (**218**).
  8. 97 (h), the conditional non-finite-axiomatisability, superseded by 171.
- **Homes:** 95, 96, 97 (h), 98, 203, 204, 205, 218.
- **Figures.** 203, 205.

## Section II. Which frames are absent

### Chapter 4. Absence by structure

- **Purpose.** The absence theorems that need no calculation beyond one first moment: kernels, sparse frames, merged hosts, cycles, and frames without a sink.
- **Contents.**
  1. Kernels: random frames have no kernel (1, with 2); frames with a kernel are absent (**3**, 4; 6 (h) superseded by 3); this gives rule KERNEL, 108,154 six-point classes.
  2. The three-point frames $K_5$ and $K_9$ (5, 7).
  3. Cycle frames and their images (14 (h) superseded by 17, 15, 16: infinitely many independent axioms); frame 20 (13 (h)).
  4. The sparse-frame theorem (**17**, with 18, 19; 50 for a subset of the points); eighteen independent axioms from four points (20).
  5. Merged hosts (21, 22 with 23 and 24, **25**, 26) and critical cycles (**27**, 28).
  6. No sink: frames without a sink, or with an initial component of the absent graph that is not a single sink, are absent (**99**, **102**).
  7. Absence from a small sub-configuration: 65, 66, 67, 68, 69, 70, 75, 76. They are needed for five points and for TRANSFER; at six points 66 and 67 still decide 30 classes.
- **Homes:** 1, 2, 3, 4, 5, 6 (h), 7, 13 (h), 14 (h), 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 50, 65, 66, 67, 68, 69, 70, 75, 76, 99, 102.
- **Figures.** 003, 017, 025, 027, 099.
- **Range of p.** Every $p$ unless stated.

### Chapter 5. The first-moment criterion

- **Purpose.** A criterion that applies to any frame, and its refinements at the margin.
- **Contents.**
  1. Clusters on cycles of absent arrows (87); the criterion (**88**, rule CRITERION, independent of $p$).
  2. Leaves (89, **90**) and the refinements, implemented together as rule LEAVES (236 six-point classes): jointly forced clusters (108), joint pairs (109), pinned leaves and free partners (110), merged leaves (144).
  3. Ties at the margin, absence through powers of $\log n$: 91, 106, 111, 145 (rule TIE). Equality gives almost absence (92).
  4. Seed and anchor cut-offs: 146, 148, 151 (rule CUTOFF).
  5. What the criterion cannot see: the examples at the margin (71, 91, 92, 93), and `FirstMoment.java` as evidence, not proof.
- **Homes:** 87, 88, 89, 90, 91, 92, 106, 108, 109, 110, 111, 144, 145, 146, 148, 151.
- **Figures.** 088, 090, 091.
- **Note.** 91 to 151 are general in form but each catches 1 to 11 classes; the chapter says so.

### Chapter 6. Presence by a second moment

- **Purpose.** The main presence method at $p = \tfrac12$: one independent set determines the partition, and overlaps are paid by coinciding-arrows lemmas. Its general form is the determined schemes.
- **Contents.**
  1. Frame 215 as the template (29, 30, **45** with 46 to 49); type E for every $p$ and its exponent (51, **52**, 53).
  2. Frame 221 (31, 32 (h) superseded by 55, 33, 34; **55**, 56) and frame 319 (35, 36 (h) superseded by 85, 37 (h) superseded by 84).
  3. Determined configurations: chains from a seed (59), 62 with 63, 77 with 78, mutual pairs 79 with 80, an anchor with a seed (64 (h)).
  4. The general criterion: plain determined schemes (**184**, with the LP certificate), leaf groups (185), one chosen cluster (186), tiny hosted points (187), a pair root (191).
  5. Hand proofs for seven-point questions: 178, and 179 with 180 (179 is absorbed by 186).
  6. Which single-class theorems of chapter A1 the schemes cover, and which they do not (review, Section C, thread 10).
- **Homes:** 29, 30, 31, 32 (h), 33, 34, 35, 36 (h), 37 (h), 45, 46, 47, 48, 49, 51, 52, 53, 55, 56, 59, 62, 63, 64 (h), 77, 78, 79, 80, 178, 179, 180, 184, 185, 186, 187, 191.
- **Figures.** 045, 052, 059, 184, 191.

### Chapter 7. Presence by construction, for every p

- **Purpose.** Thin covering sets, seeds and out-forests, which work for every $p$; joins; and complete points.
- **Contents.**
  1. The anchor construction (10) and the five present three-point frames (8).
  2. Seeds: in-seeds (39 with 40; **57** for every $p$), out-seeds (41 (h) superseded by 85), forests (42, 43), one precise link (44), an anchor with an out-seed (58), covering by a subset (60 (h), 84), frame 40703 (61 (h)).
  3. Out-forests with or without an anchor (**85**, used by 171); seeds with loops next to an anchor (86); out-forests with hosts (**190**).
  4. Joins: the join lemma (100), three joins (101), joins of schemes and out-forests (192).
  5. Complete points: 81, 82, 83, 162 to 165, which carry every presence theorem to frames with further complete points.
- **Homes:** 8, 10, 39, 40, 41 (h), 42, 43, 44, 57, 58, 60 (h), 61 (h), 81, 82, 83, 84, 85, 86, 100, 101, 162, 163, 164, 165, 190, 192.
- **Figures.** 010, 039, 085, 100, 190.

### Chapter 8. No limiting probability

- **Purpose.** Frames whose formula has no asymptotic probability, at $p = \tfrac12$ and as a function of $p$. This is the reason there are several almost sure logics (chapter 3).
- **Contents.**
  1. Through the lattice $\Lambda_n$: type E oscillates for $0.0491 < q < 0.2514$ (54); frame 221 below $q = 1/(e\gamma_+)\approx0.068677$ (56, homed in chapter 6).
  2. Absent at almost all sizes (71, 72) and present at the exceptional sizes (73), giving four five-point frames without a limit (**74**).
  3. A different kind: 93, and **94** (six six-point frames). For these the upper limit is exactly $1 - e^{-0.0899} = 0.0860$, by a Poisson limit: 159, 160 (h), **161**.
  4. Upper limit 1 by a cut-off (147); complete points (166).
  5. The gap between the sizes of 72 and 73. The same mechanism comes back at depth 3 (chapter 12).
- **Homes:** 54, 71, 72, 73, 74, 93, 94, 147, 159, 160 (h), 161, 166.
- **Figures.** 074, 094, 161.

### Chapter 9. The classification of small frames

- **Purpose.** The census, as the evidence that the theorems of chapters 4 to 8 decide small frames.
- **Contents.**
  1. Three points: the sixteen frames, with the 2002 table corrected.
  2. Four points: 92 absent, 12 present.
  3. Five points: 2,966 absent, 74 present, 4 oscillating.
  4. Six points: 291,968 classes (291,290 absent, 648 present, 30 oscillating, none open).
  5. Seven points: 96,928,992 classes, of which 3,721 are unsettled (3,412 open, 255 almost absent, 54 oscillating).
  6. The classifier as a rule chain: rule order, late rules, what rests on what (from [dependencies.md](dependencies.md)), and the tests that no absence rule and presence rule meet.
  7. Patterns visible in the classification, and the ranges of $p$ where a category changes.
- **Homes:** none. The statements are homed in chapters 4 to 8 and appendix A1. A table gives, for each rule, its class count and where its proof is (chapter, A1, or a general theorem for the rules marked X).
- **Figures.** `three-point-frames.svg`, `four-point-frames.svg`, `five-point-frames.svg`, and a table of rules with class counts.

## Section III. The characteristic formulae as axioms

### Chapter 10. The axiom frames: structure and number

- **Purpose.** What the minimal absent frames (the independent axioms) look like, and how many there are.
- **Contents.**
  1. Structure:
     - all arrows but a cycle, $Z_k$, of every size (168);
     - minimality via quotients (169), and minimality relative to a set of theorems (170);
     - an attached sink makes every frame but the complete one absent (202);
     - extensions: 175(b,c), 176, 177, 182 (every frame inside simple frames from $k + O(\log k)$ points), 183, and 188 ($O(\log k)$ is the right order).
  2. Upper bound: almost no frame is an axiom frame (172); the share is at most $\exp(-k^{1-\delta})$ (**196**).
  3. Lower bounds:
     - simple frames are axiom frames (175);
     - the earlier chain, cited in passing: 174 (h), 181 (h), 189 (its gadget and its regime-1 count are used by 199), 193 (h), 194 (h), 195 (h);
     - the share of the simple frames is $3^{-k+o(k)}$ (198, **199**);
     - effective for $k \ge 2^{38}$ (201).
  4. Axiom frames that are not simple: 197, **200**.
  5. The observations of axiom-patterns.md (converses, twins), marked as observations.
- **Homes:** 168, 169, 170, 172, 174 (h), 175, 176, 177, 181 (h), 182, 183, 188, 189, 193 (h), 194 (h), 195 (h), 196, 197, 198, 199, 200, 201, 202.
- **Figures.** 168, 175, 196, 199, 182.

### Chapter 11. $ML^{as}$ is not finitely axiomatisable

- **Purpose.** Goranko's Conjecture 4.8, unconditionally.
- **Contents.**
  1. The frames $Z_k$ are absent, by a direct first moment (**173**).
  2. Path frames are present (85(a), homed in chapter 7).
  3. A formula of bounded size cannot see one added arrow in $Z_k$ (**171**).
  4. Over $K$ this is elementary.
  5. The relation to the note `note/ml-as-not-finitely-axiomatisable.tex`.
- **Homes:** 171, 173.
- **Figures.** 171, 173.
- **Range of p.** Every $p$.

## Section IV. Beyond the characteristic formulae: depth three

### Chapter 12. Types of depth 3 with one variable

- **Purpose.** The language in which the second kind of axiom lives, and the first separations.
- **Contents.**
  1. 3-types, the 1-types $g_0, g_1, d_1, e_0$, and the normal forms: 131,520 types realised by frames with a central point, 65,761 normal forms (219).
  2. Depth 3 on the global formulae: the kernel formula is the only new one (206).
  3. **225**: at depth 3 with one variable $L = ML^r \oplus \kappa$, for every $p$. All types but two kernel types and two complete types occur in simple frames of every size.
  4. The types of $K_5$:
     - $t$ is realised (207), by a present frame with ten non-central points (208; with 210, sixteen more frames, which feeds the seven-point classifier);
     - $T_2$ is not realised outside a density-0 set of sizes (209), but is realised at the critical sizes (**213**), and the frame $F_2$ oscillates (**214**), so "not $T_2$" has no limiting probability: convergence fails at depth 3;
     - $T_3$ and $T_4$ are realised (211, 212).
- **Homes:** 206, 207, 208, 209, 210, 211, 212, 213, 214, 219, 225.
- **Figures.** 207, 213, 214, 225.

### Chapter 13. Conjecture 4.5 fails

- **Purpose.** The refutation, with the shortest proof first, and then for every $p$.
- **Contents.**
  1. The elementary witness: $\tau^\dagger$ is never realised and fails on the simple frames $R_k$ (**217**; the basis of `note/conjecture-4-5-fails.tex`).
  2. The first refutation, cited in passing: $\tau^*$ (215, 216). Theorem 215 is still the only proof for $\tau^*$ itself.
  3. Upper-bound criteria:
     - 220: the $\log n$ scale; 3,840 normal forms never realised; the never/critical/open split;
     - 221 (h), superseded by 236;
     - **236**: 5,248 more never realised;
     - **239**: three blocks with one of about $\log n$ points and witness sets; 11,086 more never realised (patterns (A) and (B) of the types with $g_1$);
     - **246**: the same without a block forced to be large (the sizes of $E$ split at a constant; for small $E$ a bound uniform in $|G|$); the 336 types of pattern (A) that the heuristic calls never and 239 excluded, never realised.
  4. For every $p$ (**237**): blocks of about $\log_{1/q} n$ points, rate $\exp(-(7/16)(\ln n)^2/\ln(1/q))$, and a witness on a simple frame with seven points. With 225, $L \ne ML^{as}$ for every $p \in (0,1)$.
  5. What this means: formulae that forbid a 3-type are a second kind of axiom, not derivable from the $\chi_F$.
- **Homes:** 215, 216 (h), 217, 220, 221 (h), 236, 237, 239, 246.
- **Figures.** 217, 220, 236, 237, 239, 246.
- **Evidence.** The chapter repeats that the refutation is checked by AI sessions only.

### Chapter 14. The finite frame property at depth 3

- **Purpose.** Whether $ML^{as} = \Lambda$ at depth 3 with one variable, type by type.
- **Contents.**
  1. Realisation criteria, each with frames that are not absent:
     - the smallest open type, 222 (h), superseded by 223/224;
     - an independent set with points of colour 1 (**223**, **224**: 12,227 normal forms);
     - a near-dominating set (**226**: 32,816);
     - colouring the points that the set does not hit (227: 12,849);
     - the same with an abundant point $r$ and a second moment over overlap patterns (**240**: 15,377, 984 of them unclassified before, all of pattern (A));
     - the same where the pool exists only by a large deviation, with a decoupling lemma for two pools (**241**: 19,788, 1,958 more of them unclassified before, all of pattern (A));
     - the same with a designated witness that is its own $e_0$-successor instead of the auxiliary point $z$ (**242**: 20,705, 846 more of them unclassified before, all of pattern (A));
     - the same with a pair of overlapping configurations charged the joint large deviation of its two pools instead of the full tail of one (**243**: 21,859, 652 more of them unclassified before, all of pattern (A));
     - the same counted in two stages, the cheap inert witnesses chosen after the rest so that configurations sharing the first stage share its pool (**244**: 1,207 of the types that fail 243, 903 of them unclassified before, all of pattern (A)).
     - the same with a small pool, $\theta q<1$ and no pool tail, the bulk points that miss it a forced class $(0,\{g_0,d_1\}\cup\mathrm{seen}(A))$ (**245**: 6,415, 507 of them unclassified before, all of pattern (A), 433 at all sizes);
     - the schemes of 240, 242 and 245 at margin 0, at a size $\theta^*k2^k$ where every pattern of value 0 is tangent, in the manner of 213 (**247**: 749, 652 of them unclassified before, 602 critical and 50 open; shown to be realised only in windows of density 0, other sizes open, $ML^d$ open);
     - every witness set (a subsection without a new statement, from `thesis/depth3-witness-search.md`, 31 December 2026): the criteria 240 to 245 and 247 as stated, with the greedy closure of their searches replaced by an exhaustive search over all witness sets: 765 more (755 open of pattern (A), 380 at all sizes; 10 critical boundary zeros, by 247 only, in windows); the 477 of (B) have no closing scheme of these two-block criteria for any witness set.
     - Theorems 223 and 226 with every scheme (a subsection without a new statement, from `thesis/depth3-pattern-b-scoping.md`, 31 December 2026): 15 types of pattern (B) satisfy 223 with $h=0$ (frames of 224; 1 at all sizes), and the 2 that do not force $d_1$ satisfy 226 with $s=0$ (at all sizes); why the scripts missed them; the exact obstruction for (B) (the two-block criteria and 227 produce $X$, 226 produces $Y^e$, so only 223, with a nearly dominating $e_0$ pool $E$ together with a nearly dominating $d_1$ set $S$, can serve); heuristic: a sharpened 223 would realise about 146 more, 106 of them at all sizes.
     - Theorem 223 with overlap patterns, a large deviation of the pool $E$ and the joint pool rate, cross placements reduced to patterns, frames of 224 with the pool pinned at weight $1+\beta$ (**248**: 148 of the 1,053 left, 146 of pattern (B) and 2 open of (A), 106 at all sizes; a lower bound, the search for (K2) not exhaustive).
     - the schemes of 240 and 242 at margin 0 at the edge of the pool, $\theta^*=1/q$, with the sizes shifted upwards as in 213, and the schemes of 241 at margin 0 with the pool's large deviation at polynomial precision, a family of frames indexed by the borderline clusters (**249**: the 84 boundary zeros and the 20 pool-LD zeros left, all critical; shown to be realised only along sizes of density 0, $ML^d$ open).
     - the count in two stages of 244 with its first stage at margin 0, at an interior tangency of 247 ($\theta^*q_X=\frac32$, windows) or a boundary tangency of 249 ($\theta^*q_X=1$, sizes shifted upwards), with no pool event and one inert witness that thins the pool (**250**: 156 of the 457 critical types without a zero scheme, 48 interior and 108 boundary; shown to be realised only along sizes of density 0, $ML^d$ open).
     - the same with its first stage at a pool-LD tangency of 249(B) ($\theta^*q_X=\frac12$, the pool made large to one point more than the final pool, windows) and a spread condition for the anti-concentration of the borderline weights (**251**: the 40 pool-LD edge zeros of the 457; shown to be realised only along sizes of density 0, $ML^d$ open).
     - a critical independent set at $\theta^*=2$ with exactly one special point of cut 2 (the core, Lemma 1⁰ of 247 at margin 0) and a colour-1 block of about $\log k-\log\log k$ points steered afterwards in the conditional space by a plain second moment over its choices, in the manner of 226, which determines a small set $E$ of type $e_0$; two frames on either side of the shifted sizes (**252**: 124 of the 252 types of R2 of the 457, those that need no truncation; shown to be realised only along sizes of density 0, $ML^d$ open);
     - the same core with two special points of cut 2 and $r$ of cut 0, counted only when the number $N_S$ of points without an arrow into $S$ is at least the critical level $k$ (a truncated second moment: every pattern positive, tangent or sloped, the sloped ones of exponent 0 at every size); a two-sided window and the frame $\mathcal F^+$ of 252 (**253**: 64 of the 128 types of R2 left by 252; shown to be realised only along sizes of density 0, $ML^d$ open);
     - the truncated core of 253 unchanged, with a single point $\varepsilon$ of type $e_0$: a colour-1 block of $3\lceil\log k\rceil$ points steered, by a second moment at a polynomial cost, so that exactly one point without an arrow into $S$ misses it; $S$ then gives both $(1,\{g_0,e_0\})$ and $(1,\{g_0\})$; the same two-sided window and a frame $\mathcal F_B^+$ split by the arrows to $\varepsilon$, not absent just above $2k2^k$ (**254**: the last 64 types of R2; shown to be realised only along sizes of density 0, $ML^d$ open);
     - the truncated core of 253 with the point $\varepsilon$ of type $e_0$ as a fourth special point, its second moment by transfer; the pool of the points that see $S$ and are seen neither by $S$ nor by $\varepsilon$ handled after the second moment; the colour-1 block is the whole pool, more than $k$ points just above $2k2^k$, for six of the types without the successors of one bulk point; no steering; one frame $\mathcal F_\tau$ per type (**255**: the last 9 critical types, of R1; only for $\varepsilon_k\le n/(2k2^k)-1\le c_0\sqrt{\ln k/k}$, sizes of density 0, $ML^d$ open).
  2. Critical types without $g_1$:
     - bounded first moments (228);
     - $\tau_2$ is realised with probability at least 0.0725 inside the window (**229**), with frames $F_\sigma$ (**230**);
     - its siblings (231);
     - $\upsilon_1$ is never realised, while $\upsilon_2$ and $\upsilon_3$ lie in $ML^d$ (232);
     - $\psi_1$ and $\psi_2$ (233, 234);
     - $\upsilon_2$, $\upsilon_3$, $\psi_3$ (235, **238**).
     Every type without $g_1$ is classified, and none is a counterexample to the finite frame property.
  3. The table of 65,761 normal forms: 22,498 never realised, 42,919 not absent, 344 unclassified (all open: 316 of pattern (B), with no closing two-block scheme for any witness set and none of 223 or 248 found, and 28 of (A); no critical type left (the 84 boundary zeros and 20 pool large deviation zeros by 249; 156 of the 457 without a zero by the two-stage count at margin 0 of 250 and the 40 pool-LD edge zeros by 251; 124 of R2 by the steered colour-1 block of 252 and 64 more by its truncated second moment in 253, the last 64 of R2 by a single point of type $e_0$ in 254, and the 9 of R1 by the whole pool of colour 1 in 255); none without a D; the 336 that the heuristic calls never but that are outside the hypotheses of 239 are never by 246). How it is reproduced (`depth3_table.py`).
  4. The types with $g_1$: patterns A, B, C, with C done by 236, all of B and most of A that the heuristic calls never done by 239 and the rest of A that it calls never by 246, and the plain and refined levels of the realisation scoping of A done by 240 and its tail levels by 241, extended by self-designation in 242, by the joint pool rate in 243, by the count in two stages in 244 and by a small pool in 245, and the interior zeros of the critical types at margin 0 in 247; the same criteria over every witness set, 223 and 226 with every scheme, and 223 with overlap patterns and the pool tail in 248; the boundary and pool large deviation zeros in 249; the count in two stages at margin 0 in 250, also with the pool's large deviation in 251; a critical independent set with a steered colour-1 block in 252, also with a truncated second moment in 253, with a single point of type $e_0$ in 254 and with the whole pool of colour 1 in 255. What is left.
- **Homes:** 222 (h), 223, 224, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 238, 240, 241, 242, 243, 244, 245, 247, 248, 249, 250, 251, 252, 253, 254, 255.
- **Figures.** 223, 226, 229, 230, 238, 240, and a bar chart of the table (`figures/src/depth-three-table.svg`, by `scripts/book_figures.py`).

## Section V. Outlook

### Chapter 15. Open questions (taken up in Part 2)

- **Purpose.** Close Part 1 with what an axiomatisation of $ML^{as}$ would have to contain, and hand the open questions to Part 2. A short chapter: the questions are stated here and worked on there.
- **Contents.**
  1. The candidate: $\Lambda$, axiomatised by $ML^r$, the $\chi_F$ and type-forbidding formulae. What the depth-3 evidence says for and against.
  2. Open problems, ranked by their bearing on the goal:
     - the types with $g_1$ (patterns A and B);
     - the finite frame property beyond depth 3 or with more variables;
     - decidability or recursive enumerability of absence at $p = \tfrac12$;
     - the choice between $ML^{as}$, $ML^d$ and the $ML^{as}_A$;
     - seven points, and whether a join of present frames is present;
     - the gap between the sizes of 72 and 73;
     - effective bounds.
  3. Questions for a reader who knows the area (from README section 6).
- **Homes:** none.

## Appendices

- **A1. The six-point presence theorems that some class needs.**
  - **Purpose.** Complete the proof of the six-point classification. These are the 113 present classes that no presence theorem of chapters 6 and 7 accepts.
  - **Contents.**
    - A table of the 113 classes, each with its theorem.
    - Then the theorems, grouped by kind, each with its coinciding-arrows lemma:
      - seed and class: 112 with 113, 114, 130, 132, 133, 149;
      - the chain on frame 15831: 125, 126, 127, 128, 129;
      - two parts: 153 with 152, 158 with 156 and 157;
      - anchor and seed: 107, 139, 140, 142, 143, 150;
      - mutual pairs: 115, 118, 131, 141, 155 with 154;
      - triangles and cycles: 121 with 120, 123 with 122, 136, 138 with 137;
      - two choices: 104.
    - Classes needed per theorem (of the 113): 104: 1; 112/114: 15; 118: 1; 121: 1; 123: 3; 126 to 129: 1 each; 130: 6; 131: 2; 132: 4; 133: 2; 136: 1; 138: 4; 139: 24; 141: 4; 142: 31; 143: 7; 149: 5; 150: 4; 153, 155, 158: 1 each. A class accepted by two of these theorems is counted under each.
    - These theorems are included only because other proofs are written against them; their own classes have proofs elsewhere:
      - 107: 139, 149 and 150 are written as changes to it;
      - 115: the first carrying over of Lemma 80 to a fourth set of any size, which the proof of 155 repeats;
      - 125: the full second moment behind 126 to 133 and 153;
      - 140: 142 takes over its estimates.
    - A note on what the general theorems (184 to 187, 190, 191) would need in order to absorb these classes. This is a question for Part 2.
  - **Homes (A):** 104, 107, 112, 113, 114, 115, 118, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 137, 138, 139, 140, 141, 142, 143, 149, 150, 152, 153, 154, 155, 156, 157, 158.
  - **Not in Part 1 (X):** 103, 105, 116, 117, 119, 124, 134, 135. Their classes are proved in the main chapters (by 184 to 187, 191 and the older rules of chapters 6 and 7); the concordance lists them with that proof.
- **A2. Computations and software.** The Java classifier, the check scripts, the kinds of evidence and what each does not show (from [REVIEW.md](../REVIEW.md), section 4), and how to reproduce every count.
- **A3. The 2002 thesis.** What it proved, what it labelled by growth rate, and the corrections (Corrections.txt; pages 34 and 35).
- **A4. Concordance.** Repository number to document number to chapter, for all 255 statements, with the AI-check counts.
- **A5. History of claims.** The wrong turns and corrections worth recording (from [HISTORY.md](../HISTORY.md)), so that no superseded claim is lost.

## Rough length

| Section | Chapters | Pages (estimate) |
|---|---|---|
| I | 1–3 | 25 |
| II | 4–9 | 110 |
| III | 10–11 | 45 |
| IV | 12–14 | 80 |
| V | 15 | 8 |
| Appendices | A1–A5 | 50 |
| Total | | about 320 |

Most of the length is in proofs that already exist in the statement files. The new writing is the introductions, the bridges between chapters, chapter 9 and chapter 15. With the smaller appendix A1 the estimate is about 300 pages.

## Checked

Every statement from 1 to 255 has exactly one home above, counting the list "Not in Part 1 (X)" as a home. A script over this file's "Homes" and "Not in Part 1" lines finds 255 distinct numbers, with no number missing and none repeated. The list for A1 comes from a run of a scratch program over `CentralFrames.classify(6)` on 12 December 2026. The program was not kept; it takes 5 seconds and is easy to rebuild from the rule chain in `CentralFrames.status`.
