# 3-types with one variable: what is known and what is predicted

*December 2026. Observations and predictions, not proofs, except where a theorem is named. Produced with scratch programs on the classifier (not kept); the theorems referred to are in [statements/](statements/README.md).*

A formula of modal depth 3 with one variable is determined, over frames in which every point has a successor, by the set of 3-types at which it holds (Proposition 206). So the formulae of depth 3 with one variable in $ML^{as}$ are known once it is known, for each 3-type, whether random frames realise it with a probability that tends to $0$. [Theorem 215](statements/215-a-type-that-random-frames-do-not-realise.md) found the first type that is consistent with $ML^r\oplus\kappa$ and is not realised, and [Theorem 216](statements/216-conjecture-4-5-fails.md) drew from it that Conjecture 4.5 fails. This file records how far the other types have been looked at.

## The question, made exact (December 2026)

[Proposition 218](statements/218-the-finite-frame-property-type-by-type.md): $ML^{as}$ and the logic $\Lambda$ of its finite frames with a central point agree on the formulae of depth at most 3 in one variable iff every 3-type that is realised by some finite frame with a central point, but by none that is not absent, is realised by random frames with probability tending to $0$. Types realised by no finite frame with a central point are harmless (their negations are in $ML^r$), and so are types realised by a frame that is not absent. [Proposition 219](statements/219-the-three-types-with-one-variable.md) gives an exact test for the first condition: 131,520 3-types (65,760 up to exchanging the colours) are realised by finite frames with a central point. If colour 1 is the one that may be missed, their 1-types are among $g_0,g_1,d_1,e_0$ and the successors of a point have among them the sixteen 2-types $(c,S)$ with $g_0\in S$. At $p=\frac12$ at least 1,016 of the 131,520 were at first known to be realised by frames that are not absent (small frames, $\mathcal F_t$ and the frames of Theorem 210, a sample of anchor frames), six were settled by Theorems 207 to 217, and the rest were not classified. *The current state* (after Theorems 220 to 224) is the table in [logic.md](logic.md), section 7: of the 65,761 normal forms, 5,825 are never realised, 12,661 are realised by frames that are not absent, and 47,275 are unclassified.

**How the rest might be classified.** In a random frame with a valuation under which some point misses colour 1, let $W$ be the set of the points of colour 1 and $M$ the set of the points that see no point of $W$. The 2-type of a point is its colour together with three bits: whether it sees $W\setminus M$ (the points of type $g_1$), $W\cap M$ (type $d_1$) and $M\setminus W$ (type $e_0$). A 3-type of a point $r$ says which of the sixteen patterns occur among the successors of $r$. Its realisation is the existence of a set $W$ and a point $r$ with these patterns; the sizes $|W\setminus M|$, $|W\cap M|$, $|M\setminus W|$ and the position of $r$ are the parameters. A pattern that a typical successor has with probability bounded away from $0$ must be in $T$ unless it is suppressed at an exponential cost; a pattern that needs a successor to miss a set of $k$ points is available only when $n2^{-k}$ is not small. This gives a finite optimisation for each type, of which the count below is a crude version. *Step (1) done in part* ([Theorem 220](statements/220-a-general-first-moment-criterion.md)): a criterion that uses the set $D$ of the points of type $d_1$, a few special points cut off from it, and the information a typical successor carries (hit by $D$, sees $D$, which 1-types it sees among the special points). Of the 65,761 normal forms it shows 3,840 never realised (rates $n^{-0.17}$ to $n^{-1}$), finds 2,454 critical at its level (like $T_2$ and $\tau^*$), and leaves 59,408 (37,098 of them with no constraint visible at this level) and 59 that do not force $d_1$. No type known to be realised by a frame that is not absent is among the 3,840. *A first attempt at step (2)* (scratch programs, not kept): frames with one independent block $\delta$ (a set $D$ of about $\log n$ points in the random frame), up to two special points and classes sorted by "hit by $D$", "sees $D$" and the arrows to and from the special points (a generalisation of the frames of Theorems 208 and 210) realise only 45 distinct 3-types at the special point, 31 of them among the 37,098 with $\lambda=0$. The reason: the special point sees a class for every pattern of arrows, so its type always contains one fixed, rich family of 2-types. The types with $\lambda=0$ are different: a typical one has nine 2-types among the successors of $r$, mixing "sees" and "misses" for the points of type $g_1$, $d_1$ and $e_0$, and 92% of them need successors that miss all points of colour 1. So realising them needs several small blocks at once ($D$, a small set of points of type $g_1$, a small set of points of type $e_0$), and conversely many of them may be impossible for a reason that Theorem 220 does not see: when the blocks have given sizes, the patterns that occur among the successors of $r$ form a threshold family (a pattern occurs when the total size of the blocks it misses is below about $\log n$), so a type whose set of 2-types is not of that shape should be impossible. A criterion that treats all three blocks is the natural next step, before any construction. *Tried, with a negative result* (scratch programs, not kept): the robust version of the threshold argument says that whatever the valuation, a pattern that misses blocks of total size below $(1-\varepsilon)\log_2 n$ occurs among at least $n^\varepsilon$ successors of $r$ (in colour 0, or in colour 1 if the set of points of type $g_1$ is huge), and the block sizes are restricted by the empty bipartite pattern from $M$ to $W$ (at leading order $m+w-d\ge mw$ in units of $\log_2n$), by $|D|\le2\log_2n$, and by "small $W$ forces huge $M$". Over all feasible block sizes this removes no genuine type beyond Theorem 220 (31 achievable families of light patterns; one degenerate single-colour type is an artefact). *Corrected later:* that run had an error in its feasibility test (it allowed polynomially many points to miss a set of more than $\log_2n$ points); corrected, the same rule removes about 1,980 normal forms beyond Theorem 220, none of them known to be realised, and [Theorem 221](statements/221-three-large-blocks.md) proves 992 of them never realised. The explanation that follows in this paragraph is therefore wrong in its conclusion. The reason: only $D$ has a counting discount (it is independent), so union bounds that fix $G_1$ or $E$ have slack of order $2^{\Theta(\log^2n)}$, and the only constraints strong enough to beat that are forbidden frequent patterns, which an adversary avoids by making blocks large; and absence is never forced, since up to about $\log_2n$ points can be made to miss even a large set. *Second attempt at constructions* (scratch programs, not kept): "seed–anchor frames", with independent blocks (seeds) seen by each other, singleton anchors related uniformly to each seed, and classes sorted by being hit by and seeing each seed and by the arrows to and from the anchors, all classes seeing each other. With one anchor and up to three seeds (2.2 million frames) they realise only 36 distinct types at the anchor, again because the anchor sees a class of every pattern. Two features of real realisations are missing. (i) Exclusions: in a random frame $r$ can miss a whole rare class of about $\theta\log_2n$ points at a cost of about $2^{-\theta\log_2n/2}$, balanced against the count $(e\theta)^s$ of the blocks; this is the trade-off that gave Theorem 207 its window $\theta\in[2.6,5.3]$. (ii) Blocks that are not independent: typically the set $W$ of the points of colour 1 is itself a set of about $\log_2n$ points seen by almost every point, $M$ is simply the set of the points that miss it, and $E$ is the colour-0 part of $M$; such a block has no counting discount but costs nothing to choose. So the presence theorem needed is one for "W-frames": a small set $W$ (a $g_1$-part and an independent $d_1$-part), the class $E$ of the points that miss $W$, the other points sorted by which parts they see and by their arrows to special points, and some rare classes declared empty for $r$ at a cost that a positive first-moment condition must cover. Its proof needs a second moment over non-independent blocks, which none of Theorems 207 to 214 provides. *Third attempt* (scratch programs, not kept): "small-block frames", with up to three blocks of fewer than $\log_2n$ points (each with a colour, independent or not, uniform relations between blocks), up to three special points, and big clusters for every light combination of blocks missed or not hitting; such frames can be built step by step in the random graph without a second moment. Sampling six million of them realises only about 400 to 500 of the 123,840 open types (both colour orders), with or without extra special points. The reason, seen on examples: in any realisation the successors of $r$ include whole classes of every light pattern, and a special point cannot avoid a class of $n^{1-\gamma}$ points; the open types need block sizes at the threshold (for instance $W$ of about $\log_2n-\log_2\log_2n$ points, so that the class $E$ of the points missing it has only polylogarithmically many points and a particular point can avoid it, at a quasi-polynomial cost paid by the $2^{\Theta(\log^2n)}$ choices of $W$). In one example $W$ must dominate the successors of a particular point of type $d_1$, at the edge of the domination number of the random graph. **Conclusion (withdrawn, see below):** the open types live in a critical regime, like $T_2$; deciding them needs a sharp second moment over non-independent blocks at threshold sizes, many of them may oscillate, and some may be impossible for reasons no first moment used so far sees. A generic construction will not settle the finite frame property at depth 3. So the 59,408 open types are presumably mostly realised, and the classification hinges on constructions with several blocks of about $\log_2n$ points, and on refined arguments of the kind of Theorem 215 for the critical and weakly constrained ones. The plan: (1) a general first-moment theorem that turns a negative optimum into a proof of $p_n\to0$ (generalising Theorems 209, 215, 217), applied by program to all 65,760 types with rigorous inequalities; (2) a general construction that turns a positive optimum into a frame that is present or at least not absent (generalising Theorems 208, 210, 212, 214), where possible as an anchor frame; (3) the critical types, where the optimum is $0$, treated as $T_2$ was. The types left over by (1) to (3), if any, are the candidates for a failure of the finite frame property.

## The enumeration

On the classes of frames with a central point, at most six points and no kernel there are 5,362 3-types (2-types and 1-types as in Proposition 206; both orders of the colours are counted). Only 418 of them occur on a class with at most six points that is not absent; this comparison is weak, since larger present frames realise more types. By the 1-types that occur, the other 4,944 fall into: 2,356 with $g_0,g_1,d_1,e_0$ and 2,356 with the colours exchanged; 73 with $g_0,g_1,d_1$ and 73 exchanged; 29 with $g_0,d_1,e_0$ and 29 exchanged; 14 with $g_0,g_1,e_0$ and 14 exchanged.

## The types with the 1-types $g_0,g_1,d_1$

There are seven 2-types: of colour 0, $A=(0,\{g_0,g_1,d_1\})$, $A'=(0,\{g_0,d_1\})$, $A^\circ=(0,\{g_0,g_1\})$; of colour 1, $B^d=(1,\{g_0,g_1,d_1\})$, $B'=(1,\{g_0,d_1\})$, $B=(1,\{g_0,g_1\})$ and $C=(1,\{g_0\})$ (the points of type $d_1$). On the frames above, 115 3-types of this kind occur (in the table: the colour of the point and the 2-types of its successors). 42 occur on a frame with at most six points that is not absent, and one more on a present frame with seven points (a scan of all 9,095 seven-point classes that are not absent; 21 further types occur there only on open or almost absent classes, which decides nothing). Five are settled by theorems: $t$, $T_3$ are realised almost surely, $T_2$ is critical, $\tau^*$ is never realised. ($T_4$ has the 1-type $e_0$ and is not in this table.)

**The count behind the predictions.** In a random frame let $D$ be the set of the points of type $d_1$, $s=|D|$, $u=n2^{-s}=\theta s$. The number of sets without arrows inside them is about $(e\theta)^s$. A type without $A^\circ$ forces every successor of colour 0 of the point $r$ to see $D$, which costs $e^{-u/2}$ and needs $s\approx\log_2n$; a type with $A^\circ$ can be realised with a set $D$ of bounded size, as on anchor frames. Each special point contributes a factor $n=\theta s2^s$ for its choice and $2^{-s}$ for each side on which it must have no arrows to or from $D$: the point $r$ if it has the colour 1 ($D$ does not see it), and again if $C$ is not among its successors (it does not see $D$); a successor of type $B$ that is not $r$ itself (twice). Let $\Delta$ be the net number of factors $2^s$. If $A'$ is absent, the points of type $g_1$ must be seen by all successors of colour 0, so there must be at least $\log_2n$ of them among the $u$ points that $D$ does not see, and this number is halved once if $B^d$ is absent (they avoid the successors of $r$) and once if $B'$ is present (they avoid the successors of that point): $\theta\ge2^h$. The exponent is $1+\ln\theta-\theta/2+\Delta\ln2$: positive on a range of $\theta$ for $\Delta\ge0$ ("almost surely"); for $\Delta=-1$ it is $g(\theta)\le0$ with $g(2)=0$, so "critical" if $\theta=2$ is allowed ($h\le1$) and "never" if not; "never" for $\Delta\le-2$. This reproduces the four theorems ($t$: $\Delta=0$; $T_3$: $0$; $T_2$: $-1$, $h=1$; $\tau^*$: $-1$, $h=2$) and is consistent with the scan (no type predicted critical or never occurs on a present or oscillating class). It is a heuristic: it ignores constraints of the kind that made $\tau^*$ need its own structure lemma, and nothing in the column "prediction" is proved except where the column "status" names a theorem.

*Added:* the count led to a type outside this table for which the deficit is two and the proof is short: $\tau^\dagger=(1,\{A^e,B,C'\})$ with the fourth 1-type $e_0$ ([Theorem 217](statements/217-a-robust-witness.md)). In the table the deficit is at most one, because a point of colour 1 that does not see $D$ can be its own successor of type $B$; a successor of type $e_0$ forbids that.

If the predictions are right, 3 further types are never realised (their formulae would be further axioms of $ML^{as}$ of depth 3 with one variable, each outside $L$ by the argument of Theorem 216 if it fails on simple frames of every size), and 23 further types are critical like $T_2$ (their formulae would have no limiting probability).

| Colour | 2-types of the successors | Status | Prediction of the count | In 12 random frames with 18 points |
|---|---|---|---|---|
| 0 | A A' A° B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° B' | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° B' C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° Bd | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° Bd B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° Bd B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° Bd C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' A° C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' B' C | on a frame with at most 6 points that is not absent | almost surely | 9 |
| 0 | A A' Bd C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A' C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° B' B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° B' B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° B' C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° Bd | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° Bd B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° Bd B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° Bd B' | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° Bd B' C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° Bd C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A A° C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 0 | A B C | realised a.s.: Theorems 211, 212 | almost surely | 11 |
| 0 | A Bd C | on a frame with at most 6 points that is not absent | almost surely | 11 |
| 0 | A C | on a frame with at most 6 points that is not absent | almost surely | 5 |
| 1 | A | on a present frame with 7 points | almost surely | 5 |
| 1 | A A' A° | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A' A° B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A' A° Bd B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A' A° Bd B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A' A° Bd C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A' A° C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° B' B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° Bd | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° Bd B | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° Bd B C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° Bd B' C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° Bd C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A A° C | on a frame with at most 6 points that is not absent | almost surely | 12 |
| 1 | A B | critical: Theorems 209, 213, 214 | critical | 11 |
| 1 | A B' | never: Theorem 215 | never | 0 |
| 0 | A A' A° B' B | not examined | almost surely | 12 |
| 0 | A A' A° B' B C | not examined | almost surely | 12 |
| 0 | A A' A° Bd B' | not examined | almost surely | 11 |
| 0 | A A' A° Bd B' C | not examined | almost surely | 12 |
| 0 | A A' B C | not examined | almost surely | 11 |
| 0 | A A' B' | not examined | almost surely | 4 |
| 0 | A A' B' B C | not examined | almost surely | 8 |
| 0 | A A' Bd | not examined | almost surely | 8 |
| 0 | A A' Bd B C | not examined | almost surely | 11 |
| 0 | A A' Bd B' | not examined | almost surely | 3 |
| 0 | A A' Bd B' B C | not examined | almost surely | 7 |
| 0 | A A° B' | not examined | almost surely | 12 |
| 0 | A A° Bd B' B | not examined | almost surely | 12 |
| 0 | A A° Bd B' B C | not examined | almost surely | 12 |
| 0 | A B' | not examined | almost surely | 3 |
| 0 | A B' B C | not examined | almost surely | 8 |
| 0 | A B' C | not examined | almost surely | 7 |
| 0 | A Bd | not examined | almost surely | 6 |
| 0 | A Bd B C | not examined | almost surely | 11 |
| 0 | A Bd B' | not examined | almost surely | 2 |
| 0 | A Bd B' B C | not examined | almost surely | 7 |
| 0 | A Bd B' C | not examined | almost surely | 7 |
| 1 | A A' | not examined | almost surely | 8 |
| 1 | A A' A° B C | not examined | almost surely | 12 |
| 1 | A A' A° B' | not examined | almost surely | 11 |
| 1 | A A' A° B' B | not examined | almost surely | 12 |
| 1 | A A' A° B' C | not examined | almost surely | 8 |
| 1 | A A' A° Bd | not examined | almost surely | 12 |
| 1 | A A' A° Bd B' C | not examined | almost surely | 10 |
| 1 | A A' B' C | not examined | almost surely | 3 |
| 1 | A A' Bd B' C | not examined | almost surely | 5 |
| 1 | A A' Bd C | not examined | almost surely | 9 |
| 1 | A A' C | not examined | almost surely | 6 |
| 1 | A A° B' | not examined | almost surely | 10 |
| 1 | A A° B' B C | not examined | almost surely | 12 |
| 1 | A A° B' C | not examined | almost surely | 12 |
| 1 | A A° Bd B' | not examined | almost surely | 9 |
| 1 | A A° Bd B' B | not examined | almost surely | 12 |
| 1 | A A° Bd B' B C | not examined | almost surely | 12 |
| 1 | A B' C | not examined | almost surely | 5 |
| 1 | A Bd B' C | not examined | almost surely | 7 |
| 1 | A Bd C | not examined | almost surely | 9 |
| 1 | A C | not examined | almost surely | 5 |
| 0 | A A' B | not examined | critical | 12 |
| 0 | A A' B' B | not examined | critical | 5 |
| 0 | A A' Bd B | not examined | critical | 12 |
| 0 | A B | not examined | critical | 12 |
| 0 | A Bd B | not examined | critical | 12 |
| 0 | A Bd B' B | not examined | critical | 7 |
| 1 | A A' B | not examined | critical | 11 |
| 1 | A A' B C | not examined | critical | 7 |
| 1 | A A' B' | not examined | critical | 0 |
| 1 | A A' B' B | not examined | critical | 3 |
| 1 | A A' B' B C | not examined | critical | 0 |
| 1 | A A' Bd | not examined | critical | 1 |
| 1 | A A' Bd B | not examined | critical | 10 |
| 1 | A A' Bd B C | not examined | critical | 8 |
| 1 | A A' Bd B' B | not examined | critical | 3 |
| 1 | A A' Bd B' B C | not examined | critical | 1 |
| 1 | A B C | not examined | critical | 9 |
| 1 | A Bd | not examined | critical | 1 |
| 1 | A Bd B | not examined | critical | 11 |
| 1 | A Bd B C | not examined | critical | 11 |
| 1 | A Bd B' | not examined | critical | 1 |
| 1 | A Bd B' B | not examined | critical | 5 |
| 1 | A Bd B' B C | not examined | critical | 2 |
| 0 | A B' B | not examined | never | 8 |
| 1 | A B' B | not examined | never | 7 |
| 1 | A B' B C | not examined | never | 0 |

## Two examples worked out (December 2026)

*After the search for frames failed, two small open types were analysed by hand. Neither is at a critical size, which contradicts the conclusion drawn from the third attempt above.*

- **$r$ of colour 1, $T=\{(0,\{g_0,g_1,e_0\}),(0,\{g_0,g_1,d_1,e_0\})\}$.** $r$ sees no point of colour 1, so it is of type $d_1$, and $D=\{r\}$ suffices. Every successor of $r$ must see the points of type $g_1$ and $e_0$, so both sets dominate the successors of $r$; with $(1+\varepsilon)\log_2n$ points each and no arrows from $E$ to $G_1\cup\{r\}$ there are about $2^{(1-\varepsilon^2)\log_2^2n}$ choices. The frame read off from this has seven points (central point, $r$, a point for $G_1$, a point for $E$, three classes sorted by the arrows to and from $r$), and the classifier calls it present (status ANCHORED). So the type was never open; the list of types known to be realised had used only frames with at most six points. A scan of all seven-point classes that are not absent (scratch program, about 19 minutes) adds 49 normal forms to that list (558 in all).
- **$r$ of colour 1, $T=\{(0,\{g_0,g_1,d_1,e_0\})\}$.** Every successor of $r$ sees all three sets of rare points; each must have more than $\frac78\log_2n$ points, and the absent arrows forced by the colours give a first moment of order $2^{-\frac7{16}\log_2^2n}$: never realised ([Theorem 221](statements/221-three-large-blocks.md), which proves the same for 1,984 open or critical normal forms: 992 in its first form, and as many again since 10 December 2026, when its hypothesis (ii) was relaxed to allow $(1,\{g_0,d_1,e_0\})$).

So the open types are a mixture: some are realised by small present frames not yet found (frames with more than seven points are not scanned), some are never realised by arguments at the scale $(\log n)^2$, and some may be critical. The plan is again: (1) first moments, now at both scales (Theorems 220 and 221); (2) frames, by targeted constructions read off from hand analyses rather than by random search.

**Several small blocks seem to give nothing more (10 December 2026; a model computation, not a proof).** The extension of Theorem 221 to successors that miss a union of small blocks was scoped (scratch program, not kept): a union of blocks with at most $(1-\varepsilon)\log_2n$ points forces the 2-type of the blocks seen into $T$, with colour 0 when $G_1$ is among the missed blocks, $D\cup E$ is the set of the points that miss $G_1\cup D$, and the first moment runs over all sub-blocks of $G_1,D,E$. It bounds exactly the 1,984 normal forms of Theorem 221 (relaxed form) and no other. Each of the other 59,878 of the 61,862 normal forms that Theorem 220 leaves open or critical has, in this model, a configuration with $D$ of $o(\log n)$ points and $E$ polynomially large, which is invisible at the scale $(\log n)^2$. The roughly 1,980 extra kills of the corrected step-164 program are exactly these (992 + 992, and one degenerate type). Further progress by first moments must therefore come at the scale $\log n$, that is, from sharpening Theorem 220 in the regime of a small $D$.


**The smallest open type is realised (10 December 2026; [Theorem 222](statements/222-the-smallest-open-type-is-realised.md)).** The hand analysis of the smallest type that Theorems 220 and 221 leave open, $t_0=(0,\{(0,\{g_0,d_1,e_0\})\})$, went the other way from the two examples above: it is realised. The successors of $r$ must avoid every point of type $g_1$, so there is none, the points of colour 1 are an independent set $S=D$, $r$ misses $S$, and every successor of $r$ sees $S$. This is the configuration of Theorem 207 with the distinguished point outside $S$, and the same second moment shows that random frames almost surely realise $t_0$. The frame read off from it has 16 non-central points: $r$, $S$ split by the arrows to $r$ into $j_1$ and $j_0$, and the other points sorted by their arrows to and from $r$ and into $j_1$, $j_0$. It has a partition with probability tending to 1 along the sizes $\lceil5k2^k\rceil$, so it is not absent. Only along a set of sizes: the two clusters of points that miss $S$ have about $u/4$ points each and must exceed $\log n$, which leaves the window $4<\theta<5.36$. The eight open seven-point classes that realise $t_0$ are not images of this frame; in each, the single point of colour 1 is uniform towards $r$ (an arrow to it in seven, none in one), which costs $2^{-k}$ and puts them at the critical boundary.

The lesson for the types that Theorem 220 leaves open: there "open" means that the first moment over $D$ and the special points grows for some $\theta$, and for $t_0$ that was enough for a second moment and a frame. The candidates for a general theorem of this kind are the types whose 2-types are fixed by $D$ and the special points alone (no set of type $g_1$ that some successors of $r$ must see), and the condition to check is the window of $\theta$ in which every small cluster has more than $\log n$ points.

**Towards a general realisation theorem: where the open types live (10 December 2026; scoping, no new statement; scratch programs, not kept).** Three computations, all heuristic.

1. *The direct generalisation of Theorem 222 is narrow.* A "realisation scheme" has a bounded number of special points with cut-offs, an independent set $S$ of about $\log n$ points split by the arrows to the specials, large classes sorted by their arrows to and from the specials, and small classes of about $u4^{-m}$ points: points that miss $S$ (some of them forbidden, at the cost $e^{-\lambda u}$), and points that receive nothing from $S$, coloured 1. Bulk classes may also be sorted by whether they miss whole groups of small classes, when a group has fewer than $\log n$ points. The schemes with at most two specials that satisfy the first- and second-moment conditions ($1+\ln\theta+\Delta\ln2-\lambda\theta>0$ and $1+\ln\theta-\lambda\theta>0$) realise only 254 of the 59,368 types that Theorems 220 and 221 leave open, and are not refuted by a known frame. The reason is that a successor of $r$ that misses $S$ belongs to a population of only about $\log n$ points, and these points see every other small class, so the successors produce only a few 2-types.
2. *The open types need e0 points at the scale $\log n$.* In 59,269 of the 59,368, $T$ contains the full 2-type $(0,\{g_0,g_1,d_1,e_0\})$, and only 163 have $e_0$ in every 2-type. So some successors of $r$ see a point of type $e_0$ and others see none. The set $E$ of the points of type $e_0$ must then have about $\log n$ points, which puts the set $W=D\cup G_1$ of the points of colour 1 at about $\log n-\log\log n$ points. Theorems 207 and 222 lie at one end of this scale ($|D|\approx\log n$). The other end is $|G_1|\approx\log n$ with $D$ of $O(\log\log n)$ points, and there are mixtures in between.
3. *An exponent model at that scale.* Write $|D|=\delta\log n$, $|G_1|=(1-\delta)\log n$ and $|E|=\theta\log n$. A successor that misses the 1-types of a set $M\subseteq\{g_1,d_1,e_0\}$, of total size $s$ (with $d_1\mapsto\delta$, $g_1\mapsto1-\delta$, $e_0\mapsto\theta$), occurs in about $n^{1-s}$ copies. So every colour-0 2-type with $s<1$ is forced into $T$. For $0<\delta<1$ the number of choices of $D$ is of order $n^{\delta\log(\theta\log n)}$, more than any power of $n$, so special points that cost a power of $n$ look affordable. Over all $(\delta,\theta)$ there are nine forced sets. For 46,791 of the 59,368 open types some forced set is contained in $T$; for the other 12,577 none is. These numbers are an upper estimate for a realisation theorem at this scale, not a result. The 12,577 are candidates for a sharper first moment or for criticality.

What a general realisation theorem would need: a second moment for $(D,G_1)$ at the scale $\log n-\log\log n$ with a superpolynomial count, special points with polynomial costs, and frames read off with clusters of fewer than $\log n$ points (bulk sorted by the groups it misses), not absent along a set of sizes. Theorem 222 is the case $\delta=1$, $|G_1|=0$, with one special point.

**The pool reduction, and the literature (10 December 2026; scoping, no new statement).** Notes on the literature are in [research/](../research/README.md). The domination number of $G(n,p)$ ([research/domination-number.md](../research/domination-number.md)) concerns sets of about $\log n-2\log\log n$ points that no point misses, a neighbouring scale; at $p=\frac12$ the plain second moment over the overlap suffices there (Wieland–Godbole), as in Theorems 207 and 222. The refinements of Glebov–Liebenau–Szabó and Bohman–Warnke–Zhu are needed only for small $p$. Two ideas may be useful later: a coupling argument for non-concentration (Bohman–Warnke–Zhu, Lemma 6), and Spencer's counting extensions for special points ([research/counting-extensions.md](../research/counting-extensions.md)).

*The pool reduction.* In the mixed range the condition on the set $D$ of the points of type $d_1$ is that $D$ has no arrow into $W=D\cup G_1$. Fix any set $G_1$ of $\gamma\log n$ points, which costs nothing. Its points see $W$ with high probability, so they are $g_1$. The pool $P$ of the points without an arrow into $G_1$ has about $n^{1-\gamma}$ points, and the arrows among its points are independent of how $P$ is defined. So $D$ is the independent set of Theorems 207 and 222 inside $G(|P|,\frac12)$, and their second moment applies conditionally on $P$. What is new is a cluster $G_1$ with fewer than $\log n$ points (bulk sorted by whether it sees $G_1$), and special points that miss $G_1$ at the cost $n^{-\gamma}$.

*A search over pool schemes* (scratch program, not kept): a fixed $G_1$ split by its arrows to the specials, $S$ inside the pool, bulk patterns (in the pool or not, missing $S$ or not, missing all e0 classes or not) kept when the exponent of their population is positive, small classes of points of the pool that miss $S$, at most two specials, and the moment conditions. It realises 496 of the open types, 625 together with the schemes of the previous section. The heuristic upper estimate of 46,791 assumes that witnesses can supply every 2-type beyond the forced ones. A typical open type has 8 to 10 2-types, of which the bulk supplies about four. So most open types need four to six special points, and enumerating schemes cannot go that far (a frame has $4^m$ classes for each pattern). The next step is a search that starts from the type: compute the forced 2-types for each $(\gamma,\theta)$, give each remaining 2-type a witness with its cut-offs, check the budget of exponents, and verify the type on the frame built from that assignment.

**A search that starts from each open type (10 December 2026; a model computation, not a proof; scratch programs, not kept).** For each of the 59,368 types that Theorems 220 and 221 leave open or critical, the search does the following:
- It tries regimes for $G_1$: none; of bounded size $h\in\{1,2,3,4,6\}$; a pool fraction $\gamma\in\{0.05,\dots,0.95\}$; and $S$ tiny.
- It tries 45 values of $\theta$ from 0.3 to about 9.
- It computes the 2-types forced by the bulk patterns whose population exponent is positive, and rejects the regime if one of them is outside $T$.
- It gives each remaining 2-type of $T$ a special point (a witness) with its cut-offs, and iterates this, since the witnesses change the 1-type of $r$ and of each other.
- It checks a budget in the form of Spencer's safe extensions: the exponent of the count of $S$, $s_S(1+\ln\theta-\lambda\theta)/\ln2$, plus the sum of the negative net exponents of the special points, must be positive. Missing $S$ costs $s_S$, missing $G_1$ costs $s_G$, missing the e0 points costs $e_S$, and the cut-off $\lambda$ comes from the forbidden small classes.

*Result.* 8,264 types pass, all of them open and none critical. Together with the earlier scheme searches the count is 8,344 of the 57,024 open types. By regime: $G_1$ a single point in 6,449, two points in 60, a pool fraction in 1,715, $S$ tiny in 24, no $G_1$ in 16. The number of witnesses is 4 at the median, with a range of 0 to 12. A single point of type $g_1$ is enough for most: it splits the bulk into the points that see it and those that do not, at no cost.

*Check.* From each solution a frame of clusters was built (the specials, $G_1$, the parts of $S$ split by their arrows to the specials, and the bulk and small classes sorted by their arrows to and from the specials), and the 3-type at $r$ was computed exactly. For a random sample of 60 solutions with at most four witnesses, the type at $r$ is exactly $T$ in all 60. Together with the earlier samples, that makes 88 out of 88.

*Status.* This is not a theorem. Three steps are heuristic:
- the second moment for $S$ in the pool with several special points (a theorem would extend Theorem 222, perhaps through counting extensions);
- the claim that each witness exists for some typical $S$ (Spencer's theorem is stated for bounded roots);
- the presence or non-absence of the frames along a set of sizes.

In a random sample, most of the types that fail have some forced 2-type outside $T$ in every regime tried. Those types would need $\theta$ or $\delta$ outside the grid, a sharper first moment (they are the candidates for being never realised), or critical sizes. The natural next statement is "Theorem 222 inside a pool with $m$ special points", with $G_1$ a single point first, since that regime alone accounts for 78% of the solutions.

**A realisation criterion (10 December 2026; [Theorem 223](statements/223-a-realisation-criterion.md)).** The heuristic search above did not give a second-moment condition. Its budget charged each witness that must miss $e_0$ the cost $2^{-|E|}$, but given $S$ all these witnesses miss the same set $E$, so two configurations that share $S$ are correlated through $|E|$. Theorem 223 sets up the configuration so that the second moment goes through. $S$, a set $G$ of $h$ points of colour 1, $r$ and the witnesses are counted together. Each special point has 0, 1 or 2 blocks of $k$ cut-offs to $S$. The outside points that $r$ must not see, and the e0 points that a witness sees, are forbidden. Their mass $\lambda$ is paid once by the count of $S$ ($e^{-u\lambda}$), and $E$ has whatever size results ($\theta m_ek$).

The second moment then splits as in Theorems 207 and 222:
- small overlaps contribute $1+o(1)$, even with coincident special points;
- in large overlaps, a shared set $Q$ of special points costs $n^{c_Q-|Q|}$ against $Me^{-u\lambda}$.

The condition is $(1+\ln\theta-\theta\lambda)/\ln2>N_2$, where $N_2$ is the number of special points with two blocks, together with an exact rule for the set of 2-types produced. A search over schemes finds 12,227 normal forms that satisfy it, 12,100 of them among the 59,368 that Theorems 220 and 221 leave open or critical and that no known frame realises. All are open for Theorem 220, and none conflicts with Theorems 220 and 221.

So for these types the formula $\neg\hat\tau$ is outside $ML^{as}$, and for 8,833 of them it is in none of the logics $ML^d$, $ML^{as}_A$. They were at first not settled for the finite frame property, because the frames read off as in Theorem 222(b) need classes of more than $\log n$ points; see the next paragraph. Most of the schemes found take $G$ of 30 points, which makes almost every outside point see $G$; the asymptotics then set in only for $k\gg2^{30}$. Of the 8,264 types of the heuristic type-driven search, 365 are not covered by the theorem. Conversely, the theorem covers about 4,200 types that the heuristic missed, mostly through a larger $G$.

**Frames for the criterion (10 December 2026; [Theorem 224](statements/224-frames-for-the-realisation-criterion.md)).** The obstacle of classes below $\log n$ goes away when the bulk is sorted by which of the classes $N_\pi$ of points without an arrow into $S$ it misses. Then no bulk point needs a random arrow into a small class; only the $O(k)$ points of $S$, $G$, the special points and the classes themselves do, and classes of $\Theta(k)$ points are enough for them. The price is a bulk cluster for every set $M$ of classes with $\theta\omega'(M)$ below $1$ minus the share of $S$ missed; such a cluster has about $n^{1-\delta}$ points. The frame $\mathcal F_{\Sigma,\theta}$ so obtained has a partition with probability tending to 1 along $\lceil\theta k2^k\rceil$ for generic $\theta$, and $r$ has the type $\tau$ in it. So the 12,227 normal forms are realised by frames that are not absent and are not counterexamples to the finite frame property; 47,268 open or critical types remain that no frame known not to be absent realises; the exact table of all 65,761 normal forms (5,825 never realised, 12,661 realised by frames that are not absent, 47,275 unclassified) is in [logic.md](logic.md), section 7. For $t_0$ the frame has 11 points for $4<\theta<5.36$ (an image of $\mathcal F_0$) and 15 for $2<\theta<4$. Most frames are very large (for $h=30$ a double exponential in the number of special points), and the asymptotics set in as late as in Theorem 223.
