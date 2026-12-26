# Proposition 177: Frame 29951 has no one-point extension that is an axiom frame

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. From the question whether every axiom frame has an axiom one-point extension ([axiom-patterns.md](../axiom-patterns.md)). Computer-assisted: it rests on the classifier and on the statements named below. [Index and notation](README.md).*

A **one-point extension** of a frame $\mathcal F$ with non-central points $y_1,\dots,y_k$ is a frame with one more non-central point $w$, whose restriction to the points of $\mathcal F$ is $\mathcal F$. The arrows between $w$ and the $y_i$, and the loop of $w$, are arbitrary, so there are $2^{2k+1}$ labelled extensions; $x$ and $w$ have arrows to each other.

**Frame 29951** has four non-central points and the absent arrows $y_3\not\to y_1$, $y_3\not\to y_2$, $y_3\not\to y_4$ and $y_4\not\to y_4$. At $p=\tfrac12$ it is absent ([Theorem 76](076-class-feeding-two-clusters.md): the probability of a partition is at most $300/L$; no faster decay is proved). It is an axiom frame ([axioms.md](../axioms.md)) because its proper images are not absent: the complete two-point frame and the three-point frames 5 and 11 by [Lemma 10](010-anchor-construction.md), frame 215 by [Theorem 45](045-frame-215-present.md) ($p=\tfrac12$), and frame 319 by [Theorem 36](036-frame-319-present.md).

**Proposition 177.** Let $p=\tfrac12$. No one-point extension of frame 29951 is an axiom frame. Of its 512 labelled extensions, in 317 classes:

- 3 classes are present, so they are not absent:
  - 16056303, by [Theorem 58](058-anchored-out-seed.md);
  - 16056311, by [Corollary 105](105-tree-frames.md);
  - 16056315, by [Theorem 143](143-thin-anchor-on-frame-215.md).
- 314 classes have a proper p-morphic image that is absent, so they are not minimal. Their smallest absent images are (where several exist at the smallest size, the program's first-found one; the counts by size do not depend on this choice, the split by theorem does, for 23 classes):

  | smallest absent image | classes | its absence |
  |---|---|---|
  | $K_2$ (one non-central point) | 32 | [Theorem 3](003-frames-with-kernel.md) |
  | $K_5$, $K_9$ (two non-central points) | 18, 18 | [Theorems 5](005-k5-absent.md), [7](007-k9-absent.md) |
  | 18 frames with three non-central points | 192 | Theorems [17](017-sparse-frames.md), [25](025-merged-hosts.md) (93, 107) and [27](027-critical-cycles.md) (311, 371) |
  | 20 frames with four non-central points | 54 | Theorems 17 and 27, and in 4 classes 29951 itself (Theorem 76; in 4 classes it is the only smallest absent image) |

  By theorem: 32 rest on Theorem 3, 18 on Theorem 5, 18 on Theorem 7, 189 on Theorem 17, 9 on Theorem 25, 44 on Theorem 27 and 4 on Theorem 76.

So the answer to "does every axiom frame have a one-point extension that is an axiom frame?" is **no** at $p=\tfrac12$.

*Proof.* By computation: `OnePointExtensions 5 29951` (in `java/`) goes through all 512 labelled extensions. For each class it looks for an absent proper image by enumerating the divisions into blocks (Proposition 167) and looking up the classification of the frames with at most five points. (Every class is settled by a named absence of an image or a named presence, so the completeness of that classification is not needed.) If there is none, it reports the status of the extension. An extension with an absent image is absent (Lemma 9) and not minimal. A present extension is not absent. Every absence and presence used is one of the statements listed, all for every $p$ except Theorems 76, 105 and 143 ($p=\tfrac12$). **Q.E.D.**

## Remarks

- **Why 29951.** It is one of the frames at the edge of absence: the probability of a partition is bounded only by $300/L$. The extensions split into those that tip it into presence (three classes) and those that create a smaller absent image (all the others; in four classes the smallest absent image is 29951 itself).
- **The survey** (`OnePointExtensions m`, classifier, $p=\tfrac12$). Every axiom frame with at most three non-central points has an axiom one-point extension. With four, all 408 except 29951 have one. With five, 31,401 of 31,403 have one, certified (classified absent, no absent proper image); 20,569 of them have one in which no old point sees $w$ (Theorem 176). The two exceptions were not settled by the classifier:
  - 16241663 (Theorem 106, absent arrows 31 32 34 45 55): 2,043 extensions with an absent image, 2 present, 3 open;
  - 18841591 (Theorem 145, absent arrows 14 41 52 53 54): 2,043 extensions with an absent image, 3 present, 2 open.

  The 5 extensions without an absent image are those in which every old point sees $w$, $w$ has a loop and misses exactly one old point; for 16241663 those missing $y_1$, $y_2$ or $y_4$ are open, for 18841591 those missing $y_2$ or $y_3$ (the indices of each frame's own code). Like 29951, both classes are absent only through a "tie", that is, barely. *Settled since* (December 2026): the open extensions are all present, by [Theorem 178](178-two-leaves-with-a-hosted-leaf.md) (a host for a leaf, in both frames) and [Theorem 179](179-chain-with-a-hosted-middle-point.md) (a host for the middle point $c$ of 16241663). So **16241663 and 18841591 have no axiom one-point extension either**, at $p=\tfrac12$, and every axiom frame with at most five non-central points other than 29951, 16241663 and 18841591 has one. All three have simple two-point extensions, so they lie inside axiom frames with two more points, for every $p$ ([Proposition 183](183-two-point-extensions-of-the-exceptions.md)); and every frame lies inside simple frames of every size from $k+O(\log k)$ on ([Theorem 182](182-every-frame-inside-a-simple-frame.md)).
- **For other $p$** the proposition is not claimed. Theorem 76 (absence of 29951), Theorem 45 (presence of its image 215) and two of the three presence results are proved only at $p=\tfrac12$.
- *Checks.* A separate scratch program, written for the survey, found the same 317 classes and the same three present ones.
- Checked by a second AI session, not reviewed by a person. Correct; with its own enumeration (not reusing `OnePointExtensions`) the referee reproduced the 317 classes, the three present ones and the rules that settle them, the counts by size of the smallest image and the survey numbers (including 20,569 at five points). Its corrections (the first-found choice behind the split by theorem, the statements behind the minimality of 29951, the bound $300/L$, the description of the open extensions) are made.
- *Added 12 December 2026, from chapter 10 of the monograph:* the presence of class 16056311 can also be certified by Theorem 185 (determined schemes with leaf groups, $p=\frac12$): `thesis/scripts/thm184_check.py --groups` gives smallest exponent about 1.25 and overlap constant 115/131. The monograph cites 185 here, since Corollary 105 is not in Part 1; the run was repeated by its referee.
- *Lean: verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S177*.lean`; theorems `S177`, `S177_codes`, `S177_absent_image`, `S177_present`, `S177_29951_axiom`): at $p=\frac12$ no one-point extension of 29951 is an axiom frame, and 29951 is one, by `decide +kernel` certificates for all 512 labelled extensions (an absent image from a cover of 37 frames with at most four non-central points, not necessarily the smallest, or a relabelling of one of the three present codes; 16056311 by Theorem 185). The count of 317 classes and the counts by image size are not formalised; an independent scratch enumeration reproduced them. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
