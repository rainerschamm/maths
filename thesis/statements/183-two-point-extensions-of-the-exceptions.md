# Proposition 183: The three frames without an axiom one-point extension have simple two-point extensions

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p for part (a); p = 1/2 for the counts in part (b). From the question whether the axiom frames without an axiom one-point extension ([Proposition 177](177-frame-29951-has-no-axiom-extension.md), Theorems [178](178-two-leaves-with-a-hosted-leaf.md) and [179](179-chain-with-a-hosted-middle-point.md)) lie inside slightly larger axiom frames. Part (a) is checked by brute force, part (b) rests on the classifier. [Index and notation](README.md).*

A **two-point extension** of a frame $\mathcal F$ with non-central points $y_1,\dots,y_k$ is a frame with two more non-central points $w_1,w_2$ whose restriction to $x$ and $y_1,\dots,y_k$ is $\mathcal F$; the arrows between $w_1,w_2$ and the $y_i$, between $w_1$ and $w_2$, and the loops of $w_1,w_2$ are arbitrary ($2^{4k+4}$ labelled extensions). Simple frames are as in [Theorem 175](175-one-point-extensions.md): no sink and no proper congruence; they are axiom frames for every $p$.

**Proposition 183.** (a) Each of the frames 29951 ($k=4$), 16241663 and 18841591 ($k=5$) has a two-point extension that is simple, hence an axiom frame for every $0<p<1$. Examples, by their absent arrows among the non-central points $1,\dots,k+2$:

| frame | absent arrows of the old frame | a simple two-point extension (absent arrows) | old frame on the points |
|---|---|---|---|
| 29951 | 31 32 34 44 | 11 12 13 14 15 16 23 24 26 33 35 41 45 52 61 | 4, 6, 2, 3 |
| 16241663 | 31 32 34 45 55 | 11 12 13 14 15 16 17 22 25 34 36 37 41 45 53 62 71 | 4, 7, 3, 6, 2 |
| 18841591 | 14 41 52 53 54 | 11 12 13 14 15 16 17 25 26 32 34 37 41 45 53 62 71 | 6, 4, 7, 2, 3 |

(The last column lists the points of the extension that play $y_1,\dots,y_k$.)

(b) At $p=\tfrac12$ the two-point extensions are distributed as follows (labelled extensions with $w_1\le w_2$ in a fixed order of the one-point extensions, so that each unordered pair is counted once or, if $w_1$ and $w_2$ have the same arrows to the old points, up to twice: $512\cdot513/2\cdot4=525{,}312$ for 29951 and $2048\cdot2049/2\cdot4=8{,}392{,}704$ for the other two; classes are isomorphism classes of the extended frames):

| | 29951 | 16241663 | 18841591 |
|---|---|---|---|
| labelled extensions with an absent proper image | 516,685 | 8,226,464 | 8,067,594 |
| certified axiom frames (absent, every proper image classified present or oscillating), labelled | 8,514 | 165,561 | 324,240 |
| the same, classes | 4,259 | 82,771 | 162,050 |
| of these, simple classes | 82 | 368 | 1,232 |
| absent, no image classified absent, but some image open or almost absent (labelled) | 0 | 449 | 643 |
| present, oscillating, open or almost absent, without an absent image (labelled) | 113 | 230 | 227 |

For the first labelled extension found in each class of certified axiom frames, in every class for 16241663 and 18841591 and in 4,248 of the 4,259 classes for 29951, each of the two one-point restrictions ($\mathcal F$ with $w_1$, and $\mathcal F$ with $w_2$) has an absent proper image; in this sense the second new point destroys the absent images of the first (an interpretation; the property depends on the labelling, since an isomorphism of the extended frame need not preserve the old points). In the other 11 classes for 29951 one restriction is present (anchored in 3, by a second moment in 8) and the other has an absent image. No two-point extension in which no old point has an arrow to $w_1$ or $w_2$ is an axiom frame: all of them (2,112 labelled for 29951 and 8,320 for each of 16241663 and 18841591) have an absent proper image.

*Proof.* (a) For each example, `scripts/thm182_check.py` finds the old frame as an induced subframe (on the points listed) and checks by brute force over all divisions of the $k+3$ points into blocks that there is no sink and no proper congruence. A simple frame is an axiom frame for every $p$ (Theorem 175(a)).

(b) By computation: `TwoPointExtensions m code` (in `java/`) goes through the labelled extensions. For each it looks for an absent proper image by enumerating the divisions into blocks (Proposition 167); images with at most six points are looked up in the complete classification, larger ones are classified by the rule chain (`CentralFrames.status`). An extension without an absent image is classified itself; it is counted as a certified axiom frame only if it is classified absent and every proper image is classified present or oscillating (so that the image is known not to be absent). For 29951 all images have at most six points, so nothing is unsettled. **Q.E.D.**

## Remarks

- **Answer to the question.** One-point extensions fail for these three frames at $p=\tfrac12$, but two points suffice, and for every $p$. [Theorem 182](182-every-frame-inside-a-simple-frame.md) shows in general that every frame lies inside simple frames of every size from $k+O(\log k)$ on; Proposition 183 shows that for the three exceptions the least size of a larger axiom frame containing them as an induced subframe is $k+2$ at $p=\tfrac12$, where $k+1$ fails (Proposition 177 and Theorems 178, 179; at other $p$, $k+1$ is not settled).
- **The mechanism differs from Theorem 176.** There the new point is seen by no old point. Here every two-point extension of that kind has an absent image, so in every axiom two-point extension some old point has an arrow to $w_1$ or $w_2$; in every simple one, each of $w_1$ and $w_2$ receives an arrow from some old point (checked by the referee).
- **The counts in (b)** are for $p=\tfrac12$ and rest on the classifier (and, for images with seven points, on the rule chain); part (a) does not.
- Checked by a second AI session, not reviewed by a person. Correct: the referee's own code confirmed part (a) (the integer codes of the three old frames, simplicity, and the embeddings, each with two that differ by a symmetry of the old frame), the sums of the table, the 82, 368 and 1,232 simple classes (each with two labelled representatives) by its own enumeration of all two-point extensions, and, as necessary conditions, that every extension whose new points no old point sees has a proper congruence and that both one-point restrictions of every simple extension have one. The certified counts rest on the classifier and were not rerun. Its wording and scope fixes are made.
- *Lean: verified for (a) (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S183.lean`, theorems `S183a_29951`, `S183a_16241663`, `S183a_18841591`, `S183a_axiom`): the three two-point extensions are simple and contain the exceptions, by a decision procedure for simplicity proved correct and `decide +kernel`. Not verified: (b), the counts, which rest on the classifier. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
