# Proposition 188: Twins need logarithmically many extra points

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: not about p. Shows that the number of extra points in [Theorem 182](182-every-frame-inside-a-simple-frame.md) is of the right order. [Index and notation](README.md).*

Frames have a central point $x$ and non-central points; congruences are as in [Proposition 167](167-congruences-and-images.md), and a frame is *simple* if it has no sink and no proper congruence ([Theorem 175](175-one-point-extensions.md)). An *extension of $\mathcal F$ by $r$ points* is a frame with $r$ further non-central points $W$ whose restriction to the points of $\mathcal F$ is $\mathcal F$.

**Out-twins.** Two distinct non-central points $y,y'$ of a frame are an *out-twin pair* if

- they have the same arrows *to* every other point, and
- [$y$ has a loop or $y\to y'$] $\iff$ [$y'$ has a loop or $y'\to y$].

(The arrows from other points to $y$ and $y'$ may differ.) An *out-twin set* is a set of non-central points that are pairwise out-twin pairs. Examples: the points of a complete frame; a set of points without loops and without arrows among them that have the same arrows to all other points.

**Proposition 188.** (a) If $\mathcal F$ has an out-twin set of $t\ge2$ points, then every simple extension of $\mathcal F$ by $r$ points has $2^{r}\ge t$, that is, $r\ge\log_2t$.

(b) Let $\mathcal C_k$ be the complete frame with $k\ge1$ non-central points (all arrows, loops included). Every simple extension of $\mathcal C_k$ by $r$ points has $2^{r}-1\ge k$, that is, $r\ge\log_2(k+1)$.

(c) Hence the least number $r(\mathcal C_k)$ of extra points in a simple frame containing $\mathcal C_k$ as an induced subframe satisfies

$$
\log_2(k+1)\ \le\ r(\mathcal C_k)\ \le\ \max\big(3,\,1+\lceil\log_2(k+1)\rceil\big),
$$

the upper bound by Theorem 182(c). So the $O(\log k)$ of Theorem 182 cannot be improved in general, and for $k\ge3$ the least number $r(\mathcal C_k)$ is $\lceil\log_2(k+1)\rceil$ or one more. (Until 25 December 2026 the upper bound here was $\max(5,\lceil4+3\log_3k\rceil)$, from Theorem 182(b), about $1.89\log_2k$; the sharper form was found in the Lean verification.)

*Proof.* (a) Let $\mathcal G$ be an extension by the points $W$, $|W|=r$. The *out-type* of $y$ is the set of $w\in W$ with $y\to w$; there are $2^{r}$ out-types. Suppose two points $y,y'$ of the out-twin set have the same out-type. Then they are an out-twin pair of $\mathcal G$: the other points of $\mathcal G$ are those of $\mathcal F$ and those of $W$, and the second condition is unchanged. Divide the points of $\mathcal G$ into the block $\{y,y'\}$ and single points. This is a congruence:

- a single point has an arrow into a block or not, so "all or none" is trivial for the singleton blocks as sources;
- $y$ and $y'$ have arrows to the same single points, and each has an arrow into $\{y,y'\}$ iff the other has, by the second condition.

It has one block fewer than $\mathcal G$ has points and at least two blocks, so it is proper. So a simple extension has distinct out-types on the out-twin set, and $t\le2^{r}$.

(b) $\mathcal C_k$ has sinks, so $r\ge1$. The points of $\mathcal C_k$ form an out-twin set, so by (a) their out-types are distinct (for $k=1$ there is nothing to show). No $y$ has arrows to all points of $W$: otherwise divide the points into $\{x,y\}$ and single points; $y$ has an arrow to every other point (to the other points of $\mathcal C_k$ and to all of $W$), so (i) of Proposition 167(b) holds, and (ii) is trivial for single points; the division has $k+r\ge2$ blocks and is a proper congruence. So the out-types are distinct proper subsets of $W$, and $k\le2^{r}-1$.

(c) is (b) and Theorem 182(c). **Q.E.D.**

## Remarks

- **Small cases** (`scripts/thm188_189_check.py`): $r(\mathcal C_k)=\lceil\log_2(k+1)\rceil$ for $k\le7$, that is $1,2,2,3,3,3,3$. For $k\le5$ and $r\le2$ this is by brute force over all extensions (up to the order of the points of $\mathcal C_k$, which is immaterial since every permutation of them is an automorphism) and all divisions into blocks; for $k=4,\dots,7$ a random search finds simple extensions by three points with distinct proper out-types (47, 25, 4 and 2 among 20,000). Whether the lower bound of (b) is attained for all $k$ is open; by (c) it is missed by at most one point.
- **A point may also not be seen by all new points** in a simple extension of $\mathcal C_k$ (it would be a sink); this is not needed for the count.
- **Frames without twins in the usual sense can still need about $\log k$ points.** Take $t$ points $a_i$ without loops, with no arrows among them and none to the points $b_j$, and $\lceil\log_2t\rceil$ points $b_j$ with $b_j\to a_i$ according to the binary digits of $i$. No two points have the same arrows to and from all others, but the $a_i$ are an out-twin set, so $r\ge\log_2t$. (For $t=4$: no simple one-point extension among all 8,192.) Whether frames without out-twin pairs always have a simple extension by a bounded number of points is open.
- **What it says about Theorem 182.** The three axiom frames without an axiom one-point extension need only two extra points ([Proposition 183](183-two-point-extensions-of-the-exceptions.md)); frames with many out-twins need about $\log k$.
- Checked by a second AI session, not reviewed by a person. The referee found the first version correct but not sharp: it used types of arrows to *and from* the new points ($4^{r}\ge t$, $(2^{r}-1)^{2}\ge k$), although the congruence involves only the arrows *from* the merged points; the statement above is the sharper one it proposed, and the example in the third remark is its counterexample to a question the first version called open. With its own exhaustive enumeration (no symmetry reduction) it confirmed the small cases (for example none simple among the 16,777,216 two-point extensions of $\mathcal C_5$) and found simple three-point extensions of $\mathcal C_4,\dots,\mathcal C_7$.
- *Lean: verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S188.lean`, theorems `S188a`, `S188b`, `S188b_log`, `S188c`, `S188c_sharp`): (a) to (c), without the hypotheses t ≥ 2 and k ≥ 1; the small cases k ≤ 7 are not formalised. With the sharper form of Theorem 182 in Lean, ⌈log₂(k+1)⌉ ≤ r(𝒞_k) ≤ max(3, ⌈log₂(k+1)⌉ + 1). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the small cases (26 December 2026)* (`Maths/Statements/S188Small.lean`; theorems `S188_small`, `S188_small_values`): r(𝒞_k) = ⌈log(k+1)⌉ for k ≤ 7, the upper bounds by explicit simple extensions checked by `decide +kernel`. Minor finding: the brute force for k ≤ 5, r ≤ 2 is not needed, since (b) gives the lower bound. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
