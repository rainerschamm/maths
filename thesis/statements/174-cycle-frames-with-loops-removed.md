# Theorem 174: All arrows but a cycle, with any loops removed: exponentially many axiom frames

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the question how the number of axiom frames grows ([axiom-patterns.md](../axiom-patterns.md)). [Index and notation](README.md).*

Throughout, $\mathcal F$ is a finite frame with a central point $x$ and non-central points $y_1,\dots,y_k$. An **axiom frame** is a minimal absent frame: absent, and with no smaller absent p-morphic image ([Corollary 12](012-minimal-absent-frames.md)). Congruences and quotients are as in [Proposition 167](167-congruences-and-images.md); a congruence is proper if it has at least two blocks and fewer blocks than $\mathcal F$ has points. A **sink** is a non-central point that receives an arrow from every non-central point, itself included.

For $k\ge1$ and $L\subseteq\{1,\dots,k\}$ let $Z_k^L$ be the frame in which every arrow is present except $y_i\to y_{i+1}$ for $i=1,\dots,k$ (indices modulo $k$) and the loops $y_i\to y_i$ for $i\in L$. So $Z_k^\emptyset=Z_k$ of [Theorem 168](168-cycle-of-absent-arrows.md).

**Theorem 174.** Let $k\ge3$ and $L\subseteq\{1,\dots,k\}$. Then, for every fixed $0<p<1$:

(a) $Z_k^L$ is a minimal absent frame, and every quotient of $Z_k^L$ by a proper congruence is a complete frame.

(b) $Z_k^L\cong Z_k^{L'}$ if and only if $L'$ is a rotation of $L$ ($L'=L+r$ modulo $k$ for some $r$).

(c) Consequently the number of axiom classes with $k$ non-central points is at least the number of binary necklaces of length $k$,

$$
N_2(k)=\frac1k\sum_{d\mid k}\varphi(d)\,2^{k/d}\ \ge\ \frac{2^k}{k},
$$

and the formulae $\chi_{Z_k^L}$ ($k\ge3$, $L$ up to rotation) together with $\chi_{K_2}$, $\chi_{K_9}$ and $\chi_{K_5}$ are independent, for every $p$.

*Proof.* (a) *Absent.* Each $y_{i+1}$ receives no arrow from $y_i$, so there is no sink, and $Z_k^L$ is absent for every $p$ by [Theorem 99](099-frames-without-a-sink.md).

*Quotients.* Since $k\ge3$, the points $y_{j-1},y_j,y_{j+1}$ are distinct. The points with no arrow to $y_j$ are $y_{j-1}$ and, if $j\in L$, $y_j$; the points to which $y_i$ has no arrow are $y_{i+1}$ and, if $i\in L$, $y_i$. The central point has all arrows.

Let $\theta$ be a congruence. For a non-central block $C$ write $M(C)$ for the set of points with no arrow into $C$; by Proposition 167(c) it is a union of non-central blocks.

*Claim 1: if $\{y_j\}$ is a block, then $\{y_{j-1}\}$ is a block.* $M(\{y_j\})$ contains $y_{j-1}$ and is contained in $\{y_{j-1},y_j\}$. The block of $y_{j-1}$ lies in $M(\{y_j\})$ and is not the block $\{y_j\}$, so it is $\{y_{j-1}\}$.

*Claim 2: if some non-central block $C$ has $M(C)\ne\emptyset$, then some $\{y_j\}$ is a block.* Let $u\in M(C)$. Then $u$ is non-central and $C$ is contained in the set of points to which $u$ has no arrow. So $u=y_i$ and $C\subseteq\{y_i,y_{i+1}\}$. If $C$ is a singleton, we are done. Otherwise $C=\{y_i,y_{i+1}\}$ and $i\in L$. A point in $M(C)$ has no arrow to $y_i$ and none to $y_{i+1}$, so it lies in $\{y_{i-1},y_i\}\cap\{y_i,y_{i+1}\}=\{y_i\}$ ($k\ge3$). So $M(C)=\{y_i\}$. But $M(C)$ is a union of blocks and the block of $y_i$ is $C\ne\{y_i\}$, a contradiction.

Now let $\theta$ be proper, and suppose some non-central block $C$ has $M(C)\ne\emptyset$. By Claim 2 some $\{y_j\}$ is a block, and by Claim 1, applied $k-1$ times, every $\{y_i\}$ is a block. Then the block of $x$ is $\{x\}$, and $\theta$ has as many blocks as $Z_k^L$ has points, which contradicts properness. So in a proper congruence every point has an arrow into every non-central block, and into the block of $x$ (to $x$): the quotient is complete. A complete frame is present for every $p$ (Lemma 10 with $S=\emptyset$), hence not absent, and $Z_k^L$ is minimal by Proposition 167(d).

(b) Rotation $y_i\mapsto y_{i+r}$ is an isomorphism $Z_k^L\to Z_k^{L+r}$. Conversely, let $h:Z_k^L\to Z_k^{L'}$ be an isomorphism. The central point is the only point with an arrow to every point, since every $y_i$ lacks the arrow to $y_{i+1}$; so $h(x)=x$. Then $h$ maps the absent arrows between distinct non-central points onto each other. These form the directed cycle $y_1\not\to y_2\not\to\dots\not\to y_k\not\to y_1$ in both frames, so $h$ is a rotation $y_i\mapsto y_{i+r}$. Since $h$ maps loops to loops, $L'=L+r$.

(c) By (b), the classes of the frames $Z_k^L$ are the orbits of the subsets of $\mathbb Z/k$ under rotation, that is, the binary necklaces of length $k$; their number is given by the usual formula, and it is at least $2^k/k$ because each orbit has at most $k$ members. By (a) each of them is an axiom frame. Independence: by Corollary 12 the formula of an axiom frame does not follow from the formulae of all the other axiom frames. The axiom frames with one and two non-central points are $K_2$, and $K_9$ and $K_5$ ([axioms.md](../axioms.md)). **Q.E.D.**

*Checks.* `scripts/thm174_check.py` enumerates every division into blocks for $k\le8$ and every $L$ up to rotation: none of the frames has a sink, and every proper quotient is complete. It also counts the isomorphism classes by brute force for $k\le7$, and they agree with the necklace numbers 3, 4, 6, 8, 14, 20 for $2\le k\le7$ (at $k=1$ both $L$ give $K_2$, one class). In the classification ($p=\tfrac12$), the $4$, $6$ and $8$ classes for $k=3,4,5$ all have no absent proper image (axiom frames), with status CYCLE for $L=\emptyset$ and SPARSE otherwise.

## Remarks

- **Small $k$.** For $k=1$ the arrow $y_1\to y_2$ is the loop, so $Z_1^L=K_2$ for both $L$. For $k=2$, $Z_2^\emptyset=K_9$ and $Z_2^{\{1\}}\cong Z_2^{\{2\}}=K_5$ are axiom frames. $Z_2^{\{1,2\}}$ is not: there both points have no arrows among the non-central points, so $\{y_1,y_2\}$ is a kernel and the frame maps onto $K_2$. Claim 2 fails there, because $\{y_1,y_2\}$ is missed by both of its points. For $k=3$, $Z_3^{\{1,2,3\}}$ is the cycle frame $C_3$ of [Theorem 14](014-cycle-frames-absent.md) (frame 98): with all loops and the cycle removed, only the reversed cycle is left.
- **What it settles and what not.** Before this, the lower bound proved for every $p$ was one axiom class per size ($Z_k$, Theorem 168), two at the odd prime sizes (with the cycle frames $C_r$, Corollary 16), besides the exhaustive counts for $k\le5$ at $p=\tfrac12$. Now it is exponential. The true counts are much larger: 22, 408 and 31,403 axiom classes for $k=3,4,5$, and at least 11,370,175 for $k=6$, compared with 4, 6, 8 and 14 here. That there are $2^{ck^2}$ axiom classes, with $c=\tfrac12-o(1)$, is [Theorem 175](175-one-point-extensions.md), by a different family. The argument here needs every point to be missed by at most one other point and to miss at most one other point (in- and out-degree at most 1 in the absent graph), and that leaves no room for more free arrows between distinct points: a further absent arrow $y_i\not\to y_j$ makes $y_j$ missed by two points.
- Checked by a second AI session, not reviewed by a person. Correct: absence, Claims 1 and 2, completeness of the proper quotients, the classification up to rotation and the necklace count; the referee's own brute force (all $2^k$ sets $L$, all partitions of all $k+1$ points, isomorphisms allowed to move $x$) agrees for $k\le7$, and the codes of the $Z_k^L$ for $k=3,4,5$ are all in the lists of axiom frames. Its corrections (the necklace number at $k=1$, the earlier lower bound, $C_3=Z_3^{\{1,2,3\}}$, a simplified Claim 1) are made.
- *Lean: verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S174.lean`; theorems `S174a_rigid`, `S174a`, `S174b`, `S174c`, `S174c_classes`, `S174c_independent`): for k ≥ 3 and every 0 < p < 1, Z_k with any loops removed is rigid and an axiom frame, two are isomorphic iff the sets of removed loops differ by a rotation, at least 2^k/k axiom classes, and the characteristic formulae independent of those of the other absent frames. Not verified: the exact necklace count. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the necklace count (26 December 2026)* (`Maths/Statements/S174Neck.lean`; theorems `s174_burnside`, `S174c_necklaces`): k·N_2(k) = Σ_{d|k} φ(d)2^{k/d}, and N_2(k) is at most the number of axiom classes. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
