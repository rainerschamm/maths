# Theorem 175: One-point extensions, and $2^{k^2/2-O(k\log k)}$ axiom classes

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the question of one-point extensions and how the number of axiom frames grows ([axiom-patterns.md](../axiom-patterns.md)). [Index and notation](README.md).*

Throughout, $\mathcal F$ is a finite frame with a central point $x$ and non-central points $V=\{y_1,\dots,y_k\}$. An **axiom frame** is a minimal absent frame: absent, and with no smaller absent p-morphic image ([Corollary 12](012-minimal-absent-frames.md)). Congruences and quotients are as in [Proposition 167](167-congruences-and-images.md); a congruence is proper if it has at least two blocks and fewer blocks than the frame has points. A **sink** is a non-central point that receives an arrow from every non-central point, itself included. For $z\in V$ let $N(z)$ be the set of non-central points to which $z$ has no arrow ($z\in N(z)$ iff $z$ has no loop).

**Definitions.** $\mathcal F$ is **simple** if it has no sink and no proper congruence. $\mathcal F$ is **rigid** if it has no sink and the quotient by every proper congruence is a complete frame. (Simple frames are rigid; $Z_k$ ($k\ge2$) and the frames $Z_k^L$ ($k\ge3$) of [Theorem 174](174-cycle-frames-with-loops-removed.md) are rigid but not simple; $Z_2^{\{1\}}\cong K_5$ is simple.)

**The extension.** For $O\subseteq V$ and $\ell\in\{0,1\}$ let $\mathcal F^{O,\ell}$ be $\mathcal F$ with a new non-central point $w$, where:

- $x$ and $w$ have arrows to each other;
- no old non-central point has an arrow to $w$;
- $w$ has an arrow to $y\in V$ iff $y\notin O$, and a loop iff $\ell=1$;
- the arrows of $\mathcal F$ are unchanged.

Call $(O,\ell)$ a **twin** of $z\in V$ if $O\setminus\{z\}=N(z)\setminus\{z\}$ and [$z$ has a loop] $\iff$ [$z\notin O$ or $\ell=1$].

**Theorem 175.** Let $\mathcal F$ have $k\ge1$ non-central points, and let $O\ne\emptyset$ and $(O,\ell)$ not a twin of any $z\in V$. Then, for every fixed $0<p<1$:

(a) A simple frame is an axiom frame.

(b) If $\mathcal F$ is simple, so is $\mathcal F^{O,\ell}$.

(c) If $\mathcal F$ is rigid and $O\ne V$, then $\mathcal F^{O,\ell}$ is an axiom frame. Each of its proper quotients is either complete or a complete frame with one more point $w'$, with no arrows into $w'$ from the other non-central points, arrows from $w'$ to at least one of them, a loop at $w'$ or not, and arrows both ways between $w'$ and the central point; such a frame is present by Lemma 10.

(d) Let $T_1=\{K_2\}$ (one non-central point, no loop), and let $T_{k+1}$ be the set of frames $\mathcal F^{O,\ell}$ with $\mathcal F\in T_k$ on the points $y_1,\dots,y_k$, $w=y_{k+1}$, and $(O,\ell)$ as above. Every frame in $T_k$ is a simple axiom frame, and $|T_k|\ge2^{k(k+1)/2-9}$ for $k\ge3$. Hence the number of axiom classes with $k$ non-central points is at least

$$
\frac{2^{k(k+1)/2-9}}{k!}=2^{k^2/2-k\log_2k+O(k)} .
$$

With [Theorem 172](172-almost-no-frame-is-an-axiom-frame.md), the base-2 logarithm of the number of axiom classes lies between $k^2/2-k\log_2k+O(k)$ and $k^2-\log_2k!$. So there are at least $2^{(1/2-o(1))k^2}$ axiom classes, for every $p$; the constant in the exponent lies between $\tfrac12$ and $1$. ([Theorem 181](181-a-gadget-and-a-random-block.md) has since shown that it is $1$: there are $2^{k^2-O(k\log k)}$ axiom classes.)

*Proof.* (a) A frame without a sink is absent for every $p$ ([Theorem 99](099-frames-without-a-sink.md)). With no proper congruence it has no smaller p-morphic image other than the single reflexive point, which is present (Proposition 167(a),(d)).

*Absence of the extension.* $\mathcal F^{O,\ell}$ has no sink: an old point $y$ is not a sink of $\mathcal F$, so some old non-central point has no arrow to $y$; and $w$ receives no arrow from any old non-central point ($k\ge1$). So $\mathcal F^{O,\ell}$ is absent by Theorem 99.

*Restriction.* Let $\theta$ be a congruence of $\mathcal F^{O,\ell}$. Let $\theta'$ be the division of the points of $\mathcal F$ into the non-empty sets $B\cap(V\cup\{x\})$, $B$ a block of $\theta$. **$\theta'$ is a congruence of $\mathcal F$.** Let $b$ be a point of $\mathcal F$ and $C$ a block of $\theta$ with $C'=C\setminus\{w\}\ne\emptyset$. Then $b$ has an arrow into $C$ in $\mathcal F^{O,\ell}$ iff it has one into $C'$ in $\mathcal F$: for $b=x$ both hold, and for $b\in V$ the only possible extra arrow would go to $w$, and there is none. So the condition "all or none" for $\theta$ gives it for $\theta'$. The block of $x$ in $\theta'$ is the block of $x$ in $\theta$, without $w$.

Now let $\theta$ be proper. There are three cases.

*Case 1: $\{w\}$ is a block.* The set $M(\{w\})$ of points with no arrow to $w$ contains $V$ and is a union of non-central blocks (Proposition 167(c)). So the block of $x$ is $\{x\}$, and $\theta'$ has at least two blocks ($k\ge1$). $\theta'$ has one block fewer than $\theta$, so fewer than $k+1$; hence $\theta'$ is proper.

*Case 2: $w$ lies in the block $A$ of $x$.* Then $w$ has an arrow into every non-central block (Proposition 167(b)(i)). $\theta'$ has as many blocks as $\theta$, so at least two. If $\theta'$ had $k+1$ blocks, every old point would be a block of its own, so $w$ would have an arrow to every $y\in V$, i.e. $O=\emptyset$, which is excluded. So $\theta'$ is proper.

*Case 3: $w$ lies in a non-central block $C_w$ with at least one old point.* $\theta'$ has as many blocks as $\theta$, at least two. Suppose it has $k+1$, so every old point is a block of its own. Then $C_w=\{z,w\}$ for some $z\in V$, the block of $x$ is $\{x\}$, and the congruence condition for the source $\{z,w\}$ says: for every $y\in V\setminus\{z\}$, $w$ has an arrow to $y$ iff $z$ has; and $w$ has an arrow into $\{z,w\}$ iff $z$ has. The first condition says $O\setminus\{z\}=N(z)\setminus\{z\}$. In the second, $z$ has an arrow into $\{z,w\}$ iff it has a loop, and $w$ has one iff $z\notin O$ or $\ell=1$. So $(O,\ell)$ is a twin of $z$, which is excluded. So $\theta'$ is proper.

(b) If $\mathcal F$ is simple, it has no proper congruence, so by the three cases neither has $\mathcal F^{O,\ell}$. With the absence above, $\mathcal F^{O,\ell}$ is simple.

(c) Let $\mathcal F$ be rigid and $\theta$ proper. By the three cases $\theta'$ is proper, so $\mathcal F/\theta'$ is complete: every point of $\mathcal F$ has an arrow into every block of $\theta'$. By the restriction, every point of $\mathcal F$ then has an arrow into every block of $\theta$ other than $\{w\}$.

- *In Case 2 and Case 3,* $w$ shares its block with a point of $\mathcal F$ and so has an arrow into the same blocks, namely all of them. So the quotient is complete.
- *In Case 1,* the old points have arrows into every block other than $\{w\}$, and none has an arrow to $w$. The block $\{w\}$ has an arrow into an old block $D$ iff $D\not\subseteq O$, to the central block always, and to itself iff $\ell=1$. So the quotient is a complete frame on the blocks of $\theta'$, with the point $\{w\}$ added: it receives no arrow from the old blocks, and it has arrows to and from the central block and to the blocks not contained in $O$.

  Since $O\ne V$, some old point $z\notin O$ lies in a block not contained in $O$. Lemma 10 applies with $S=\{\{w\}\}$. (A1): the central block and the old blocks have all arrows among themselves. (A2): for $a=1$ the covering point is the central block, which has arrows to and from $\{w\}$. For $a=0$ it is the block of $z$, which has no arrow to $\{w\}$ and receives one from it. So the quotient is present for every $p$.

In both cases no proper quotient is absent, and $\mathcal F^{O,\ell}$ is an axiom frame by Proposition 167(d).

(d) $K_2$ is simple: it has no sink, since its non-central point has no loop, and with two points it has no proper congruence. By (b) and induction every frame in $T_k$ is simple, and by (a) it is an axiom frame.

*Counting.* For $\mathcal F\in T_k$, let $g(\mathcal F)$ be the number of admissible pairs $(O,\ell)$. Each $z$ excludes at most three pairs. $O\setminus\{z\}$ is fixed, which leaves two choices of $O$. If $z\notin O$, the loop condition does not depend on $\ell$. If $z\in O$, it holds for exactly one $\ell$. The two pairs with $O=\emptyset$ are also excluded. So $g(\mathcal F)\ge2^{k+1}-3k-2$.

The map $(\mathcal F,O,\ell)\mapsto\mathcal F^{O,\ell}$ is injective on labelled frames: $\mathcal F$ is the restriction to $y_1,\dots,y_k$, and $(O,\ell)$ is read off $w=y_{k+1}$. So $|T_{k+1}|\ge|T_k|\min_{\mathcal F}g(\mathcal F)$. By direct enumeration $|T_3|=2$. Hence, for $k\ge3$,

$$
|T_k|\ \ge\ 2\prod_{j=3}^{k-1}\big(2^{j+1}-3j-2\big)\ =\ 2^{k(k+1)/2-5}\prod_{j=3}^{k-1}\Big(1-\frac{3j+2}{2^{j+1}}\Big).
$$

The product is at least $1/16$:

- the factors for $j=3,4,5,6$ multiply to $\frac{5}{16}\cdot\frac{18}{32}\cdot\frac{47}{64}\cdot\frac{108}{128}>0.1089$;
- for $j\ge7$ the factors are positive, so the remaining product is at least $1-\sum_{j\ge7}(3j+2)2^{-j-1}=1-\frac{13}{64}>0.79$;
- and $0.1089\cdot0.79>0.086>1/16$.

So $|T_k|\ge2^{k(k+1)/2-9}$. An isomorphism class with $k$ non-central points contains at most $k!$ labelled frames, so the frames of $T_k$ fall into at least $2^{k(k+1)/2-9}/k!$ classes, all of them axiom frames. Stirling's formula gives the asymptotic form. The upper bound is Theorem 172: there are $o(2^{k^2}/k!)$ axiom classes. **Q.E.D.**

*Checks.* `scripts/thm175_check.py` builds $T_k$ for $k\le6$ and tests every frame by brute force over all divisions into blocks: none has a sink or a proper congruence.

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| labelled frames in $T_k$ | 1 | 1 | 2 | 16 | 354 | 18,478 |
| isomorphism classes | 1 | 1 | 2 | 15 | 275 | |
| least $g$ (bound $2^{k+1}-3k-2$) | | | 7 (5) | 20 (18) | 49 (47) | 110 (108) |

The script also checks the bound $2\prod(2^{j+1}-3j-2)\ge2^{k(k+1)/2-9}$ for $3\le k\le40$. By the classifier ($p=\tfrac12$), all 374 frames of $T_1,\dots,T_5$ are axiom frames. For (c): over all rigid classes with $k=2,3,4$ (2, 8 and 110 classes) and all admissible $(O,\ell)$ with $O\ne V$, the classifier finds that all 2, 54 and 2,319 extensions are axiom frames.

## Remarks

- **$T_2$** consists of $K_5$ alone: $y_1$ without a loop, $y_2$ with a loop, and no arrows between them. **The shape of $T_k$:** every point misses every later point, $y_1$ misses everything, and the later points miss non-empty, non-twin sets of earlier points. The frames are far from random, which is how they avoid the obstruction of Theorem 172.
- **What it says about one-point extensions.** Every rigid frame, and in particular every simple one, has at least $2^{k+1}-3k-4$ one-point extensions that are axiom frames: the bound above, less the at most two pairs with $O=V$. Every simple frame has at least $2^{k+1}-3k-2$ that are again simple. For comparison, over the sink-free axiom frames and the extensions in which some old point misses $w$, 34% ($k=3\to4$) and 37% ($k=4\to5$) of the extensions are axiom frames; over all extensions of all axiom frames, 25.4% and 31.4% ([axiom-patterns.md](../axiom-patterns.md)). The extensions of (c) are in general not rigid, since their Case 1 quotients are not complete; that is why (d) iterates through simple frames. Whether every axiom frame has an axiom one-point extension: no at $p=\tfrac12$ ([Proposition 177](177-frame-29951-has-no-axiom-extension.md), frame 29951); [Theorem 176](176-extensions-of-axiom-frames.md) extends (c) to more frames. As for the present proof, the proof needs the proper quotients of $\mathcal F$ to be complete (rigid). For other axiom frames the quotient in Case 1 is a quotient of $\mathcal F$ with an extra point, and its presence is not known in general.
- **The constant.** $c=\tfrac12$ comes from the free arrows from $w$ to the old points; the arrows into $w$ are all absent. The data for $k\le6$ (about 11.7% of all classes at $k=6$ are axiom frames) suggest that the true exponent is closer to $k^2$. The gap between $\tfrac12$ and $1$ was closed by [Theorem 181](181-a-gadget-and-a-random-block.md), which uses the extension only for a gadget of $O(\log k)$ points and adds the remaining points all at once, with random arrows among them.
- Checked by a second AI session, not reviewed by a person. Correct: the restriction, the three cases (the twin condition is exactly the congruence with block $\{z,w\}$), part (c) with Lemma 10, and the counting in (d), including the constants and the fact that every isomorphism fixes $x$. The referee's own brute force (no shared code) confirms $|T_k|=1,1,2,16,354,18{,}478$ for $k\le6$, all simple, and for (c) every admissible extension with $O\ne V$ of every rigid class with $k=2,3,4$ (2, 54, 2,319) and of every $Z_k^L$, $k=3,4,5$, has only complete quotients or quotients of the stated form satisfying (A1), (A2). Its corrections (the loop of $w'$, the parenthesis on $Z_2^L$, the wording of the constant, the sourcing of the shares) are made.
- *Lean: verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S175.lean`, `S175Count.lean`; theorems `S175a`, `S175b`, `S175c`, `S175c_present`, `S175d_pairs`, `S175d_simple`, `S175d_axiom`, `S175d_card`, `S175d_classes`): (a) to (d) for frames of any size and every 0 < p < 1, with at least 2^{k(k+1)/2−9}/k! classes of simple axiom frames; |T_3| = 2 and |T_4| = 16 checked. The axiom-frame part of (c) is taken from Theorem 176, and the product bound is proved by induction. Not verified: the upper estimate by Stirling, the comparison with Theorem 172, and the table from |T_5| on. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the estimates (26 December 2026)* (`Maths/Statements/S175Est.lean`; theorems `S175e_form`, `S175e_Nk`, `S175e_upper`): log N_k ≥ k²/2 − k log k + k/2 − 9 for k ≥ 3, and the comparison with Theorem 172 (log N_k ≤ k² − log k! for k ≥ 2^(2^32), the threshold of the Lean Theorem 172; ≤ k² − k log k + 3k for k ≥ 63). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
