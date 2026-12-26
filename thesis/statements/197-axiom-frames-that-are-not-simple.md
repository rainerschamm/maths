# Theorem 197: One more arrow in a simple frame; $2^{k^2-O(k)}$ axiom frames that are not simple

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the question how many axiom frames are not simple ([Theorem 195](195-two-layers-of-special-points.md), remarks; [axiom-patterns.md](../axiom-patterns.md), section 6). [Index and notation](README.md).*

Throughout, a frame has a central point $x$ and a set $V$ of $k$ non-central points. Congruences and quotients are as in [Proposition 167](167-congruences-and-images.md); a congruence is proper if it has at least two blocks and fewer blocks than the frame has points. A **sink** is a non-central point that receives an arrow from every non-central point, itself included. As in [Theorem 175](175-one-point-extensions.md), a frame is **simple** if it has no sink and no proper congruence, and **rigid** if it has no sink and the quotient by every proper congruence is a complete frame. A rigid frame is an axiom frame for every $p$: it is absent ([Theorem 99](099-frames-without-a-sink.md)), and complete frames are present ([Lemma 10](010-anchor-construction.md) with $S=\emptyset$), so no proper quotient is absent (Proposition 167(d)). Logarithms are to base 2.

**The point $z$.** A simple frame with $k\ge2$ has exactly one non-central point $z$ without arrows to non-central points. *At least one:* otherwise the division into $\{x\}$ and $V$ is a congruence (every point of $V$ has an arrow into $V$), and it is proper. *At most one:* two such points could be put into one block, all other points being blocks on their own; this is a congruence with $k$ blocks, and it is proper.

**Theorem 197.** (a) Let $\mathcal F$ be a simple frame with $k\ge3$, let $z$ be its point without arrows to non-central points, and let $t\ne z$ be a non-central point such that

- (N) $t$ has an arrow to every non-central point other than $z$ and $t$ (it may have a loop or not).

Let $\mathcal G$ be $\mathcal F$ with the arrow $z\to t$ added. Then $\mathcal G$ has no sink, the division into $\{x\}$ and $V$ is a proper congruence of $\mathcal G$, and every proper congruence of $\mathcal G$ has exactly two blocks and the complete frame with one non-central point as its quotient. So $\mathcal G$ is rigid and not simple, and it is an axiom frame for every $p$.

(b) Let $\mathcal F_0$ be a simple frame with $k-1\ge2$ non-central points $V_0$, and $z$ its point without arrows to non-central points. Suppose

- (H) no point of $\mathcal F_0$ has arrows to exactly the points of $V_0\setminus\{z\}$ (so: a loop, arrows to all other points but $z$, and none to $z$).

Add a new non-central point $t$ with arrows to and from $x$, with arrows $t\to y$ for all $y\in V_0\setminus\{z\}$, with a loop or not, and with the arrow $z\to t$; no other arrows. The frame $\mathcal G$ so obtained is rigid and not simple.

(c) For $k\ge2^{18}+1$ at least $2^{k^2-9.82k}$ labelled frames with $k$ non-central points are rigid and not simple. Hence, for every fixed $0<p<1$, the number $N'_k$ of classes of axiom frames with $k$ non-central points that are not simple satisfies

$$
\log N'_k\ \ge\ k^2-k\log k-8.82k,\qquad\text{so}\qquad\log N'_k=k^2-k\log k-O(k),
$$

the same form as for all axiom classes ([Theorem 195](195-two-layers-of-special-points.md)).

In words: a simple frame has a point $z$ that sees no non-central point, and that is what excludes the congruence "$x$ alone, all other points together". Give $z$ one arrow, to a point $t$ that sees everything except $z$. Then that congruence appears, and with it other divisions into two blocks, all with a complete quotient. Nothing else appears: in a congruence with more blocks, the block of $z$ would see only the block of $t$, and the block of $t$ sees every block; so the block of $t$ could be moved into the central block, which would give a proper congruence of the simple frame.

## Proof of (a)

The arrows of $\mathcal G$ are those of $\mathcal F$ and $z\to t$. Since $k\ge3$, the set $Y=V\setminus\{z,t\}$ is not empty.

*Two consequences of (N) in a simple frame.*

- (N') $t$ has no arrow to $z$. Otherwise $t$ has an arrow to every non-central point other than itself, and the division into $\{x,t\}$ and the other points as blocks on their own is a congruence of $\mathcal F$ with $k\ge2$ blocks, which is proper.
- (M) Some point of $Y$ has no arrow to $t$. Suppose every point of $Y$ has one. Let $Y_1$ be the set of the points of $Y$ with an arrow to $z$ and $Y_0=Y\setminus Y_1$, and take the blocks $\{x\}\cup Y_1$, $\{z\}$ and $C=\{t\}\cup Y_0$. The points of $Y_1$ have arrows to $z$ and to $t$. No point of $C$ has an arrow to $z$ (by (N') for $t$). Every point of $C$ has an arrow into $C$: a point of $Y_0$ to $t$, and $t$ to a point of $Y_0$ by (N), unless $C=\{t\}$, a block with one point. So this is a congruence of $\mathcal F$ (Proposition 167(b)), with three blocks and $k+1\ge4$ points, which is proper. Impossible.

*No sink.* The point $t$ is not a sink, by (M). A point $s\ne t$ receives the same arrows in $\mathcal G$ as in $\mathcal F$, where it is not a sink.

*The division into $\{x\}$ and $V$.* Every non-central point has an arrow into $V$: $z$ has the arrow to $t$, $t$ has one by (N), and every other point has one already in $\mathcal F$, because $z$ is the only point of $\mathcal F$ without one. So the division is a congruence (Proposition 167(b)), with two blocks and $k+1\ge4$ points; it is proper, and $\mathcal G$ is not simple.

*The proper congruences.* Let $\theta$ be a proper congruence of $\mathcal G$, with the blocks $A\ni x$ and the non-central blocks, and let $B$ be the block of $z$. A division into blocks is a congruence of $\mathcal G$ iff (i) every point of $A$ has an arrow into every non-central block and (ii) for any two non-central blocks, all points of the first have an arrow into the second or none has (Proposition 167(b)); the same holds for $\mathcal F$. The two frames differ only in the arrows of $z$. In $\mathcal G$, the point $z$ has an arrow into exactly one block other than $A$, the block of $t$, if that is not $A$; and into none, if $t\in A$.

*Case 1: $B=\{z\}$, a non-central block.* The conditions (i) and (ii) with a source other than $B$ are the same in $\mathcal F$ and $\mathcal G$, and those with the source $B$ hold for a block with one point. So $\theta$ is a proper congruence of $\mathcal F$, which has none.

*Case 2: $B=A$.* By (i), $z$ has an arrow into every non-central block. So there is exactly one non-central block $C$ ($\theta$ has at least two blocks), and $t\in C$. If $C=\{t\}$, every non-central point other than $t$ lies in $A$ and has an arrow to $t$ by (i), against (M). So $C$ contains a point $y\ne t$, and $y\ne z$ because $z\in A$; $t$ has an arrow to $y$ by (N). So $t$ has an arrow into $C$, hence every point of $C$ has (ii), and every point of $A$ has (i). The quotient is complete.

*Case 3: $B$ is a non-central block with at least two points.* By (ii), every point of $B$ has arrows into the same non-central blocks as $z$.

- *3a: $t\in A$.* No point of $B$ has an arrow into a non-central block, in $\mathcal G$ and so in $\mathcal F$. So the conditions with the source $B$ hold in $\mathcal F$ as well, and $\theta$ is a proper congruence of $\mathcal F$. Impossible.
- *3b: $t$ lies in a non-central block $T\ne B$.* Let $\theta''$ be the division with the blocks $A\cup T$, $B$ and the other blocks $E$ of $\theta$. We show that it is a congruence of $\mathcal F$.

  The point $t$ has an arrow into every non-central block of $\theta$ other than $T$: such a block $E\ne B$ is non-empty and contains neither $z$ nor $t$, so (N) applies; and $B$ contains a point other than $z$, which is not $t$. By (ii) every point of $T$ has an arrow into every non-central block other than $T$, in $\mathcal G$; and $z\notin T$, so in $\mathcal F$ too. The points of $A$ have these arrows by (i), and $z\notin A$. This is (i) for $\theta''$ in $\mathcal F$.

  For (ii): a source $E$ does not contain $z$, and the condition is the one for $\theta$. For the source $B$: in $\mathcal G$ the points of $B$ have arrows into $T$ and into no other non-central block, so no point of $B$ has an arrow into $B$ or into a block $E$, in $\mathcal G$ and so in $\mathcal F$.

  $\theta''$ has the two different blocks $A\cup T$ and $B$, and fewer blocks than $\theta$. So it is a proper congruence of $\mathcal F$. Impossible.
- *3c: $t\in B$.* The points of $B$ have arrows into $B$ and into no other non-central block. By (N), $t$ has an arrow to every non-central point other than $z$ and $t$; so each of these lies in $B$ or in $A$. So $\theta$ has the two blocks $A$ and $B$. Every point of $B$ has an arrow into $B$ ($z$ has, to $t$), and every point of $A$ has by (i). The quotient is complete.

So only Cases 2 and 3c occur, and in both the congruence has two blocks and a complete quotient. With "no sink", $\mathcal G$ is rigid. **Q.E.D. (a)**

## Proof of (b)

Let $\mathcal F$ be $\mathcal G$ without the arrow $z\to t$. It is the extension $\mathcal F_0^{O,\ell}$ of Theorem 175 with $w=t$ and $O=\{z\}$: no old non-central point has an arrow to $t$, and $t$ has arrows to the old points outside $O$.

*$\mathcal F$ is simple.* By Theorem 175(b) it suffices that $O\ne\emptyset$ and that $(O,\ell)$ is not a twin of any $y\in V_0$, that is, not both $O\setminus\{y\}=N(y)\setminus\{y\}$ and [$y$ has a loop] $\iff$ [$y\notin O$ or $\ell=1$], where $N(y)$ is the set of points of $V_0$ to which $y$ has no arrow. For $y=z$: $O\setminus\{z\}=\emptyset$, but $N(z)\setminus\{z\}=V_0\setminus\{z\}\ne\emptyset$. For $y\ne z$: $O\setminus\{y\}=\{z\}$, so a twin $y$ would have arrows to all points of $V_0$ other than $z$ and $y$, none to $z$, and, as $y\notin O$, a loop. That is excluded by (H).

*The hypotheses of (a).* $\mathcal F$ has $k\ge3$ non-central points. Its point without arrows to non-central points is $z$ ($z$ has none in $\mathcal F_0$ and none to $t$). (N) holds by construction. So (a) applies. **Q.E.D. (b)**

## Proof of (c)

Let $\kappa=k-1\ge2^{18}$. We use the proof of Theorem 195(b) for frames with $\kappa$ non-central points $V\cup W$ (a gadget $V$ of six points, $n=\kappa-6$ further points $W$, the special points $u_1,\dots,u_s$, the coordinates $u_1,\dots,u_h$, $W_0$ the points of $W$ that are not special, $n_0=|W_0|$). There, for every good configuration $c$, the set $\Omega_c$ is defined; in a uniform random frame of $\Omega_c$ the free arrows are independent fair coins, and the frame is simple unless (E3) fails or some division of the set $\Theta$ is a congruence, which has probability at most $1/\kappa+2^{-\kappa/8}$.

*(H) in these frames.* For $y\in W_0$ let $E_y$ be the event that $y$ has arrows to all points of $W$ that are not coordinates (itself included). These are $n-h$ free arrows, so $E_y$ has probability $2^{-(n-h)}$ in $\Omega_c$, and some $E_y$ occurs with probability at most $n_02^{-(n-h)}\le2^{-\kappa/2}$. Now take a simple frame of $\Omega_c$ with (E3) (only such frames are counted) in which no $E_y$ occurs. Its point $z$ without arrows to non-central points is a gadget point, because the points of $W$ have arrows to at least four gadget points. A point $y$ with arrows to exactly the non-central points other than $z$ is not a gadget point (those have no arrow to $W$), not a special point $u_j$ (which has no arrow to the non-empty set $C_j$, by (E2) and (E3)), and not a point of $W_0$ (that would be $E_y$). So (H) holds.

So at least $|\Omega_c|\,(1-1/\kappa-2^{-\kappa/8}-2^{-\kappa/2})\ge\frac12|\Omega_c|$ frames of $\Omega_c$ are simple and satisfy (H). This is the bound that the count in the proof of Theorem 195(b) uses, so at least $2^{\kappa^2-7.82\kappa}$ labelled simple frames with $\kappa$ non-central points satisfy (H).

*Labelled frames.* For each of them and each of the two choices of the loop, (b) gives a rigid frame that is not simple, on $V_0$ and the new point $t$. Different pairs give different frames: $\mathcal F_0$ is the restriction to $V_0$ without the arrows that involve $t$, and the loop is read off $t$. So there are at least

$$
2\cdot2^{\kappa^2-7.82\kappa}=2^{k^2-9.82k+9.82}\ \ge\ 2^{k^2-9.82k}
$$

of them.

*Classes.* A class has at most $k!$ labelled frames, and $\log k!\le k\log k-k$. So $\log N'_k\ge k^2-9.82k-k\log k+k$. The upper bound is the one for all axiom classes, $\log N_k\le k^2-k\log k+O(k)$ (Theorem 172). **Q.E.D.**

## Remarks

- **What is settled and what is not.** Before this, the only families of axiom frames proved not to be simple were $Z_k$ with loops removed ($2^k/k$ classes, [Theorem 174](174-cycle-frames-with-loops-removed.md)) and the extensions of Theorem 175(c) of rigid frames that are not simple (a proper congruence of the rigid frame with the central point alone in its block, and the new point as a block, is a proper congruence of the extension). Now both kinds have $2^{k^2-O(k)}$ labelled frames: the simple ones at least $2^{k^2-7.82k}$ and at most $k2^{k^2-k}$ (Theorem 195; *added 11 December 2026:* now $2^{k^2-k\log_23+O(k/\log k)}$, [Proposition 198](198-an-upper-bound-for-the-simple-frames.md) and [Theorem 199](199-the-share-of-the-simple-frames.md)), those that are not simple at least $2^{k^2-9.82k}$ and at most $2^{k^2}\exp(-k^{1-\delta})$ for every $\delta>0$ and large $k$ ([Theorem 196](196-the-share-of-axiom-frames-is-nearly-exponentially-small.md)). Which kind is the larger for large $k$ is still open. At the sizes that can be sampled the frames that are not simple are the large majority ([axiom-patterns.md](../axiom-patterns.md), section 6).
- **The frames of the theorem are not the typical ones at small sizes.** They are rigid. Among the 9,508 labelled axiom frames with $k=4$ ($p=\frac12$, classifier), 1,536 are simple and 1,038 are rigid but not simple; the other 6,934 are not rigid (most of them have a quotient that is an anchor frame with two non-central points). Of the 1,038, part (a) gives 408.
- **One arrow, any target.** For $k=4$, adding $z\to t$ to a simple frame gives a rigid frame for 648 of the 4,608 pairs $(\mathcal F,t)$ (the 408 with (N), and 240 others), and an axiom frame for 2,256 of them (49%; classifier, $p=\frac12$, a scratch program, not kept). For $k=5$, in a sample of 500 simple frames, 998 of the 2,000 pairs give an axiom frame (50%), 189 a rigid one, and 70 have (N). If a fixed share of the pairs gave axiom frames at every size, the axiom frames that are not simple would be at least a fixed multiple of the simple ones; nothing of this kind is proved. Without (N) the proof fails in Cases 3b and 3c: the block of $t$ need not see every block.
- **The hypotheses.** A first version had (N') and (M) as hypotheses; the referee showed that they follow from (N) in a simple frame. (N) is not necessary for $\mathcal G$ to be rigid (the 240 other pairs with $k=4$). In (b), if (H) fails for a point $y$, then $\{y,t\}$ and the single points form a congruence of $\mathcal G$ without the arrow $z\to t$, and of $\mathcal G$; its quotient is not complete (the block of $z$ has no arrow into itself), so $\mathcal G$ is not rigid.
- **The constant.** Of the $9.82$, $7.82$ is the loss of Theorem 195 and $2$ is the new point: its arrows are fixed (all but the loop), and so are the arrows to it. A point $t$ with (N) inside the frames of Theorem 195 would save one of the two.
- *Checks.* [`scripts/thm197_check.py`](../scripts/thm197_check.py): (1) every labelled simple frame with 3 and 4 non-central points (24 and 1,536) and every $t$: the 12 and 408 pairs with (N) give 12 and 408 different frames (and (N') and (M) hold for each), all without a sink and with only two-block congruences with a complete quotient (brute force over all divisions); (2) the extension of (b) for random simple frames with 4, 5 and 6 points and both loops, likewise; (3) the arithmetic of (c) for $k-1=2^{18},\dots,2^{300}$. By the classifier, all 408 frames with $k=4$ are axiom frames ($p=\frac12$; scratch program).

- **Added later in December 2026.** The count of (c) is superseded: at least $2^{k^2-(\log3+1)k-o(k)}$ labelled frames are rigid and not simple ([Theorem 200](200-more-axiom-frames-that-are-not-simple.md), by part (a) inside the family of [Theorem 199](199-the-share-of-the-simple-frames.md)).

## Check

- Checked by a second AI session, not reviewed by a person. Verdict: correct, with corrections (made). The referee went through (a) case by case (the case distinction is exhaustive; in 3b both conditions of Proposition 167(b) hold for $\theta''$ in $\mathcal F$, and it is proper), the twin computation of (b), and (c) against the text of the proof of Theorem 195(b) (the $n-h$ arrows are free; the arithmetic). Its main finding: the hypotheses (M) and "no arrow to $z$" of the first version follow from (N), with the proof now given at the start of (a). Its own program (C, no shared code, congruences from the definition) found: 24, 1,536 and 515,520 simple labelled frames for $k=3,4,5$; 12, 408 and 81,360 pairs with (N), all giving different frames with the stated congruences, and 5,619 more pairs in a sample with $k=6$; rigid frames from 648 of the 4,608 pairs with $k=4$ and 213,480 of the 2,062,080 with $k=5$; rigid frames that are not simple 16, 1,038 and 278,784; for (b), all 24, 2,352, 55,674 (sample) and 22,710 (sample) extensions with (H) of simple frames with 3 to 6 points as stated, and none of the extensions without (H) rigid. Not checked by the referee: the numbers in the remarks that come from the classifier, and the script.
- *Lean: verified for (a) and (b) (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S197.lean`, theorems `S197a`, `S197a_rigid`, `S197a_two`, `S197a_axiom`, `S197b`, `S197b_axiom`, and Lemma 10.38 as `s197_point_z`): for frames of any size and every 0 < p < 1. Not verified: (c), the count, which rests on the construction of Theorem 195(b). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the count of (c) for k ≥ 2^38 (25 December 2026)*, as a corollary of Theorem 200 (`Maths/Statements/S200.lean`, theorem `S197c_count`): at least 2^{k² − 9.82k} labelled frames are rigid and not simple. Not verified: (c) for 2^18 < k < 2^38, which rests on Theorem 195(b), and the statement on classes. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the count of (c) for k ≥ 2^18 + 1 (26 December 2026)*, by the book's route through Theorem 195(b) (`Maths/Statements/S197c.lean`, theorem `S197c_count'`): at least 2^{k² − 9.82k} labelled frames are rigid, not simple and axiom frames, for every 0 < p < 1. So the count of (c) is verified in the book's whole range. Not verified: the statement on the classes N'_k. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the statement on classes of (c) (26 December 2026)* (`Maths/Statements/S197cCls.lean`; theorems `S197c_classes_log`, `S197c_Nk`, `S197c_iso`): for k ≥ 2^18 + 1, log N'_k ≥ k² − 9.82k − k log k + k, for every 0 < p < 1. So (c) is verified in full; the upper bound from Theorem 172 is not restated. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
