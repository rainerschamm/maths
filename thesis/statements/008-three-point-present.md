# Theorem 8: Patterns 5, 10, 11, 13 and 15 are present

*Formerly Theorem of existence-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

### The frames

All five frames have the points $x,y_1,y_2$, with $x$ central: $x$ has a loop and arrows to and from $y_1$ and $y_2$. In the numbering of the Java programs, the four bits of the pattern give the arrows among $y_1,y_2$: bit 1 is the loop at $y_1$, bit 2 is $y_1\to y_2$, bit 4 is $y_2\to y_1$ and bit 8 is the loop at $y_2$.

| Pattern | Arrows among $y_1,y_2$ | Arrows *not* present |
|---|---|---|
| 15 | all four | none |
| 10 | $y_1\to y_2$, loop at $y_2$ | loop at $y_1$, $y_2\to y_1$ |
| 11 | loop at $y_1$, $y_1\to y_2$, loop at $y_2$ | $y_2\to y_1$ |
| 5 | mirror image of 10 ($y_1$ and $y_2$ swapped) | |
| 13 | mirror image of 11 | |

Random frames are as in the thesis: $n$ points, each of the $n^2$ possible arrows (loops included) present independently with probability $p$, and $q=1-p$.

By Definition 3.31 and the formula for $\Phi_{\mathcal F}$, three non-empty clusters $P_x,P_1,P_2$ covering a frame $\mathcal G$ form an $\mathcal F$-partition exactly when, for every ordered pair of points $s,t$ of $\mathcal F$:

- if $s\to t$ in $\mathcal F$, every point of $P_s$ has a successor in $P_t$, and
- if $s\not\to t$ in $\mathcal F$, there is no arrow from $P_s$ to $P_t$.

The map sending $P_x,P_1,P_2$ to $x,y_1,y_2$ is then an onto p-morphism.

**Theorem 8.** Let $\mathcal F$ be the frame of pattern 5, 10, 11, 13 or 15, and $0<p<1$ fixed. Then the probability that a random frame of size $n$ has an $\mathcal F$-partition tends to $1$, exponentially fast:

- pattern 15: $P(\text{no }\mathcal F\text{-partition})\leq 3n\,q^{\lfloor n/3\rfloor}$;
- patterns 10 and 5: $P(\text{no }\mathcal F\text{-partition})\leq p^{n}+e^{-(n-1)p^{2}/2}+e^{-(n-1)q^{2}/2}+n\left(q^{(n-1)p/2-1}+q^{(n-1)q/2-1}\right)$;
- patterns 11 and 13: the same with $p^n$ replaced by $q^n$.

So the existence of an $\mathcal F$-partition is almost surely **true** in the finite, and $\chi_{\mathcal F}$ is almost surely **not** valid.

The first-moment method cannot show this, since a large expected number of partitions does not mean that one exists. The proof instead builds one partition explicitly and shows that it almost surely works.

### Proof for pattern 15

In the complete frame no arrow is forbidden, so the only requirement is that every point has a successor in each of the three clusters.

Fix the clusters in advance, without looking at the frame: $P_x$, $P_1$, $P_2$ are the first, second and third block of $\lfloor n/3\rfloor$ points, with the remaining $0$–$2$ points added to $P_2$. Each cluster has at least $\lfloor n/3\rfloor$ points. A fixed point $w$ has no successor in a fixed cluster $P$ with probability $q^{|P|}\leq q^{\lfloor n/3\rfloor}$, since the $|P|$ arrows from $w$ into $P$ (possibly including the loop at $w$) are independent. A union bound over the $n$ points and $3$ clusters gives

$$
P(\text{the fixed thirds fail})\leq 3n\,q^{\lfloor n/3\rfloor}\longrightarrow 0 .
$$

### Proof for patterns 10 and 11

The idea is to make the $y_1$ cluster a single point $v$, and to put into $P_x$ exactly the points that have an arrow to $v$. Then the forbidden arrows are absent and the arrows into $P_1$ are present by construction, and what is left are "has a successor in a large set" conditions, which hold with overwhelming probability.

**The construction.** Given a frame $\mathcal G$ with points $1,\dots,n$:

1. Let $v$ be the smallest point **without** a loop (pattern 10), respectively **with** a loop (pattern 11). If there is none, the construction fails.
2. Let $P_1=\{v\}$, $P_x=\{w\neq v: w\to v\}$ and $P_2=\{w\neq v: w\not\to v\}$.

**What has to be checked.** Go through the nine ordered pairs of points of $\mathcal F$.

- $y_1\to y_1$: forbidden in pattern 10, and $v$ has no loop by step 1. Required in pattern 11, and $v$ has a loop by step 1.
- $y_2\to y_1$: forbidden, and no point of $P_2$ has an arrow to $v$ by definition of $P_2$.
- $x\to y_1$: required, and every point of $P_x$ has an arrow to $v$ by definition of $P_x$.
- $x\to x$, $x\to y_2$, $y_1\to x$, $y_1\to y_2$, $y_2\to x$, $y_2\to y_2$: all required, in both patterns.

So the clusters form an $\mathcal F$-partition as soon as

$$
\text{every point } w \text{ has a successor in } P_x \text{ and a successor in } P_2 \tag{1}
$$

(this also makes $P_x$ and $P_2$ non-empty). Condition (1) is $2n$ requirements.

**Revealing the frame in stages.** The clusters depend on the frame, so (1) cannot be bounded naively. Instead, look at the arrows in three disjoint groups, which are independent of each other:

- **Stage 1: the loops.** They determine $v$. The construction fails here with probability $p^n$ (pattern 10: all loops present) or $q^n$ (pattern 11: no loops present).
- **Stage 2: the $n-1$ arrows $w\to v$ with $w\neq v$.** They determine $P_x$ and $P_2$. These arrows are not loops, so given the outcome of stage 1 they are still independent with probability $p$. Hence $|P_x|$ is binomial with parameters $n-1$ and $p$, and $|P_2|=n-1-|P_x|$ is binomial with parameters $n-1$ and $q$. By Hoeffding's inequality,

$$
P\!\left(|P_x|<\tfrac{(n-1)p}{2}\right)\leq e^{-(n-1)p^{2}/2},\qquad P\!\left(|P_2|<\tfrac{(n-1)q}{2}\right)\leq e^{-(n-1)q^{2}/2}.
$$

- **Stage 3: all remaining arrows**, that is, arrows $w\to z$ with $w\neq z$ and $z\neq v$. None of them was looked at in stages 1 and 2, so given everything revealed so far they are still independent with probability $p$.

Now condition on stages 1 and 2, assuming $v$ exists and both size bounds hold. For a point $w$ and a cluster $P\in\{P_x,P_2\}$, the arrows from $w$ to the points of $P\setminus\{w\}$ all belong to stage 3, since $v\notin P$. There are at least $|P|-1$ of them, so

$$
P(w \text{ has no successor in } P\setminus\{w\})\leq q^{|P|-1}.
$$

A successor in $P\setminus\{w\}$ is in particular a successor in $P$. (The loop at $w$ is ignored here because it was already revealed in stage 1; ignoring possible successors only makes the bound weaker.) A union bound over the $n$ points and two clusters gives

$$
P\big((1)\text{ fails}\mid\text{stages 1, 2}\big)\leq n\left(q^{(n-1)p/2-1}+q^{(n-1)q/2-1}\right).
$$

**Adding up** the failure probabilities of the three stages gives the bound in the theorem. Every term decreases exponentially in $n$. **Q.E.D.**

**Patterns 5 and 13.** These are patterns 10 and 11 with $y_1$ and $y_2$ swapped. So the same construction works with the roles of $P_1$ and $P_2$ swapped: $P_2=\{v\}$, $P_x$ the other points with an arrow to $v$, and $P_1$ the rest.

## Remarks and checks

**What the result gives.** By Lemma 3.26, a 2-step complete frame (which almost every finite frame is; the thesis's "diameter 2" is too weak, see [logic.md](../logic.md), section 0) fails to validate $\chi_{\mathcal F}$ exactly when $\mathcal F$ is a p-morphic image of it. So for these five frames $\chi_{\mathcal F}$ is almost surely not valid. They contribute no new elements of $ML^{as}$. What the theorem adds is that the classification of the sixteen 3-point frames with a central point is now complete:

| Patterns | $\mathcal F$-partition | $\chi_{\mathcal F}$ | Proof |
|---|---|---|---|
| 0, 2, 3, 4, 6, 7, 12, 14 | almost surely absent | almost surely valid | [Theorem 3](003-frames-with-kernel.md) |
| 1, 8 | almost surely absent | almost surely valid | [Theorem 5](005-k5-absent.md) |
| 9 | almost surely absent | almost surely valid | [Theorem 7](007-k9-absent.md) |
| 5, 10, 11, 13, 15 | almost surely present | almost surely not valid | this theorem |

This matches the experimental split in the Appendix: these five are exactly the patterns whose expected number of partitions does not tend to $0$ and that do not map onto $F_2$ (see the remarks to [Theorem 3](003-frames-with-kernel.md)).

(*Added 11 December 2026:* the anchor construction, [Lemma 10](010-anchor-construction.md), generalises this construction to frames of any size; at three points it gives exactly these five present frames and none of the others.)

**Why a single point works.** In patterns 10 and 11 the only forbidden arrows end in $y_1$. Making $P_1$ a single point turns "no forbidden arrows" from a condition on many arrows, which is unlikely, into a definition. In the other eleven frames this fails: for example, every frame that maps onto $F_2$ forces the preimage of $y$ to be a kernel, and a kernel needs about $\log_{1/q} n$ points, so it cannot be chosen as one point.

**An alternative route through first-order logic.** For patterns 10 and 11, the sentence "there is a point $v$ such that the clusters of step 2 form an $\mathcal F$-partition" is first-order, and every requirement in it says that some point has a successor with prescribed arrows to and from $v$. It should therefore follow from extension axioms, and hence hold almost surely by the first-order zero-one law of chapter 2. I have not checked that the thesis's extension axioms, as stated, cover loops in the required way, so the direct proof above is the one relied on here. For pattern 15 the statement is not first-order in the same way (the clusters are fixed thirds), but the direct proof is a single union bound.

**Checks.** For $p=\tfrac12$ the construction was simulated with 2000 random frames for each $n$ and pattern:

| $n$ | pattern 10: failure rate / bound | pattern 11: failure rate / bound | pattern 15: failure rate / bound |
|---|---|---|---|
| 10 | 0.72 / $\geq 1$ | 0.74 / $\geq 1$ | 0.97 / $\geq 1$ |
| 20 | 0.14 / $\geq 1$ | 0.15 / $\geq 1$ | 0.51 / 0.94 |
| 40 | 0.000 / 0.20 | 0.0005 / 0.20 | 0.015 / 0.015 |
| 80 | 0.000 / $4.7\times10^{-4}$ | 0.000 / $4.7\times10^{-4}$ | 0.000 / $4\times10^{-6}$ |

At $n=1000$ the bounds are $1.2\times10^{-54}$ for patterns 10 and 11 and $1.7\times10^{-97}$ for pattern 15. The simulated construction is deliberately crude (it uses a single partition out of very many), so its failure rate at small $n$ is only an upper bound on the true probability that no partition exists.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S008`, `S008_exactly` (`Maths/Statements/S008.lean`, `Maths/Random/S008Anchor.lean`), for every 0 < p < 1, with an exponentially small bound (not the book's rate): exactly the five frames 5, 10, 11, 13, 15 have an anchor set (`decide`). No error found. Only the standard axioms; the Lean statement was read by the author.
