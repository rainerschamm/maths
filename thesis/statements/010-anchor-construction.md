# Lemma 10: The anchor construction

*Formerly Lemma 2 of four-point-frames.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

This generalises the construction in [Theorem 8](008-three-point-present.md).

**Lemma 10.** *Let $\mathcal F$ have central point $x$. Suppose there is a set $S$ of non-central points (possibly empty), with complement $B$ ($x\in B$), such that:*

- *(A1) all arrows among the points of $B$ are present in $\mathcal F$ (loops included);*
- *(A2) for every vector $a\in\{0,1\}^S$ there is a "covering" point $c_a\in B$ with $c_a\to s$ exactly when $a_s=1$, and $s\to c_a$ for every $s\in S$.*

*Then a random frame almost surely has an $\mathcal F$-partition. For $p=\tfrac12$, the probability that it has none is at most*

$$
(1-2^{-r^{2}})^{\lfloor\sqrt n\rfloor}+4^{r}e^{-c n}+n m\,q^{\,n/(4m4^{r})-1}
$$

*for large $n$, where $r=|S|$, $m$ is the number of points of $\mathcal F$, and $c>0$ depends only on $r$. For other $p$ the same proof works with $2^{-1}$ replaced by $\min(p,q)$.*

In words: each anchor $s\in S$ becomes a single point $v_s$. Every other point is sorted by its arrows to and from the anchors. Condition (A2) guarantees that every point fits somewhere.

*Proof.* Reveal the random frame $\mathcal G$ in three stages.

**Stage 1 (choose the anchors).** Let $D$ be the first $r\lfloor\sqrt n\rfloor$ points, split into $\lfloor\sqrt n\rfloor$ blocks of $r$ points. Reveal all arrows inside $D$. Take the first block whose induced subframe matches $\mathcal F$ restricted to $S$ under a fixed bijection, loops included, and call its points $v_s$. Each block matches with probability at least $\min(p,q)^{r^2}$. So this fails with probability at most $(1-\min(p,q)^{r^2})^{\lfloor\sqrt n\rfloor}$, which is the first term for $p=\tfrac12$.

**Stage 2 (sort the other points).** Reveal all arrows between anchors and non-anchors. A non-anchor $w$ has the *type* $(a,b)\in\{0,1\}^S\times\{0,1\}^S$, where $a_s=[w\to v_s]$ and $b_s=[v_s\to w]$. Write $f(c,d)=1$ if $c\to d$ in $\mathcal F$ and $f(c,d)=0$ otherwise. Call $w$ *compatible* with $c\in B$ if $a_s=f(c,s)$ and $b_s\le f(s,c)$ for all $s$. The covering point $c_a$ is compatible with every type whose first part is $a$, so every point has at least one compatible cluster. Put $P_s=\{v_s\}$. Within each type, deal the points outside $D$ round-robin to the compatible clusters, and put the points in $D$ into any compatible cluster.

For points outside $D$, the anchor arrows were not revealed in stage 1. So each such point has each type independently with probability at least $\min(p,q)^{2r}$. By Hoeffding's inequality, outside an event of probability at most $4^re^{-cn}$, every type has at least $n\min(p,q)^{2r}/2$ points outside $D$. Then every $P_c$ ($c\in B$) receives at least $n/(4m4^r)$ points outside $D$ (taking $p=\tfrac12$, for large $n$). It also receives at least one point of each type that is compatible with it.

**Stage 3 (all other arrows).** Every requirement of Definition 3.31 now holds by construction, except "every point of $P_c$ has a successor in $P_{c'}$" for $c,c'\in B$:

- *anchor to anchor:* exact by stage 1;
- *$c\to s$:* $w\in P_c$ has $w\to v_s$ exactly when $f(c,s)=1$, by compatibility;
- *$s\to c$ forbidden:* compatibility gives $b_s=0$, so there is no arrow;
- *$s\to c$ required:* $P_c$ contains a point of type $(f(c,\cdot),e_s)$, which is compatible with $c$. That point receives an arrow from $v_s$.

For the remaining requirement, (A1) says it is required for all $c,c'\in B$. A point $w$ needs an arrow to some $z\in P_{c'}\setminus D$ with $z\ne w$. These arrows join two non-anchors, $z\notin D$ and $z\neq w$, so stages 1 and 2 never revealed them. The clusters depend only on stages 1 and 2. So, conditionally, the arrows are independent and

$$
P(w\text{ has no successor in }P_{c'}\setminus(D\cup\{w\}))\le q^{\,n/(4m4^r)-1}.
$$

A union bound over the $n$ points and $m$ clusters gives the last term. **Q.E.D.**

**Checks against the 3-point case.** For pattern 15, $S=\emptyset$ and (A2) is trivial. For pattern 10, $S=\{y_1\}$: the covering points are $x$ (for $a=1$) and $y_2$ (for $a=0$). Patterns 5, 11 and 13 work the same way. Lemma 10 reproduces exactly the five "present" 3-point frames and none of the others.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$. Precisions: in stage 3 the union bound runs over the points that are not anchors (the arrows from an anchor were revealed in stage 2; the requirements of the anchors are covered by the bullet on required arrows $s\to c$); in the explicit bound for $p\ne\frac12$ the factor $4^r$ becomes $\min(p,q)^{-2r}$ in the last term too, and $c$ depends on $p$; $m$ here counts all points of the frame. `CentralFrames.anchors` tests exactly (A1) and (A2).
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S010`, `S010_bound`, `S010_chi` (`Maths/Statements/S008.lean`, `Maths/Random/S008Anchor.lean`), for every 0 < p < 1, with an exponentially small bound; no central point needed; the classifier's ANCHOR test is exactly the hypothesis (by reading). No error found. Only the standard axioms; the Lean statement was read by the author.
