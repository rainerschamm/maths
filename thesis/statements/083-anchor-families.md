# Theorem 83: The anchor theorems for frames with further points

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for frames with six and more points. [Index and notation](README.md).*

[Theorem 64](064-anchor-with-seed.md) and [Theorem 73](073-present-at-exceptional-sizes.md) are stated for frames with exactly four non-central points $y,h,s,c$. In both, the cluster of $y$ is a single point $v$, the anchor. As in [Theorem 58](058-anchored-out-seed.md), further points are harmless as long as they are complete among themselves and towards $h,s,c$; their arrows to and from $y$ may be anything, because the anchor divides the points into four cells and each further point takes its cluster from the cell that suits it.

**Theorem 83.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c$ and $b_1,\dots,b_r$ ($r\ge0$) such that

- $h$ is a host for $y$;
- among the points other than $y$, the only absent arrows are $c\to s$ and the loop at $s$.

The loop at $y$ and the arrows between $y$ and the points $s$, $c$, $b_i$ are restricted only as follows.

- **(a)** If $y$ has arrows to $s$ and to $c$, then $\mathcal F$ is present.
- **(b)** If $y$ has an arrow to $c$ and none to $s$, and $c$ has no arrow to $y$, then the probability of an $\mathcal F$-partition tends to $1$ along every sequence of sizes as in Theorem 73, and to $0$ along a set of sizes of density $1$. So $\mathcal F$ is oscillating.

For $r=0$, (a) is Theorem 64 and (b) is Theorem 73 with [Corollary 74](074-oscillating-at-half.md).

*Proof.* The sets of [Lemma 38](038-set-equations.md) for the old points are as before, except that $N_y$ now also contains the $b_i$ that have no arrow to $y$; and $N_{b_i}$ is $\{y\}$ if $y$ has no arrow to $b_i$, and empty otherwise.

*The count.* Configurations $\omega=(v,S,C)$, the events $H_\omega$ and the number $W$ are defined exactly as in Theorem 64 for (a) and as in Theorem 73 for (b). They do not mention the points $b_i$. So $P(W=0)\to0$ as proved there (in case (b) along the sequence of sizes considered).

*From a configuration to a partition.* Fix, before looking at any arrow, blocks $W_0,\dots,W_r$ of at least $\lfloor n/(r+1)\rfloor$ points. For a point $v$ let $\mathrm{Pre}(v)$ and $\mathrm{Zv}(v)$ be as in Theorem 64, and let $\mathrm{Dv}(v)$ be the set of points other than $v$ that receive no arrow from $v$. These divide the points other than $v$ into four **cells**: in $\mathrm{Pre}$ or $\mathrm{Zv}$, and in $\mathrm{Dv}$ or not. Let $E_*^{+}$ be the event that for every point $v$, every cell of $v$ and every block $W_i$: every point other than $v$ has at least $10L$ successors in the part of the cell that lies in $W_i$ (so that part has at least $10L$ points). For points $w\ne v$ and $z\notin\{v,w\}$ the arrows $w\to z$, $z\to v$, $v\to z$ are different arrows, so the number of successors of $w$ in a given cell and block is binomial with at least $\lfloor n/(r+1)\rfloor-2$ trials and success probability $\frac18$. Hence $P(\neg E_*^{+})\to0$.

Suppose $E_*^{+}$ and $H_\omega$ hold, and let $T=S\cup C$. For each $i$ let the cell of $b_i$ be: in $\mathrm{Pre}(v)$ if $b_i$ has an arrow to $y$ and in $\mathrm{Zv}(v)$ if not; in $\mathrm{Dv}(v)$ if $y$ has no arrow to $b_i$ and outside it if $y$ has one. Put

$$
P_{b_i}=\big(W_i\cap\text{cell of }b_i\big)\setminus T,\qquad A=\mathrm{Pre}(v)\setminus\big(T\cup\textstyle\bigcup_iP_{b_i}\big),\qquad P_h=\mathrm{Zv}(v)\setminus\big(T\cup\textstyle\bigcup_iP_{b_i}\big),
$$

and $P_y=\{v\}$, $P_s=S$, $P_c=C$ as before. These sets cover all points and are disjoint. We check Lemma 38.

- *$Z(P_{b_i})$.* Every point other than $v$ sends an arrow into $P_{b_i}$, by $E_*^{+}$ and $|T|<5L$; and $P_{b_i}$ has at least $5L$ points. The point $v$ sends none if the cell lies in $\mathrm{Dv}(v)$ and sends one to every point of it otherwise. So $Z(P_{b_i})$ is $\{v\}$ or empty, as $N_{b_i}$ requires.
- *$Z(A)$ and $Z(P_h)$.* $A$ contains the two cells in $\mathrm{Pre}(v)$ inside $W_0$, less $T$, and $P_h$ the two cells in $\mathrm{Zv}(v)$ inside $W_0$, less $T$. Each contains a cell outside $\mathrm{Dv}(v)$, to whose points $v$ sends arrows; and every other point sends an arrow into them by $E_*^{+}$. So both are empty, as required ($y$ has arrows to $x$ and to its host $h$).
- *$Z(\{v\})$.* The points that send no arrow to $v$ are those of $\mathrm{Zv}(v)$, and $v$ itself iff it has no loop. $\mathrm{Zv}(v)$ consists of $P_h$, of the $P_{b_i}$ with $b_i\in N_y$, and of $S$ and $C$ as far as $H_\omega$ prescribes. This is $\bigcup_{t\in N_y}P_t$.
- *$Z(S)$ and $Z(C)$.* These are as in Theorem 64, respectively 73: $H_\omega$ asks every point outside $T$ (in case (b): outside $T\cup\{v\}$) to send an arrow into $S$, and every point to send one into $C$. The points of the clusters $P_{b_i}$ are among them, as they must be, since $b_i$ has arrows to $s$ and to $c$.

So this is an $\mathcal F$-partition. This proves (a) and the first half of (b).

*The second half of (b).* The hypotheses of [Theorem 71](071-almost-absent.md) hold for $\mathcal F$: $s$ has no loop; $N_s=\{s,c,y\}$, because $h$ and the $b_i$ have arrows to $s$; $N_c=\emptyset$; and $c$ has no arrow to $y$. So by [Corollary 72](072-almost-absent-density.md) the probability of an $\mathcal F$-partition tends to $0$ along a set of sizes of density $1$. **Q.E.D.**

## Remarks and checks

- **Simulation.** For the six-point frames with one further point $b$, in each of the four cases for the arrows between $b$ and $y$, the construction was carried out on random frames with $n=128$ and the result verified with the direct test of the definition. In case (a) a partition was found in $22$ to $31$ of $40$ frames (for the five-point frames of Theorem 64 it is about $37$ of $50$ at this size). In case (b) the mean number of partitions found was $0.10$ to $0.20$, as for the five-point frames of Theorem 73, where the expected number is $0.18$.
- **How many frames.** With $r$ further points there are $2\cdot2^{2}\cdot4^{r}$ frames in case (a) (the loop at $y$, the arrows $s\to y$ and $c\to y$, and two arrows for each $b_i$) and $2\cdot2\cdot4^{r}$ in case (b), before identifying frames that differ by a relabelling of the $b_i$.
- **In the classifier.** `CentralFrames.anchorSeed` and `CentralFrames.oscillating` check these hypotheses for frames of any size.
- **The restriction on the further points.** A point $b$ that has no arrow to $s$, or none from $c$, changes the count itself, and the proofs of Theorems 64 and 73 would have to be redone.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $p=\frac12$: part (b) as Theorems 71 and 73 (every equation of Lemma 38 for the construction with cells and blocks; planted test 60 of 60 on six six-point classes), part (a) given Theorem 64. The blocks $W_0,\dots,W_r$ are meant disjoint. The classifier rules `oscillating` and `anchorSeed` are `anchorFamily` for any number of points, i.e. parts (b) and (a) of this theorem; they accept exactly the 4 five-point and 16 six-point classes of (b), and 26 six-point classes have the status MOMENT by (a).
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S083a`, `S083b` (`Maths/Statements/S083.lean`, `Maths/Random/S083Part*.lean`), at p = 1/2, the limit only: (a) present, (b) oscillating, with blocks the residue classes. The anchor's own successors need the argument via the cells outside Dv(v), since E_*⁺ speaks only of other points. **Not verified:** that the examples are exactly the classifier's 26 and 16 classes. No error found. Only the standard axioms; the Lean statement was read by the author.
