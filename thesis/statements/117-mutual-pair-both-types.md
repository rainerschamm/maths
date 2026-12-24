# Theorem 117: A mutual pair with both fourth points (class 20905711)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 20905711 has the absent arrows 15, 24, 42, 53, 54 and all loops. With $r=y_2$, $q'=y_4$, $t=y_5$, $w=y_3$ and $b=y_1$: the points $r,q'$ have no arrows between them, $t$ has no arrow to $q'$, $t$ has no arrow to $w$ (as in frame 40699, type B of [Theorem 79](079-mutual-pair-frames-present.md)), and $b$ has no arrow to $t$ (as the fourth point of frame 46973, type A). So

$$
N_r=\{q'\},\qquad N_{q'}=\{r,t\},\qquad N_t=\{b\},\qquad N_w=\{t\},\qquad N_b=\emptyset,
$$

and by [Lemma 38](038-set-equations.md), with $R,Q,T,V,B$ the clusters of $r,q',t,w,b$, a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad Z(T)=B,\qquad Z(V)=T,\qquad Z(B)=Z(A)=\emptyset .
$$

Deleting $b$ gives frame 40699 and deleting $w$ gives frame 46973.

**Theorem 117.** For $p=\tfrac12$, class 20905711 is present.

The proof is that of Theorem 79 with the requirements of both types, and [Lemma 116](116-coinciding-arrows-five-sets.md) in place of Lemma 80. The changes are listed below. Notation as there: $q=\frac12$, $L=\log_2n$, and $q$ also denotes the size of $Q$.

### Sizes and configurations

$r$, $q=r-1$, $\rho$, $\varsigma=2\rho$ are as in Theorem 79; $t$ is as there for type A, the smallest integer with $\tau=n2^{-t}\le\sqrt2\,L$ (so $t=r$ and $\tau=\rho$); and $v=\lceil L\rceil$, $\nu=n2^{-v}\in(\frac12,1]$. All sizes lie between $L-\log_2L-2$ and $M=L+1$, and each of $2^{-r},2^{-q},2^{-t},2^{-v}$ is at most $3L/n$.

A **configuration** is a tuple $\omega=(R,Q,T,V,B)$ of disjoint sets of sizes $r,q,t,v,v$; $\mathcal U$ is their union, $s=r+q+t+2v$, and $O$ the set of the other points. $G_\omega$ is the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, from $T$ to $Q$, from $B$ to $T$, or from $T$ to $V$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point outside $B$ sends an arrow into $T$;
- (d4) every point outside $T$ sends an arrow into $V$, and every point sends an arrow into $B$;
- (d5) every point of $O$ receives an arrow from $T$.

**The probability of one configuration.** Sort the arrows by the set in which they end: $R$, $Q$, $T$, $V$, $B$ (subject to (f) and to (d1) to (d4)), and $O$ (subject to (d5) for the arrows from $T$). These are disjoint sets of arrows, so

$$
\pi=P(G_\omega)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n-v}(1-2^{-v})^{n-t}(1-2^{-v})^{n}(1-2^{-t})^{n-s},\qquad F=2rq+tq+2tv .
$$

$E[W]=N\pi$ with $N=\dfrac{n!}{r!\,q!\,t!\,v!^{2}\,(n-s)!}$.

**$R$ determines the configuration.** If $G_\omega$ holds, then $Q=Z(R)$ and $T=Z(Q)\setminus R$ as in Theorem 79; $B=Z(T)$ by (f) and (d3); and $V$ is the set of points outside $R\cup Q\cup T\cup B$ that receive no arrow from $T$, by (f) and (d5).

**A good configuration gives a partition.** (f) and (d1) to (d4) give the equations above; with probability tending to $1$ every point has more than $n/4$ successors, and then every point sends an arrow into $A=O$, because $|\mathcal U|\le5M$.

### Step 1: the expected number

**Claim.** $E[W]\ge e^{L}$ for large $n$.

As in Theorem 79, with $n^{v}2^{-tv}=\tau^{v}$ once for $V$ and once for $B$, a factor $e^{-\tau}$ from (d3) and one from (d5):

$$
E[W]\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\binom{r+t}r\cdot\Big(\frac{\tau^{v}e^{-\tau}}{v!}\Big)^{2}.
$$

The first three factors are bounded as there ($r=t$). The last factor is the square of the type A factor of Theorem 79: with $\tau=\tau'L$, $\tau'\in(\frac1{\sqrt2},\sqrt2]$, it is at least $L^{-C_1}\exp\big(2L(1+\ln\tau'-\tau')\big)\ge L^{-C_1}e^{-0.136L}$. The exponents add up to at least $2\ln2-0.068-0.136-0.136=1.046$.

### Step 2: the second moment

Near, swapped and far pairs are defined as in Theorem 79 (with the cells of Lemma 116), and $R$ determines the configuration, so the reduction is the same.

**The far pairs.**

- *One pair.* A point $y\notin\mathcal U\cup\mathcal U'$ has six requirements for $\omega$: an arrow into each of $R,Q,T,V,B$, and an arrow from $T$. With $e_0=P(E_y)$, $\pi\ge2^{-F}e_0^{\,n}$. The bound for $P(\neg E_y\wedge\neg E'_y)$ is that of Theorem 79 for type B with one more set: the sum runs over the 25 pairs of sets into which $y$ has to send an arrow and the pair $T,T'$, and failures in opposite directions give $C_3L^{2}/n^{2}$. A *large overlap* is defined with the five sets. Then (1) of Theorem 79 holds, with $\Lambda$ as in Lemma 116.
- *Counting.* The number of $\omega'$ with given numbers in the 25 cells, of sum $a$, is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$, as there.
- *Summing.* By Lemma 116 the two alternatives are those of Lemma 80. With $a\le5M$ the second gives $(2M^{2})^{5M}2^{-M^{2}/8}e^{C_4L}\le n^{-L/9}$. There are at most $(a+1)^{25}$ patterns with a given $a$ and at most $(5M+1)^{25}$ in all. So the far pairs with $a\ge1$ contribute $o(E[W]^{2})$, and those with $a=0$ at most $(1+o(1))E[W]^{2}$.

**The device.** Unchanged, with at most six requirements for each point of $U$.

**The near pairs.** As there. The arrows of (N1) and (N2) are arrows between $Q$ and points outside $R$, between $R$ and points outside $Q$, and at points of $O$. The forbidden arrows of $\omega$ that end in $Q$ begin in $R$ or $T$, those that begin in $Q$ end in $R$, and those that begin or end in $R$ end or begin in $Q$; the two further forbidden pairs $B\to T$ and $T\to V$ do not touch $Q$ or $R$. So the factors $\gamma_z$, $\gamma'_y$ are unchanged. In the sum over $J'$ the number of points outside $O$ is at most $5M$, and $5M\cdot4^{m}\le n$. The near pairs contribute at most $27L^{3}n^{-1}E[W]$.

**The swapped pairs.** As there, with $y\in Q\cup V\cup B$ in place of $y\in Q\cup V$ in (W2) and in $\gamma''_y$: arrows between $Q$ and $B$ are not forbidden. That is at most $3M$ points instead of $2M$, and the bound $\frac1{j!}\big(3L^{2}2^{m'}/n\big)^{j}$ for the sum over $J'$ still holds, because $t\,2^{-(r-m')}\le1.5L^{2}2^{m'}/n$, $n4^{-r}\le2L^{2}/n\le L^{2}2^{m'}/n$ and $3M4^{-(r-m')}$ is of smaller order. The swapped pairs contribute at most $17L^{3}n^{-1}E[W]$.

Hence $E[W^{2}]\le(1+o(1))E[W]^{2}+(1+o(1))E[W]$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** As a list of changes to Theorem 79; that proof is written out in full there. Lemma 116 is complete.
- **Why the expected number is larger than for frame 40699.** In type B alone, $Z(T)$ must be empty, which costs $e^{-\tau}$ and pushes $\tau$ down to about $L/2$, where the set $V$ of $L$ points without an arrow from $T$ is unlikely (exponent $-0.761$). Here $Z(T)=B$ must have about $L$ points, which is typical for $\tau\approx L$, and so is $V$.
- **The exact expected number.** $\ln E[W]=\ln(N\pi)$ from the formulas above, at 5000 positions of $n$ in a period of $L$ (the referee's computation; the smallest value is at the size where $r$ changes, near fractional part $0.82$ to $0.88$ of $L$): the smallest value is about $-6.0$, $11.4$, $49.7$, $129.7$, $293.5$, $624.8$ at $L\approx20,40,80,160,320,640$, and the largest $8.3$, $33.1$, $85.5$, $193.4$, $412.1$, $852.7$. So $E[W]>1$ at all sizes from about $L=26.2$, and the claim $E[W]\ge e^{L}$ holds at all sizes only from about $L=1017$ (at $L\approx640$ the smallest value is still $0.975L$). The bound $n^{-L/9}$ for the far pairs takes effect later still. Nothing was simulated.
- **The classifier.** `CentralFrames.mutualPairBoth` recognises the class (status MOMENT).
- *Added 11 December 2026:* **Contained in later theorems.** [Theorem 118](118-mutual-pair-and-typed-points.md) contains this theorem (class 20905711 satisfies its hypotheses, with another construction), and the class also satisfies [Theorem 191](191-determined-schemes-with-a-pair-root.md) (the classifier predicate `DeterminedSchemes.theorem191` accepts it). The rule is kept, placed before both, so the class keeps its status by this theorem.
- Checked by a second AI session, not reviewed by a person. It carried the changes through the proof of Theorem 79 line by line, decided again for (N1), (N2), (W1), (W2) which arrows are forbidden with the five forbidden pairs, and found no gap; it confirmed that no absence rule of the classifier holds for the class. It corrected two figures in the remark on the exact expected number (my grid of 200 positions missed the smallest values, and $E[W]>1$ holds from about $L=27$, not from just above $20$).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: as Theorem 115, with the five forbidden pairs and (d5); the arrows of (d5) end in $O$ and are disjoint from the rest, and the device $G^{-U}$ also drops the incoming (d5) of the points of $U\cap O$ (in all $6\cdot5M=30M$ requirements, against $25M$ in Theorem 79; harmless).
- *Lean (24 December 2026)*: the class 20905711 is verified present at p = 1/2 as the (Z, D) example of [Theorem 118](118-mutual-pair-and-typed-points.md) (`Modal.Random.S118_six`, `lean/Maths/Statements/S118.lean`); the proof written here is not verified in Lean. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
