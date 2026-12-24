# Theorem 115: Frame 46973 with its last point doubled (class 24625019)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 24625019 has the absent arrows 13, 23, 35, 45, 54 and all loops. With $r=y_4$, $q'=y_5$, $t=y_3$ and $w_1=y_1$, $w_2=y_2$ it is frame 46973 of [Theorem 79](079-mutual-pair-frames-present.md) (type A) with the point $w$ replaced by two points that have the same arrows: $N_r=\{q'\}$, $N_{q'}=\{r,t\}$, $N_t=\{w_1,w_2\}$, $N_{w_1}=N_{w_2}=\emptyset$. By [Lemma 38](038-set-equations.md) a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad Z(T)=V_1\cup V_2,\qquad Z(V_1)=Z(V_2)=Z(A)=\emptyset .
$$

In Theorem 79 the cluster $V=Z(T)$ has about $L$ points, just enough for every point to send an arrow into it. It cannot be divided in two. Here $Z(T)$ must have about $2L$ points, so $T$ has one point fewer; everything else is as there.

**Theorem 115.** For $p=\tfrac12$, class 24625019 is present.

The proof is that of Theorem 79, type A, with the changes listed below. Notation as there: $q=\frac12$, $L=\log_2n$, and $q$ also denotes the size of $Q$.

### Sizes and configurations

$r$, $q=r-1$, $\rho$, $\varsigma=2\rho$ and $v=\lceil L\rceil$, $\nu=n2^{-v}$ are as in Theorem 79. **Change:** $t$ is the smallest integer with $\tau:=n2^{-t}\le2\sqrt2\,L$; so $t=q$ and $\tau=\varsigma\in(\sqrt2L,2\sqrt2L]$. The sizes $r,q,t,v$ still lie between $L-\log_2L-2$ and $M=L+1$, and each of $2^{-r},2^{-q},2^{-t},2^{-v}$ is at most $3L/n$.

A **configuration** is a tuple $\omega=(R,Q,T,V)$ of disjoint sets of sizes $r,q,t$ and $2v$. $V_1$ is the set of the first $v$ points of $V$ (in the order of the points) and $V_2=V\setminus V_1$. $\mathcal U$ is the union, $s=r+q+t+2v$, and $O$ the set of the other points. $G_\omega$ is the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, from $T$ to $Q$, or from $V$ to $T$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point outside $V$ sends an arrow into $T$;
- (d4) every point sends an arrow into $V_1$ and an arrow into $V_2$.

Sorting the arrows by the set in which they end ($R$, $Q$, $T$, $V_1$, $V_2$) shows as before that the requirements concern disjoint sets of arrows, and

$$
\pi=P(G_\omega)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n-2v}(1-2^{-v})^{2n},\qquad F=2rq+tq+2tv .
$$

$E[W]=N\pi$ with $N=\dfrac{n!}{r!\,q!\,t!\,(2v)!\,(n-s)!}$.

*$R$ determines the configuration:* $Q=Z(R)$, $T=Z(Q)\setminus R$, $V=Z(T)$, as in Theorem 79. *A good configuration gives a partition:* (f) and (d1) to (d4) give the equations above, and every point sends an arrow into $A=O$ because $|\mathcal U|\le5M$.

### Step 1: the expected number

**Claim.** $E[W]\ge e^{L}$ for large $n$.

As in Theorem 79, with $n^{2v}2^{-2tv}=\tau^{2v}$ and $(1-2^{-v})^{2n}\ge\frac14e^{-2\nu}\ge\frac14e^{-2}$:

$$
E[W]\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\binom{r+t}r\cdot\frac{\tau^{2v}e^{-\tau}}{(2v)!}.
$$

The first three factors are bounded as there ($r$ and $t$ still differ by at most $1$: $r=t+1$). For the last, write $\tau=\tau'L$ with $\tau'\in(\sqrt2,2\sqrt2]$; since $2L\le2v\le2L+2$ and $e\tau'/2>1$,

$$
\frac{\tau^{2v}e^{-\tau}}{(2v)!}\ge L^{-C_1}\exp\big(L\,(2-\tau'+2\ln\tfrac{\tau'}2)\big)\ge L^{-C_1}e^{-0.136L},
$$

the same function as in the second factor. The exponents add up to at least $2\ln2-0.068-0.136-0.136=1.046$.

### Step 2: the second moment

Near, swapped and far pairs are defined as in Theorem 79, and $R$ determines the configuration, so the reduction is the same.

**Lemma 80 with a larger $V$.** [Lemma 80](080-coinciding-arrows-mutual-pair.md), type A, holds for configurations in which $R,Q,T,R',Q',T'$ have at most $M$ points and $V,V'$ have any size. Its proof writes $Ma-\Lambda$ as a sum, over the 16 cells, of the cell times a bracket; the brackets are $M$ minus one of the cells $\alpha,\xi,a_1,b_1,c,d,e,f,\eta$, none of which is a cell of $V$ or $V'$; so every bracket is non-negative as before, and cases 1 and 2 use only bounds on those nine cells. Here the forbidden pairs are those of type A with $V=V_1\cup V_2$, and $\Lambda$ is the number of arrows forbidden for both configurations.

**The far pairs.** Three changes.

- *One pair.* A point $y\notin\mathcal U\cup\mathcal U'$ has five requirements for $\omega$: an arrow into each of $R,Q,T,V_1,V_2$. With $e_0=P(E_y)$, again $\pi\ge2^{-F}e_0^{\,n}$. The sum in the bound for $P(\neg E_y\wedge\neg E'_y)$ runs over the 25 pairs of these sets; each of the five sets has at most $M$ points and $n2^{-|X|}\le3L$ (for $V_1,V_2$: $\nu\le1$), so each term is at most $\frac{3L}n2^{-(|X'|-|X\cap X'|)}$ as before. A *large overlap* is defined with $X\in\{R,Q,T,V_1,V_2\}$ and $X'$ likewise. Then (1) of Theorem 79 holds.
- *Counting.* A set of $\omega$ or $\omega'$ has at most $2M$ points. So the number of $\omega'$ with given cells of sum $a$ is at most $(1+o(1))\,N\,(4M^{2}/n)^{a}$.
- *Summing.* With $4M^{2}$ in place of $M^{2}$ and $a\le5M$: the first alternative gives $\big(8M^{2}n^{-1/4}\big)^{a}\Delta$, the second $(8M^{2})^{5M}2^{-M^{2}/8}e^{C_4L}\le n^{-L/9}$. A large overlap still has more than $L/3$ points, all counted in $a$, and the number of patterns is at most $(5M+1)^{16}$. So the far pairs with $a\ge1$ contribute $o(E[W]^{2})$ and those with $a=0$ at most $(1+o(1))E[W]^{2}$.

**The device.** Unchanged, with $U$ of at most $5M$ points and five requirements for each point.

**The near pairs.** The forbidden arrows of $\omega$ that are named there are the same: an arrow from $z\in M'$ to $K\subseteq Q$ is forbidden only if $z\in T$; arrows between $J'$ and $R$ only for points of $Q$. (The forbidden arrows from $V$ end in $T$.) In the sum over $J'$ the number of points outside $O$ is at most $5M$ instead of $4M$, and $5M\cdot4^{m}\le n$ for $m<L/4$. In the sum over $M'$, $t\varsigma+\varsigma^{2}\le13L^{2}$ holds because $t\le M$. So the near pairs contribute at most $27L^{3}n^{-1}E[W]$.

**The swapped pairs.** Arrows between $Q$ and $V$ are still not forbidden, so (W1), (W2) and the factors $\gamma''_y$ are as there, with $y\in Q\cup V$ for at most $3M$ points instead of $2M$; the bound $\frac1{j!}\big(3L^{2}2^{m'}/n\big)^{j}$ for the sum over $J'$ still holds, because $t\,2^{-(r-m')}\le1.5L^{2}2^{m'}/n$, $n4^{-r}\le2L^{2}/n\le L^{2}2^{m'}/n$ and $3M4^{-(r-m')}$ is of smaller order. So the swapped pairs contribute at most $17L^{3}n^{-1}E[W]$.

Hence $E[W^{2}]\le(1+o(1))E[W]^{2}+(1+o(1))E[W]$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** As a list of changes to Theorem 79; that proof is written out in full there.
- **More copies.** With $k$ points in place of $w$, $t$ would be chosen with $\tau\approx kL$ up to a factor $\sqrt2$; the last factor then has exponent at least $-0.068k$ and the binomial factor stays $4^{L}$ up to powers of $L$, so the expected number still grows for small $k$; the proof has not been written for $k>2$. Frame 40699 (type B) with $w$ doubled has not been looked at.
- **The exact expected number.** $\ln E[W]=\ln(N\pi)$, computed from the formulas above, is $8.9$, $32.5$, $81.6$, $181.4$, $382.7$ at $L=20,40,80,160,320$; for frame 46973 itself the same computation gives $11.4$, $35.4$, $85.3$, $186.9$, $392.0$. These are not the worst positions of $n$. The smallest value over a period of $L$ (near fractional part $0.83$) is $-5.2$, $12.7$, $51.3$, $131.7$, $295.9$, $627.6$ at $L\approx20,40,80,160,320,640$ (the referee's computation). So $E[W]>1$ at all sizes from about $L=25$, and the claim $E[W]\ge e^{L}$ holds at all sizes only from about $L=942$. Nothing was simulated.
- **The classifier.** `CentralFrames.mutualPairDoubled` recognises the class (status MOMENT).
- *Added 11 December 2026:* **Contained in later theorems.** [Theorem 118](118-mutual-pair-and-typed-points.md) contains this theorem (class 24625019 satisfies its hypotheses, with another construction), and the class also satisfies [Theorem 191](191-determined-schemes-with-a-pair-root.md) (the classifier predicate `DeterminedSchemes.theorem191` accepts it). The rule is kept, placed before both, so the class keeps its status by this theorem.
- Checked by a second AI session, not reviewed by a person. It carried the changes through the proof of Theorem 79 line by line and found no error or gap; it tested Lemma 80 with $|V|=|V'|=2M$ arrow by arrow on about 28,000 random far pairs without a failure, and confirmed that no absence rule of the classifier holds for the class. It corrected the remark on the exact expected number (an earlier version looked only at integer and half-integer $L$ and said the claim holds from $L=80$).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: every change was carried through the far, near and swapped pairs of Theorem 79. Lemma 80 (type A) with $|V|,|V'|\le2M$ holds because every bracket is $M$ minus a cell among $\alpha,\xi,a_1,b_1,c,d,e,f,\eta$, none of them a cell of $V$ (these cells are at most $M$ since $R,Q,T,R',Q',T'$ have at most $M$ points); tested on 13,633 pairs. The near and swapped arrows were checked by brute force on about 26,000 pairs. The first moment tends to infinity at every position of $n$ (smallest $\ln E/L$: $0.315$, $0.822$, $0.980$, $1.037$, $1.047$ at $L\approx40,160,640,5000,40000$).
- *Lean: verified (24 December 2026), the conclusion only*, in the Lean project [`lean/`](../../lean), `Modal.Random.S115`, `S115_chi` (`Maths/Statements/S115.lean`): class 24625019 is present at p = 1/2 (limit only), as the (Z, Z) example of [Theorem 118](118-mutual-pair-and-typed-points.md), which contains this theorem with another construction. The proof written here (its configurations of five sets, Lemma 80 with a larger V, E W ≥ e^L, the pair bounds) is not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
