# Theorem 128: A seed without a loop, its class, and an independent set that the seed avoids (class 8109819)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 8109819 has the absent arrows 13, 24, 35, 44, 54, 55; the loops at $y_1,y_2,y_3$ are present. Write $s=y_5$, $c=y_3$, $t=y_4$, $w_1=y_1$, $w_2=y_2$: $s$ and $t$ have no loop, $c$ has no arrow to $s$, $s$ has no arrow to $t$, $w_1$ has no arrow to $c$, and $w_2$ has no arrow to $t$. So

$$
N_s=\{s,c\},\qquad N_c=\{w_1\},\qquad N_t=\{t,s,w_2\},\qquad N_{w_1}=N_{w_2}=\emptyset,
$$

and by [Lemma 38](038-set-equations.md), with $S,C,T,V_1,V_2$ the clusters, a partition is a cover with

$$
S\text{ independent},\quad Z(S)=S\cup C,\qquad Z(C)=V_1,\qquad T\text{ independent},\quad Z(T)=T\cup S\cup V_2,\qquad Z(V_1)=Z(V_2)=Z(A)=\emptyset .
$$

This is class 8371963 of [Theorem 124](124-seed-class-and-a-missed-point.md) with the loop at $t$ (there called $r$) removed. In Theorem 124 the cluster of that point is any set of $0.7L$ points that receive no arrow from $S$. Among the at most $3L$ points that receive no arrow from $S$ there is no independent set of that size, so here $T$ is small, about $2\log_2L$ points, and then, as in Theorems [126](126-seed-class-and-a-kernel.md) and [127](127-seed-class-and-an-avoided-set.md), no point may miss both $C$ and $T$, and $T$ is part of the configuration. The proof follows [Theorem 127](127-seed-class-and-an-avoided-set.md); it is simpler in one place, because the conditions on $T$ involve the seed and not the class.

**Theorem 128.** For $p=\tfrac12$, class 8109819 is present.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

The sizes are those of Theorem 126: $k$ the smallest integer with $U:=n2^{-k}\le2\sqrt2\,L$, $c$ the smallest integer with $\mu:=n2^{-c}\le4L$, $y=\lceil2\log_2L\rceil+1$. Put $\alpha:=n2^{-(c+y)}\in(\frac1{2L},\frac2L]$ and $\beta:=U2^{-y}=n2^{-(k+y)}\in(\frac1{3L},\frac{\sqrt2}L]$.

A **configuration** is a triple $\omega=(S,C,T)$ of disjoint sets of sizes $k,c,y$; $\mathcal U$ is their union and $O$ the set of the other points. Its **forbidden pairs** are

$$
S\to S,\qquad C\to S,\qquad S\to T,\qquad T\to T,
$$

with the forbidden arrows defined as in [Theorem 125](125-frame-15831-second-moment.md) (loops included for $S\to S$ and $T\to T$); $F=k^{2}+ck+ky+y^{2}$. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d1) every point outside $S\cup C$ sends an arrow into $S$;
- (d2) every point of $S\cup C\cup T$ sends an arrow into $C$;
- (d3) every point of $C$ sends an arrow into $T$;
- (d4) every point of $O$ sends an arrow into $C\cup T$.

All these arrows end in $\mathcal U$. Sorting them by the set in which they end, and keeping the arrows from $O$ into $C\cup T$ together, shows that the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}(1-2^{-k})^{n-k-c}(1-2^{-c})^{k+c+y}(1-2^{-y})^{c}(1-2^{-(c+y)})^{n-k-c-y}.
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{k!\,c!\,y!\,(n-|\mathcal U|)!}$. If $G_\omega$ holds, then $C=Z(S)\setminus S$ by (f) and (d1): *$S$ determines $C$, but not $T$.*

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{1.25L-C_1\log^{2}L}$.

As in Theorem 126, with $n^{y}2^{-ky-y^{2}}=\beta^{y}$ in place of $\alpha^{y}$: $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$; the four powers of $1-\dots$ in $\pi$ are at least $\frac12e^{-U}$, $1-12L^{2}/n$, $1-1/L$ and $\frac14$; so $E[W'']\ge C_0\,\dfrac{U^{k}}{k!}\cdot\dfrac{U^{c}e^{-U}}{c!}\cdot\dfrac{\beta^{y}}{y!}$. The first two factors are bounded as there, and $\beta^{y}/y!\ge(3L)^{-y}y^{-y}\ge e^{-C\log^{2}L}$.

### Step 2: the second moment of $W''$

Cells $x_{XY'}$, their sum $a$, $i=x_{SS'}$ and $\Lambda$ are as in Theorem 125; a pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** otherwise.

#### A lemma on coinciding forbidden arrows

**Lemma.** If $i\le\frac34M$, then $\Lambda\le\frac45Ma$ for large $n$.

*Proof.* As for the lemmas of Theorems 125 and 127. $\Lambda$ is the sum of the products $x_{XX'}x_{YY'}$ over the 16 pairs of a forbidden pair $X\to Y$ of $\omega$ and one, $X'\to Y'$, of $\omega'$. The *small cells* are the five in the row of $T$ or the column of $T'$; two of them in one row or one column add up to at most $y$. The four products without a small cell are $i^{2}$, $i\,x_{SC'}$, $i\,x_{CS'}$, $i\,x_{CC'}$ (from $S\to S$ and $C\to S$ with $S'\to S'$ and $C'\to S'$); attach $i^{2}$ to $i$ and the others to their second factor. The twelve others:

| forbidden pairs of $\omega$, $\omega'$ | product | attached to |
|---|---|---|
| $S\to S$, $S'\to T'$ | $i\,x_{ST'}$ | $x_{ST'}$ |
| $S\to S$, $T'\to T'$ | $x_{ST'}^{2}$ | $x_{ST'}$ |
| $C\to S$, $S'\to T'$ | $x_{CS'}\,x_{ST'}$ | $x_{CS'}$ |
| $C\to S$, $T'\to T'$ | $x_{CT'}\,x_{ST'}$ | $x_{CT'}$ |
| $S\to T$, $S'\to S'$ | $i\,x_{TS'}$ | $x_{TS'}$ |
| $S\to T$, $C'\to S'$ | $x_{SC'}\,x_{TS'}$ | $x_{SC'}$ |
| $S\to T$, $S'\to T'$ | $i\,x_{TT'}$ | $x_{TT'}$ |
| $S\to T$, $T'\to T'$ | $x_{ST'}\,x_{TT'}$ | $x_{ST'}$ |
| $T\to T$, $S'\to S'$ | $x_{TS'}^{2}$ | $x_{TS'}$ |
| $T\to T$, $C'\to S'$ | $x_{TC'}\,x_{TS'}$ | $x_{TC'}$ |
| $T\to T$, $S'\to T'$ | $x_{TS'}\,x_{TT'}$ | $x_{TS'}$ |
| $T\to T$, $T'\to T'$ | $x_{TT'}^{2}$ | $x_{TT'}$ |

So

$$
\begin{aligned}
Ma-\Lambda={}&i\,(M-i)+x_{SC'}(M-i-x_{TS'})+x_{CS'}(M-i-x_{ST'})+x_{CC'}(M-i)\\
&+x_{ST'}(M-i-x_{ST'}-x_{TT'})+x_{CT'}(M-x_{ST'})+x_{TS'}(M-i-x_{TS'}-x_{TT'})+x_{TC'}(M-x_{TS'})+x_{TT'}(M-i-x_{TT'}).
\end{aligned}
$$

Each of the nine cells occurs once in front of a bracket. Where two small cells are subtracted in one bracket they lie in the column of $T'$ ($x_{ST'},x_{TT'}$) or in the row of $T$ ($x_{TS'},x_{TT'}$). So every bracket is at least $M-i-y\ge\frac14M-y\ge\frac15M$ for large $n$. **Q.E.D.**

#### The far pairs

As in Theorem 127: a point $v\notin\mathcal U\cup\mathcal U'$ has two requirements for $\omega$, an arrow into $S$ and an arrow into $C\cup T$; $e_0=(1-2^{-k})(1-2^{-(c+y)})$; and

$$
\pi\ge2^{-F}e_0^{\,n}(1-2^{-c})^{k+c+y}(1-2^{-y})^{c}\ge(1-2/L)\,2^{-F}e_0^{\,n}.
$$

So (1) of Theorem 125 holds, and with the lemma above the counting and the summing there give: the far pairs contribute at most $(1+o(1))E[W'']^{2}$.

#### The close pairs

Let $i>\frac34M$. For $S'$: $O_S=S'\cap S$, $N_S=S'\setminus S$, $m=|N_S|=k-i<\frac14M$; a point of $N_S$ is of *kind a* if it lies in $O$, and of *kind u* if it lies in $C\cup T$; $A_S,B_S$ are their numbers (the points in $C$ and those in $T$ both count in $B_S$; they get different cost arrows below). For $T'$: $N_T=T'\setminus T$, $j=|N_T|$, and a point $z\in N_T$ is of *kind a* if $z\in O$, of *kind c* if $z\in C$, of *kind s* if $z\in S\setminus S'$; $A_T,B_T,D_T$ are their numbers, and $D_T\le m$.

**$m+j\ge1$**, as in Theorem 126.

Fix $\omega$, $S'$ and $T'$, and let $U_0=\mathcal U\cup S'\cup T'$. We bound the sum of $P(G_\omega\wedge G_{\omega'})$ over the configurations $\omega'=(S',C^{*},T')$.

*The device.* As in Theorem 127: $G^{-}_\omega$ is the event (f), and (d1) for the points outside $U_0$; $P(G^{-}_\omega)\le(1+o(1))\pi$; and $G^{-}_\omega$ concerns only the forbidden arrows of $\omega$ and arrows that begin outside $U_0$ and end in $S$.

*The cost arrows of $S'$.* If $G_{\omega'}$ holds, $S'$ is independent. Take

- for $z\in N_S$ of kind a: the $i$ arrows from $O_S$ to $z$ and the $i$ arrows from $z$ to $O_S$;
- for $z\in N_S$ in $C$: the $i$ arrows from $O_S$ to $z$;
- for $z\in N_S$ in $T$: the $i$ arrows from $z$ to $O_S$.

These are $i(2A_S+B_S)$ different arrows inside $S'$. None is forbidden for $\omega$: an arrow that begins in $S$ is forbidden only if it ends in $S$ or in $T$; an arrow that begins in $T$ is forbidden only if it ends in $T$; and a point of kind a is not in $\mathcal U$. (This differs from Theorem 125 for the points of $T$, because here $S\to T$ is a forbidden pair.)

*The cost arrows of $T'$.* If $G_{\omega'}$ holds, $T'$ is independent and receives no arrow from $S'$. Take

- for $z\in N_T$ of kind a: the $k$ arrows from the points of $S'$ to $z$, and the arrows between $z$ and the points of $T'$ in both directions, with the loop at $z$; over all such $z$ these are $A_Tk+A_T(2y-A_T)\ge A_T(k+y)$ arrows. None is forbidden for $\omega$, because $z\notin\mathcal U$.
- for $z\in N_T$ of kind c: the $k$ arrows from the points of $S'$ to $z$. None is forbidden for $\omega$, because no forbidden arrow of $\omega$ ends in $C$.
- for $z$ of kind s: none.

These are at least $A_T(k+y)+B_Tk$ different arrows. They end in $T'$, which is disjoint from $S'$, so none of them is a cost arrow of $S'$. None is an arrow that begins outside $U_0$ and ends in $S$: an arrow from $S'$ begins in $U_0$; an arrow between a point $z$ of kind a and a point of $T'$ ends in $z\in O$ or begins in $z\in U_0$. Unlike in Theorems 126 and 127 they do not depend on $C^{*}$.

*One pair, and the sum over $C^{*}$.* All cost arrows begin in $U_0$ or end outside $S$, and none is forbidden for $\omega$; so they are independent of $G^{-}_\omega$, and for every $C^{*}$

$$
P(G_\omega\wedge G_{\omega'})\le P\big(G^{-}_\omega\text{ and no cost arrow is present}\big)\le(1+o(1))\,\pi\;2^{-i(2A_S+B_S)}\;2^{-A_T(k+y)-B_Tk}.
$$

For fixed $S'$ and $T'$ the events $G_\omega\wedge G_{\omega'}$ with different $C^{*}$ exclude each other ($C^{*}=Z(S')\setminus S'$), and all of them lie in the one event "$G^{-}_\omega$ and no cost arrow is present", which does not depend on $C^{*}$. So the sum over $C^{*}$ satisfies the same bound.

*Counting and summing.* As in Theorem 127, with $n2^{-(k+y)}=\beta\le\sqrt2/L$ and $M2^{-k}\le3LM/n$: the close pairs with given numbers $A_S,B_S,A_T,B_T,D_T$ contribute at most

$$
2\pi\,\big(2M^{2}n^{-1/2}\big)^{m}\,(yM)^{D_T}\Big(\frac{\sqrt2\,y}L\Big)^{A_T}\Big(\frac{3yLM}{n}\Big)^{B_T}\le2\pi\,\big(2yM^{3}n^{-1/2}\big)^{m}\Big(\frac{2y}L\Big)^{A_T+B_T}.
$$

Summing over the numbers with $m+j\ge1$ and over $\omega$: the close pairs contribute at most $C_2\,\dfrac{\log L}L\,E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: a good configuration gives a partition, with probability near 1

As step 3 of Theorem 126, word for word, with the sets $V_1$ (the points of $O$ that send no arrow into $C$), $V_2$ (those that send none into $T$) and $A$: by (d4) they are disjoint, the points of $V_1$ send arrows into $T$ and those of $V_2$ into $C$; $|V_1|\ge1.5L$, $|V_2|\ge n/(10L^{2})$, $|A|\ge n/2$, and every point sends an arrow into each of the three, outside an event of probability $2n^{-0.07}$.

Then $S,C,T,V_1,V_2,A$ form a partition, by Lemma 38:

- $Z(S)=S\cup C$: (f) and (d1);
- $Z(C)=V_1$: the points of $S\cup C\cup T$ send an arrow into $C$ by (d2), and a point of $O$ sends one exactly if it is not in $V_1$;
- $Z(T)=T\cup S\cup V_2$: the points of $S\cup T$ send no arrow into $T$ by (f), those of $C$ send one by (d3), and a point of $O$ sends one exactly if it is not in $V_2$;
- $Z(V_1)=Z(V_2)=Z(A)=\emptyset$.

With $W$ the number of configurations for which $G_\omega$ holds and this succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The lemma and the close pairs in full; step 1, the far pairs and step 3 by reference to Theorems 125, 126 and 127 with the changes stated.
- **An earlier assessment was too pessimistic.** A first look at this class (six-point-frames.md, HISTORY step 78) asked for an independent set among the points without an arrow from $S$ into which all of $C$ and $Z(C)$ send arrows, *for a given seed*, and found that the expected number of such sets grows only like a small power of $L$, with thin margins. That is the wrong question. With $T$ in the configuration its expected number per seed may be tiny (here $\beta^{y}/y!$, about $e^{-c\log^{2}L}$); what matters is the expected number of configurations.
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ over the sizes with $L_0\le L<L_0+10$ evaluated on both sides of every jump of the sizes (between jumps it is concave in $L$): smallest value $-40.1$, $-7.1$, $65.3$, $234.7$, $601.2$ for $L_0=40,80,160,320,640$, largest $-19.8$, $18.3$, $100.9$, $291.6$, $701.2$; it exceeds $1$ at all sizes from about $L=98.1$. (The smallest values agree with those of Theorems 126 and 127 to the digits shown.) Nothing was simulated.
- **The classifier.** `CentralFrames.seedClassIndependentMissed` recognises the class (status CHAIN).
- Checked by a second AI session, not reviewed by a person. It found no error or gap. It re-derived the lemma and tested it arrow by arrow on 1500 pairs (largest $\Lambda/(Ma)=0.760$); it checked the cost arrows case by case and by brute force on 40,000 close pairs (13,440 with $S'=S$; new points of $S'$ in $O$, $C$ and $T$; new points of $T'$ of all three kinds): they were distinct, exactly as many as stated, not forbidden for $\omega$, forbidden for $\omega'$, and never among the arrows on which $G^{-}_\omega$ depends. As a control, the choice of Theorems 125 and 127 for a new point of $S'$ in $T$ would have been forbidden for $\omega$ in every such pair, so the change made here is needed. It went through all 36 pairs of clusters in step 3 and recomputed the expected numbers. No absence rule of the classifier holds for the class; deleting $y_2$ gives the absent frame 15229, which is no contradiction (deleting a point is not a p-morphism, and without $w_2$ the set $T$ would need about $L$ points).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the changes to Theorem 125 carry through; the changed choice for a new point of $S'$ lying in $T$ is necessary and right.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S128`, `S128_chi` (`Maths/Statements/S128.lean`, `Maths/Random/S128*.lean`): class 8109819 is present at p = 1/2 (limit only), so its χ is not in ML^as; the book's configurations and second moment, with other sizes, Chebyshev for Chernoff and cruder bounds for the far and close pairs; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
