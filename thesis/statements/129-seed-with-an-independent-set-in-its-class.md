# Theorem 129: A seed without a loop whose class contains a second independent set (class 8109821)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 8109821 has the absent arrows 12, 24, 35, 44, 54, 55; the loops at $y_1,y_2,y_3$ are present. Write $s=y_4$, $x=y_2$, $t=y_5$, $w_1=y_1$, $w_2=y_3$: $s$ and $t$ have no loop, $x$ and $t$ have no arrow to $s$, $w_1$ has no arrow to $x$, and $w_2$ has no arrow to $t$. So

$$
N_s=\{s,x,t\},\qquad N_x=\{w_1\},\qquad N_t=\{t,w_2\},\qquad N_{w_1}=N_{w_2}=\emptyset,
$$

and by [Lemma 38](038-set-equations.md), with $S,X,T,V_1,V_2$ the clusters, a partition is a cover with

$$
S\text{ independent},\quad Z(S)=S\cup X\cup T,\qquad Z(X)=V_1,\qquad T\text{ independent},\quad Z(T)=T\cup V_2,\qquad Z(V_1)=Z(V_2)=Z(A)=\emptyset .
$$

Here the class of the seed is $X\cup T$: it contains a second independent set $T$. As in Theorems [126](126-seed-class-and-a-kernel.md) to [128](128-seed-class-and-an-independent-missed-set.md), $T$ is small, no point may miss both $X$ and $T$ ($Z(X)\cap Z(T)=V_1\cap(T\cup V_2)=\emptyset$), and $T$ is not determined by the seed: the seed determines $X\cup T$, but not how it is divided. The proof follows [Theorem 128](128-seed-class-and-an-independent-missed-set.md).

**Theorem 129.** For $p=\tfrac12$, class 8109821 is present.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants. The letter $x$ is a point of the frame; the size of $X$ is written $k_X$, and the cells are $x_{PQ'}$ as before.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le2\sqrt2\,L$, $k_X$ the smallest integer with $\mu:=n2^{-k_X}\le4L$, and $y=\lceil2\log_2L\rceil+1$; $\alpha:=n2^{-(k_X+y)}\in(\frac1{2L},\frac2L]$ and $\beta:=n2^{-(k+y)}\in(\frac1{3L},\frac{\sqrt2}L]$. These are the sizes of Theorem 128, with $X$ in place of $C$.

A **configuration** is a triple $\omega=(S,X,T)$ of disjoint sets of sizes $k,k_X,y$; $\mathcal U$ is their union and $O$ the set of the other points. Its **forbidden pairs** are

$$
S\to S,\qquad X\to S,\qquad T\to S,\qquad T\to T,
$$

with the forbidden arrows defined as in [Theorem 125](125-frame-15831-second-moment.md) (loops included for $S\to S$ and $T\to T$); $F=k^{2}+k_Xk+yk+y^{2}$. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d1) every point of $O$ sends an arrow into $S$;
- (d2) every point of $S\cup X\cup T$ sends an arrow into $X$;
- (d3) every point of $S\cup X$ sends an arrow into $T$;
- (d4) every point of $O$ sends an arrow into $X\cup T$.

All these arrows end in $\mathcal U$. Sorting them by the set in which they end, and keeping the arrows from $O$ into $X\cup T$ together, shows that the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}(1-2^{-k})^{n-|\mathcal U|}(1-2^{-k_X})^{|\mathcal U|}(1-2^{-y})^{k+k_X}(1-2^{-(k_X+y)})^{n-|\mathcal U|},\qquad|\mathcal U|=k+k_X+y .
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{k!\,k_X!\,y!\,(n-|\mathcal U|)!}$. If $G_\omega$ holds, then $X\cup T=Z(S)\setminus S$ by (f) and (d1): *$S$ and $T$ determine $X$.*

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{1.25L-C_1\log^{2}L}$.

$N\ge\frac12n^{|\mathcal U|}/(k!\,k_X!\,y!)$, $n^{k}2^{-k^{2}}=U^{k}$, $n^{k_X}2^{-k_Xk}=U^{k_X}$, $n^{y}2^{-yk-y^{2}}=\beta^{y}$; the four powers of $1-\dots$ in $\pi$ are at least $\frac12e^{-U}$, $1-12L^{2}/n$, $1-1/L$ and $\frac14$. So

$$
E[W'']\ge C_0\cdot\frac{U^{k}}{k!}\cdot\frac{U^{k_X}e^{-U}}{k_X!}\cdot\frac{\beta^{y}}{y!},
$$

which is the bound of Theorem 128 with $k_X$ in place of $c$: the first two factors are bounded as in Theorem 126 ($k_X$ is defined as $c$ is there; that the class of $S$ has $k_X+y$ points does not enter, the $y$ points of $T$ are paid for in $\beta^{y}$), and $\beta^{y}/y!\ge e^{-C\log^{2}L}$.

### Step 2: the second moment of $W''$

Cells $x_{PQ'}=|P\cap Q'|$ ($P\in\{S,X,T\}$, $Q'\in\{S',X',T'\}$), their sum $a$, $i=x_{SS'}$ and $\Lambda$ are as in Theorem 125; a pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** otherwise.

#### A lemma on coinciding forbidden arrows

**Lemma.** If $i\le\frac34M$, then $\Lambda\le\frac45Ma$ for large $n$.

*Proof.* $\Lambda$ is the sum of the products $x_{PP'}x_{QQ'}$ over the 16 pairs of a forbidden pair $P\to Q$ of $\omega$ and one, $P'\to Q'$, of $\omega'$. Nine of the pairs combine two of $S\to S$, $X\to S$, $T\to S$; they give $i$ times each of the nine cells:

$$
i\,\big(i+x_{SX'}+x_{ST'}+x_{XS'}+x_{XX'}+x_{XT'}+x_{TS'}+x_{TX'}+x_{TT'}\big)=i\,a .
$$

The seven others involve $T\to T$ or $T'\to T'$:

| forbidden pairs of $\omega$, $\omega'$ | product | attached to |
|---|---|---|
| $S\to S$, $T'\to T'$ | $x_{ST'}^{2}$ | $x_{ST'}$ |
| $X\to S$, $T'\to T'$ | $x_{XT'}\,x_{ST'}$ | $x_{XT'}$ |
| $T\to S$, $T'\to T'$ | $x_{TT'}\,x_{ST'}$ | $x_{TT'}$ |
| $T\to T$, $S'\to S'$ | $x_{TS'}^{2}$ | $x_{TS'}$ |
| $T\to T$, $X'\to S'$ | $x_{TX'}\,x_{TS'}$ | $x_{TX'}$ |
| $T\to T$, $T'\to S'$ | $x_{TT'}\,x_{TS'}$ | $x_{TT'}$ |
| $T\to T$, $T'\to T'$ | $x_{TT'}^{2}$ | $x_{TT'}$ |

So

$$
Ma-\Lambda=(M-i)\,a-x_{ST'}^{2}-x_{XT'}x_{ST'}-x_{TS'}^{2}-x_{TX'}x_{TS'}-x_{TT'}\,(x_{ST'}+x_{TS'}+x_{TT'}) .
$$

Each of the five cells $x_{ST'},x_{XT'},x_{TS'},x_{TX'},x_{TT'}$ is at most $y$, and with the products attached as in the table each cell is multiplied by at most $2y$ (for $x_{TT'}$: $x_{ST'}\le y$ and $x_{TS'}+x_{TT'}\le|T|=y$). So $Ma-\Lambda\ge(M-i-2y)\,a\ge(\frac14M-2y)\,a\ge\frac15Ma$ for large $n$. **Q.E.D.**

#### The far pairs

As in Theorem 128: a point $v\notin\mathcal U\cup\mathcal U'$ has two requirements for $\omega$, an arrow into $S$ and an arrow into $X\cup T$; $e_0=(1-2^{-k})(1-2^{-(k_X+y)})$; and

$$
\pi\ge2^{-F}e_0^{\,n}(1-2^{-k_X})^{|\mathcal U|}(1-2^{-y})^{k+k_X}\ge(1-2/L)\,2^{-F}e_0^{\,n}.
$$

So (1) of Theorem 125 holds, and with the lemma above the counting and the summing there give: the far pairs contribute at most $(1+o(1))E[W'']^{2}$.

#### The close pairs

Let $i>\frac34M$. For $S'$: $O_S=S'\cap S$, $N_S=S'\setminus S$, $m=|N_S|=k-i<\frac14M$; a point of $N_S$ is of *kind a* if it lies in $O$ and of *kind u* if it lies in $X\cup T$; $A_S,B_S$ are their numbers. For $T'$: $N_T=T'\setminus T$, $j=|N_T|$, and a point $z\in N_T$ is of *kind a* if $z\in O$, of *kind x* if $z\in X$, of *kind s* if $z\in S\setminus S'$; $A_T,B_T,D_T$ are their numbers, and $D_T\le m$.

**$m+j\ge1$.** If $m=0$ and $j=0$ then $S'=S$ and $T'=T$, hence $X'=X$ on $G_\omega\wedge G_{\omega'}$, and $\omega'=\omega$.

Fix $\omega$, $S'$ and $T'$, and let $U_0=\mathcal U\cup S'\cup T'$. We bound the sum of $P(G_\omega\wedge G_{\omega'})$ over the configurations $\omega'=(S',X^{*},T')$.

*The device.* $G^{-}_\omega$ is the event: (f), and (d1) for the points outside $U_0$. The dropped requirements (d2), (d3), (d4) have probabilities at least $1-12L^{2}/n$, $1-1/L$ and $1-\alpha\ge1-2/L$, and at most $2M$ requirements (d1) are dropped (those of the points of $S'\cup T'$ outside $\mathcal U$), each of probability at least $1-3L/n$; so $P(G^{-}_\omega)\le(1+o(1))\pi$. $G^{-}_\omega$ concerns only the forbidden arrows of $\omega$ and arrows that begin outside $U_0$ and end in $S$.

*The cost arrows of $S'$.* As in Theorem 125: for every $z\in N_S$ the $i$ arrows from $O_S$ to $z$, and for $z$ of kind a also the $i$ arrows from $z$ to $O_S$. These are $i(2A_S+B_S)$ different arrows inside $S'$, all absent if $S'$ is independent. None is forbidden for $\omega$: an arrow that begins in $S$ is forbidden only if it ends in $S$, and a point of kind a is not in $\mathcal U$.

*The cost arrows of $T'$.* If $G_{\omega'}$ holds, $T'$ is independent and sends no arrow into $S'$. Take

- for $z\in N_T$ of kind a: the $k$ arrows from $z$ to the points of $S'$, and the $y$ arrows from the points of $T'$ to $z$ (the loop at $z$ among them). None is forbidden for $\omega$, because $z\notin\mathcal U$.
- for $z\in N_T$ of kind x: the $y$ arrows from the points of $T'$ to $z$. None is forbidden for $\omega$, because no forbidden arrow of $\omega$ ends in $X$.
- for $z$ of kind s: none.

These are $A_T(k+y)+B_Ty$ different arrows (those into different points $z$ are different, and an arrow from $z$ into $S'$ is not an arrow into a point of $T'$). They begin in $T'\subseteq U_0$. None has both ends in $S'$, so none is a cost arrow of $S'$. They do not depend on $X^{*}$.

*One pair, and the sum over $X^{*}$.* All cost arrows begin in $U_0$ and none is forbidden for $\omega$; so they are independent of $G^{-}_\omega$, and

$$
P\big(G^{-}_\omega\text{ and no cost arrow is present}\big)\le(1+o(1))\,\pi\;2^{-i(2A_S+B_S)}\;2^{-A_T(k+y)-B_Ty}.
$$

For fixed $S'$ and $T'$ the events $G_\omega\wedge G_{\omega'}$ with different $X^{*}$ exclude each other ($X^{*}=Z(S')\setminus(S'\cup T')$), and all of them lie in the event on the left, which does not depend on $X^{*}$. So the sum over $X^{*}$ is at most the right side.

*Counting and summing.* Fix $\omega$ and the numbers $A_S,B_S,A_T,B_T,D_T$. $S'$ can be chosen in at most $M^{m}n^{A_S}(2M)^{B_S}$ ways. For $T'$: its old points in $\binom yj\le y^{j}$ ways, its new points of kind a in at most $n^{A_T}$ ways, of kind x in at most $M^{B_T}$ ways, of kind s in at most $m^{D_T}\le M^{D_T}$ ways. With $2^{-i}\le n^{-3/4}$, $n2^{-(k+y)}=\beta\le\sqrt2/L$ and $M2^{-y}\le M/(2L^{2})\le1/L$, the close pairs with these numbers contribute at most

$$
2\pi\,\big(2M^{2}n^{-1/2}\big)^{m}\,(yM)^{D_T}\Big(\frac{\sqrt2\,y}L\Big)^{A_T}\Big(\frac yL\Big)^{B_T}\le2\pi\,\big(2yM^{3}n^{-1/2}\big)^{m}\Big(\frac{2y}L\Big)^{A_T+B_T}.
$$

Summing over the numbers with $m+j\ge1$ (if $m=0$ then $D_T=0$ and $A_T+B_T=j\ge1$) and over $\omega$: the close pairs contribute at most $C_2\,\dfrac{\log L}L\,E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: a good configuration gives a partition, with probability near 1

As step 3 of Theorem 126, with $X$ in place of $C$. Fix $\omega$ and condition on $G_\omega$, which involves only arrows that end in $\mathcal U$; for the points of $O$ it says that each sends an arrow into $S$ and an arrow into $X\cup T$, independently for different points. Let $V_1$ be the set of points of $O$ that send no arrow into $X$, $V_2$ the set of those that send none into $T$, and $A=O\setminus(V_1\cup V_2)$. By (d4) they are disjoint, the points of $V_1$ send arrows into $T$ and those of $V_2$ into $X$. As there, $|V_1|\ge1.5L$, $|V_2|\ge n/(10L^{2})$, $|A|\ge n/2$, and every point sends an arrow into each of the three, outside an event of probability $2n^{-0.07}$.

Then $S,X,T,V_1,V_2,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition:

- $Z(S)=S\cup X\cup T$: (f) and (d1);
- $Z(X)=V_1$: the points of $S\cup X\cup T$ send an arrow into $X$ by (d2), and a point of $O$ sends one exactly if it is not in $V_1$;
- $Z(T)=T\cup V_2$: the points of $T$ send no arrow into $T$ by (f), those of $S\cup X$ send one by (d3), and a point of $O$ sends one exactly if it is not in $V_2$;
- $Z(V_1)=Z(V_2)=Z(A)=\emptyset$.

With $W$ the number of configurations for which $G_\omega$ holds and this succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The lemma and the close pairs in full; step 1, the far pairs and step 3 by reference to Theorems 125, 126 and 128 with the changes stated.
- **The roles.** The seed is $y_4$. The point $y_5$ has no loop either; its cluster is the small set $T$, and the cluster of $y_3$, the only other point with no arrow to $y_5$, is the large set $V_2$. The class of the seed, $X\cup T$, has about $L+\log_2L$ points; $X$ has $L-\log_2L-O(1)$ of them, so that $V_1=Z(X)$ has $2L$ to $4L$ points.
- **A new point of $T'$ that lies in $X$** (kind x) is the cheapest change: $T'$ is another small independent subset of nearly the same class. Its cost arrows are those from $T'$ to it, $y$ of them, which leaves a factor $M2^{-y}\le1/L$. The arrows from it into $S$ cannot be used: they are forbidden for $\omega$ already.
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ over the sizes with $L_0\le L<L_0+10$ evaluated on both sides of every jump of the sizes (between jumps it is concave in $L$): smallest value $-40.1$, $-7.1$, $65.3$, $234.7$, $601.2$ for $L_0=40,80,160,320,640$, largest $-19.8$, $18.3$, $100.9$, $291.6$, $701.2$; it exceeds $1$ at all sizes from about $L=98.1$. These are the figures of Theorem 128 to the digits shown. Nothing was simulated.
- **The classifier.** `CentralFrames.seedClassInnerSet` recognises the class (status CHAIN).
- Checked by a second AI session, not reviewed by a person. It found no error or gap. It re-derived the lemma and tested it arrow by arrow on 1,831 pairs (largest $\Lambda/(Ma)=0.751$); checked the cost arrows case by case and by brute force on 39,993 close pairs (13,395 with $S'=S$; new points of all kinds): distinct, exactly as many as stated, not forbidden for $\omega$, forbidden for $\omega'$, never an arrow from outside $U_0$ into $S$; and as a control, for all 20,658 points of kind x the arrows from the point into $S'$ included one forbidden for $\omega$, so they could not have been used. It checked all 36 pairs of clusters in step 3 and tested 3,000 sampled frames, and recomputed the expected numbers. No absence rule of the classifier holds for the class; deleting $y_2$ or $y_3$ gives an absent frame, which is no contradiction (without $x$ the set $T$ would be the whole class, about $L$ independent points; without $w_2$ it would be a kernel of the whole frame).

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the changes to Theorem 125 carry through; the arrows of kind $x$ end in $X$, where no forbidden arrow ends, and $X^*=Z(S')\setminus(S'\cup T')$ gives the mutual exclusion.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S129_frame`, `S129`, `S129_chi` (`Maths/Statements/S129.lean`, `Maths/Random/S129*.lean`): class 8109821 is present at p = 1/2 (limit only), so its χ is not in ML^as; the book's configurations and second moment, with the sizes of Theorem 126, Chebyshev for Chernoff and cruder bounds for the far and close pairs; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
