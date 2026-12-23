# Theorem 127: A seed without a loop, its class, and an independent set that the class avoids (class 16117239)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 16117239 has the absent arrows 14, 25, 33, 43, 45, 55; the loops at $y_1,y_2,y_4$ are present. Write $s=y_3$, $c=y_4$, $t=y_5$, $w_1=y_1$, $w_2=y_2$: $s$ and $t$ have no loop, $c$ has no arrow to $s$ and none to $t$, $w_1$ has no arrow to $c$, and $w_2$ has no arrow to $t$. So

$$
N_s=\{s,c\},\qquad N_c=\{w_1\},\qquad N_t=\{t,c,w_2\},\qquad N_{w_1}=N_{w_2}=\emptyset,
$$

and by [Lemma 38](038-set-equations.md), with $S,C,T,V_1,V_2$ the clusters, a partition is a cover with

$$
S\text{ independent},\quad Z(S)=S\cup C,\qquad Z(C)=V_1,\qquad T\text{ independent},\quad Z(T)=T\cup C\cup V_2,\qquad Z(V_1)=Z(V_2)=Z(A)=\emptyset .
$$

This is class 8252919 of [Theorem 126](126-seed-class-and-a-kernel.md) with the arrow between $c$ and $t$ turned round: there $T$ sends no arrow into $C$, here $C$ sends no arrow into $T$. Again no point may miss both $C$ and $T$ ($Z(C)\cap Z(T)=V_1\cap(T\cup C\cup V_2)=\emptyset$), and again $T$ is not determined by the seed. The proof follows Theorem 126 and [Theorem 125](125-frame-15831-second-moment.md).

**Theorem 127.** For $p=\tfrac12$, class 16117239 is present.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

The sizes are those of Theorem 126: $k$ the smallest integer with $U:=n2^{-k}\le2\sqrt2\,L$, $c$ the smallest integer with $\mu:=n2^{-c}\le4L$, $y=\lceil2\log_2L\rceil+1$, and $\alpha:=n2^{-(c+y)}\in(\frac1{2L},\frac2L]$.

A **configuration** is a triple $\omega=(S,C,T)$ of disjoint sets of sizes $k,c,y$; $\mathcal U$ is their union and $O$ the set of the other points. Its **forbidden pairs** are

$$
S\to S,\qquad C\to S,\qquad C\to T,\qquad T\to T,
$$

with the forbidden arrows defined as in Theorem 125 (loops included for $S\to S$ and $T\to T$); $F=k^{2}+ck+cy+y^{2}$. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d1) every point outside $S\cup C$ sends an arrow into $S$;
- (d2) every point of $S\cup C\cup T$ sends an arrow into $C$;
- (d3) every point of $S$ sends an arrow into $T$;
- (d4) every point of $O$ sends an arrow into $C\cup T$.

All these arrows end in $\mathcal U$. Sorting them by the set in which they end, and keeping the arrows from $O$ into $C\cup T$ together, shows that the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}(1-2^{-k})^{n-k-c}(1-2^{-c})^{k+c+y}(1-2^{-y})^{k}(1-2^{-(c+y)})^{n-k-c-y}.
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{k!\,c!\,y!\,(n-|\mathcal U|)!}$. If $G_\omega$ holds, then $C=Z(S)\setminus S$ by (f) and (d1): *$S$ determines $C$, but not $T$.*

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{1.25L-C_1\log^{2}L}$.

As in Theorem 126: $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{y}2^{-cy-y^{2}}=\alpha^{y}$; the four powers of $1-\dots$ in $\pi$ are at least $\frac12e^{-U}$, $1-12L^{2}/n$, $1-1/L$ and $\frac14$; so $E[W'']\ge C_0\,\dfrac{U^{k}}{k!}\cdot\dfrac{U^{c}e^{-U}}{c!}\cdot\dfrac{\alpha^{y}}{y!}$, and the three factors are bounded as there.

### Step 2: the second moment of $W''$

Cells $x_{XY'}$, their sum $a$, $i=x_{SS'}$ and $\Lambda$ (the number of arrows forbidden for both configurations) are as in Theorem 125; a pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** otherwise.

#### A lemma on coinciding forbidden arrows

**Lemma.** If $i\le\frac34M$, then $\Lambda\le\frac45Ma$ for large $n$.

*Proof.* As for the lemma of Theorem 125; only the third forbidden pair is different. $\Lambda$ is the sum of the products $x_{XX'}x_{YY'}$ over the 16 pairs of a forbidden pair $X\to Y$ of $\omega$ and one, $X'\to Y'$, of $\omega'$. The *small cells* are the five in the row of $T$ or the column of $T'$; two of them in one row or one column add up to at most $y$. The four products without a small cell are $i^{2}$, $i\,x_{SC'}$, $i\,x_{CS'}$, $i\,x_{CC'}$, as there. The twelve others:

| forbidden pairs of $\omega$, $\omega'$ | product | attached to |
|---|---|---|
| $S\to S$, $C'\to T'$ | $x_{SC'}\,x_{ST'}$ | $x_{SC'}$ |
| $S\to S$, $T'\to T'$ | $x_{ST'}^{2}$ | $x_{ST'}$ |
| $C\to S$, $C'\to T'$ | $x_{CC'}\,x_{ST'}$ | $x_{CC'}$ |
| $C\to S$, $T'\to T'$ | $x_{CT'}\,x_{ST'}$ | $x_{CT'}$ |
| $C\to T$, $S'\to S'$ | $x_{CS'}\,x_{TS'}$ | $x_{CS'}$ |
| $C\to T$, $C'\to S'$ | $x_{CC'}\,x_{TS'}$ | $x_{CC'}$ |
| $C\to T$, $C'\to T'$ | $x_{CC'}\,x_{TT'}$ | $x_{CC'}$ |
| $C\to T$, $T'\to T'$ | $x_{CT'}\,x_{TT'}$ | $x_{CT'}$ |
| $T\to T$, $S'\to S'$ | $x_{TS'}^{2}$ | $x_{TS'}$ |
| $T\to T$, $C'\to S'$ | $x_{TC'}\,x_{TS'}$ | $x_{TC'}$ |
| $T\to T$, $C'\to T'$ | $x_{TC'}\,x_{TT'}$ | $x_{TC'}$ |
| $T\to T$, $T'\to T'$ | $x_{TT'}^{2}$ | $x_{TT'}$ |

So

$$
\begin{aligned}
Ma-\Lambda={}&i\,(M-i)+x_{SC'}(M-i-x_{ST'})+x_{CS'}(M-i-x_{TS'})+x_{CC'}(M-i-x_{ST'}-x_{TS'}-x_{TT'})\\
&+x_{ST'}(M-x_{ST'})+x_{CT'}(M-x_{ST'}-x_{TT'})+x_{TS'}(M-x_{TS'})+x_{TC'}(M-x_{TS'}-x_{TT'})+x_{TT'}(M-x_{TT'}).
\end{aligned}
$$

Each of the nine cells occurs once in front of a bracket. In the bracket of $x_{CC'}$ the cell $x_{ST'}$ is at most $y$ and $x_{TS'}+x_{TT'}\le|T|=y$; in the others the small cells lie in one row or one column. So every bracket is at least $M-i-2y\ge\frac14M-2y\ge\frac15M$ for large $n$. **Q.E.D.**

#### The far pairs

As in Theorem 126: a point $v\notin\mathcal U\cup\mathcal U'$ has two requirements for $\omega$, an arrow into $S$ and an arrow into $C\cup T$; $e_0=(1-2^{-k})(1-2^{-(c+y)})$; and

$$
\pi\ge2^{-F}e_0^{\,n}(1-2^{-c})^{k+c+y}(1-2^{-y})^{k}\ge(1-2/L)\,2^{-F}e_0^{\,n}.
$$

So (1) of Theorem 125 holds, and with the lemma above the counting and the summing there give: the far pairs contribute at most $(1+o(1))E[W'']^{2}$.

#### The close pairs

Let $i>\frac34M$. For $S'$: $O_S$, $N_S$, $m=|N_S|<\frac14M$ and the kinds a (in $O$) and u (in $C\cup T$) with numbers $A_S,B_S$ are as in Theorem 125. For $T'$: $N_T=T'\setminus T$, $j=|N_T|$, and a point $z\in N_T$ is of

- *kind a* if $z\in O$,
- *kind c* if $z\in C$,
- *kind s* if $z\in S\setminus S'$;

$A_T,B_T,D_T$ are their numbers, so $j=A_T+B_T+D_T$ and $D_T\le|S\setminus S'|=m$. ($T'$ is disjoint from $S'$, so these are all the cases.)

**$m+j\ge1$**, as in Theorem 126: if $m=0$ then $S'=S$ and $C'=C$ on $G_\omega\wedge G_{\omega'}$, and if also $j=0$ then $\omega'=\omega$.

Fix $\omega$, $S'$ and $T'$, and let $U_0=\mathcal U\cup S'\cup T'$. We bound the sum of $P(G_\omega\wedge G_{\omega'})$ over the configurations $\omega'=(S',C^{*},T')$.

*The device.* Let $G^{-}_\omega$ be the event: (f), and (d1) for the points outside $U_0$. That is $G_\omega$ without (d2), (d3), (d4) and without (d1) for the points of $U_0$. The dropped requirements have probabilities $(1-2^{-c})^{k+c+y}\ge1-12L^{2}/n$, $(1-2^{-y})^{k}\ge1-1/L$, $(1-2^{-(c+y)})^{n-|\mathcal U|}\ge1-\alpha\ge1-2/L$, and at least $1-3L/n$ for each of the at most $2M$ dropped requirements (d1). So

$$
P(G^{-}_\omega)\le(1+o(1))\,\pi .
$$

$G^{-}_\omega$ concerns only the forbidden arrows of $\omega$ and arrows that begin outside $U_0$ and end in $S$.

*The cost arrows of $S'$.* As in Theorem 125: $i(2A_S+B_S)$ arrows inside $S'$, none forbidden for $\omega$ (an arrow that begins in $S$ is forbidden only if it ends in $S$).

*The cost arrows of $T'$, given $C^{*}$.* If $G_{\omega'}$ holds, $T'$ is independent and receives no arrow from $C^{*}$. Take

- for $z\in N_T$ of kind a: the $c$ arrows from the points of $C^{*}$ to $z$, and the arrows between $z$ and the points of $T'$ in both directions, with the loop at $z$; over all such $z$ these are $A_Tc+A_T(2y-A_T)\ge A_T(c+y)$ arrows. None is forbidden for $\omega$, because $z\notin\mathcal U$.
- for $z\in N_T$ of kind c: the $c$ arrows from the points of $C^{*}$ to $z$. None is forbidden for $\omega$, because no forbidden arrow of $\omega$ ends in $C$.
- for $z$ of kind s: none.

These are at least $A_T(c+y)+B_Tc$ different arrows, whatever $C^{*}$ is. Two things about them are used below.

- *None is an arrow that begins outside $U_0$ and ends in $S$.* An arrow $u\to z$ with $u\in C^{*}$ ends in $z\in O\cup C$. An arrow between a point $z$ of kind a and a point of $T'$ either ends in $z\in O$, or begins in $z\in U_0$.
- *None ends in $S'$:* they end in $T'$, which is disjoint from $S'$.

*One $C^{*}$, and the sum.* Let $K$ be the event that $G^{-}_\omega$ holds and no cost arrow of $S'$ is present, $H(C^{*})$ the event that $Z(S')\setminus S'=C^{*}$, and $J(C^{*})$ the event that no cost arrow of $T'$ (given $C^{*}$) is present. If $G_\omega\wedge G_{\omega'}$ holds for $\omega'=(S',C^{*},T')$, then $K$, $H(C^{*})$ and $J(C^{*})$ hold. $H(C^{*})$ concerns only arrows that end in $S'$ and begin outside $S'$; $K$ concerns the forbidden arrows of $\omega$, arrows that begin outside $U_0$ and end in $S$, and arrows inside $S'$. The cost arrows of $T'$ are none of these: they are not forbidden for $\omega$; they end in $T'$, which is disjoint from $S'$; and by the last paragraph they are not arrows from outside $U_0$ into $S$. So $J(C^{*})$ is independent of $K\wedge H(C^{*})$, and since the events $H(C^{*})$ exclude each other,

$$
\sum_{C^{*}}P(G_\omega\wedge G_{\omega'})\le P(K)\,2^{-A_T(c+y)-B_Tc}\le(1+o(1))\,\pi\;2^{-i(2A_S+B_S)}\;2^{-A_T(c+y)-B_Tc}.
$$

*Counting and summing.* Fix $\omega$ and the numbers $A_S,B_S,A_T,B_T,D_T$. $S'$ can be chosen in at most $M^{m}n^{A_S}(2M)^{B_S}$ ways. For $T'$: its old points in $\binom yj\le y^{j}$ ways, its new points of kind a in at most $n^{A_T}$ ways, of kind c in at most $M^{B_T}$ ways, of kind s in at most $m^{D_T}\le M^{D_T}$ ways, and $D_T\le m$. With $2^{-i}\le n^{-3/4}$, $n2^{-(c+y)}=\alpha\le2/L$ and $M2^{-c}\le4LM/n$, the close pairs with these numbers contribute at most

$$
2\pi\,\big(2M^{2}n^{-1/2}\big)^{m}\,(yM)^{D_T}\Big(\frac{2y}L\Big)^{A_T}\Big(\frac{4yLM}{n}\Big)^{B_T}\le2\pi\,\big(2yM^{3}n^{-1/2}\big)^{m}\Big(\frac{2y}L\Big)^{A_T+B_T}.
$$

Summing over the numbers with $m+j\ge1$ (if $m=0$ then $D_T=0$ and $A_T+B_T=j\ge1$) gives at most $C_2\,\pi\,y/L$, and summing over $\omega$: the close pairs contribute at most $C_2\,\dfrac{\log L}L\,E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: a good configuration gives a partition, with probability near 1

As step 3 of Theorem 126. Fix $\omega$ and condition on $G_\omega$, which involves only arrows that end in $\mathcal U$; for the points of $O$ it says that each sends an arrow into $S$ and an arrow into $C\cup T$, independently for different points. Let $V_1$ be the set of points of $O$ that send no arrow into $C$, $V_2$ the set of those that send none into $T$, and $A=O\setminus(V_1\cup V_2)$. By (d4), $V_1$ and $V_2$ are disjoint, the points of $V_1$ send arrows into $T$ and those of $V_2$ into $C$. As there, $|V_1|\ge1.5L$ outside an event of probability $n^{-0.07}$, $|V_2|\ge n/(10L^{2})$ and $|A|\ge n/2$ outside an event of probability $e^{-n^{1/2}}$, and every point sends an arrow into $V_1$, into $V_2$ and into $A$, except with probability $2n^{-1/2}$.

Then $S,C,T,V_1,V_2,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition:

- $Z(S)=S\cup C$: (f) and (d1);
- $Z(C)=V_1$: the points of $S\cup C\cup T$ send an arrow into $C$ by (d2), and a point of $O$ sends one exactly if it is not in $V_1$;
- $Z(T)=T\cup C\cup V_2$: the points of $C\cup T$ send no arrow into $T$ by (f), those of $S$ send one by (d3), and a point of $O$ sends one exactly if it is not in $V_2$;
- $Z(V_1)=Z(V_2)=Z(A)=\emptyset$.

With $W$ the number of configurations for which $G_\omega$ holds and this succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The lemma and the close pairs in full; step 1, the far pairs and step 3 by reference to Theorems 125 and 126 with the changes stated.
- **The difference from Theorem 126 in the close pairs.** There the new points of $T'$ *send* no arrow into the class $C^{*}$, and those arrows begin in $T'$. Here they *receive* none, and those arrows begin in $C^{*}$, which is not a fixed set. So the device here drops the requirements (d2), (d3), (d4) for all points, not only for those of $U_0$ (for (d3) this is not needed, but harmless); that costs only a factor $1+o(1)$, because (d4) as a whole has probability at least $1-\alpha$. Then the event $K$ says nothing about arrows from $C^{*}$ to points outside $S$.
- **Points of $S\setminus S'$ in $T'$** (kind s) are given no cost arrows: an arrow from $C^{*}$ to such a point may be forbidden for $\omega$ (if it begins in $S\cup C$), or may be one of the arrows of (d1) that $G^{-}_\omega$ still contains (if it begins outside $U_0$). There are at most $m$ of them, each with at most $m$ choices, and the factor $n^{-1/2}$ of each new point of $S'$ pays for them.
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ over the sizes with $L_0\le L<L_0+10$ evaluated on both sides of every jump of the sizes (between jumps it is concave in $L$): smallest value $-40.1$, $-7.1$, $65.3$, $234.7$, $601.2$ for $L_0=40,80,160,320,640$, largest $-11.6$, $27.3$, $111.3$, $303.3$, $714.3$; it exceeds $1$ at all sizes from about $L=98.1$. These are the figures of Theorem 126 to the digits shown ($\pi$ differs only in factors within $1/L$ of $1$). Nothing was simulated.
- **The classifier.** `CentralFrames.seedClassAvoided` recognises the class (status CHAIN).
- Checked by a second AI session, not reviewed by a person. It found no error or gap. It was asked to attack the device for the close pairs: it confirmed that $P(G^{-}_\omega)$ is exactly $2^{-F}(1-2^{-k})^{n-|U_0|}$, listed the arrows on which $K$, $H(C^{*})$ and $J(C^{*})$ depend and found them disjoint, and tested by brute force 40,000 close pairs (15,820 with $S'=S$; new points of $T'$ of all three kinds; $C^{*}$ meeting $S\setminus S'$, $C$, $T$ and $O$): the cost arrows were distinct, exactly as many as stated, not forbidden for $\omega$, forbidden for $\omega'$, never an arrow from outside $U_0$ into $S$, and never ending in $S'$. It tested the lemma arrow by arrow on 1500 pairs (largest ratio $\Lambda/(Ma)=0.758$), went through all 36 pairs of clusters in step 3, and recomputed the expected numbers. No absence rule of the classifier holds for the class.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the changes to Theorem 125 carry through. The arrows of $T'$ begin in $C^*$, possibly outside $U_0$; this is safe because $G^-$ keeps only (d1) there, whose arrows end in $S$, while the cost arrows end in $O\cup C$.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S127`, `S127_chi` (`Maths/Statements/S127.lean`, `Maths/Random/S127*.lean`): class 16117239 is present at p = 1/2 (limit only), so its χ is not in ML^as; the book's configurations and second moment, with other sizes, Chebyshev for Chernoff and cruder bounds for the far and close pairs; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
