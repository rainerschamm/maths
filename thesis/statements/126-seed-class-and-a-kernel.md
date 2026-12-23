# Theorem 126: A seed without a loop, its class, and a kernel among the points that miss the class (class 8252919)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 8252919 has the absent arrows 14, 25, 33, 43, 54, 55; the loops at $y_1,y_2,y_4$ are present. Write $s=y_3$, $c=y_4$, $t=y_5$, $w_1=y_1$, $w_2=y_2$: $s$ and $t$ have no loop, $c$ has no arrow to $s$, $t$ and $w_1$ have no arrow to $c$, and $w_2$ has no arrow to $t$. So

$$
N_s=\{s,c\},\qquad N_c=\{t,w_1\},\qquad N_t=\{t,w_2\},\qquad N_{w_1}=N_{w_2}=\emptyset,
$$

and by [Lemma 38](038-set-equations.md), with $S,C,T,V_1,V_2$ the clusters, a partition is a cover with

$$
S\text{ independent},\quad Z(S)=S\cup C,\qquad Z(C)=T\cup V_1,\qquad T\text{ independent},\quad Z(T)=T\cup V_2,\qquad Z(V_1)=Z(V_2)=Z(A)=\emptyset .
$$

This is frame 15831 ([Theorem 125](125-frame-15831-second-moment.md)) with one more point, $w_1$: there $Z(C)=T$, here $Z(C)=T\cup V_1$. The points of $V_1$ are not in $T\cup V_2=Z(T)$, so they send an arrow into $T$: the set $T$ is an independent set inside $Z(C)$ into which every other point of $Z(C)$ sends an arrow, a *kernel* of the frame induced on $Z(C)$. For a given seed $S$ such a set is unlikely, and when there is one it is not determined by $S$. The proof is that of Theorem 125 with the changes that this requires.

**Theorem 126.** For $p=\tfrac12$, class 8252919 is present.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

Let $k$ be the smallest integer with $U:=n2^{-k}\le2\sqrt2\,L$, $c$ the smallest integer with $\mu:=n2^{-c}\le4L$, and $y=\lceil2\log_2L\rceil+1$. So

$$
\sqrt2L<U\le2\sqrt2L,\qquad2L<\mu\le4L,\qquad k,c<L,\qquad2^{-k}\le\frac{3L}n,\quad2^{-c}\le\frac{4L}n,\qquad\frac1{4L^{2}}<2^{-y}\le\frac1{2L^{2}}.
$$

Put $\alpha:=\mu2^{-y}=n2^{-(c+y)}$; then $\frac1{2L}<\alpha\le\frac2L$.

A **configuration** is a triple $\omega=(S,C,T)$ of disjoint sets of sizes $k,c,y$; $\mathcal U$ is their union and $O$ the set of the other points. Its **forbidden pairs** are those of Theorem 125,

$$
S\to S,\qquad C\to S,\qquad T\to C,\qquad T\to T,
$$

with the forbidden arrows defined as there (loops included); $F=k^{2}+ck+yc+y^{2}$. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d1) every point outside $S\cup C$ sends an arrow into $S$;
- (d2) every point of $S\cup C$ sends an arrow into $C$;
- (d3) every point of $S\cup C$ sends an arrow into $T$;
- (d4) every point of $O$ sends an arrow into $C\cup T$.

All these arrows end in $\mathcal U$. Sorting them by the set in which they end, and keeping the arrows from $O$ into $C\cup T$ together, shows that the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}(1-2^{-k})^{n-k-c}(1-2^{-c})^{k+c}(1-2^{-y})^{k+c}(1-2^{-(c+y)})^{n-k-c-y}.
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{k!\,c!\,y!\,(n-|\mathcal U|)!}$.

**$S$ determines $C$, but not $T$.** If $G_\omega$ holds, then $C=Z(S)\setminus S$ by (f) and (d1).

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{1.25L-C_1\log^{2}L}$.

$N\ge\frac12n^{k+c+y}/(k!c!y!)$, and $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{y}2^{-yc-y^{2}}=\alpha^{y}$. The four powers of $1-\dots$ in $\pi$ are at least $\frac12e^{-U}$, $1-8L^{2}/n$, $1-1/L$ and $\frac12e^{-\alpha}\ge\frac14$. So

$$
E[W'']\ge C_0\cdot\frac{U^{k}}{k!}\cdot\frac{U^{c}e^{-U}}{c!}\cdot\frac{\alpha^{y}}{y!}.
$$

The first two factors are bounded as in step 1 of Theorem 125 (here $L-c\le\log_2(4L)$, so $(e\gamma)^{c}\ge L^{-C}(e\gamma)^{L}$): their product is at least $L^{-C}e^{L\Phi_1(\gamma)}$ with $\gamma=U/L\in(\sqrt2,2\sqrt2]$ and $\Phi_1\ge1.251$. And $\alpha^{y}/y!\ge(2L)^{-y}y^{-y}\ge e^{-C\log^{2}L}$.

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$; the pairs with $\omega'=\omega$ contribute $E[W'']$. Cells $x_{XY'}$, their sum $a$, $i=x_{SS'}$ and $\Lambda$ are as in Theorem 125, and a pair with $\omega'\ne\omega$ is **close** if $i>\frac34M$ and **far** otherwise. The lemma of Theorem 125 applies: it uses only that the forbidden pairs are these four, that $S,C,S',C'$ have at most $M$ points and that $T,T'$ have at most $y\le M/40$ points. So $\Lambda\le\frac45Ma$ for the far pairs.

#### The far pairs

As in Theorem 125, with one change: a point $v\notin\mathcal U\cup\mathcal U'$ has two requirements for $\omega$, an arrow into $S$ and an arrow into $C\cup T$. So $e_0=(1-2^{-k})(1-2^{-(c+y)})$, and the sum for $P(\neg E_v\wedge\neg E'_v)$ runs over $X\in\{S,\,C\cup T\}$, $X'\in\{S',\,C'\cup T'\}$; again $2^{-|X|}\le3L/n$, a *large overlap* is $|X\cap X'|>|X'|-2\log_2L$ for one of these four pairs, and $\Delta\le e^{48/L}$ without a large overlap and $\Delta\le e^{48L}$ always. Further

$$
\pi\ge2^{-F}e_0^{\,n}(1-2^{-c})^{k+c}(1-2^{-y})^{k+c}\ge(1-2/L)\,2^{-F}e_0^{\,n},
$$

so (1) of Theorem 125 holds: $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi^{2}2^{\Lambda}\Delta$. The counting and the summing are as there (a large overlap has more than $L/3$ points, all counted in $a$, because $(C\cup T)\cap(C'\cup T')$ is the union of four cells). So the far pairs contribute at most $(1+o(1))E[W'']^{2}$.

#### The close pairs

Let $i>\frac34M$. For $S'$: $O_S=S'\cap S$, $N_S=S'\setminus S$, $m=|N_S|=k-i<\frac14M$; a point of $N_S$ is of *kind a* if it lies in $O$ and of *kind u* if it lies in $C\cup T$; $A_S$ and $B_S$ are their numbers. For $T'$: $N_T=T'\setminus T$, $j=|N_T|$; a point of $N_T$ is of *kind a* if it lies outside $\mathcal U\cup S'$ and of *kind u* otherwise (then it lies in $(S\setminus S')\cup C$); $A_T$ and $B_T$ are their numbers.

**$m+j\ge1$.** If $m=0$ then $S'=S$, hence $C'=C$ on $G_\omega\wedge G_{\omega'}$; if also $j=0$ then $T'=T$ and $\omega'=\omega$.

Fix $\omega$, $S'$ and $T'$, and let $U_0=\mathcal U\cup S'\cup T'$ (at most $5M$ points). We bound the sum of $P(G_\omega\wedge G_{\omega'})$ over the configurations $\omega'=(S',C^{*},T')$, that is, over the sets $C^{*}$.

*The device.* Let $G^{-}_\omega$ be $G_\omega$ without the requirements (d1) to (d4) of the points of $U_0$. The requirements (d2), (d3) are dropped altogether, and they have probability at least $(1-2^{-c})^{2M}(1-2^{-y})^{2M}\ge1-2/L$; at most $10M$ requirements (d1) or (d4) are dropped, each of probability at least $1-3L/n$. So $P(G^{-}_\omega)\le(1+o(1))\pi$. The event $G^{-}_\omega$ consists of (f) and of requirements for arrows that begin outside $U_0$.

*The cost arrows of $S'$.* As in Theorem 125: for every $z\in N_S$ the $i$ arrows from $O_S$ to $z$, and for $z$ of kind a also the $i$ arrows from $z$ to $O_S$. They are $i(2A_S+B_S)$ different arrows inside $S'$, all absent if $S'$ is independent, and none is forbidden for $\omega$.

*The cost arrows of $T'$, given $C^{*}$.* If $G_{\omega'}$ holds, $T'$ is independent and sends no arrow into $C^{*}$. Take

- for $z\in N_T$ of kind a: the $c$ arrows from $z$ to the points of $C^{*}$, and the arrows between $z$ and the points of $T'$ in both directions, with the loop at $z$. Over all such $z$ these are $A_T\,c+A_T(2y-A_T)\ge A_T(c+y)$ arrows. None is forbidden for $\omega$, because $z\notin\mathcal U$.
- for $z\in N_T$ of kind u: the arrows from $z$ to the points of $C^{*}\setminus S$. Since $C^{*}$ is disjoint from $S'$, $|C^{*}\cap S|\le|S\setminus S'|=m<\frac14M$, so these are at least $c-\frac14M\ge\frac12M$ arrows. None is forbidden for $\omega$: $z\in S\cup C$, and an arrow that begins in $S\cup C$ is forbidden only if it ends in $S$.

Call their number $\kappa_T$; $\kappa_T\ge A_T(c+y)+\frac12MB_T$, whatever $C^{*}$ is. The cost arrows of $T'$ begin in $T'\subseteq U_0$ and end in $C^{*}\cup T'$, which is disjoint from $S'$; so none of them is a cost arrow of $S'$, and none ends in $S'$.

*One $C^{*}$, and the sum.* Let $K$ be the event that $G^{-}_\omega$ holds and no cost arrow of $S'$ is present, $H(C^{*})$ the event that $Z(S')\setminus S'=C^{*}$, and $J(C^{*})$ the event that no cost arrow of $T'$ (given $C^{*}$) is present. If $G_\omega\wedge G_{\omega'}$ holds for $\omega'=(S',C^{*},T')$, then $K$, $H(C^{*})$ and $J(C^{*})$ hold. Now $H(C^{*})$ concerns only arrows that end in $S'$; $K$ concerns the forbidden arrows of $\omega$, arrows that begin outside $U_0$, and arrows inside $S'$; and the cost arrows of $T'$ begin in $U_0$, are not forbidden for $\omega$, and do not end in $S'$. So $J(C^{*})$ is independent of $K\wedge H(C^{*})$, and

$$
\sum_{C^{*}}P\big(K\wedge H(C^{*})\wedge J(C^{*})\big)\le\sum_{C^{*}}P\big(K\wedge H(C^{*})\big)\,2^{-A_T(c+y)-\frac12MB_T}\le P(K)\,2^{-A_T(c+y)-\frac12MB_T},
$$

because the events $H(C^{*})$ exclude each other. As in Theorem 125, $P(K)\le(1+o(1))\,\pi\,2^{-i(2A_S+B_S)}$. So for fixed $\omega$, $S'$, $T'$:

$$
\sum_{C^{*}}P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi\;2^{-i(2A_S+B_S)}\;2^{-A_T(c+y)-\frac12MB_T}. \tag{1}
$$

*Counting and summing.* Fix $\omega$ and the numbers $A_S,B_S,A_T,B_T$. The set $S'$ can be chosen in at most $M^{m}n^{A_S}(2M)^{B_S}$ ways, as in Theorem 125. The set $T'$: its old points in $\binom yj\le y^{j}$ ways, its new points of kind a in at most $n^{A_T}$ ways and those of kind u in at most $(2M)^{B_T}$ ways. With $2^{-i}\le n^{-3/4}$, $n2^{-(c+y)}=\alpha\le2/L$ and $2^{-M/2}\le n^{-1/2}$, the close pairs with these numbers contribute at most

$$
2\pi\,\big(2M^{2}n^{-1/2}\big)^{m}\Big(\frac{2y}L\Big)^{A_T}\Big(\frac{2My}{\sqrt n}\Big)^{B_T}\le2\pi\,\big(2M^{2}n^{-1/2}\big)^{m}\Big(\frac{2y}L\Big)^{j}.
$$

There are at most $(m+1)(j+1)$ choices of the four numbers for given $m$ and $j$. Summing over $m\ge0$, $j\ge0$ with $m+j\ge1$ gives at most $C_2\,\pi\,y/L$, and summing over $\omega$: the close pairs contribute at most $C_2\,\dfrac{\log L}{L}\,E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: a good configuration gives a partition, with probability near 1

Fix $\omega$ and condition on $G_\omega$. This involves only arrows that end in $\mathcal U$; for the points of $O$ it says that each sends an arrow into $S$ and an arrow into $C\cup T$, and these events are independent for different points. Let

$$
V_1=\{v\in O:\ v\text{ sends no arrow into }C\},\qquad V_2=\{v\in O:\ v\text{ sends no arrow into }T\},\qquad A=O\setminus(V_1\cup V_2).
$$

By (d4), $V_1$ and $V_2$ are disjoint, every point of $V_1$ sends an arrow into $T$, and every point of $V_2$ sends one into $C$. Given $G_\omega$, a point of $O$ lies in $V_1$ with probability $2^{-c}(1-2^{-y})/(1-2^{-(c+y)})\ge0.99\,\mu/n$ and in $V_2$ with probability $2^{-y}(1-2^{-c})/(1-2^{-(c+y)})\ge\frac1{5L^{2}}$, independently for different points. So $|V_1|\ge1.5L$ outside an event of probability $e^{-(0.45L)^{2}/(2\cdot1.95L)}\le n^{-0.07}$ (Chernoff, with mean at least $1.95L$), and $|V_2|\ge n/(10L^{2})$, $|A|\ge n/2$ outside an event of probability $e^{-n^{1/2}}$.

No arrow that ends in $O$ has been looked at, and the points of $V_1$, $V_2$, $A$ were selected by arrows that leave them. So every point sends an arrow into $V_1$, into $V_2$ and into $A$, except with probability $n2^{-1.5L}+2n\,2^{-n/(10L^{2})}\le2n^{-1/2}$.

Then $S,C,T,V_1,V_2,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition:

- $Z(S)=S\cup C$: (f) and (d1);
- $Z(C)=T\cup V_1$: the points of $T$ send no arrow into $C$ by (f), those of $S\cup C$ send one by (d2), and a point of $O$ sends one exactly if it is not in $V_1$;
- $Z(T)=T\cup V_2$: the points of $T$ send none by (f), those of $S\cup C$ send one by (d3), and a point of $O$ sends one exactly if it is not in $V_2$;
- $Z(V_1)=Z(V_2)=Z(A)=\emptyset$.

With $W$ the number of configurations for which $G_\omega$ holds and this succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$; since $E[W'']\to\infty$, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$ and $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full for everything that differs from Theorem 125; the lemma on $\Lambda$, the bound (1) there for one far pair with its counting and summing, the bounds for $U^{k}/k!$ and $U^{c}e^{-U}/c!$, and the cost arrows of $S'$ are taken from Theorem 125 with the changes stated.
- **Where the kernel costs.** For a given seed and class, the expected number of sets $T$ is about $\alpha^{y}/y!$, which is $e^{-c\log^{2}L}$: tiny, but only a power of $L$ in the exponent, against the $e^{1.25L}$ seeds. The number of points of $Z(C)$ is taken as $2L$ to $4L$, just enough for $V_1$ to receive an arrow from every point. $T$ has between $2\log_2L+1$ and $2\log_2L+2$ points: that is what (d3) needs (the $2L$ points of $S\cup C$ all send arrows into $T$) and what the close pairs need ($y\alpha\to0$); for the points of $V_1$ alone a bounded $\alpha$ would do. A larger $Z(C)$ would need a larger $T$, at a cost of $2^{-y^{2}}$.
- **$T$ is not determined by the seed.** Two configurations may have the same $S$ and $C$ and different sets $T$. They are among the close pairs ($m=0$, $j\ge1$): each new point of $T'$ has $n$ choices and must send no arrow into $C$ or $T'$, which leaves the factor $\alpha\le2/L$. This is where the bound for the close pairs is only $\log L/L$ and not a power of $n$.
- **The sum over $C^{*}$.** The class of $S'$ is not looked at; the bound uses only that it is determined by the arrows that end in $S'$, and that the arrows from the new points of $T'$ into it are other arrows.
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ from the formulas above, over the sizes with $L_0\le L<L_0+10$ evaluated on both sides of every jump of the sizes (between jumps it is concave in $L$): smallest value $-40.1$, $-7.1$, $65.3$, $234.7$, $601.2$ for $L_0=40,80,160,320,640$, largest $-11.6$, $27.3$, $111.3$, $303.3$, $714.3$. It exceeds $1$ at all sizes from about $L=98.1$; the smallest value is $0.94L$ at $L\approx640$. Nothing was simulated.
- **The classifier.** `CentralFrames.seedClassKernel` recognises the class (status CHAIN).
- Checked by a second AI session, not reviewed by a person. It found no error or gap. It was asked to attack the close pairs hardest: it listed the arrows on which each of the events $K$, $H(C^{*})$, $J(C^{*})$ depends and confirmed that they are disjoint, checked that no pair of configurations escapes both counts, and tested by brute force 40,000 close pairs (18,214 with $S'=S$; new points of $T'$ in $O$, in $C$ and in $S\setminus S'$): the cost arrows were distinct, not forbidden for $\omega$, forbidden for $\omega'$, and at least as many as stated, in every pair. It checked all 36 pairs of clusters of step 3 on 300 sampled frames, and recomputed the expected numbers. No absence rule of the classifier holds for the class.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the changes to Theorem 125 carry through completely. The arrows of $T'$ begin in $T'\subseteq U_0$ and end in $C^*\cup T'$; the events $K$, $H(C^*)$, $J(C^*)$ depend on disjoint sets of arrows for each $C^*$, and the $H(C^*)$ are pairwise disjoint. $P(G^-)$ is $\pi$ divided by the product of the dropped independent factors, each $1-o(1)$ in total.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S126`, `S126_chi` (`Maths/Statements/S126.lean`, `Maths/Random/S126*.lean`): class 8252919 is present at p = 1/2 (limit only), so its χ is not in ML^as; the book's configurations and second moment, with other sizes, Chebyshev for Chernoff and cruder bounds for the far and close pairs; the remarks not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
