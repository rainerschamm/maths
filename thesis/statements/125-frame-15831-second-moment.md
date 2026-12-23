# Theorem 125: Frame 15831 is present, with the second moment written out

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

Frame 15831 is the fifth frame of [Theorem 59](059-chains.md). There its first moment is written out, and the second moment is given as a list of changes to [Theorem 62](062-frames-30639-16239-present.md) and [Lemma 63](063-determined-few-common.md). Here the whole proof is written out, by the method of [Theorem 121](121-three-cycle-with-pendant.md): pairs of configurations are *far* or *close*; for the far ones the forbidden arrows of the two configurations coincide too rarely, and for the close ones the new points of the second configuration cost more than their number of choices. Nothing is taken from Theorem 62.

Frame 15831 has the absent arrows 14, 22, 32, 43, 44. Write $s=y_2$, $c=y_3$, $t=y_4$, $w=y_1$: $s$ and $t$ have no loop, $c$ has no arrow to $s$, $t$ has no arrow to $c$, and $w$ has no arrow to $t$. So

$$
N_s=\{s,c\},\qquad N_c=\{t\},\qquad N_t=\{t,w\},\qquad N_w=\emptyset,
$$

and by [Lemma 38](038-set-equations.md), with $S,C,T,P_w$ the clusters, a partition is a cover with

$$
S\text{ independent},\quad Z(S)=S\cup C,\qquad Z(C)=T,\qquad T\text{ independent},\quad Z(T)=T\cup P_w,\qquad Z(P_w)=Z(A)=\emptyset .
$$

**Theorem 125.** For $p=\tfrac12$, frame 15831 is present.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

As in Theorem 59: let $k$ be the smallest integer with $U:=n2^{-k}\le2\sqrt2\,L$, $y=\lceil2\log_2L\rceil$, and $c$ the smallest integer with $\mu:=n2^{-c}\le2y$. So

$$
\sqrt2L<U\le2\sqrt2L,\qquad y<\mu\le2y,\qquad k,c<L,\qquad2^{-k},2^{-c}\le3L/n,\qquad2^{-y}\le L^{-2}.
$$

A **configuration** is a triple $\omega=(S,C,T)$ of disjoint sets of sizes $k,c,y$; $\mathcal U$ is their union and $O$ the set of the other points. Its **forbidden pairs** are

$$
S\to S,\qquad C\to S,\qquad T\to C,\qquad T\to T,
$$

and its *forbidden arrows* are the arrows $u\to v$ with $u\in X$, $v\in Y$ for a forbidden pair $X\to Y$ (loops included for $S\to S$ and $T\to T$); there are $F=k^{2}+ck+yc+y^{2}$ of them. $G_\omega$ is the event that

- (f) no forbidden arrow is present (so $S$ and $T$ are independent);
- (d1) every point outside $S\cup C$ sends an arrow into $S$;
- (d2) every point outside $T$ sends an arrow into $C$;
- (d3) every point of $S\cup C$ sends an arrow into $T$.

All these arrows end in $S$, $C$ or $T$. Sorting them by the set in which they end shows that the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-F}(1-2^{-k})^{n-k-c}(1-2^{-c})^{n-y}(1-2^{-y})^{k+c}.
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{k!\,c!\,y!\,(n-|\mathcal U|)!}$.

**$S$ determines the configuration.** If $G_\omega$ holds, then $C=Z(S)\setminus S$ by (f) and (d1), and $T=Z(C)$ by (f) and (d2).

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{1.25L-C_1\log^{2}L}$.

$N\ge\frac12n^{k+c+y}/(k!c!y!)$, and $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{y}2^{-yc}=\mu^{y}$. With $(1-x)^{n}\ge\frac12e^{-nx}$ for $x\le3L/n$ and $(1-2^{-y})^{k+c}\ge1-2L\cdot L^{-2}$,

$$
E[W'']\ge C_0\cdot\frac{U^{k}}{k!}\cdot\frac{U^{c}e^{-U}}{c!}\cdot\frac{\mu^{y}e^{-\mu}}{y!}\cdot2^{-y^{2}} .
$$

Write $U=\gamma L$, $\gamma\in(\sqrt2,2\sqrt2]$. Since $k!\le e\sqrt k(k/e)^{k}$, $k\le L$ and $e\gamma>1$: $U^{k}/k!\ge L^{-1}(e\gamma)^{k}$, and $k\ge L-\log_2(3L)$, so this is at least $L^{-C}(e\gamma)^{L}$. In the same way $U^{c}/c!\ge L^{-1}(e\gamma)^{c}\ge e^{-C\log L\cdot\log\log L}(e\gamma)^{L}$, because $L-c\le\log_2(2y)+1$. For the third factor, $(\mu/y)e^{1-\mu/y}\ge2/e$ on $(1,2]$, so $\mu^{y}e^{-\mu}/y!\ge(2/e)^{y}/(e\sqrt y)\ge L^{-C}$. And $2^{-y^{2}}\ge e^{-C\log^{2}L}$. Together

$$
E[W'']\ge\exp\big(L\,\Phi_1(\gamma)-C_1\log^{2}L\big),\qquad\Phi_1(\gamma)=2+2\ln\gamma-\gamma ,
$$

and $\Phi_1$ is concave with $\Phi_1(\sqrt2)=1.279$, $\Phi_1(2\sqrt2)=1.251$.

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$; the pairs with $\omega'=\omega$ contribute $E[W'']$. For two configurations write $x_{XY'}=|X\cap Y'|$ for the nine *cells* ($X\in\{S,C,T\}$, $Y'\in\{S',C',T'\}$), $a$ for their sum, $i=x_{SS'}$, and $\Lambda$ for the number of arrows that are forbidden for both. Call a pair with $\omega'\ne\omega$

- **close** if $i>\frac34M$;
- **far** otherwise.

#### A lemma on coinciding forbidden arrows

**Lemma.** If $i\le\frac34M$, then $\Lambda\le\frac45Ma$ for large $n$.

*Proof.* $\Lambda$ is the sum of the products $x_{XX'}\,x_{YY'}$ over the 16 pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$ (for the pairs $S\to S$ and $T\to T$ this counts ordered pairs of points, loops included, as the definition of the forbidden arrows does). Call the five cells in the row of $T$ or the column of $T'$ the *small cells*; each is at most $y$, and their sum is at most $2y$. The four products without a small cell are

$$
i^{2},\qquad i\,x_{SC'},\qquad i\,x_{CS'},\qquad i\,x_{CC'}
$$

(from $(S\to S,S'\to S')$, $(S\to S,C'\to S')$, $(C\to S,S'\to S')$, $(C\to S,C'\to S')$). The twelve others contain a small cell. Attach $i^{2}$ to the cell $i$ and each of the three other products above to its second factor; attach a product of a small cell and one of $x_{SC'},x_{CS'},x_{CC'}$ to the latter; and attach a product of two small cells to one of them. Going through the twelve products:

| forbidden pairs of $\omega$, $\omega'$ | product | attached to |
|---|---|---|
| $S\to S$, $T'\to C'$ | $x_{ST'}\,x_{SC'}$ | $x_{SC'}$ |
| $S\to S$, $T'\to T'$ | $x_{ST'}^{2}$ | $x_{ST'}$ |
| $C\to S$, $T'\to C'$ | $x_{CT'}\,x_{SC'}$ | $x_{SC'}$ |
| $C\to S$, $T'\to T'$ | $x_{CT'}\,x_{ST'}$ | $x_{CT'}$ |
| $T\to C$, $S'\to S'$ | $x_{TS'}\,x_{CS'}$ | $x_{CS'}$ |
| $T\to C$, $C'\to S'$ | $x_{TC'}\,x_{CS'}$ | $x_{CS'}$ |
| $T\to C$, $T'\to C'$ | $x_{TT'}\,x_{CC'}$ | $x_{CC'}$ |
| $T\to C$, $T'\to T'$ | $x_{TT'}\,x_{CT'}$ | $x_{CT'}$ |
| $T\to T$, $S'\to S'$ | $x_{TS'}^{2}$ | $x_{TS'}$ |
| $T\to T$, $C'\to S'$ | $x_{TC'}\,x_{TS'}$ | $x_{TC'}$ |
| $T\to T$, $T'\to C'$ | $x_{TT'}\,x_{TC'}$ | $x_{TC'}$ |
| $T\to T$, $T'\to T'$ | $x_{TT'}^{2}$ | $x_{TT'}$ |

So

$$
\begin{aligned}
Ma-\Lambda={}&i\,(M-i)+x_{SC'}(M-i-x_{ST'}-x_{CT'})+x_{CS'}(M-i-x_{TS'}-x_{TC'})+x_{CC'}(M-i-x_{TT'})\\
&+x_{ST'}(M-x_{ST'})+x_{CT'}(M-x_{ST'}-x_{TT'})+x_{TS'}(M-x_{TS'})+x_{TC'}(M-x_{TS'}-x_{TT'})+x_{TT'}(M-x_{TT'}).
\end{aligned}
$$

Each of the nine cells occurs once in front of a bracket. Where two small cells are subtracted in one bracket they lie in the column of $T'$ or in the row of $T$, so their sum is at most $y$. So every bracket is at least $M-i-y\ge\frac14M-y\ge\frac15M$ for large $n$. **Q.E.D.**

#### The far pairs

*One pair.* Keep of $G_\omega\wedge G_{\omega'}$ only:

- that no forbidden arrow of $\omega$ or of $\omega'$ is present: these are $2F-\Lambda$ arrows, all between points of $\mathcal U\cup\mathcal U'$;
- for every point $v\notin\mathcal U\cup\mathcal U'$, its requirements for $\omega$ (event $E_v$: an arrow into $S$ and one into $C$) and for $\omega'$ (event $E'_v$).

These concern different arrows, and the events for different $v$ are independent. Let $e_0=P(E_v)=(1-2^{-k})(1-2^{-c})$. Then

$$
P(E_v\wedge E'_v)=e_0^{2}-(1-e_0)^{2}+P(\neg E_v\wedge\neg E'_v)\le e_0^{2}\big(1+4P(\neg E_v\wedge\neg E'_v)\big),
$$

and $P(\neg E_v\wedge\neg E'_v)\le\sum_{X,X'}2^{-|X\cup X'|}$ over $X\in\{S,C\}$, $X'\in\{S',C'\}$. Each term is $2^{-|X|}2^{-(|X'|-|X\cap X'|)}\le\frac{3L}n2^{-(|X'|-|X\cap X'|)}$. Say the pair has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for one of these four pairs of sets. Without a large overlap each term is at most $3/(nL)$, and always at most $3L/n$. So

$$
\prod_vP(E_v\wedge E'_v)\le e_0^{\,2(n-|\mathcal U\cup\mathcal U'|)}\,\Delta,\qquad\Delta\le\begin{cases}e^{48/L}&\text{without a large overlap}\\ e^{48L}&\text{always.}\end{cases}
$$

On the other hand $\pi\ge2^{-F}e_0^{\,n}(1-2^{-y})^{k+c}\ge(1-2/L)\,2^{-F}e_0^{\,n}$, and $e_0^{-2|\mathcal U\cup\mathcal U'|}\le(1-3L/n)^{-24M}=1+o(1)$, since $|\mathcal U\cup\mathcal U'|\le6M$. Hence

$$
P(G_\omega\wedge G_{\omega'})\le2^{-(2F-\Lambda)}e_0^{\,2(n-|\mathcal U\cup\mathcal U'|)}\Delta\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta . \tag{1}
$$

*Counting.* Fix $\omega$ and the nine cells, of sum $a$. The points of $\omega'$ that lie in $\mathcal U$ can be chosen in at most $M^{a}$ ways (each cell is a subset of a set of at most $M$ points). The other $k+c+y-a$ points in at most $n^{k+c+y-a}/\big((k-a_S)!\,(c-a_C)!\,(y-a_T)!\big)$ ways, where $a_S,a_C,a_T$ are the numbers of points of $S',C',T'$ in $\mathcal U$; and $k!/(k-a_S)!\le M^{a_S}$, and so on. So the number of such $\omega'$ is at most

$$
\frac{n^{k+c+y}}{k!\,c!\,y!}\Big(\frac{M^{2}}n\Big)^{a}\le(1+o(1))\,N\,\Big(\frac{M^{2}}n\Big)^{a},
$$

and for $a=0$ at most $N$.

*Summing.* The far pairs with $a=0$ have $\Lambda=0$ and no large overlap (as $k,c>2\log_2L$), and contribute at most $(1+o(1))N^{2}\pi^{2}=(1+o(1))E[W'']^{2}$. For $a\ge1$, by the lemma and $2^{M}=2n$, $2^{\Lambda}\le(2n)^{4a/5}$, so the far pairs with given cells contribute at most

$$
2\,E[W'']^{2}\,\big(2M^{2}n^{-1/5}\big)^{a}\,\Delta .
$$

A large overlap has more than $L-3\log_2L-3>L/3$ points, all counted in $a$; then $e^{48L}(2M^{2}n^{-1/5})^{a}\le n^{-L/20}$. There are at most $(a+1)^{9}$ patterns of cells with a given $a$, and at most $(3M)^{9}$ in all. So the far pairs with $a\ge1$ contribute at most

$$
E[W'']^{2}\Big(3\sum_{a\ge1}(a+1)^{9}\big(2M^{2}n^{-1/5}\big)^{a}+2(3M)^{9}n^{-L/20}\Big)=o\big(E[W'']^{2}\big).
$$

#### The close pairs

Let $i>\frac34M$. Put $O_S=S'\cap S$ (the *old* points of $S'$) and $N_S=S'\setminus S$ (its *new* points), $m=|N_S|=k-i<\frac14M$. If $m=0$ then $S'=S$, and since $S$ determines the configuration, $G_\omega\wedge G_{\omega'}$ is impossible for $\omega'\ne\omega$. So $m\ge1$. A new point is of *kind a* if it lies in $O$ and of *kind u* if it lies in $C\cup T$; let $A$ and $B$ be their numbers, $m=A+B$. (In step 3 the letter $A$ is the central cluster.)

*The arrows that cost.* If $G_{\omega'}$ holds, $S'$ is independent. Take, for every new point $z$, the $i$ arrows from the points of $O_S$ to $z$; and for every new point $z$ of kind a also the $i$ arrows from $z$ to the points of $O_S$. These are the *cost arrows*: $i(2A+B)$ different arrows, none of them a loop, all absent if $G_{\omega'}$ holds. None is forbidden for $\omega$: an arrow that begins in $S$ is forbidden only if it ends in $S$, and $z\notin S$; and the forbidden arrows of $\omega$ join points of $\mathcal U$, while a point of kind a is not in $\mathcal U$.

*One pair.* Let $U_0=\mathcal U\cup S'$ and let $G^{-}_\omega$ be the event defined like $G_\omega$ but without the requirements (d1), (d2), (d3) of the points of $U_0$. Then

$$
P(G^{-}_\omega)\le\pi\,(1-3L/n)^{-2|U_0|}(1-2^{-y})^{-(k+c)}=(1+o(1))\,\pi .
$$

The event $G^{-}_\omega$ consists of (f) and of requirements for arrows that begin outside $U_0$. The cost arrows begin in $U_0$ and are not forbidden for $\omega$. So they are independent of $G^{-}_\omega$, and

$$
P(G_\omega\wedge G_{\omega'})\le P\big(G^{-}_\omega\text{ and no cost arrow is present}\big)\le(1+o(1))\,\pi\,2^{-i(2A+B)} .
$$

The right side depends only on $S'$. For a fixed $S'$ the events $G_{\omega'}$, over the configurations $\omega'$ with first set $S'$, exclude each other. So the sum of $P(G_\omega\wedge G_{\omega'})$ over these $\omega'$ satisfies the same bound.

*Counting and summing.* Fix $\omega$, $A$ and $B$. The old points can be chosen in $\binom km\le M^{m}$ ways, the new points of kind a in at most $n^{A}$ ways and those of kind u in at most $(2M)^{B}$ ways. With $2^{-i}\le2^{-\frac34M}\le n^{-3/4}$, the close pairs with these numbers contribute at most

$$
(1+o(1))\,\pi\,M^{m}n^{A}(2M)^{B}\,n^{-\frac34(2A+B)}\le2\pi\,\big(Mn^{-1/2}\big)^{A}\big(2M^{2}n^{-3/4}\big)^{B}\le2\pi\,\big(2M^{2}n^{-1/2}\big)^{m}.
$$

There are $m+1$ choices of $(A,B)$ for a given $m\ge1$. Summing over $m$ and then over $\omega$: the close pairs contribute at most $n^{-1/3}E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Step 3: a good configuration gives a partition, with probability near 1

Fix $\omega$ and condition on $G_\omega$. This involves only arrows that end in $\mathcal U$. Look at the arrows from $O$ to $T$; let $P_w$ be the set of points of $O$ that send none, and $A$ the set of the others. A point of $O$ lies in $P_w$ with probability $2^{-y}$, between $\frac12L^{-2}$ and $L^{-2}$, independently; so $|P_w|\ge n/(4L^{2})$ and $|A|\ge n/2$ outside an event of probability $e^{-n^{1/2}}$. No arrow that ends in $O$ has been looked at, and the points of $P_w$ and $A$ were selected by arrows that leave them. So every point sends an arrow into $P_w$ and into $A$, except with probability $2n\,2^{-n/(4L^{2})}$.

Then $S,C,T,P_w,A$ are disjoint, non-empty and cover all points, and by Lemma 38 they form a partition:

- $Z(S)=S\cup C$: (f) and (d1);
- $Z(C)=T$: (f) and (d2);
- $Z(T)=T\cup P_w$: the points of $T$ send no arrow into $T$ by (f), the points of $S\cup C$ send one by (d3), and a point of $O$ sends one exactly if it is in $A$;
- $Z(P_w)=Z(A)=\emptyset$.

With $W$ the number of configurations for which $G_\omega$ holds and this succeeds, $E[W]\ge(1-\varepsilon_n)E[W'']$. Since $E[W'']\to\infty$ by step 1,

$$
E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2},
$$

and $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full. The only things used from elsewhere are Lemma 38 (with the definition of a partition), Chebyshev's inequality, Chernoff's bound for the sizes of $P_w$ and $A$ in step 3, and Stirling's bound $k!\le e\sqrt k(k/e)^{k}$.
- **Why the small set does no harm.** $T$ has only $2\log_2L$ points. In the lemma its cells count for nothing (their brackets are $M$ minus at most $2y$), and for the close pairs $T'$ does not have to be looked at, because it is determined by $S'$. The price of $T$ is in the first moment only: the factor $2^{-y^{2}}$ for its independence.
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ from the formulas above, over the sizes with $L_0\le L<L_0+10$ evaluated on both sides of every jump of the sizes (between jumps it is concave in $L$): its smallest value is $-62.8$, $-37.1$, $17.7$, $173.0$, $522.7$ for $L_0=40,80,160,320,640$, and its largest $-37.3$, $-11.5$, $60.0$, $236.5$, $629.0$. So with these sizes the expected number exceeds $1$ at all sizes only from about $L=145$, and the smallest value is $0.82L$ at $L\approx640$, far from the limit $1.25L$: the term $C_1\log^{2}L$ is large. `scripts/critical_frames_expected.py` sums over all sizes of $C$ and $T$ and finds that the expected number of partitions passes $1$ near $n=2^{11.5}$ (Theorem 59); the sizes here are chosen for the proof, with $2^{-y}\le L^{-2}$.
- **Simulation:** see Theorem 59.
- **For other frames.** Four six-point classes need a second, small independent set that is not determined by the seed. All four are settled with this proof as the model: 8252919 ([Theorem 126](126-seed-class-and-a-kernel.md)), 16117239 ([Theorem 127](127-seed-class-and-an-avoided-set.md)), 8109819 ([Theorem 128](128-seed-class-and-an-independent-missed-set.md)) and 8109821 ([Theorem 129](129-seed-with-an-independent-set-in-its-class.md)).
- Checked by a second AI session, not reviewed by a person. It re-derived every step and found no error or gap. It tested the lemma arrow by arrow on 11,843 pairs (the formula for $\Lambda$ and the identity held exactly; the bound $\frac45Ma$ held whenever $y\le M/40$, and fails for small $M$ with $y$ of 4 to 8, as it may), checked the cost arrows by brute force on 20,000 close pairs, went through all 25 ordered pairs of clusters in step 3, and recomputed the expected numbers. It confirmed that nothing is taken from Theorems 55, 59, 62 or Lemma 63.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, and self-contained: all 16 products of the lemma on $\Lambda$, the far pairs (independence of the kept events, $\Delta\le e^{48/L}$ or $e^{48L}$, the count), the close pairs (the cost arrows are distinct, absent on $G_{\omega'}$, not forbidden for $\omega$ and disjoint from the arrows of $G^-$), and every pair is far or close. (In step 1 the loss in $U^c/c!$ is in fact only a power of $\log L$.)
- *Lean: verified (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s062_present15831_half` (`Maths/Statements/S062Apply.lean`, `Maths/Random/S062*15831.lean`), at p = 1/2, the limit only, with a cruder Λ and other windows: frame 15831 is present. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S125`, `S125_chi`, `S125_determined` (`Maths/Statements/S125.lean`, `Maths/Random/S125Det.lean`): frame 15831 is present at p = 1/2 (limit only) by the earlier Lean proof of Theorem 62, which follows this outline with other sizes and cruder far-pair bounds; the lemma that S determines C and T proved separately; the book's exact far-pair constants not verified as written. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
