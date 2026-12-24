# Theorem 131: A mutual pair whose fourth point is missed by a fifth point

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

The frames of [Theorem 79](079-mutual-pair-frames-present.md) have a core $r,q',t$ and a fourth point $v$ (called $w$ there). In type A the cluster $V$ of $v$ is $Z(T)$, in type B it is the set of points that receive no arrow from $T$, and in both $Z(V)$ is small (empty, respectively $T$): $V$ has to receive an arrow from (almost) every point, so it has about $L$ points. Here a fifth point $w$ has no arrow to $v$, so $Z(V)$ must contain a non-empty cluster $P_w$, and $V$ must have clearly fewer than $L$ points, or, if $v$ has no loop, be an independent set. Two constructions:

- **(i) $v$ has a loop.** $T$ gets about $L-\log_2L$ points, so that $V$ (defined by $T$ as in Theorem 79) has a *typical* size between $L/16$ and $L/2$. It is not prescribed and costs nothing; then $P_w$, the points outside that send no arrow into $V$, has at least $\sqrt n/4$ points. The second moment is needed only for the triple $(R,Q,T)$, as in [Theorem 118](118-mutual-pair-and-typed-points.md).
- **(ii) $v$ has no loop.** $V$ must be independent, which costs $2^{-|V|^{2}}$. So $V$ gets only $k=\lceil\log_2(L\log_2L)\rceil$ points, enough for $3L$ given points to send arrows into it with probability $1-o(1)$, and it is part of the configuration, as in Theorem 79 (the four sets are determined by $R$). The independence costs $e^{-O(\log^{2}L)}$, which is negligible against the $e^{1.18L}$ of the core.

**The frames.** Let $\mathcal F$ have central point $x$ and non-central points $r,q',t,v,w$, such that the absent arrows among the non-central points are exactly

- $r\to q'$, $q'\to r$, $t\to q'$ (the core of Theorem 79), and $w\to v$;
- $v\to t$ (**type A**) or $t\to v$ (**type B**);
- and possibly the loop $v\to v$.

All other arrows, and the loops of $r,q',t,w$, are present. Then $N_r=\{q'\}$, $N_{q'}=\{r,t\}$, $N_w=\emptyset$, $N_t=\{v\}$ (A) or $\emptyset$ (B), and $N_v$ consists of $w$, of $t$ in type B and of $v$ if $v$ has no loop. By [Lemma 38](038-set-equations.md), with $R,Q,T,V,P_w$ the clusters of $r,q',t,v,w$ and $A$ the central cluster, a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad Z(T)=\begin{cases}V&\text{(A)}\\ \emptyset&\text{(B)}\end{cases},\qquad Z(V)=P_w\ \cup\ \begin{cases}\emptyset&\text{(A)}\\ T&\text{(B)}\end{cases}\ \cup\ \begin{cases}\emptyset&v\text{ with loop}\\ V&v\text{ without loop}\end{cases},\qquad Z(P_w)=Z(A)=\emptyset .
$$

These are four six-point classes, one for each type and loop:

| Case | Class | absent arrows | $r$ | $q'$ | $t$ | $v$ | $w$ |
|---|---|---|---|---|---|---|---|
| (i), type A | 24625021 | 12 23 35 45 54 | $y_4$ | $y_5$ | $y_3$ | $y_2$ | $y_1$ |
| (i), type B | 20905723 | 13 24 42 53 54 | $y_2$ | $y_4$ | $y_5$ | $y_3$ | $y_1$ |
| (ii), type A | 8255343 | 15 23 32 43 54 55 | $y_2$ | $y_3$ | $y_4$ | $y_5$ | $y_1$ |
| (ii), type B | 16119663 | 15 23 32 43 45 55 | $y_2$ | $y_3$ | $y_4$ | $y_5$ | $y_1$ |

**Theorem 131.** For $p=\tfrac12$, the four classes 24625021, 20905723, 8255343 and 16119663 are present.

Notation as in Theorem 79: $L=\log_2n$, $M=L+1$, the letters $r,q,t$ also denote the sizes of $R,Q,T$ (and $\frac12$ is written out); "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

In all cases $r$, $q=r-1$, $\rho=n2^{-r}\in(\frac L{\sqrt2},\sqrt2L]$ and $\varsigma=n2^{-q}=2\rho$ are as in Theorem 79.

**Case (i).** Let $t$ be the smallest integer with $\tau:=n2^{-t}\le L/4$, so $L/8<\tau\le L/4$. Then $t=L-\log_2\tau$ and $t-r=\log_2(\rho/\tau)\in(1.5,3.5)$, so $t\in\{r+2,r+3\}$; all three sizes are at most $M$, $r+t\ge2L-2\log_2L+1$, and $2^{-r},2^{-q},2^{-t}\le3L/n$. A **configuration** is a triple $\omega=(R,Q,T)$ of disjoint sets of sizes $r,q,t$; $\mathcal U$ is their union, $s=r+q+t$, and $O$ is the set of the other $n-s$ points. $G_\omega$ is the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, or from $T$ to $Q$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) (type B only) every point sends an arrow into $T$.

All these arrows end in $R$, $Q$ or $T$; sorting them by the set in which they end,

$$
\pi=P(G_\omega)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}\cdot\begin{cases}1&\text{(A)}\\ (1-2^{-t})^{n}&\text{(B)},\end{cases}\qquad F=2rq+tq,
$$

and $E[W'']=N\pi$ with $N=\dfrac{n!}{r!\,q!\,t!\,(n-s)!}$, where $W''$ is the number of configurations for which $G_\omega$ holds. If $G_\omega$ holds, then $Q=Z(R)$ and $T=Z(Q)\setminus R$: *$R$ determines the configuration.*

**Case (ii).** Let $k=\lceil\log_2(L\log_2L)\rceil$, so $L\log_2L\le2^{k}<2L\log_2L$. Let $t$ be the smallest integer with $\tau:=n2^{-t}\le\sqrt2k$ (type A), respectively $\tau\le k/\sqrt2$ (type B), so $\tau\in(\frac k{\sqrt2},\sqrt2k]$ (A), respectively $(\frac k{2\sqrt2},\frac k{\sqrt2}]$ (B). Then $t=L-\log_2\tau$ lies between $L-\log_2k-1$ and $L$, $0<t-r<\log_2L$ for large $n$, all four sizes $r,q,t,k$ are at most $M$, and $2^{-r},2^{-q},2^{-t}\le3L/n$. A **configuration** is a tuple $\omega=(R,Q,T,V)$ of disjoint sets of sizes $r,q,t,k$; $\mathcal U$, $s=r+q+t+k$ and $O$ as before. $G_\omega$ is the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, from $T$ to $Q$, or from $V$ to $V$ (loops included: $V$ is independent); and none from $V$ to $T$ (type A), respectively none from $T$ to $V$ (type B);
- (d1), (d2) as in case (i);
- (d3) every point outside $V$ sends an arrow into $T$ (type A); every point sends an arrow into $T$ (type B);
- (d5) (type B only) every point of $O$ receives an arrow from $T$.

There is no requirement (d4) of arrows into $V$ (they are dealt with in step 3). The arrows of (f), (d1) to (d3) end in $R$, $Q$, $T$ or $V$, those of (d5) in $O$, and the only requirements on arrows that end in $V$ are those of (f). So the requirements concern disjoint sets of arrows, and

$$
\pi=P(G_\omega)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}\cdot\begin{cases}(1-2^{-t})^{n-k}&\text{(A)}\\ (1-2^{-t})^{n}(1-2^{-t})^{n-s}&\text{(B)},\end{cases}\qquad F=2rq+tq+kt+k^{2}.
$$

$E[W'']=N\pi$ with $N=\dfrac{n!}{r!\,q!\,t!\,k!\,(n-s)!}$. If $G_\omega$ holds, then $Q=Z(R)$, $T=Z(Q)\setminus R$, and $V=Z(T)$ in type A (by (f) and (d3)), while in type B $V$ is the set of points outside $R\cup Q\cup T$ that receive no arrow from $T$ (by (f) and (d5)). *$R$ determines the configuration.* (This is the configuration of Theorem 79 with $|V|=k$ in place of $v$, the forbidden pair $V\to V$ added and (d4) removed.)

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{1.1L}$ in case (i), type A; $E[W'']\ge e^{0.9L}$ in case (i), type B; and $E[W'']\ge e^{1.1L}$ in case (ii), both types; for large $n$.

*Proof.* As in Theorem 79, $N\ge\frac12n^{s}/(r!q!t!\,[k!])$, $(1-x)^{n}\ge\frac12e^{-nx}$ for $x\le3L/n$, $n^{q}2^{-rq}=\rho^{q}$ and $n^{r+t}2^{-(r+t)q}=\varsigma^{r+t}$; in case (ii) also $n^{k}2^{-kt}=\tau^{k}$. So

$$
E[W'']\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\binom{r+t}r\cdot X,\qquad X=\begin{cases}1&\text{(i), A}\\ e^{-\tau}&\text{(i), B}\\ \dfrac{\tau^{k}e^{-j\tau}}{k!}\,2^{-k^{2}}&\text{(ii)},\ j=1\text{ (A)},\ j=2\text{ (B)}.\end{cases}
$$

- The first factor is at least $L^{-C_1}e^{-0.068L}$, as in Theorem 79.
- In all cases $r+t$ differs from $2L$ by at most $2\log_2L+4$, so the second factor is at least $L^{-C_1}e^{-0.136L}$, as there.
- $\binom{r+t}r\ge L^{-C_1}4^{L}$: with $m=\lfloor(r+t)/2\rfloor$ and $d=|r-m|$ ($d\le2$ in case (i), $d\le\frac12\log_2L$ in case (ii)), $\binom{r+t}r/\binom{r+t}m\ge\big(\frac{m-d}{m+d+1}\big)^{d}\ge1-\frac{d(2d+1)}m\ge\frac12$ for large $n$, so $\binom{r+t}r\ge\frac{2^{r+t}}{4\sqrt{r+t}}$, and $2^{r+t}\ge4^{L}L^{-2}$ in case (i), $2^{r+t}\ge4^{L}L^{-C}$ in case (ii) (there $r+t\ge2L-\log_2L-\log_2k-3$).
- Case (i), B: $X=e^{-\tau}\ge e^{-L/4}$.
- Case (ii): with $\tau=\tau'k$, $k!\le e\sqrt k(k/e)^{k}$ gives $\tau^{k}e^{-j\tau}/k!\ge\exp\big(k(1+\ln\tau'-j\tau')\big)/(e\sqrt k)$, and $1+\ln\tau'-j\tau'\ge-0.068$ (A, $\tau'\in(\frac1{\sqrt2},\sqrt2]$), $\ge-0.761$ (B, $\tau'\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$, the function $\Phi_2$ of [Lemma 46](046-frame-215-first-moment.md)); since $k\le\log_2L+\log_2\log_2L+1$, this is at least $L^{-C_1}$. And $2^{-k^{2}}\ge e^{-C_1\log^{2}L}$.

The exponents add up to at least $2\ln2-0.068-0.136=1.182$, minus $0.25$ in case (i), B; the losses $L^{-C}$ and $e^{-C\log^{2}L}$ are of smaller order. **Q.E.D.**

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$. In every case $R$ determines the configuration, so pairs with $R'=R$, $\omega'\ne\omega$ contribute $0$, and for a fixed $R'$ the events $G_{\omega'}$ exclude each other. Near, swapped and far pairs are defined as in Theorem 79 ($x_{RR'}>\frac34M$, $x_{QR'}>\frac34M$, otherwise). The claim is $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$ in each case.

**Case (i), type A.** $G_\omega$ is word for word the event of step 2 of [Theorem 118](118-mutual-pair-and-typed-points.md) (the triple $(R,Q,T)$ with (f), (d1), (d2)); only the size $t$ differs. That step uses of $t$ only that $t\le M$ (in $t\varsigma+\varsigma^{2}\le13L^{2}$ and in the counting) and, for large overlaps, that the requirement sets $R$, $Q$ have more than $L-\log_2L-2$ points. Both hold. So step 2 of Theorem 118 applies unchanged.

**Case (i), type B.** This is step 2 of Theorem 79, type B, for configurations without the fourth set and without (d4), (d5): the forbidden pairs are $R\to Q$, $Q\to R$, $T\to Q$ ([Lemma 80](080-coinciding-arrows-mutual-pair.md) with $V=V'=\emptyset$, as in Theorem 118), and an outside point has three requirements, arrows into $R$, $Q$ and $T$. The changes:

- *One far pair.* $e_0=(1-2^{-r})(1-2^{-q})(1-2^{-t})$ and $\pi\ge2^{-F}e_0^{\,n}$ by the formula for $\pi$. The sum in the bound for $P(\neg E_y\wedge\neg E'_y)$ runs over the nine pairs $X\in\{R,Q,T\}$, $X'\in\{R',Q',T'\}$, and each term is at most $\frac{3L}n2^{-(|X'|-|X\cap X'|)}$, since $n2^{-|X|}\le3L$ for each of these sets ($n2^{-t}=\tau\le L/4$). A large overlap ($|X\cap X'|>|X'|-2\log_2L$) still has more than $L/3$ points, as all of $r,q,t$ exceed $L-\log_2L-2$. All requirements are for arrows that leave $y$, so (1) of Theorem 79 holds.
- *Counting and summing* with nine cells and $a\le3M$, as in Theorem 118.
- *The device* is unchanged (at most $3M$ points in $U$ apart from $M'\cup J'$, three requirements each, each of probability at least $1-3L/n$).
- *The near and the swapped pairs* are as in Theorem 79 word for word: they use only the absence of arrows between $R'$ and $Q'$, the forbidden arrows of $\omega$ (the same three pairs; an arrow from $z\in M'$ to $K\subseteq Q$ is forbidden only for $z\in T$), and $t\le M$.

**Case (ii), both types.** This is step 2 of Theorem 79, of the same type, with $|V|=k\le M$ in place of $v$, with the forbidden pair $V\to V$ added, and with (d4) removed. The changes:

- *Coinciding forbidden arrows.* Let $\Lambda_{80}$ be the number of arrows that are forbidden for both configurations by the forbidden pairs of Lemma 80 (those of Theorem 79, with $V$ of size $k$). Lemma 80 applies to it (all eight sets have at most $M$ points). An arrow that is forbidden for both but not counted in $\Lambda_{80}$ belongs to the pair $V\to V$ of $\omega$ or to the pair $V'\to V'$ of $\omega'$. Every forbidden arrow of $\omega'$ begins in $\mathcal U'$; so an arrow of $V\to V$ that is forbidden for $\omega'$ begins in one of the $\sum_{Y'}x_{VY'}\le a$ points of $V\cap\mathcal U'$ and ends in one of the $k$ points of $V$: there are at most $ka$ of them, and symmetrically at most $ka$ for $V'\to V'$. So, under the hypothesis of Lemma 80,
  $$
  \Lambda\le\tfrac34Ma+2ka\qquad\text{or}\qquad\Lambda\le Ma-\tfrac18M^{2}+2ka .
  $$
- *One far pair.* The requirements of an outside point $y$ are those of Theorem 79 without the arrow into $V$: arrows into $R$, $Q$, $T$, and in type B an arrow from $T$. $e_0$ is the product of the three, respectively four, factors, and $\pi\ge2^{-F}e_0^{\,n}$ by the formula for $\pi$. The sum for $P(\neg E_y\wedge\neg E'_y)$ runs over the pairs of these sets (and the pair $T,T'$ for the arrows from $T$), each term at most $\frac{3L}n2^{-(|X'|-|X\cap X'|)}$; large overlaps are defined with these sets and have more than $L/3$ points. So (1) of Theorem 79 holds.
- *Counting* is unchanged: at most $(1+o(1))N(M^{2}/n)^{a}$ configurations $\omega'$ with given cells of sum $a$.
- *Summing.* Since $2^{2k}<4L^{2}\log_2^{2}L$, the first alternative gives at most $2E[W'']^{2}\big(2^{2k}\cdot2M^{2}n^{-1/4}\big)^{a}\Delta\le2E[W'']^{2}\big(9L^{5}n^{-1/4}\big)^{a}\Delta$ (as $2^{3M/4}=2^{3/4}n^{3/4}$), and with a large overlap ($a>L/3$) $e^{C_4L}(9L^{5}n^{-1/4})^{a}\le n^{-L/20}$. The second alternative gives at most $2E[W'']^{2}(2^{2k}\cdot2M^{2})^{4M}2^{-M^{2}/8}e^{C_4L}\le E[W'']^{2}n^{-L/9}$, because $(2^{2k}2M^{2})^{4M}=2^{O(L\log L)}$. With at most $(4M+1)^{16}$ patterns the far pairs with $a\ge1$ contribute $o(E[W'']^{2})$, and those with $a=0$ at most $(1+o(1))E[W'']^{2}$.
- *The device* is unchanged ($|\mathcal U|\le4M$; every dropped requirement has probability at least $1-3L/n$, including (d5)). It still holds that $G^{-U}_\omega$ says nothing about an arrow that begins and ends in $U$ unless it is forbidden for $\omega$: the requirements of points outside $U$ concern arrows that begin outside $U$ ((d1) to (d3)) or end outside $U$ ((d5)).
- *The near pairs.* The arrows of (N1), (N2) are not forbidden for $\omega$ except as in Theorem 79: an arrow between $z\in M'$ and $K\subseteq Q$ is forbidden only from $z\in T$ (the new pair $V\to V$ and the pair $V\to T$ or $T\to V$ do not meet $Q$), and arrows between $J'$ and $R$ only for points of $Q$. So $\gamma_z$ and $\gamma'_y$ are as there ($\gamma_z=4^{-(q-j)}$ for $z\in V$). The number of points of $\mathcal U$ outside $O$ is at most $4M$, and $4M\cdot4^{m}\le n$ for $m<L/4$. The near pairs contribute at most $27L^{3}n^{-1}E[W'']$.
- *The swapped pairs.* Arrows between $Q$ and $V$ are not forbidden, so (W1), (W2) and $\gamma''_y$ are as there. The swapped pairs contribute at most $17L^{3}n^{-1}E[W'']$.

### Step 3: given a good configuration, the rest works with probability near 1

Fix $\omega$ and condition on $G_\omega$. In case (i), type A, this involves only arrows that end in $R$ or $Q$; in case (i), type B, arrows that end in $R$, $Q$ or $T$; in case (ii), arrows that end in $R$, $Q$, $T$, arrows inside $V$, the arrows between $T$ and $V$ of the forbidden pair, and in type B the arrows from $T$ to $O$. All other arrows are independent and uniform given $G_\omega$. In type B of both cases, for $u\in T$ and $w\in O$, the conditional probability that $u\to w$ is absent is at most $\frac12$, independently over $w$, once the arrows from $T$ to $w$ are conditioned only to be not all absent: in case (ii) by (d5), and in case (i) for $w\notin V$ after stage 1 (where these arrows are looked at for the first time).

**Case (i).**

*Stage 0 (type A only).* Every point of $\mathcal U$ sends an arrow into $T$ (these arrows end in $T$ and have not been looked at), except with probability $3M2^{-t}\le3ML/n$. (In type B this is part of (d3).)

*Stage 1.* Let $V$ be the set of points of $O$ that send no arrow into $T$ (type A), respectively receive no arrow from $T$ (type B). The arrows looked at here (from $O$ to $T$, respectively from $T$ to $O$) are not involved in $G_\omega$. So $|V|$ is binomial with $n-s$ trials and probability $2^{-t}$, of mean $\mu=(n-s)2^{-t}\in(L/9,L/4]$, and by Chernoff's bounds $L/16\le|V|\le L/2$ except with probability $e^{-L/100}+e^{-L/12}$ (lower tail: $\exp(-\mu\delta^{2}/2)$ with $\delta=\frac7{16}$ and $\mu>L/9$; upper tail: $\exp(-\mu_H/3)$ with $\mu_H=L/4\ge\mu$).

*Stage 2.* Every point of $R\cup Q\cup V$, and in type A also every point of $T$, sends an arrow into $V$. These arrows end in $V\subseteq O$; the only arrows ending in $O$ that have been looked at are those from $T$ (type B), and those are not needed. So, given $|V|\ge L/16$, this fails with probability at most $4M2^{-L/16}=4Mn^{-1/16}$.

*Stage 3.* Let $P_w$ be the set of points of $O\setminus V$ that send no arrow into $V$, and $A=O\setminus(V\cup P_w)$. These arrows have not been looked at; each point of $O\setminus V$ lies in $P_w$ independently with probability $2^{-|V|}\ge n^{-1/2}$. So $|P_w|\ge\frac14\sqrt n$ and $|A|\ge n/4$ except with probability $e^{-c\sqrt n}$.

*Stage 4.* Every point sends an arrow into $P_w$ and into $A$. These arrows end in $O\setminus V$. In type A none of them has been looked at; in type B only those from $T$, and each of those is present with conditional probability at least $\frac12$, independently. The sets $P_w$ and $A$ were chosen by arrows that leave their points. So this fails with probability at most $2n2^{-\sqrt n/4}$.

*It is a partition.* The sets $R,Q,T,V,P_w,A$ are disjoint, non-empty and cover all points. By Lemma 38: $Z(R)=Q$ and $Z(Q)=R\cup T$ by (f), (d1), (d2). In type A, $Z(T)=V$ by stage 0 and the definition of $V$; in type B, $Z(T)=\emptyset$ by (d3). $Z(V)=P_w$ (A), respectively $T\cup P_w$ (B): the points of $T$ send no arrow into $V$ in type B by the definition of $V$, the points of $R$, $Q$, $V$ (and of $T$ in type A) send one by stage 2, those of $A$ by definition, and those of $P_w$ none. $Z(P_w)=Z(A)=\emptyset$ by stage 4.

**Case (ii).**

*Stage 1.* Every point of $R\cup Q$, and in type A also every point of $T$, sends an arrow into $V$. These arrows end in $V$ and are not arrows inside $V$ or between $T$ and $V$ of type B; they have not been looked at. This fails with probability at most $3M2^{-k}\le3M/(L\log_2L)\to0$.

*Stage 2.* Let $P_w$ be the set of points of $O$ that send no arrow into $V$, and $A=O\setminus P_w$. These arrows have not been looked at; each point of $O$ lies in $P_w$ independently with probability $2^{-k}>1/(2L\log_2L)$. So $|P_w|\ge n/(5L\log_2L)$ and $|A|\ge n/3$ except with probability $e^{-cn/(L\log L)}$.

*Stage 3.* Every point sends an arrow into $P_w$ and into $A$. These arrows end in $O$; in type A none of them has been looked at, in type B only those from $T$, each present with conditional probability at least $\frac12$, independently. This fails with probability at most $2n2^{-n/(5L\log_2L)}$.

*It is a partition.* Disjoint, non-empty, covering. $Z(R)=Q$, $Z(Q)=R\cup T$ by (f), (d1), (d2). In type A $Z(T)=V$ by (f) and (d3); in type B $Z(T)=\emptyset$ by (d3). $Z(V)=V\cup P_w$ (A), respectively $V\cup T\cup P_w$ (B): $V$ is independent and in type B receives no arrow from $T$ by (f); the points of $R\cup Q$ (and of $T$ in type A) send an arrow into $V$ by stage 1, those of $A$ by definition, those of $P_w$ none. $Z(P_w)=Z(A)=\emptyset$ by stage 3.

**Conclusion.** In each case the failure probability of the construction, given $G_\omega$, is at most some $\varepsilon_n\to0$, uniformly in $\omega$. Let $W$ be the number of configurations for which $G_\omega$ holds and the construction succeeds. Then $E[W]\ge(1-\varepsilon_n)E[W'']$, $W\le W''$, and since $E[W'']\to\infty$ by step 1, $E[W^{2}]\le E[W''^{2}]\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$. So $P(W=0)\to0$, and each class is present. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** Steps 1 and 3 in full. Step 2 as lists of changes: to step 2 of Theorem 118 (case (i), A), to step 2 of Theorem 79, type B, with the fourth set removed (case (i), B), and to step 2 of Theorem 79 with a small independent fourth set and without (d4) (case (ii)); the bound on the additional coinciding arrows of the pair $V\to V$ is written in full.
- **Why the size of $T$ in case (i).** $Z(V)$ must contain the non-empty cluster $P_w$, and the remaining points of $Z(V)$ must be exactly $P_w$ (and $T$ in type B), so $V$ must have clearly fewer than $L$ points; it must also have more than $\log_2L$ points, so that the $O(L)$ points of $\mathcal U\cup V$ send arrows into it. With $\tau\in(L/8,L/4]$ its typical size is between $L/16$ and $L/2$, with no cost in the expected number: only the binomial factor $\binom{r+t}r$ sees $t$, and $t$ is still $L-O(\log L)$. In type B the requirement $Z(T)=\emptyset$ costs $e^{-\tau}\ge e^{-L/4}$; a smaller $\tau$ would cost less, but the concentration of $|V|$ needs $\tau$ of order $L$ (or at least $\gg\log L$).
- **Why $k=\lceil\log_2(L\log_2L)\rceil$ in case (ii).** The independence of $V$ costs $2^{-k^{2}}$; stage 1 needs $3M\,2^{-k}\to0$. $k=\lceil2\log_2L\rceil$ (as for the set $T$ of [Theorem 125](125-frame-15831-second-moment.md)) also works, but makes the expected number exceed $1$ only from about $L=155$ (type A) and $L=182$ (type B).
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ from the formulas above, over $L_0\le L<L_0+1$, evaluated on both sides of every jump of the sizes (between jumps $\ln E[W'']$ is concave in $L$, so the minimum is at a jump) (`scripts/thm131_expected.py`; the sizes $r$, $t$ have period $1$ in $L$ up to the slow drift of the bounds, and $k$ changes only at isolated $L$):

  | $L_0$ | (i) A: min / max | (i) B: min / max | (ii) A: min / max | (ii) B: min / max |
  |---|---|---|---|---|
  | 20 | 7.0 / 17.6 | 3.3 / 13.6 | −30.0 / −18.8 | −33.7 / −23.2 |
  | 40 | 27.6 / 42.2 | 20.4 / 36.5 | −18.7 / −4.1 | −23.2 / −9.2 |
  | 80 | 71.8 / 94.8 | 57.5 / 84.7 | ≈1.0 / 37.2 | −4.9 / 31.6 |
  | 160 | 163.3 / 203.4 | 134.8 / 183.4 | 77.9 / 118.4 | 71.4 / 111.5 |
  | 320 | 349.3 / 422.9 | 292.6 / 382.9 | 249.3 / 322.4 | 242.0 / 314.7 |
  | 640 | 724.6 / 864.2 | 611.4 / 784.2 | 608.4 / 746.7 | 600.4 / 738.3 |

  Checked on a grid of step $10^{-5}$ near the jumps of the sizes (a grid of step $0.005$ misses short dips): $\ln E[W'']>0$ for all $L>13.23$ (24625021), $L>16.55$ (20905723), $L>68.60$ (8255343) and $L>84.91$ (16119663); windows of width 3 in $L$ give the same minima as windows of width 1. (The minima are the exact values just before the jumps of the sizes.) The smallest values at $L\approx640$ are $1.13L$, $0.95L$, $0.95L$ and $0.94L$, approaching the bounds $1.18L$, $0.93L$ (exceeded already: the bound for B uses $\tau\le L/4$ at its worst), $1.18L$ and $1.18L$ slowly. The worst positions are at fractional part of $L$ near $0.83$ to $0.88$ and $0.41$ to $0.43$. Nothing was simulated.
- **The predicate.** `CentralFrames.mutualPairMissedFourth` recognises the frames of the hypotheses: six points, absent arrows exactly $r\to q'$, $q'\to r$, $t\to q'$, $w\to v$, one of $v\to t$, $t\to v$, and possibly $v\to v$. Among the classes with four, five and six points it accepts exactly the four classes above, all OPEN in the current classifier (`predicate-run.txt`).
- **Relation to other statements.** Without $w$ (and with the loop of $v$) the frames are 46973 and 40699 of Theorem 79. Case (i), A is close to Theorem 118 with a further point of type Z, but $w$ violates (M2) there (its absent arrow goes to $v$, not to or from $t$), and the sizes are different ($t\approx L-\log_2L$ instead of $0.4L$, so that $Z(T)$ is a set of about $L/6$ points and not of $n^{0.6}$). Case (ii) is the analogue of the small independent set $T$ of Theorem 125, with the mutual-pair core in place of the seed and its class.
- **Other values of $p$** are not treated.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error in any of the four cases; it verified that step 2 of Theorem 118 applies with $t$ near $L$, re-derived the bound $\Lambda\le\Lambda_{80}+2ka$ for case (ii), checked every "not looked at" claim of step 3 and all 36 ordered pairs of clusters for each frame, and corrected two numerical remarks (thresholds from a too coarse grid). No absence rule of the classifier holds for any of the four classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every jump of the integer sizes (between jumps the logarithm of the expected number is concave in $L$), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: steps 1 and 3 in full, and every change to Theorems 118 and 79 in step 2 carries through; in case (ii) $\Lambda\le\Lambda_{80}+2ka$ holds. Precision: in case (ii) the failure probability of stage 1, $3M/(L\log_2L)$, tends to $0$ only like $1/\log L$, so the convergence is very slow for those two classes.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S131`, `S131_chi`, `S131_six` (`Maths/Statements/S131.lean`, `Maths/Random/S131*.lean`): the theorem as stated (both types, with or without a loop at v), at p = 1/2, limit only, and the four classes 24625021, 20905723, 8255343, 16119663 (checked by `decide`); one construction for both cases, other sizes, the second moment of Theorem 79 with Lemma 80, a weaker first moment, step 3 by a global event; the remarks and the book's constants not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
