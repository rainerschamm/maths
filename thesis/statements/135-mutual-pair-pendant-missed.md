# Theorem 135: A mutual pair with a point that only one cluster misses (classes 20446943 and 20905949)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Both classes are a frame of [Theorem 79](079-mutual-pair-frames-present.md) with one more point $u$ that only one other point misses, and in both the cluster of $u$ has to be found among the points that receive no arrow from a cluster of about $L$ points. In [Theorem 119](119-mutual-pair-with-a-point-missed-by-r.md) (frame 46973 with a point missed by $r$) this was done after the count, by making $\rho=n2^{-|R|}$ larger than $L$. Here the cluster of $u$ is part of the configuration, as the set $V$ is in type B of Theorem 79: the configuration is still determined by its first set, and the extra set costs a factor of the same kind as the set $V$ of type B. All loops are present in both classes.

| Class | absent arrows | $r$ | $q'$ | $t$ | fourth point | $u$ | the two further absent arrows |
|---|---|---|---|---|---|---|---|
| 20446943 (case I) | 21 24 45 53 54 | $y_5$ | $y_4$ | $y_2$ | $v=y_1$ | $y_3$ | $t\to v$ (frame 40699, type B) and $r\to u$ |
| 20905949 (case II) | 12 21 42 53 54 | $y_1$ | $y_2$ | $y_4$ | $b=y_5$ | $y_3$ | $b\to t$ (frame 46973, type A) and $b\to u$ |

In both, $N_r=\{q'\}$ and $N_{q'}=\{r,t\}$. In case I, $N_t=\emptyset$, $N_v=\{t\}$, $N_u=\{r\}$; in case II, $N_t=\{b\}$, $N_b=\emptyset$, $N_u=\{b\}$. By [Lemma 38](038-set-equations.md), with $R,Q,T$ the clusters of $r,q',t$, $V$ or $B$ that of the fourth point and $U$ that of $u$, a partition is a cover with $Z(A)=\emptyset$ for the central cluster and

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad\begin{cases}Z(T)=\emptyset,\ \ Z(V)=T,\ \ Z(U)=R&\text{(case I)}\\ Z(T)=B,\ \ Z(B)=\emptyset,\ \ Z(U)=B&\text{(case II).}\end{cases}
$$

So $U$ consists of points that receive no arrow from $R$ (case I) or from $B$ (case II), and every other point sends an arrow into $U$. Deleting $u$ gives frame 40699 (case I) or 46973 (case II).

**Theorem 135.** For $p=\tfrac12$, classes 20446943 and 20905949 are present.

The proof is that of Theorem 79 with a fifth set and [Lemma 134](134-coinciding-arrows-pendant-missed.md) in place of Lemma 80; in case II it is the proof of [Theorem 117](117-mutual-pair-both-types.md) with the forbidden pair $T\to V$ replaced by $B\to U$. Notation as in Theorem 79: $L=\log_2n$, "for large $n$" is understood, $C_0,C_1,\dots$ are absolute constants, and $q$ denotes the size of $Q$ (the probability $\frac12$ is written out).

### Sizes and configurations

$r$, $q=r-1$, $\rho=n2^{-r}\in(\frac L{\sqrt2},\sqrt2L]$ and $\varsigma=n2^{-q}=2\rho$ are as in Theorem 79, and $u=\lceil L\rceil$, $\mu:=n2^{-u}\in(\frac12,1]$.

- *Case I:* $t$ is the smallest integer with $\tau:=n2^{-t}\le L/\sqrt2$ and $v=\lceil L\rceil$, as in type B of Theorem 79; so $\tau\in(\frac L{2\sqrt2},\frac L{\sqrt2}]$, $\rho/\tau=2$, and $t=r+1$.
- *Case II:* $t$ is the smallest integer with $\tau\le\sqrt2L$, as in type A (so $t=r$, $\tau=\rho$), and $b$ is the smallest integer with $\beta:=n2^{-b}\le L/\sqrt2$; so $\beta\in(\frac L{2\sqrt2},\frac L{\sqrt2}]$ and $b=r+1$.

All five sizes lie between $L-\log_2L-2$ and $M:=L+1$, and $2^{-k}\le3L/n$ for each size $k$.

A **configuration** is a tuple $\omega=(R,Q,T,V,U)$ (case I), respectively $\omega=(R,Q,T,B,U)$ (case II), of disjoint sets with these sizes; $\mathcal U$ is their union, $s$ the sum of the sizes, and $O$ the set of the other $n-s$ points. Let $G_\omega$ be the event that, in case I,

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, from $T$ to $Q$, from $T$ to $V$, or from $R$ to $U$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point sends an arrow into $T$;
- (d4) every point outside $T$ sends an arrow into $V$;
- (d5) every point outside $R\cup T$ sends an arrow into $U$;
- (d6) every point of $O\cup U$ receives an arrow from $T$;
- (d7) every point of $O$ receives an arrow from $R$;

and in case II,

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, from $T$ to $Q$, from $B$ to $T$, or from $B$ to $U$;
- (d1), (d2) as in case I;
- (d3) every point outside $B$ sends an arrow into $T$;
- (d4) every point sends an arrow into $B$;
- (d5) every point outside $B$ sends an arrow into $U$;
- (d6) every point of $O$ receives an arrow from $B$.

Let $W''$ be the number of configurations for which $G_\omega$ holds.

(In case I the requirement that the points of $T$ send arrows into $U$ is left out of $G_\omega$, because those arrows also carry the requirement (d6) for the points of $U$; it is added in step 3.)

**The probability of one configuration.** Sort the arrows by the set in which they end. In case I: the arrows ending in $R$ are subject to (f) (from $Q$) and (d1) (from the others); ending in $Q$, to (f) (from $R\cup T$) and (d2); ending in $T$, to (d3); ending in $V$, to (f) (from $T$) and (d4); ending in $U$, to (f) (from $R$), to (d6) (from $T$; one requirement for each point of $U$) and to (d5) (from the points outside $R\cup T$; one requirement for each such point); ending in $O$, to (d6) (from $T$) and (d7) (from $R$), and nothing else. Within each class the requirements concern disjoint sets of arrows. In case II: ending in $R$ and $Q$ as before; in $T$, (f) (from $B$) and (d3); in $B$, (d4); in $U$, (f) (from $B$) and (d5); in $O$, (d6). So in both cases the requirements concern disjoint sets of arrows, and exactly

$$
\pi:=P(G_\omega)=2^{-F}\cdot\begin{cases}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n}(1-2^{-v})^{n-t}(1-2^{-u})^{n-r-t}(1-2^{-t})^{n-s+u}(1-2^{-r})^{n-s}&\text{(I)}\\ (1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n-b}(1-2^{-b})^{n}(1-2^{-u})^{n-b}(1-2^{-b})^{n-s}&\text{(II),}\end{cases}
$$

with $F=2rq+tq+tv+ru$ (I), respectively $F=2rq+tq+bt+bu$ (II), the number of forbidden arrows. $E[W'']=N\pi$ with $N=\dfrac{n!}{r!\,q!\,t!\,v!\,u!\,(n-s)!}$, respectively with $b!$ in place of $v!$.

**$R$ determines the configuration.** Suppose $G_\omega$ holds. As in Theorem 79, $Q=Z(R)$ by (f) and (d1), and $T=Z(Q)\setminus R$ by (f) and (d2).

- Case I: $V$ is the set of points outside $R\cup Q\cup T$ that receive no arrow from $T$, by (f) and (d6); then $U$ is the set of points outside $R\cup Q\cup T\cup V$ that receive no arrow from $R$, by (f) and (d7).
- Case II: $B=Z(T)$ by (f) and (d3); then $U$ is the set of points outside $R\cup Q\cup T\cup B$ that receive no arrow from $B$, by (f) and (d6).

So at most one configuration with a given first set has $G_\omega$.

**A good configuration gives a partition.** With probability tending to $1$ every point has more than $n/4$ successors, and then every point sends an arrow into $A:=O$, since $|\mathcal U|\le5M$. In case II, (f) and (d1) to (d5) give the equations above. In case I they give all equations except that $Z(U)=R$ needs in addition

- (S) every point of $T$ sends an arrow into $U$.

The clusters are non-empty, disjoint and cover all points.

### Step 1: the expected number

**Claim.** $E[W'']\ge e^{0.35L}$ for large $n$, in both cases.

*Proof.* As in Theorem 79, $N\ge\frac12n^{s}/(\prod k!)$ and $(1-x)^{n}\ge\frac12e^{-nx}$ for $x\le3L/n$. Besides $n^{q}2^{-rq}=\rho^{q}$, $n^{r}2^{-rq}=\varsigma^{r}$, $n^{t}2^{-tq}=\varsigma^{t}$, use $n^{v}2^{-tv}=\tau^{v}$ and $n^{u}2^{-ru}=\rho^{u}$ (case I), respectively $n^{b}2^{-tb}=\tau^{b}$ and $n^{u}2^{-bu}=\beta^{u}$ (case II). The requirements for $U$ to be hit cost at least $\frac12e^{-\mu}\ge\frac12e^{-1}$, and in case I those for $V$ at least $\frac12e^{-1}$. So

$$
E[W'']\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\binom{r+t}r\cdot\begin{cases}\dfrac{\tau^{v}e^{-2\tau}}{v!}\cdot\dfrac{\rho^{u}e^{-\rho}}{u!}&\text{(I)}\\[10pt]\dfrac{\tau^{b}e^{-\tau}}{b!}\cdot\dfrac{\beta^{u}e^{-2\beta}}{u!}&\text{(II).}\end{cases}
$$

(In case I the two factors $e^{-\tau}$ come from (d3) and (d6), the second $e^{-\rho}$ from (d7); in case II, $e^{-\tau}$ comes from (d3) and the two factors $e^{-\beta}$ from (d4) and (d6).) With $\rho=\rho'L$, $\tau=\tau'L$, $\beta=\beta'L$:

- the first three factors are bounded as in Theorem 79, by $L^{-C_1}\exp\big(L(2\ln2-0.068-0.136)\big)$ ($r$ and $t$ differ by at most $1$);
- case I: $\dfrac{\tau^{v}e^{-2\tau}}{v!}\ge L^{-C_1}\exp\big(L\,\Phi_2(\tau')\big)\ge L^{-C_1}e^{-0.761L}$ with $\Phi_2(x)=1+\ln x-2x$, exactly as for type B there; and $\dfrac{\rho^{u}e^{-\rho}}{u!}\ge L^{-C_1}\exp\big(L(1+\ln\rho'-\rho')\big)\ge L^{-C_1}e^{-0.068L}$, since $u=\lceil L\rceil$ and $e\rho'>1$;
- case II: $\dfrac{\beta^{u}e^{-2\beta}}{u!}\ge L^{-C_1}e^{-0.761L}$ in the same way ($\beta'\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$, $L\le u\le L+1$); and $\dfrac{\tau^{b}e^{-\tau}}{b!}\ge L^{-C_1}\exp\big(L(1+\ln\tau'-\tau')\big)\ge L^{-C_1}e^{-0.068L}$: by $b!\le e\sqrt b\,(b/e)^{b}$ and $b\le L$ the factor is at least $(e\tau')^{b}e^{-\tau}/(e\sqrt b)$, and since $L-b\le\log_2L$ and $e\tau'\le e\sqrt2$, $(e\tau')^{b}\ge(e\tau')^{L}L^{-3}$.

The exponents add up to at least $2\ln2-0.068-0.136-0.761-0.068=0.353$. **Q.E.D.**

### Step 2: the second moment of $W''$

$E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$. The pairs with $\omega'=\omega$ give $E[W'']$, and those with $R'=R$, $\omega'\ne\omega$ give $0$, because $R$ determines the configuration. Near, swapped and far pairs are defined as in Theorem 79 (by $x_{RR'}>\frac34M$, $x_{QR'}>\frac34M$, neither), with the 25 cells of Lemma 134. For a fixed $R'$ the events $G_{\omega'}$ exclude each other, so for the near and the swapped pairs it suffices, as there, to sum over $R'$ and $Q'=Z(R')$.

**The far pairs.**

- *One pair.* A point $y\notin\mathcal U\cup\mathcal U'$ (so $y\in O$) has seven requirements for $\omega$ in case I (an arrow into each of $R,Q,T,V,U$, and an arrow from $T$ and one from $R$) and six in case II (an arrow into each of $R,Q,T,B,U$ and one from $B$). With $e_0=P(E_y)$, the product of the corresponding factors $1-2^{-|X|}$, the formula for $\pi$ gives $\pi\ge2^{-F}e_0^{\,n}$, since every factor there has an exponent at most $n$. In the bound for $P(\neg E_y\wedge\neg E'_y)$ of Theorem 79 the sum runs over the 25 pairs of sets into which $y$ has to send an arrow and over the pairs of sets from which it has to receive one ($T,T'$; $T,R'$; $R,T'$; $R,R'$ in case I; $B,B'$ in case II); each set has at most $M$ points and $n2^{-|X|}\le3L$, so each term is at most $\frac{3L}n2^{-(|X'|-|X\cap X'|)}$; failures in opposite directions give $C_3L^{2}/n^{2}$. A *large overlap* is defined with the five sets. Then (1) of Theorem 79 holds, with $\Lambda$ as in Lemma 134.
- *Counting.* The number of $\omega'$ with given numbers in the 25 cells, of sum $a$, is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$, as there.
- *Summing.* By Lemma 134 the two alternatives are those of Lemma 80. With $a\le5M$ the second gives $(2M^{2})^{5M}2^{-M^{2}/8}e^{C_4L}\le n^{-L/9}$; a large overlap has more than $L/3$ points, all counted in $a$. There are at most $(a+1)^{25}$ patterns with a given $a$ and at most $(5M+1)^{25}$ in all. So the far pairs with $a\ge1$ contribute $o(E[W'']^{2})$ and those with $a=0$ at most $(1+o(1))E[W'']^{2}$ (exactly as in [Theorem 117](117-mutual-pair-both-types.md)).

**The device.** As in Theorem 79, for a set $U_0$ of at most $5M$ points ($U_0$ is the set called $U$ there), $G^{-U_0}_\omega$ drops the requirements (d1) to (d7) (case II: (d1) to (d6)) of the points of $U_0$; that is at most $35M$ factors, each at least $1-3L/n$, so $P(G^{-U_0}_\omega)\le(1+o(1))\pi$. Each requirement concerns its own set of arrows (see the sorting above), so this follows from the product formula. Any event about arrows that begin and end in $U_0$, none of them forbidden for $\omega$, is independent of $G^{-U_0}_\omega$.

**The near pairs.** Notation as in Theorem 79: $M_1=R\setminus R'$, $M'=R'\setminus R$, $m=|M'|$, $K=Q\cap Q'$, $J'=Q'\setminus Q$, $j=|J'|$, $U_0=R\cup Q\cup M'\cup J'$, and the events (N1), (N2).

- *Case II.* The two new forbidden pairs $B\to T$ and $B\to U$ touch neither $Q$ nor $R$, so the forbidden arrows of $\omega$ among those of (N1) and (N2) are as there, and the factors $\gamma_z$, $\gamma'_y$ are unchanged. In the sum over $J'$ the number of points outside $O$ is at most $5M$, and $5M\cdot4^{m}\le n$ for $m<L/4$. The near pairs contribute at most $27L^{3}n^{-1}E[W'']$.
- *Case I.* (N1): an arrow from $K\subseteq Q$ to $z\in M'$ is forbidden for $\omega$ only if $z\in R$, which is not the case; an arrow from $z$ to $K$ only if $z\in T$. So $\gamma_z$ is unchanged. (N2): for $y\in J'$ (so $y\notin Q$), an arrow from $y$ to $R$ is never forbidden for $\omega$; an arrow from $R$ to $y$ is forbidden exactly if $y\in U$ (the pair $R\to U$; this is new). Arrows at points of $O$ are never forbidden. So, given $G^{-U_0}_\omega$, the probability of (N1) and (N2) is at most $\prod_{z\in M'}\gamma_z\prod_{y\in J'}\gamma'_y$ with $\gamma_z$ as there and
  $$
  \gamma'_y=4^{-r}\ (y\in O),\qquad4^{-(r-m)}\ (y\in R\cup T\cup V),\qquad2^{-(r-m)}\ (y\in U)
  $$
  (a point of $J'\cap R$ lies in $M_1$, and arrows inside $R$ are not forbidden). The sum of $\prod\gamma'_y$ over the $j$-sets is at most $\frac1{j!}\big(n4^{-r}+3M\,4^{-(r-m)}+u\,2^{-(r-m)}\big)^{j}$. Here $n4^{-r}+3M4^{-(r-m)}\le2\rho^{2}/n\le4L^{2}/n$ as there ($3M\cdot4^{m}\le n$), and $u\,2^{-(r-m)}=u\rho\,2^{m}/n\le2L^{2}2^{m}/n$. So the sum over $J'$ is at most $\frac1{j!}\big(6L^{2}2^{m}/n\big)^{j}$, and with the factors $L^{j}$ (for $K$) and $4^{jm}$ (from the sum over $M'$) the sum over $j$ is at most $\exp(6L^{3}8^{m}/n)=1+o(1)$, because $8^{m}<n^{3/4}$ for $m<L/4$. The rest is as there: the near pairs with given $\omega$ and $m$ have total probability at most $2\pi(13L^{3}/n)^{m}$, and they contribute at most $27L^{3}n^{-1}E[W'']$.

**The swapped pairs.** Notation as in Theorem 79: $Q_0=Q\cap R'$, $M'=R'\setminus Q$, $m'=|M'|\ge1$, $K=Q'\cap R$, $J'=Q'\setminus R$, $j=|J'|$, the events (W1), (W2), and $U_0=R\cup Q\cup M'\cup J'$.

- *Case II.* As in Theorem 117: (W1) is unchanged (an arrow between $K\subseteq R$ and $z\in M'$ is forbidden only if $z\in Q$); in (W2), arrows between $Q_0$ and a point of $J'\cap(Q\cup B\cup U)$ are not forbidden, so these points get the factor $4^{-(r-m')}$. That is at most $3M$ points, and the sum over $J'$ is at most $\frac1{j!}\big(3L^{2}2^{m'}/n\big)^{j}$ as there. The swapped pairs contribute at most $17L^{3}n^{-1}E[W'']$.
- *Case I.* (W1): an arrow from $z\in M'$ to $K\subseteq R$ is forbidden for $\omega$ only if $z\in Q$, which is not the case; an arrow from $K$ to $z$ is forbidden exactly if $z\in U$ (new). So the probability of (W1) is at most $\prod_{z\in M'}\gamma_z$ with $\gamma_z=4^{-(q-j)}$ for $z\notin U$ and $2^{-(q-j)}$ for $z\in U$, and the sum over the $m'$-sets $M'$ is at most
  $$
  \frac1{m'!}\big(n4^{-(q-j)}+u\,2^{-(q-j)}\big)^{m'}\le\frac{4^{jm'}}{m'!}\Big(\frac{\varsigma^{2}+u\varsigma}n\Big)^{m'}\le\frac{4^{jm'}}{m'!}\Big(\frac{12L^{2}}n\Big)^{m'},
  $$
  in place of $\frac{4^{jm'}}{m'!}(n4^{-q})^{m'}$ with $n4^{-q}\le8L^{2}/n$ there (here $\varsigma\le2\sqrt2L$ and $u\le L+1$). (W2): for $y\in J'$, the arrows between $y$ and $Q_0\subseteq Q$ are forbidden for $\omega$ only if $y\in T$ (from $y$ to $Q_0$) or $y\in R$ (excluded); so $y\in J'\cap T$ gets $2^{-(r-m')}$, $y\in J'\cap(Q\cup V\cup U)$ gets $4^{-(r-m')}$ (at most $3M$ points), and $y\in J'\cap O$ gets $4^{-r}$ (arrows at points of $O$ are not forbidden). The sum over $J'$ is at most $\frac1{j!}\big(3L^{2}2^{m'}/n\big)^{j}$ as in Theorem 117. With $L^{m'-1}$ choices of $Q_0$ and $L^{j+1}$ of $K$, the swapped pairs with given $\omega$ and $m'$ have total probability at most
  $$
  (1+o(1))\,\pi\,L^{m'}\frac1{m'!}\Big(\frac{12L^{2}}n\Big)^{m'}\sum_{j\ge0}\frac1{j!}\Big(\frac{L\cdot3L^{2}\cdot8^{m'}}n\Big)^{j}\le2\pi\Big(\frac{12L^{3}}n\Big)^{m'},
  $$
  and they contribute at most $25L^{3}n^{-1}E[W'']$.

Hence $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$, in both cases.

### Step 3: the condition (S) in case I

In case II, let $W=W''$. In case I, let $W$ be the number of configurations for which $G_\omega$ and (S) hold. Write $G_\omega=H_\omega\cap D_\omega$, where $D_\omega$ is the part of (d6) for the points of $U$ (every point of $U$ receives an arrow from $T$) and $H_\omega$ is the rest. The arrows from $T$ to $U$ occur in $G_\omega$ only in $D_\omega$ (they are not forbidden, and (d3), (d4), (d5) concern arrows into $T$, into $V$, and into $U$ from points outside $R\cup T$). So $H_\omega$ is independent of the arrows from $T$ to $U$, while $D_\omega$ and (S) are increasing events in these arrows. By Harris's inequality $P(D_\omega\wedge S)\ge P(D_\omega)P(S)$, hence
$$
P(G_\omega\wedge S)=P(H_\omega)P(D_\omega\wedge S)\ge P(G_\omega)\,P(S)\ge P(G_\omega)\,(1-t\,2^{-u})\ge P(G_\omega)\,(1-M/n).
$$
So $E[W]\ge(1-M/n)E[W'']$, and $W\le W''$ gives $E[W^{2}]\le E[W''^{2}]$. With steps 1 and 2, $E[W^{2}]\le(1+o(1))E[W]^{2}$, and Chebyshev's inequality gives $P(W=0)\to0$. A configuration counted by $W$ gives a partition (with probability tending to $1$, every point sends an arrow into $A=O$). **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The configurations, the event, the product formula, the determination by $R$, step 1, step 3, and every change in the near and the swapped pairs are written out; the far pairs, the device and the unchanged parts of the near and swapped pairs are cited from Theorem 79 (and Theorem 117 for case II). Lemma 134 is complete.
- **Why the extra set is put into the configuration.** In Theorem 119 the cluster of the missed point is built after the count from the points that receive no arrow from $R$, which needs $\rho>L$; there that was affordable. Here it would cost more: in case II the cluster $B$ would need $n2^{-|B|}>L$, and then the requirement that every point sends an arrow into $B$ costs $e^{-L}$ or more, against $e^{-0.761L}$ with $U$ in the configuration (the factor $\Phi_2$ of frame 40699, which also governs case I).
- **The exact expected number.** $\ln E[W'']=\ln(N\pi)$ from the formulas above, with the sizes of the proof, at 2000 positions of $n$ per unit of $L$ (`scripts/thm135_expected.py proof`; the smallest values lie just before a change of $r$):

  | $L_0$ | 20 | 30 | 40 | 60 | 80 | 160 | 320 | 640 |
  |---|---|---|---|---|---|---|---|---|
  | case I, min | $-19.3$ | $-17.5$ | $-15.8$ | $-10.5$ | $-5.3$ | $19.2$ | $72.0$ | $181.6$ |
  | case I, max | $-5.5$ | $0.0$ | $5.4$ | $17.8$ | $30.1$ | $82.5$ | $190.4$ | $409.1$ |
  | case II, min | $-21.3$ | $-20.0$ | $-18.0$ | $-13.3$ | $-7.8$ | $16.5$ | $69.0$ | $178.2$ |
  | case II, max | $-4.7$ | $0.5$ | $5.6$ | $18.2$ | $30.2$ | $82.5$ | $190.3$ | $409.0$ |

  (min and max over $L_0\le L<L_0+1$). So at the worst positions of $n$ the expected number exceeds $1$ only from about $L=96.1$ (case I) and $L=107.2$ (case II), and at $L\approx640$ the smallest value is $0.28L$, below the rate $0.353L$ of step 1 because of the factors $L^{-C_1}$. The exponent of the configurations at the worst position of $n$, computed from the limiting formulas, is $0.355$ in both cases (`scripts/thm135_expected.py exponent`). Nothing was simulated.
- **The predicate.** `CentralFrames.mutualPairPendantMissed` recognises the frames of the hypotheses: six points, all loops, and absent arrows exactly $r\to q'$, $q'\to r$, $t\to q'$ together with $t\to w$, $r\to u$ (case I) or $w\to t$, $w\to u$ (case II). Among the frames with four, five and six points it accepts exactly the two classes 20446943 and 20905949, both OPEN in the current classifier (a scratch run of the time, `predicate-run.txt`, not kept). (*Added 11 December 2026:* both are now MOMENT by this rule; both also satisfy [Theorem 191](191-determined-schemes-with-a-pair-root.md) (the classifier predicate `DeterminedSchemes.theorem191` accepts them), a computer-checked criterion with an independent proof.)
- Checked by a second AI session, not reviewed by a person. It found no mathematical error or gap in either case; it checked the product formula, the use of Harris's inequality in step 3, every ordered pair of clusters, the far pairs, and that the lists of changes for the near and swapped pairs are complete; it recomputed the expected numbers (the smallest value crosses $0$ near $L=97$ in case I and $L=107$ in case II). No absence rule of the classifier holds for either class.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the changes to Theorem 79 carry through in both cases; in case I the only changed factors are $\gamma'_y=2^{-(r-m)}$ and $\gamma_z=2^{-(q-j)}$, and the sums still close. Harris's inequality in step 3 is used in the right direction.
