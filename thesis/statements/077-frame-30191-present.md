# Theorem 77: Frame 30191 is present

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

Frame 30191 has the absent arrows 21, 32, 34, 44. Write $s=y_4$, $c=y_3$, $t=y_2$, $u=y_1$. Then $s$ has no loop, and

$$
N_s=\{s,c\},\qquad N_c=\emptyset,\qquad N_t=\{c\},\qquad N_u=\{t\}.
$$

Without $u$ this is frame 215 ([Theorem 45](045-frame-215-present.md)). By [Lemma 38](038-set-equations.md) a partition is a cover $S,C,P,D,A$ (the clusters of $s,c,t,u,x$) with

$$
S\text{ independent},\qquad Z(S)=S\cup C,\qquad Z(C)=\emptyset,\qquad Z(P)=C,\qquad Z(D)=P,\qquad Z(A)=\emptyset .
$$

**Theorem 77.** Let $p=\tfrac12$. The probability that a random frame of size $n$ has a 30191-partition tends to $1$.

**What is different from frame 215.** Let $B$ be the set of points outside $S\cup C$ that receive no arrow from $C$. In frame 215 the cluster $P$ can be taken to be all of $B$. Here $P$ must leave about $L$ points that receive no arrow from it (the cluster $D$), so it can have only about $L-\log_2L$ points; but it has to be a subset of $B$ that still receives an arrow from every point. So $P$ is a *choice* inside $B$, and a seed $S$ can have many partitions or none. This has two consequences for the proof.

- The number of sets $P$ for a given $S$ varies enormously with $|B|$. So the size of $B$ is prescribed: $|B|=b$. Then a seed has at most $\binom b{|P|}$ configurations, a polynomial in $n$.
- Two configurations can have the same seed. These pairs are a new range in the second moment.

Otherwise the proof follows [Theorem 45](045-frame-215-present.md), with [Lemma 78](078-coinciding-arrows-chain.md) in place of the bound for $\Lambda$ in [Lemma 48](048-frame-215-few-common.md).

Throughout, $q=\tfrac12$ and $L=\log_2n$; "for large $n$" is understood where needed, and $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

Let $k$, $c$, $p$ be the smallest integers with

$$
U:=n2^{-k}\le2\sqrt2\,L,\qquad\mu:=n2^{-c}\le L,\qquad\lambda:=n2^{-p}\le\frac L{\sqrt2},
$$

and let $b=\lceil1.4\,L\rceil$, $d=\lceil L\rceil$, $\nu:=n2^{-d}$. So

$$
\sqrt2L<U\le2\sqrt2L,\qquad\tfrac12L<\mu\le L,\qquad\frac L{2\sqrt2}<\lambda\le\frac L{\sqrt2},\qquad\tfrac12<\nu\le1,
$$

and $L-\log_2L-2<k\le c\le p\le L\le d\le L+1$. Put $M=L+1$. Then $k,c,p,d\le M$, $k+b\le2.41M$, and each of $2^{-k},2^{-c},2^{-p},2^{-d}$ is at most $3L/n$.

A **configuration** is a tuple $\omega=(S,C,P,Q,D)$ of disjoint sets with $|S|=k$, $|C|=c$, $|P|=p$, $|Q|=b-p$, $|D|=d$. Write $B=P\cup Q$, $\mathcal U=S\cup C\cup B\cup D$, and $O$ for the set of the other $n_O=n-k-c-b-d$ points. Let $G_\omega$ be the event that

- (g1) no point of $C$ sends an arrow into $S$, and every point of $B\cup D\cup O$ sends one;
- (g2) every point sends an arrow into $C$;
- (g3) no point of $C$ sends an arrow into $B$, and every point of $D\cup O$ receives an arrow from $C$;
- (g4) every point outside $C$ sends an arrow into $P$;
- (g5) no point of $P$ sends an arrow into $D$, and every point of $Q\cup O$ receives an arrow from $P$;
- (g6) every point outside $P$ sends an arrow into $D$.

For a $k$-set $S$ let $W_S$ be the number of configurations with first set $S$ for which $G_\omega$ holds, and $W=\sum_SW_S\,1[S\text{ independent}]$.

**What $S$ determines.** If $S$ is independent and $G_\omega$ holds, then $C=Z(S)\setminus S$ by (g1), and $B$ is the set of points outside $S\cup C$ that receive no arrow from $C$, by (g3). Given $P\subseteq B$, the set $D$ is the set of points outside $S\cup C\cup P$ that receive no arrow from $P$, by (g5). So a configuration with $G_\omega$ is determined by $S$ and $P$, and

$$
W_S\le\binom bp\quad\text{always.} \tag{1}
$$

**A good configuration gives a partition.** Let $S$ be independent and $G_\omega$ hold, and put $A=Q\cup O$. With probability tending to $1$ every point of the frame has more than $n/4$ successors, and then every point sends an arrow into $A$, since $|\mathcal U|\le5L$. By (g1) $Z(S)=S\cup C$; by (g2) $Z(C)=\emptyset$; by (g3) and (g4) $Z(P)=C$; by (g5) and (g6) $Z(D)=P$. So $S,C,P,D,A$ is a 30191-partition.

It remains to show $P(W=0)\to0$.

**The probability of one configuration.** The requirements of a point of $O$ are: it sends arrows into $S$, $C$, $P$ and $D$, and receives arrows from $C$ and from $P$. These six concern different arrows, and

$$
e_0:=(1-2^{-k})(1-2^{-c})^{2}(1-2^{-p})^{2}(1-2^{-d})\ \ge\ 1-\frac{18L}n .
$$

The arrows that $G_\omega$ and "$S$ independent" require to be absent are those of $S\times S$, $C\times S$, $C\times B$ and $P\times D$. Put

$$
\pi_0:=2^{-c(k+b)-pd}\;e_0^{\,n_O}.
$$

This is the probability, given that $S$ is independent, of the absent arrows of $G_\omega$ and of the requirements of the points of $O$; all of these concern different arrows. The remaining requirements are those of the points of $\mathcal U$. Each of them asks for at least one arrow from a given point into (or from) one of the sets $S,C,P,D$, among arrows that are not required to be absent, and fails with probability at most $3L/n$; there are at most $30L$ of them. So, with $N_\omega$ the number of configurations with a given first set,

$$
\big(1-\tfrac{90L^{2}}n\big)\,\pi_0\le P(G_\omega\mid S\text{ independent})\le\pi_0,\qquad\sigma:=E[W_S\mid S\text{ independent}]=(1+o(1))\,N_\omega\pi_0 . \tag{2}
$$

Let $a_k=\binom nk2^{-k^{2}}$. Then $E[W]=a_k\,\sigma$.

### Step 1: the expected number

**Claim.** For large $n$,

$$
E[W]\ge e^{0.25L},\qquad\frac{E[W]}{\binom bp}\ge n^{-0.85},\qquad\sigma\ge n^{-5}. \tag{3}
$$

*Proof.* As in [Lemma 46](046-frame-215-first-moment.md): $e_0^{\,n}\ge\frac12e^{-U-2\mu-2\lambda-\nu}$, and each binomial coefficient $\binom{n-j}{r}$ that occurs is at least $\frac12n^{r}/r!$. Since $N_\omega=\binom{n-k}c\binom{n-k-c}b\binom bp\binom{n-k-c-b}d$ and $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{b}2^{-cb}=\mu^{b}$, $n^{d}2^{-pd}=\lambda^{d}$,

$$
E[W]\ge C_0\cdot\frac{U^{k}}{k!}\,\frac{U^{c}}{c!}\,e^{-U}\cdot\frac{\mu^{b}}{b!}\,e^{-2\mu}\cdot\binom bp\cdot\frac{\lambda^{d}}{d!}\,e^{-2\lambda}.
$$

Write $U=\gamma L$, $\mu=\beta L$, $\lambda=\beta'L$, so $\gamma\in(\sqrt2,2\sqrt2\,]$, $\beta\in(\frac12,1]$, $\beta'\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$. With $r!\le e\sqrt r\,(r/e)^{r}$:

- $\dfrac{U^{k}}{k!}\dfrac{U^{c}}{c!}e^{-U}\ge L^{-C_1}e^{L\Phi_1(\gamma)}$ with $\Phi_1(\gamma)=2+2\ln\gamma-\gamma\ge1.251$, exactly as in Lemma 46 (there the second set also has between $L-\log_2L-2$ and $L$ points).
- $\dfrac{\mu^{b}}{b!}e^{-2\mu}\ge\dfrac1{e\sqrt b}\Big(\dfrac{e\mu}b\Big)^{b}e^{-2\mu}\ge L^{-C_1}e^{L\,g(\beta)}$ with $g(\beta)=1.4\big(1+\ln\frac\beta{1.4}\big)-2\beta$. The function $g$ is concave, $g(\frac12)=-1.042$ and $g(1)=-1.072$; so $g(\beta)\ge-1.072$.
- $\binom bp\ge\binom b{\lceil L\rceil}\ge L^{-C_1}e^{0.837L}$, because $b/2\le p\le\lceil L\rceil$ and $1.4\,H(\frac1{1.4})=0.8377$, where $H(z)=-z\ln z-(1-z)\ln(1-z)$.
- $\dfrac{\lambda^{d}}{d!}e^{-2\lambda}\ge L^{-C_1}e^{L\Phi_2(\beta')}$ with $\Phi_2(\beta')=1+\ln\beta'-2\beta'\ge-0.761$, as in Lemma 46.

The sum of the four exponents is at least $1.251-1.072+0.837-0.761=0.255$, which gives the first claim. Without the third factor it is at least $-0.582>-0.85\ln2$, which gives the second. For the third, $a_k\le U^{k}/k!\le e^{U}\le n^{4.1}$ and $E[W]\ge1$. **Q.E.D.**

Two further quantities. Call $S$ **eligible** (for given $C$, $B$) if it is independent and the parts of (g1), (g2), (g3) that do not mention $P$, $Q$, $D$ hold: $C=Z(S)\setminus S$, every point sends an arrow into $C$, and $B$ is exactly the set of points outside $S\cup C$ that receive no arrow from $C$. Let $\mathcal E$ be the expected number of triples $(S,C,B)$ with $S$ eligible. By the first two items above,

$$
\mathcal E\ge L^{-C_1}e^{(1.251-1.072)L}\ge e^{0.17L}. \tag{4}
$$

### Step 2: the second moment, by the overlap of the seeds

For $k$-sets $S,S'$ with $|S\cap S'|=i$ let $h_i$ be the proportion of $k$-sets that meet a given one in $i$ points ([Lemma 47](047-pairs-of-independent-sets.md)), and

$$
B_i:=E\big[W_SW_{S'}\mid S,S'\text{ independent}\big].
$$

Then, as in the proof of [Theorem 45](045-frame-215-present.md),

$$
\frac{E[W^{2}]}{E[W]^{2}}=\sum_{i=0}^{k}h_i\,2^{i^{2}}\,\frac{B_i}{\sigma^{2}} .
$$

Let $\varepsilon=\frac1{100}$ and $m=k-i$. We treat five ranges of $i$.

**Range 1: $i\le\varepsilon L$.** Claim: $B_i\le(1+\varepsilon_n)\,\sigma^{2}$ with $\varepsilon_n\to0$. With $h_0\le1$ and [Lemma 47](047-pairs-of-independent-sets.md) (a) this range then contributes at most $(1+\varepsilon_n)(1+4L^{2}/\sqrt n)$.

*Proof of the claim.* It follows steps 1 to 4 of the proof of [Lemma 48](048-frame-215-few-common.md). Condition on $S$ and $S'$ being independent. $B_i$ is the sum of $P(G_\omega\wedge G_{\omega'})$ over the configurations $\omega$, $\omega'$ with first sets $S$, $S'$.

*One pair.* Keep of $G_\omega\wedge G_{\omega'}$ only the absent arrows of both, and for every point $v\notin\mathcal U\cup\mathcal U'$ its six requirements for $\omega$ (event $E_v$) and its six for $\omega'$ (event $E'_v$). In the notation of [Lemma 78](078-coinciding-arrows-chain.md) the forbidden arrows of $\omega$ are exactly its absent arrows together with $S\times S$. So the absent arrows of the two configurations that are not already absent by the conditioning number $2\big(c(k+b)+pd\big)-(\Lambda-i^{2})$, and have probability $2^{-2(c(k+b)+pd)+\Lambda-i^{2}}$.

For the outside points: $P(E_v)=P(E'_v)=e_0\ge\frac12$ and $P(E_v\wedge E'_v)\le e_0^{2}\big(1+4P(\neg E_v\wedge\neg E'_v)\big)$. If both fail, a requirement for $\omega$ and one for $\omega'$ fail. There are $16$ pairs of the kind "no arrow from $v$ into $X$" and "into $X'$" ($X\in\{S,C,P,D\}$) and $4$ of the kind "no arrow from $X$ to $v$" and "from $X'$" ($X\in\{C,P\}$); each has probability $2^{-|X\cup X'|}$, and $n2^{-|X\cup X'|}\le3L\cdot2^{-(|X'|-|X\cap X'|)}$. The $16$ mixed pairs concern arrows in opposite directions and have probability at most $(3L/n)^{2}$. Say that the pair of configurations has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{S,C,P,D\}$ and $X'\in\{S',C',P',D'\}$. Then, exactly as in Lemma 48,

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi_0^{2}\;2^{\Lambda-i^{2}}\;\Delta,\qquad\Delta\le\begin{cases}e^{C_2/L}&\text{without a large overlap}\\ e^{C_2L}&\text{always,}\end{cases} \tag{5}
$$

with an $o(1)$ that depends only on $n$.

*The exponent.* By [Lemma 78](078-coinciding-arrows-chain.md), $\Lambda-i^{2}\le i\,a+0.92\,M\,a\le0.94\,L\,a$ for large $n$, because $i\le L/100$. So $2^{\Lambda-i^{2}}\le n^{0.94a}$.

*Counting.* The number of pairs of configurations with given numbers $x_{XY'}$ in the $24$ cells other than $S\cap S'$ is at most $(1+o(1))\,N_\omega^{2}\,(2L^{2}/n)^{a}$: forcing one point of a class of $\omega'$ to lie in a given class of $\omega$ costs a factor at most $M^{2}/(n-5L)$, since all classes have at most $M$ points.

*Summing.* The pairs with $a=0$ have $\Lambda=i^{2}$ and no large overlap (the only overlap is $S\cap S'$, with $i\le\varepsilon L$ points). They contribute at most $(1+o(1))\,N_\omega^{2}\pi_0^{2}=(1+o(1))\,\sigma^{2}$. The pairs with a given pattern and $a\ge1$ contribute at most

$$
2\,\sigma^{2}\Big(\frac{2L^{2}}n\Big)^{a}n^{0.94a}\,\Delta=2\,\sigma^{2}\,\big(2L^{2}n^{-0.06}\big)^{a}\,\Delta .
$$

A large overlap other than $S\cap S'$ consists of at least $k-2\log_2L>L/3$ points counted in $a$; then $e^{C_2L}(2L^{2}n^{-0.06})^{a}\le n^{-L/100}$. There are at most $(a+1)^{24}$ patterns with a given $a$, and at most $(6L)^{24}$ in all, since $a\le|\mathcal U|\le5L$. Hence the pairs with $a\ge1$ contribute at most

$$
\sigma^{2}\Big(3\sum_{a\ge1}(a+1)^{24}\big(2L^{2}n^{-0.06}\big)^{a}+2\,(6L)^{24}\,n^{-L/100}\Big)=o(\sigma^{2}).
$$

This proves the claim.

**Range 2: $\varepsilon L<i\le L/2$.** By (1), $B_i\le\binom bp^{2}\le4^{b}\le n^{2.9}$. With [Lemma 47](047-pairs-of-independent-sets.md) (a) and $\sigma\ge n^{-5}$, each term is at most $(2L^{2}/\sqrt n)^{L/100}n^{13}$.

**Range 3: $i>L/2$ and $m>L/4$.** Again $B_i\le n^{2.9}$. By [Lemma 47](047-pairs-of-independent-sets.md) (b), $a_k\,h_i2^{i^{2}}\le(9L^{3}2^{m}/n)^{m}\le(9L^{3}/\sqrt n)^{L/4}$, since $m<L/2$. So the term is at most $(9L^{3}/\sqrt n)^{L/4}\,n^{2.9}/(\sigma\,E[W])\le(9L^{3}/\sqrt n)^{L/4}n^{8}$.

**Range 4: $1\le m\le L/4$.** By (1), $B_i\le\binom bp\,E[W_S\mid S,S'\text{ independent}]$. Claim: $E[W_S\mid S,S'\text{ independent}]\le5\,\sigma$.

*Proof.* As in [Lemma 49](049-frame-215-many-common.md). Compared with conditioning on $S$ alone, the arrows inside $S'$ are now absent as well. For a configuration $\omega$ this can only help through the absent arrows of $G_\omega$ that lie inside $S'$ (the other requirements of the points of $S'$ we drop, at the cost of a factor $1+o(1)$). Let

$$
x_1=|C\cap S'|,\qquad x_2=|B\cap S'|,\qquad x_4=|D\cap S'| .
$$

These points lie in $S'\setminus S$, so $x_1+x_2+x_4\le m$. The absent arrows of $G_\omega$ inside $S'$ are those of $(C\cap S')\times(S\cap S')$, of $(C\cap S')\times(B\cap S')$ and of $(P\cap S')\times(D\cap S')$: at most $x_1i+x_1x_2+x_2x_4$ arrows. The number of configurations with given $x_1,x_2,x_4$ is at most $(1+o(1))N_\omega(2mL/n)^{x_1+x_2+x_4}$. So

$$
E[W_S\mid S,S'\text{ independent}]\le(1+o(1))\,\sigma\sum_{x_1,x_2,x_4}\Big(\frac{2mL}n\Big)^{x_1+x_2+x_4}2^{\,x_1i+x_1x_2+x_2x_4}.
$$

Now $2^{x_1x_2+x_2x_4}\le2^{m(x_2+x_4)}$ and $2^{m}\le n^{1/4}$, so the factors with $x_2$ and $x_4$ are at most $(2mL\,n^{-3/4})^{x_2+x_4}$. And $2^{i}=n/(U2^{m})$, so $\frac{2mL}n2^{i}=\frac{2mL}{U2^{m}}\le\sqrt2\,m\,2^{-m}\le\frac{\sqrt2}2$. The sum is at most $\frac1{1-0.71}\cdot(1+o(1))\le4$. **Q.E.D.**

With [Lemma 47](047-pairs-of-independent-sets.md) (b) the term for $m$ is therefore at most

$$
\frac{5\binom bp}{E[W]}\Big(\frac{9L^{3}2^{m}}n\Big)^{m}.
$$

For $m=1$ this is $90L^{3}\binom bp/(n\,E[W])\le90L^{3}n^{-0.15}$ by (3). For $m\ge2$, $(9L^{3}2^{m}/n)^{m}\le(9L^{3}n^{-3/4})^{m}$, and the sum over $m\ge2$ is at most $162L^{6}n^{-3/2}$ times $5\binom bp/E[W]\le5n^{0.85}$. Both tend to $0$.

**Range 5: $i=k$, that is $S=S'$.** Here $B_k=E[W_S^{2}\mid S\text{ independent}]=\sigma+E[W_S(W_S-1)\mid S\text{ independent}]$. The first part gives the term $1/E[W]$. The second is the subject of step 3, which shows

$$
a_k\,E\big[W_S(W_S-1)\mid S\text{ independent}\big]\le\frac{C_3\,E[W]^{2}}{\mathcal E}. \tag{6}
$$

So this range contributes at most $1/E[W]+C_3/\mathcal E$.

**Conclusion of step 2.** All ranges except the first tend to $0$, by (3), (4) and (6). So $E[W^{2}]/E[W]^{2}\to1$ and $P(W=0)\to0$ by Chebyshev's inequality. With the paragraph "A good configuration gives a partition", this proves the theorem, given (6).

### Step 3: two configurations with the same seed

Fix disjoint sets $S,C,B$ of $k,c,b$ points. Let $E_0$ be the event that $S$ is eligible for $C$ and $B$; it concerns the arrows that end in $S$ or in $C$ or begin in $C$. Let $Y$ be the set of the other $n_Y=n-k-c-b$ points. For $P\subseteq B$ with $|P|=p$ let $D(P)$ be the set of points of $Y$ that receive no arrow from $P$, and $X_P=|D(P)|$. If $G_\omega$ holds for a configuration with these $S,C,B$ and this $P$, then $E_0$ holds and

- (r1) every point of $Y$ sends an arrow into $P$;
- (r2) $X_P=d$

(by (g4) and (g5); note that $D\subseteq Y$). The events (r1), (r2) concern arrows between $Y$ and $B$, so they are independent of $E_0$ and of each other, and

$$
\vartheta:=P(\text{r1})\,P(\text{r2})=(1-2^{-p})^{n_Y}\cdot P(X_P=d).
$$

Conversely, given $E_0$, (r1) and (r2), the remaining requirements of $G_\omega$ are (g6) and requirements of points of $\mathcal U$; (g6) for the points of $Y$ concerns arrows inside $Y$, which are new, and has probability at least $e^{-2\nu}\ge e^{-2}$. The others fail with probability $O(L^{2}/n)$, also given $E_0$: the only one that shares arrows with $E_0$ is "every point of $C$ sends an arrow into $D$", and $E_0$ restricts the arrows from $C$ to $Y$ only by requiring that every point of $Y$ receives one, which makes arrows more likely. Hence

$$
E[W]\ge\tfrac18\,\mathcal E\,\binom bp\,\vartheta. \tag{7}
$$

Now let $P,P'\subseteq B$ be two different $p$-sets with $|P\setminus P'|=m'\ge1$. We bound the probability that (r1) and (r2) hold for both.

*(r1) for both.* A point of $Y$ sends arrows into both sets with probability $1-2\cdot2^{-p}+2^{-p-m'}$. So

$$
P(\text{r1 for both})\le\exp\big(-n_Y2^{-p}(2-2^{-m'})\big)\le(1+o(1))\,P(\text{r1})^{2}\,e^{\lambda2^{-m'}}.
$$

*(r2) for both.* For a point of $Y$ let $\xi=1$ if it receives no arrow from $P$ and $\xi'=1$ if none from $P'$. Then $P(\xi=1)=P(\xi'=1)=\rho:=2^{-p}$ and $P(\xi=\xi'=1)=\rho\,2^{-m'}$, independently for the points of $Y$. If $z$ points have $\xi=\xi'=1$, then $X_P=X_{P'}=d$ means that $d-z$ further points have $\xi=1$ only and $d-z$ have $\xi'=1$ only. With $\Lambda_Y=n_Y\rho$,

$$
P(X_P=X_{P'}=d)\le\sum_{z\ge0}\frac{(\Lambda_Y2^{-m'})^{z}}{z!}\Big(\frac{\Lambda_Y^{\,d-z}}{(d-z)!}\Big)^{2}(1-2\rho+\rho2^{-m'})^{n_Y-2d}\le(1+o(1))\Big(\frac{\Lambda_Y^{\,d}e^{-\Lambda_Y}}{d!}\Big)^{2}\exp\!\Big(\Lambda_Y2^{-m'}\big(1+\tfrac{d^{2}}{\Lambda_Y^{2}}\big)\Big),
$$

using $\Lambda_Y^{d-z}/(d-z)!\le(\Lambda_Y^{d}/d!)\,(d/\Lambda_Y)^{z}$. Since $P(X_P=d)\ge(1-o(1))\Lambda_Y^{d}e^{-\Lambda_Y}/d!$ and $d/\Lambda_Y\le3$,

$$
P(\text{r2 for both})\le(1+o(1))\,P(\text{r2})^{2}\,e^{10\lambda2^{-m'}} .
$$

Also, trivially, $P(\text{r2 for both})\le P(\text{r2})$.

The events (r1) and (r2) concern arrows in opposite directions. So for the pair $P,P'$:

$$
P(\text{r1, r2 for both})\le(1+o(1))\,\vartheta^{2}\cdot\min\Big(e^{11\lambda2^{-m'}},\ \frac{e^{\lambda2^{-m'}}}{P(\text{r2})}\Big). \tag{8}
$$

*Summing over $P'$.* Let $m_0=\lceil3\log_2L\rceil$.

- *$m'>m_0$.* Then $11\lambda2^{-m'}\le11L^{-2}$, and (8) is at most $2\vartheta^{2}$. There are at most $\binom bp$ sets $P'$.
- *$m'\le m_0$.* There are at most $\binom p{m'}\binom{b-p}{m'}\le(2L^{2})^{m'}$ sets $P'$ with a given $m'$, so at most $e^{C_4\log^{2}L}$ in all. By (8) with $m'\ge1$, each contributes at most $2\vartheta^{2}e^{\lambda/2}/P(\text{r2})$. And $P(\text{r2})\ge\frac1{4\sqrt L}\exp\big(-L(\beta'-1-\ln\beta')-C_5\big)$, as in step 1. So this part is at most
  $$
  \vartheta^{2}\exp\Big(L\big(\tfrac32\beta'-1-\ln\beta'\big)+C_6\log^{2}L\Big)\le\vartheta^{2}\,e^{0.58L}\le\vartheta^{2}\binom bp\,e^{-0.2L},
  $$
  because $\frac32\beta'-1-\ln\beta'$ is convex with values $0.570$ and $0.407$ at the ends of the interval for $\beta'$, and $\binom bp\ge e^{0.83L}$.

So for each $P$ the sum of (8) over $P'\ne P$ is at most $3\binom bp\vartheta^{2}$, and

$$
E\big[W_S(W_S-1)\,;\,E_0\big]\le P(E_0)\cdot3\binom bp^{2}\vartheta^{2}.
$$

Summing over $(S,C,B)$ gives $a_k\,E[W_S(W_S-1)\mid S\text{ independent}]\le3\,\mathcal E\,\binom bp^{2}\vartheta^{2}\le192\,E[W]^{2}/\mathcal E$ by (7). This is (6). **Q.E.D.**

## Remarks and checks

**How fully this is written out.** Steps 1 and 3 and ranges 2 to 5 are complete. In range 1 the single-pair bound (5) and the counting are taken from steps 1 and 2 of the proof of [Lemma 48](048-frame-215-few-common.md), which is written out in full for frame 215; here a point outside has six requirements instead of four and a configuration has five classes instead of three, and the constants change accordingly. What is specific to this frame in range 1 is [Lemma 78](078-coinciding-arrows-chain.md), which is complete.

**It has not been reviewed by a person.** The margins are: $0.255$ in the exponent of $E[W]$ at the worst position of $n$; $0.17$ for the number of eligible seeds; $0.06$ in the exponent per overlapping point in range 1; $0.15$ in range 4.

**Why $|B|$ is $1.4\,L$.** Three things are balanced. The seeds must be many (this needs $|B|$ small, since $B$ is larger than is typical for an affordable $C$): exponent $\Phi_1(\gamma)+g(\beta)\ge0.179$. A seed must be likely enough to have a suitable $P$ that the total grows: $0.255$. And in range 4 the crude bound (1) must be affordable, which needs $E[W]/\binom bp\ge n^{-1+\delta}$. With $|B|=2L$, the size at which the expected number of configurations is largest, there would be only polynomially many eligible seeds, each with about $n$ sets $P$; the count would be concentrated on a few seeds and the second moment would fail.

**Numbers.** With the sizes of the proof, the smallest value of $\ln E[W]$ over the positions of $n$ is $3.1$, $29.5$, $84$, $196$ at $L\approx80,160,320,640$, that is $0.04L$, $0.18L$, $0.26L$, $0.31L$, and the smallest value of $\ln\mathcal E$ is $-2.0$, $17.6$, $59$, $147$ (`scripts/frame30191_expected.py sizes`). The second bound of (3) has the smallest margin and holds only from about $L=350$ on. So this frame, like frame 215, is present only for frames far larger than any that can be examined: $n$ beyond about $2^{80}$. No simulation is possible.

**Other values of $p$** are not treated. As for frame 215, the exponent depends on $p$ and on the position of $n$, and for larger $p$ the frame can be expected to oscillate.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $p=\frac12$ at every $n\to\infty$. All constants of step 1 were recomputed; the second bound of (3) has a margin of $0.008$ in the exponent and holds only from about $L\approx350$ on, which is enough for an asymptotic statement; ranges 1 to 5 and step 3 were checked, and a planted test gave 200 partitions of 200. `CentralFrames.chainWithChoice` tests exactly the hypotheses.
- *Lean: verified conditionally (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S077.s077_mapsOnto_of_good`, `s077_present_of_ratio` (`Maths/Statements/S077.lean`): the partition step and the reduction; presence assumes E[W²]/E[W]² → 1. **Not verified:** steps 1–3 (the first moment, the eligible seeds, the ranges of the second moment). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean (15 December 2026)*: the probabilistic part is now also verified through the general framework, via [Theorem 186](186-determined-schemes-with-one-choice.md) with frame 30191 (`Modal.GenSM.s186_present_of_bound`); presence still assumes one analytic limit. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S077B.s077_present` (`Maths/Statements/S077B.lean`, `Maths/Random/S077B*.lean`), at p = 1/2, the limit only, unconditionally, through the general second-moment framework; own sizes (b = ⌊1.3L⌋), so the margin 0.008 in (3) was not re-checked. No error found. Only the standard axioms; the Lean statement is still to be read by the author.
