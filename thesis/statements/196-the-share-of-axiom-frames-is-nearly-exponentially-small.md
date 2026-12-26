# Theorem 196: The share of the axiom frames is at most $\exp(-k^{1-\delta})$, for every $\delta>0$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Sharpens the rate of [Theorem 172](172-almost-no-frame-is-an-axiom-frame.md), which gives only that the share tends to $0$. From the question whether the share is exponentially small ([Theorem 195](195-two-layers-of-special-points.md), remarks). [Index and notation](README.md).*

Notation and the counting model are those of [Theorem 172](172-almost-no-frame-is-an-axiom-frame.md): a random frame with $k$ non-central points $V$ has each arrow between two different non-central points present independently with probability $\frac12$; the loops are given by a fixed vector $\ell$ or are independent fair coins. Congruences and quotients are as in [Proposition 167](167-congruences-and-images.md); a sink is a non-central point that receives an arrow from every non-central point, itself included. Logarithms are to base 2 unless written $\ln$.

**Theorem 196.** (a) For every $0<\delta\le1$ there is $k_0(\delta)$ such that for $k\ge k_0(\delta)$ the probability that a random frame with $k$ non-central points has no proper congruence whose quotient has no sink is at most $\exp(-k^{1-\delta})$, for every loop vector $\ell$ (and when the loops are random).

(b) Consequently, for every fixed $0<p<1$ and $k\ge k_0(\delta)$, the share of the axiom frames is at most $\exp(-k^{1-\delta})$ among the labelled frames with $k$ non-central points and among those with any given loops, and at most $\exp(-k^{1-\delta})+4k^22^{-(k-1)}$ among the classes of all frames and among the classes of the frames with all loops present.

With [Theorem 195](195-two-layers-of-special-points.md): the share $\alpha_k$ of the axiom frames among the labelled frames satisfies

$$
k^{1-o(1)}\ \le\ -\ln\alpha_k\ \le\ 5.43\,k\qquad(k\to\infty).
$$

So the share is smaller than every power of $1/k$ and "exponentially small up to $k^{o(1)}$ in the exponent"; whether $-\ln\alpha_k\ge ck$ stays open.

In words: Theorem 172 finds one set $T$ of about $\log k$ points inside a pool of points, and fails with a probability that its proof bounds only by about $1/\log k$. Here the pools are made small (a power $k^{0.38\delta}$) and the construction is run in $k^{1-0.7\delta}$ disjoint pools. The searches in different pools use different arrows, apart from the few arrows between the pools, so about half the pools produce a set $T$. The last condition (every point sees every group) uses the same arrows for every pool, but the groups of different pools hardly overlap, so that it fails in all pools together only with a probability that is exponentially small in the number of pools.

## Parameters

Fix $0<\delta\le1$ and put $\varepsilon=\delta/4$ and $r=\lceil8/\delta\rceil+1$. Let $k$ be large (how large depends on $\delta$) and put

$$
k'=k-\lceil k^{1-\delta/4}\rceil,\qquad L=\log k',\qquad q=\lceil k^{1-0.7\delta}\rceil,\qquad m'=\lfloor q/6\rfloor,\qquad g=\lceil10L\rceil .
$$

Let $t$ be the integer with $\lambda:=k'2^{-t}\in(\varepsilon L^2/2,\ \varepsilon L^2]$, and $\beta=2^{-t}(1-2^{-t})$, $\mu(d)=\binom dt(1-\beta)^{k'-t}$, $j=\lfloor\lambda/(10g)\rfloor$. (With $\varepsilon=\frac12$, $t,\lambda,\beta,\mu$ would be those of Theorem 172 for $k'$ points; here $\varepsilon\le\frac14$, and $g$, $j$ differ from the ones there.)

**Notation for a $t$-set $T$ of non-central points** (as in Theorem 172): for a non-central point $w\notin T$ the pattern $a_w\in\{0,1\}^T$ ($a_w(s)=1$ iff $w\to s$) and the miss set $M_w=\{s\in T:s\not\to w\}$; $w$ is $T$-bad if $M_w=\emptyset$ and $a_w\ne\mathbf1$; the cells $C_a=\{w\notin T:a_w=a\}$ and $Z_s=\{w\notin T:s\in M_w\}$. The pair $(a_w,M_w)$ is a function of the $2t$ arrows between $w$ and $T$, and $w$ is not $T$-bad iff $(a_w,M_w)\in\Omega=\{(a,M):M\ne\emptyset\text{ or }a=\mathbf1\}$, $|\Omega|=4^t-2^t+1$. Let $\Sigma^0$ be the first $j$ points of $T$ (in a fixed order of $V$) and $U_a=\{w\in C_a:M_w\cap\Sigma^0=\emptyset\}$.

Two facts about the uniform distribution on $\Omega$. If $(a,M)$ is uniform on $\Omega$, then

$$
P(a=a_0)\le\frac{2^t}{|\Omega|}\le2^{1-t}\ \ (a_0\in\{0,1\}^T),\qquad P(S\subseteq M)\le\frac{2^{-|S|}}{1-2^{-t}}\ \ (\emptyset\ne S\subseteq T). \tag{1}
$$

**Lemma S (Steps 0 and 1 of Theorem 172 with the parameter $\varepsilon$).** Let $0<\varepsilon\le\frac12$ be fixed, consider a random frame with $k'$ non-central points, and let $L,t,\lambda,\beta,\mu$ be as above. For large $k'$ there is a least $d$ with $\mu(d)\ge L$; it satisfies $4t<d\le k'^{1.51\varepsilon}$ and $L\le\mu(d)\le2L$. For every set $D$ of $d$ non-central points, the number $X$ of $t$-sets $T\subseteq D$ for which no point outside $T$ is $T$-bad has $E[X]=\mu(d)$ and $P(X=0)\to0$ as $k'\to\infty$, uniformly in the loops.

*Proof.* The proof of Steps 0 and 1 of Theorem 172 (written there for $\lambda\in(L^2/4,L^2/2]$ and $k$) applies with these changes.

- *Step 0.* $\mu(2t)\le2^{2L}e^{-\lambda/3}\to0$ because $\lambda>\varepsilon L^2/2$. $\log\mu(k')\ge L^2-3L\log L-2L-1.46\,\varepsilon L^2\to\infty$ because $\varepsilon\le\frac12$ (here $\lambda(1+2^{1-t})\log e\le1.46\,\varepsilon L^2$). So $d$ exists, $2t<d$ and $L\le\mu(d)\le2L$. Inequality (1) there becomes $\ln(d/t)\ge\lambda''/t-1\ge\varepsilon L/3$, since $\lambda''=\lambda(1-o(1))\ge\varepsilon L^2/2\cdot(1-o(1))$ and $t\le L$; so $d\ge t\,k'^{0.48\varepsilon}$, hence $d>4t$ and $d/t^3\to\infty$.
- *The upper bound for $d$* (not in Theorem 172). From $\lambda\le\varepsilon L^2$, $t\ge L-2\log L$. Let $d_1=\lceil tk'^{1.5\varepsilon}\rceil$. Then $\binom{d_1}t\ge(d_1/t)^t\ge2^{1.5\varepsilon Lt}\ge2^{1.5\varepsilon L^2-3\varepsilon L\log L}$ and $(1-\beta)^{k'-t}\ge e^{-\lambda(1+2^{1-t})}\ge2^{-1.46\varepsilon L^2}$, so $\log\mu(d_1)\ge0.04\,\varepsilon L^2-3\varepsilon L\log L\ge\log L$ for large $k'$, and $d\le d_1\le k'^{1.51\varepsilon}$.
- *Step 1.* The computation is unchanged up to the two values of $f$. $t\,e^{f(1)}\to0$ because $d/t^3\to\infty$. And $f(t-1)\le-\lambda''+\frac{\lambda'}2+\frac{\lambda''}t+t(2+\ln t)=-\frac\lambda2(1+o(1))+O(L\log L)\le-\varepsilon L^2/5$ for large $k'$ (using $\lambda>\varepsilon L^2/2$ and $\lambda''/t=O(L)$). The other terms: $1/E[X]\le1/L$, and $\rho\,e^{\lambda'2^{-t}}=1+o(1)$ because $\lambda2^{-t}=\lambda^2/k'\to0$ and $\rho=(1-\beta)^{-2t}\to1$. So $E[X^2]/E[X]^2\le1+o(1)$ and $P(X=0)\to0$. $\square$

Let $d$ be the number of Lemma S. For large $k$:

- (P1) $L-2\log L\le t\le L$, $\ 2^{-t}\le L^2/k'$, $\ \log k\le L+1$, $\ j\ge\varepsilon L/202$, $\ 2r\le j\le t$.
- (P2) $d\le k^{0.38\delta}$ (Lemma S; $1.51\varepsilon<0.38\delta$).

**The sets.** Fix pairwise disjoint sets $D_1,\dots,D_q\subseteq V$ (the *pools*) of $d$ points each and a set $Q\subseteq V$ of $k'-d$ points disjoint from all of them; this is possible because $(q-1)d\le k^{1-0.32\delta}\le\lceil k^{1-\delta/4}\rceil$ by (P2). Put $R=V\setminus Q$ and $V_i=Q\cup D_i$. So

$$
|V_i|=k',\qquad |Q|\ge0.99k',\qquad |R|=\lceil k^{1-\delta/4}\rceil+d\le2k^{1-\delta/4}.
$$

**The conditions.** For a $t$-set $T\subseteq V$ (patterns, cells and so on are taken in $V\setminus T$):

- (G1) no $w\in V\setminus T$ is $T$-bad;
- (G2) for every $a\ne\mathbf1$ and every $s\in T$: (i) $|C_a\cap Z_s\cap Q|\ge\lambda/5$, and (ii) $|U_a|\le j$;
- $T$ is *good* if (G1) and (G2) hold.

*Groups of a good $T$.* As in Theorem 172, Step 2, with the reserved points taken in $Q$. Fix $a\ne\mathbf1$. Put $\Sigma_a=\Sigma^0\cup\{\min M_u:u\in U_a\}$; so $|\Sigma_a|\le2j$ and $|\Sigma_a|g\le\lambda/5$. Going through $s\in\Sigma_a$ in order, reserve $g$ points of $C_a\cap Z_s\cap Q$ not reserved before (possible by (i), since fewer than $|\Sigma_a|g\le\lambda/5$ points are reserved at any time); call this set $G^\circ_{a,s}$. Assign every unreserved $w\in C_a$ to some $s\in\Sigma_a\cap M_w$ (non-empty: by (G1) $M_w\ne\emptyset$, and $M_w$ meets $\Sigma^0$ or contains $\min M_w\in\Sigma_a$). The group $G_{a,s}\supseteq G^\circ_{a,s}$ consists of the points reserved for or assigned to $s$. The groups partition $V\setminus(T\cup C_{\mathbf1})$; $G_{a,s}\subseteq C_a\cap Z_s$; there are at most $2^tt\le k$ groups; and the groups and the sets $G^\circ_{a,s}$ are functions of the arrows between $T$ and $V\setminus T$.

- (G3) every $w\in V\setminus T$ has an arrow into every group $G_{a,s}$.

**Lemma A** (Theorem 172, Step 4). If $T$ is good and (G3) holds, then $A=\{x\}\cup C_{\mathbf1}$, the singletons $\{s\}$, $s\in T$, and the groups form a proper congruence whose quotient has no sink.

*Proof.* Word for word Step 4 of Theorem 172: it uses only that $t\ge1$, that the groups partition $V\setminus(T\cup C_{\mathbf1})$, that each group has at least two points, lies in one cell $C_a$, $a\ne\mathbf1$, and in one $Z_s$, that every cell $C_a$, $a\ne\mathbf1$, is non-empty (by (G2)(i)), and (G3). $\square$

Let $F$ be the event that the frame has no proper congruence whose quotient has no sink. By Lemma A, on $F$ every good $T$ fails (G3).

## Proof of (a)

Call the pool $D_i$ *productive* if it contains a good $t$-set. Let $\mathcal E$ be the event that fewer than $m'$ pools are productive. If $\mathcal E$ fails, choose $m'$ productive pools and a good set in each; on $F$ they all fail (G3). So

$$
F\subseteq\mathcal E\ \cup\ \mathcal H,\qquad \mathcal H=\{\text{there are }J'\subseteq[q],\ |J'|=m',\text{ and }t\text{-sets }T_i\subseteq D_i\ (i\in J'),\text{ all good and all failing (G3)}\}.
$$

### Step 1: about half the pools have a candidate

*Local conditions.* For a $t$-set $T\subseteq D_i$ consider the frame induced on $V_i$ (it has $k'$ non-central points and is a random frame in the sense of the counting model):

- (G1$_i$) no $w\in V_i\setminus T$ is $T$-bad;
- (G2$_i$) for every $a\ne\mathbf1$ and $s\in T$: (i) $|C_a\cap Z_s\cap Q|\ge\lambda/5$, and (ii) $|U_a\cap V_i|\le j-r$.

Let $S_i$ be the event that some $t$-set $T\subseteq D_i$ satisfies (G1$_i$) and (G2$_i$). $S_i$ is a function of the arrows between $D_i$ and $Q$ (in both directions) and inside $D_i$; these sets of arrows are disjoint for different $i$, so the events $S_1,\dots,S_q$ are independent.

*Claim 1: $P(\neg S_i)\to0$, uniformly in the loops; in particular $P(S_i)\ge\frac12$ for large $k$.* The number of $t$-sets $T\subseteq D_i$ with (G1$_i$) is the variable $X$ of Lemma S for the frame on $V_i$ with $D=D_i$. So it is $0$ with probability $o(1)$, uniformly in the loops. Given (G1$_i$) for a fixed $T$, the pairs $(a_w,M_w)$, $w\in V_i\setminus T$, are independent and uniform on $\Omega$. Then:

- (i) $|C_a\cap Z_s\cap Q|$ is binomial with $|Q|\ge0.99k'$ trials and success probability $2^{t-1}/|\Omega|\ge2^{-t-1}$, so with mean $\nu\ge0.49\lambda$; by Chernoff's bound it is below $\nu/2$ (and $\lambda/5<\nu/2$) with probability at most $e^{-\nu/8}\le e^{-0.03\varepsilon L^2}$. There are at most $2^tt\le k'$ pairs $(a,s)$.
- (ii) $|U_a\cap V_i|$ is binomial with at most $k'$ trials and success probability $(2^{t-j}-1)/|\Omega|\le2^{1-t-j}$, so
$$P(|U_a\cap V_i|\ge j-r+1)\le\binom{k'}{j-r+1}2^{(1-t-j)(j-r+1)}\le(2\lambda2^{-j})^{j-r+1}\le\big(L^22^{-\varepsilon L/202}\big)^{\varepsilon L/404}\le2^{-\varepsilon^2L^2/163216}$$
for large $k$ (by (P1): $j-r+1\ge j/2\ge\varepsilon L/404$, and $L^22^{-\varepsilon L/202}\le2^{-\varepsilon L/404}$). There are fewer than $k'$ cells.

So $P(\neg\mathrm{G2}_i(T)\mid\mathrm{G1}_i(T))\le\eta:=k'(e^{-0.03\varepsilon L^2}+2^{-\varepsilon^2L^2/163216})$, and

$$
P(\neg S_i)\le o(1)+\sum_{T\subseteq D_i}P(\mathrm{G1}_i(T))\,\eta\le o(1)+2L\eta\to0 .
$$

*Consequence.* The events $S_i$ are independent with probability at least $\frac12$ each, so the number of $i$ with $S_i$ dominates a binomial variable with parameters $q$ and $\frac12$; by Hoeffding's inequality it is below $q/3$ with probability at most $e^{-2q(1/2-1/3)^2}=e^{-q/18}$.

### Step 2: few candidates are spoiled by the other pools

Let $\mathcal F_1$ be the $\sigma$-algebra of the arrows between $D_i$ and $Q$ and inside $D_i$, for all $i$. For each $i$ with $S_i$ let $T_i$ be the first $t$-set in $D_i$ with (G1$_i$) and (G2$_i$); it is $\mathcal F_1$-measurable. Say that such an $i$ is *in trouble* (an index without $S_i$ is never in trouble) if

- (B) some $w\in R\setminus D_i$ is $T_i$-bad, or
- (C) some $r$ points of $R\setminus D_i$ have the same pattern on $T_i$.

*If $S_i$ holds and $i$ is not in trouble, then $T_i$ is good.* (G1): the points of $V\setminus T_i$ are those of $V_i\setminus T_i$ and of $R\setminus D_i$. (G2)(i) is (G2$_i$)(i). (G2)(ii): $U_a$ has at most $j-r$ points in $V_i$ and at most $r-1$ in $R\setminus D_i$.

So $\mathcal E$ implies that fewer than $q/3$ of the $S_i$ hold or that at least $n:=\lceil q/6\rceil$ indices are in trouble (since $q/3-(n-1)\ge m'$).

*Claim 2: given $\mathcal F_1$, the probability that at least $n$ indices are in trouble is at most $(128k^{-\delta/5})^n$.* Fix the outcome of $\mathcal F_1$, so the sets $T_i$ are fixed. Trouble for $i$ has a witness: a point $w_i\in R\setminus D_i$ with all $t$ arrows from $T_i$ to $w_i$ present (this is implied by (B)), or an $r$-set $K_i\subseteq R\setminus D_i$ such that for every $s\in T_i$ the $r$ arrows from $K_i$ to $s$ are all present or all absent. All these arrows join points of different pools, or a point of a pool with a point of $R$ outside the pools, so they are independent of $\mathcal F_1$. Fix a set $I$ of $n$ indices and one witness for each $i\in I$.

- The arrow sets $T_i\times\{w_i\}$ of the witnesses of the first kind are disjoint for different $i$ (different sources). They are all present with probability $2^{-t}$ each.
- Given that, consider a witness $K_i$ of the second kind. Its columns (the sets $K_i\times\{s\}$, $s\in T_i$) are disjoint from the columns of the other witnesses of the second kind (different targets). An arrow of the column of $s$ is among the arrows fixed above only if $s=w_{i'}$ and its source lies in $T_{i'}$, for some $i'$. The sets $T_{i'}$ are disjoint, so at most $r$ indices $i'$ have $T_{i'}\cap K_i\ne\emptyset$, and each of them has a single target $w_{i'}$; so at most $r$ columns contain a fixed arrow. Each of the other at least $t-r$ columns is constant with probability $2^{-(r-1)}$, independently.

So the probability of the chosen witnesses is at most $\prod_{i\in I}\max(2^{-t},2^{-(r-1)(t-r)})$, and summing over the witnesses (at most $|R|$ of the first kind and $|R|^{r}$ of the second for each $i$) and over $I$:

$$
P(\ge n\text{ in trouble}\mid\mathcal F_1)\le\binom qn\varrho^n\le(64\varrho)^n,\qquad\varrho=|R|2^{-t}+|R|^{r}2^{-(r-1)(t-r)} ,
$$

using $\binom qn\le2^q\le2^{6n}$. By (P1), $|R|2^{-t}\le2k^{1-\delta/4}L^2/k'\le k^{-\delta/5}$, and $|R|^{r}2^{-(r-1)(t-r)}=2^{r(r-1)}|R|\,(|R|2^{-t})^{r-1}\le2^{r^2}\cdot2k\cdot k^{-(\delta/5)(r-1)}\le2^{r^2+1}k^{-0.6}\le k^{-\delta/5}$ for large $k$ (as $(\delta/5)(r-1)\ge1.6$ and $\delta/5<0.6$), so $\varrho\le2k^{-\delta/5}$. $\square$

Hence

$$
P(\mathcal E)\le e^{-q/18}+(128k^{-\delta/5})^{q/6}. \tag{2}
$$

### Step 3: many good sets cannot all fail (G3)

Fix $J'\subseteq[q]$ with $|J'|=m'$ and $t$-sets $T_i\subseteq D_i$, $i\in J'$. Put $T^*=\bigcup_{i\in J'}T_i$ and $V^\circ=V\setminus T^*$; note $Q\subseteq V^\circ$. We bound the probability $\pi$ that all $T_i$ are good and all fail (G3).

*The conditional measure.* Let (G1$^-_i$) be the event that no $w\in V^\circ$ is $T_i$-bad. For $w\in V^\circ$ and $i\in J'$ the event "$w$ is $T_i$-bad" depends on the $2t$ arrows between $w$ and $T_i$; these sets of arrows are disjoint for different pairs $(w,i)$. So $P(\bigcap_i\mathrm{G1}^-_i)=(1-\beta)^{m'(k-m't)}$, and under the conditional measure $P^-=P(\,\cdot\mid\bigcap_i\mathrm{G1}^-_i)$:

- the pairs $\xi_i(w)=(a_w,M_w)$ taken for $T_i$, $w\in V^\circ$, $i\in J'$, are independent and uniform on $\Omega$; write $\xi_i=(\xi_i(w))_{w\in V^\circ}$;
- the arrows inside $T^*$ (call them $Y$) and the arrows inside $V^\circ$ (call them $Z$) are independent fair coins, independent of each other and of the $\xi_i$.

Whether $T_i$ is good, and its groups and reserved sets, are functions of the arrows between $T_i$ and $V\setminus T_i$, that is of $\xi_i$ and $Y$. A good $T_i$ satisfies (G1$^-_i$). So

$$
\pi=(1-\beta)^{m'(k-m't)}\;P^-\big(\text{all }T_i\text{ good and all fail (G3)}\big). \tag{3}
$$

*The overlap condition.* For $I\subseteq J'$ and patterns $a_i\in\{0,1\}^{T_i}$, $i\in I$, let $\mathrm{mult}(v)=|\{i\in I:a_v=a_i\text{ for }T_i\}|$ for $v\in Q$, and $\mathrm{ov}(I,(a_i))=\sum_{v\in Q}(\mathrm{mult}(v)-1)^+$. Let $\mathcal O$ be the event that $\mathrm{ov}(I,(a_i))<|I|g/2$ for every $I\subseteq J'$ with $|I|\ge m'/6$ and all patterns. It is a function of the $\xi_i$.

*Claim 3: $P^-(\neg\mathcal O)\le2^{-m'L}$ for large $k$.* Fix $I$ and $(a_i)$. Under $P^-$ the variables $\mathrm{mult}(v)$, $v\in Q$, are independent, and by (1) $P^-(\mathrm{mult}(v)\ge r')\le\binom{|I|}{r'}2^{(1-t)r'}\le\theta^{r'}$ with $\theta=m'2^{1-t}$. By (P1), $\theta\le2m'L^2/k'$, so $4\theta\le\frac12$ and $8\theta^2k\le m'$ for large $k$ (as $m'\le k^{1-0.7\delta}$). So $E^-\big[4^{(\mathrm{mult}(v)-1)^+}\big]\le1+\sum_{r'\ge2}4^{r'-1}\theta^{r'}\le1+8\theta^2$, and by Markov's inequality

$$
P^-\big(\mathrm{ov}\ge|I|g/2\big)\le4^{-|I|g/2}(1+8\theta^2)^k\le e^{m'}\,2^{-10L|I|}.
$$

There are at most $2^{t|I|}\le2^{L|I|}$ choices of the patterns and $2^{m'}$ of $I$, and $|I|\ge m'/6$; so $P^-(\neg\mathcal O)\le2^{2.45m'-9Lm'/6}$. $\square$

*Witnesses.* Suppose all $T_i$ are good and all fail (G3). For each $i\in J'$ choose a witness: a point $u_i\in V\setminus T_i$ and a group $G_i$ of $T_i$ such that $u_i$ has no arrow into $G_i$; then $u_i$ has no arrow into $G_i^\circ\setminus\{u_i\}$, where $G_i^\circ\subseteq Q$ is the reserved set of $G_i$ ($g$ points). The witness is of *type B* if $u_i\in V^\circ$ and of *type A* if $u_i\in T^*$, that is $u_i\in T_{\phi(i)}$ for some $\phi(i)\in J'\setminus\{i\}$. Either at least $m'/2$ witnesses are of type B or more than $m'/2$ are of type A.

*Claim 4 (type B): $P^-(\text{all good},\ \mathcal O,\ \text{at least }m'/2\text{ witnesses of type B})\le2^{m'-(m'/2)(3L-3)}$.* Condition on the $\xi_i$ and $Y$; then the groups are fixed, and the arrows $Z$ are fair coins. Fix $I_B\subseteq J'$ with $|I_B|\ge m'/2$ and for $i\in I_B$ a point $u_i\in V^\circ$ and a group $G_i$ of $T_i$, lying in the cell of the pattern $a_i$. The event is that all arrows of $E=\bigcup_{i\in I_B}\{u_i\}\times(G_i^\circ\setminus\{u_i\})$ are absent; these are arrows inside $V^\circ$ between different points, so its probability is $2^{-|E|}$. For a point $u$ let $I_u=\{i\in I_B:u_i=u\}$ and $c_u(v)=|\{i\in I_u:v\in G_i^\circ\}|$. Then $|\bigcup_{i\in I_u}G_i^\circ|=|I_u|g-\sum_v(c_u(v)-1)^+$. Since $G_i^\circ\subseteq C_{a_i}\cap Q$, $\sum_uc_u(v)\le\mathrm{mult}(v)$ (for $I_B$ and $(a_i)$), and $\sum_u(c_u-1)^+\le(\sum_uc_u-1)^+$ for non-negative integers. Removing $u$ itself costs at most one point for each of the at most $|I_B|$ different points $u$. So on $\mathcal O$

$$
|E|\ \ge\ |I_B|g-\mathrm{ov}(I_B,(a_i))-|I_B|\ \ge\ |I_B|\,(g/2-1).
$$

There are at most $k$ choices of $u_i$ and $k$ of $G_i$, and $2^{m'}$ of $I_B$ (the bound for a set $I_B$ is largest for the smallest size $|I_B|\ge m'/2$); with $g/2-1-2\log k\ge3L-3$ (by (P1)) the claim follows. $\square$

*Claim 5 (type A): $P^-(\text{all good},\ \mathcal O,\ \text{more than }m'/2\text{ witnesses of type A})\le2^{m'+1-(m'/6)\cdot2.5L}$.* Let $I_A$ be the set of indices whose chosen witness is of type A, and $\phi:I_A\to J'$ the map above, $\phi(i)\ne i$. The graph on $I_A$ with the edges $\{i,\phi(i)\}$, $\phi(i)\in I_A$, has at most one cycle in each component, so it has a proper colouring with three colours; let $I'$ be a largest colour class. Then $|I'|\ge m'/6$ and $\phi(i)\notin I'$ for $i\in I'$. Fix $I'$, and for $i\in I'$ fix $\phi(i)\in J'\setminus I'$, $u_i\in T_{\phi(i)}$ and the name $(a_i,s_i)$ of a group. Condition on $Y$ and on $\xi_i$, $i\in I'$: this fixes whether the $T_i$, $i\in I'$, are good, the sets $G_i^\circ$ of the named groups, and whether $\mathrm{ov}(I',(a_i))<|I'|g/2$; the $\xi_l$, $l\notin I'$, are still independent and uniform. "$u_i$ has no arrow to $v$" means $u_i\in M_v$ for $T_{\phi(i)}$. So the event is: for every $v\in Q$ and every $l\in J'\setminus I'$, the set $B_{v,l}=\{u_i:i\in I',\ \phi(i)=l,\ v\in G_i^\circ\}$ lies in $M_v$ for $T_l$. By (1) and independence its probability is at most

$$
\prod_{(v,l):B_{v,l}\ne\emptyset}\frac{2^{-|B_{v,l}|}}{1-2^{-t}}\ \le\ 2\cdot2^{-\sum_{v,l}|B_{v,l}|},
$$

because there are at most $|I'|g\le m'g$ non-empty sets $B_{v,l}$ and $(1-2^{-t})^{-m'g}\le e^{2^{1-t}m'g}\le2$ for large $k$ (by (P1), $2^{-t}m'g\le11L^3m'/k'\to0$). And $\sum_l|B_{v,l}|\ge1$ whenever $v$ lies in some $G_i^\circ$, so $\sum_{v,l}|B_{v,l}|\ge|\bigcup_{i\in I'}G_i^\circ|\ge|I'|g-\mathrm{ov}(I',(a_i))\ge|I'|g/2$. There are at most $q\cdot t\cdot2^tt\le2^{2.5L}$ choices of $(\phi(i),u_i,a_i,s_i)$ for each $i$ (as $2^t\le2k'/(\varepsilon L^2)$) and $2^{m'}$ of $I'$ (again the bound is largest for the smallest size), and $g/2-2.5L\ge2.5L$. $\square$

*Sum.* By (3) and Claims 3 to 5, $\pi\le(1-\beta)^{m'(k-m't)}\cdot2^{-m'L/3}$ for large $k$. Now $(1-\beta)^{k-m't}\le(1-\beta)^{k'-t}$, since $k-m't\ge k'-t$: indeed $(m'-1)t\le k^{1-0.7\delta}L\le\lceil k^{1-\delta/4}\rceil=k-k'$ for large $k$. (An earlier version kept a factor $e^{m'}$ here, which is not needed; found while checking the proof in Lean, 26 December 2026.) Summing over the $t$-sets, $\sum_{T_i\subseteq D_i}(1-\beta)^{k'-t}=\mu(d)\le2L$, so

$$
P(\mathcal H)\le\binom q{m'}\,(2L)^{m'}\cdot2^{-m'L/3}\le\big(2^8L\,2^{-L/3}\big)^{m'}\le2^{-m'} \tag{4}
$$

for large $k$ (using $\binom q{m'}\le2^q\le2^{7m'}$, valid as $q\le6m'+5\le7m'$).

### Conclusion

By (2) and (4), $P(F)\le e^{-q/18}+(128k^{-\delta/5})^{q/6}+2^{-\lfloor q/6\rfloor}\le e^{-q/20}\le e^{-k^{1-0.7\delta}/20}\le e^{-k^{1-\delta}}$ for large $k$ (note $2^{-q/6}=e^{-0.1155q}$). None of the bounds depends on the loops: no condition above looks at a loop (in (G3) a point may see its own group through its loop, which only helps; the bound of Claim 4 does not use it). **Q.E.D. (a)**

## Proof of (b)

A frame with a proper congruence whose quotient has no sink is not an axiom frame for any $p$ (Theorem 172, proof of (b); [Theorem 99](099-frames-without-a-sink.md)). So the share among the labelled frames with a given loop vector is at most $P(F)$; averaging over the loop vectors gives all labelled frames. For classes, the proof of Theorem 172(b) shows that the number of axiom classes is at most $\frac1{k!}\#\{\text{labelled axiom frames}\}+\frac{2\varepsilon_k2^N}{k!}$ and the number of classes is at least $2^N/k!$, with $\varepsilon_k\le\sum_{m\ge2}k^m2^{-m(k-1)/2}\le2k^22^{-(k-1)}$ for large $k$. **Q.E.D. (b)**

The displayed bounds for $\alpha_k$: the lower bound $k^{1-o(1)}\le-\ln\alpha_k$ is (b) for every $\delta$; the upper bound is $\alpha_k\ge2^{-7.82k}$ (Theorem 195) and $7.82\ln2<5.43$.

## Remarks

- **What is proved and what is not.** $-\ln\alpha_k$ lies between $k^{1-\delta}$ (every $\delta>0$, large $k$) and $5.43k$. (*Added 11 December 2026:* by [Theorem 199](199-the-share-of-the-simple-frames.md)(d), $\alpha_k\ge3^{-k-o(k)}$, so the upper end is $(\ln3+o(1))k\approx1.10k$; the display after the proof of (b) uses Theorem 195.) Whether it is at least $ck$ is open. We do not expect this method to decide it: it uses disjoint sets $T$ of about $\log k$ points, so at most $k/\log k$ of them, and the pools must be large enough for the second moment of Lemma S ($d\ge k^{0.48\varepsilon}$).
- **A guess (not proved, and with no real evidence).** We guess that $-\ln\alpha_k=\Theta(k)$. The only support is that we know no way to destroy all the congruences of Theorem 172 by fixing fewer than about $k$ arrows: a $T$-bad point must be seen by all of $T$, and to make some point bad for every $T$ one needs points seen by almost every point. That concerns one mechanism only, and no frame built this way is shown to be an axiom frame.
- **Constants.** As in Theorem 172, "large $k$" is astronomically large and grows as $\delta$ falls: Claim 1 needs $\varepsilon^2L^2/163216>L+O(\log L)$, so $\log_2k$ above about $2.6\cdot10^6/\delta^2$, and the second moment of Lemma S must be small. Nothing here can be seen by enumeration.
- **What is new against Theorem 172.** (1) Small pools (Lemma S with a small $\varepsilon$) and the local conditions of Step 1, which make the pools independent. (2) Groups of at least $10\log k$ points instead of $2\log k+3\log\log k$; after half of each reserved set is given up to overlaps, half of the failing sets (Claim 4) or a sixth of them (Claim 5) still contribute a factor about $k^{-3}$ or $k^{-2.5}$ each, so $2^{-m'L/3}$ in all. (3) The overlap condition: under the conditional measure the cells of different sets $T_i$ are independent, so no choice of one cell per set has a large common part, and failures of (G3) for different sets use nearly disjoint sets of arrows.
- **History.** The first version of this theorem had the pools of Theorem 172 ($\varepsilon=\frac12$, pools of up to $k^{0.76}$ points, $k^{1/10}$ pools) and the bound $\exp(-k^{1/10}/20)$; an AI referee found it correct (that version is not in the repository). The present version changes the parameters only (Lemma S, $r$ in place of 50, the base 4 in Claim 3).
- **Checks.** [`scripts/thm196_check.py`](../scripts/thm196_check.py) evaluates the inequalities marked "for large $k$" in logarithms for several $\delta$ and sizes, tests the two facts (1) on the uniform distribution on $\Omega$ exactly for $t\le6$, and the colouring step of Claim 5 on random maps. It does not test the theorem itself.

## Check

- Checked by a second AI session, not reviewed by a person. Verdict: correct; no error or gap in (a) or (b). The referee went through Steps 0 and 1 of Theorem 172 line by line with the new range of $\lambda$ (Lemma S), recomputed the parameter arithmetic, and checked the independence claims, the conditional measure, the counting in Claims 4 and 5 and the passage to classes; its own script evaluated $d$, $f(1)$ and $f(t-1)$ for $\varepsilon$ from $0.5$ to $0.0025$. Its corrections were wording (incorporated): which parameters coincide with Theorem 172, "in trouble" defined only for indices with $S_i$, the chosen witness in Claim 5, the sums over sets of varying size, and two remarks that claimed more than is shown (the factor per failing set; the heuristic for $\Theta(k)$, now marked as a guess). Not checked: an explicit $k_0(\delta)$; the second moment of Lemma S is verified asymptotically only. An earlier referee session had checked the first version (the same argument with the pools of Theorem 172), with brute-force tests of Lemma A on 3,000 small frames and of the counting inequalities of Claims 2, 4 and 5 on random instances.
- *Lean: partly verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S196Share.lean`; theorems `S196b_of_a`, `s196_eps_le`, `s196_pools`): part (b) from part (a) for every k and every 0 < p < 1 (with the class error term 2k²2^{−⌊(k−1)/3⌋} in place of 4k²2^{−(k−1)}), and the pool count of Step 1 by a union bound in place of Hoeffding's inequality; part (a) itself is not formalised. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: (a) in progress, stages 1 and 2 of 6 (26 December 2026)* (`Maths/Statements/S196Det.lean`, `S196Plan.lean`, `S196Pool.lean`, `S196PoolEst.lean`, `S196PoolAsym.lean`; theorems `s196_cong`, `s196_lemmaS`): the congruence lemma with reserved sets in Q, and Lemma S (the second moment over a pool, the choice of d); the plan fixes the statements of the remaining stages. Not verified: (a) itself (Claims 1 to 5, Steps 2 and 3, the assembly). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: (a) in progress, stages 3 and 4 of 6 (26 December 2026)* (`Maths/Statements/S196C1.lean`, `S196C1Pools.lean`, `S196C2.lean`; theorems `s196_claim1`, `s196_poolsFail`, `s196_claim2`): Claim 1 (each pool succeeds with high probability; few pools fail) and Step 2 with Claim 2 (indices in trouble). Not verified: (a) itself (Step 3 with Claims 3 to 5, the assembly). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: (a) in progress, stage 5 of 6 (26 December 2026)* (`Maths/Statements/S196C3Blocks.lean`, `S196C3.lean`, `S196C4.lean`, `S196C5.lean`, `S196Step3.lean`; theorems `s196_claim3`, `s196_claim4`, `s196_claim5`, `s196_step3`): Step 3 of the proof (the overlap, the witnesses of types A and B, the sum (4)) at fixed size, with an averaging subset of density 1/4 in place of the 3-colouring. Not verified: (a) itself (the assembly). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: (a) and (b) verified (26 December 2026)* (`Maths/Statements/S196AsmFixed.lean` to `S196Final.lean`, with the files of the earlier stages; theorems `S196a`, `S196b`): for every 0 < δ ≤ 1 and large k, at most exp(−k^{1−δ})·2^{k(k−1)} labelled frames with a given loop vector have no proper congruence whose quotient has no sink, and the share of axiom frames is at most exp(−k^{1−δ}) for every 0 < p < 1 (plus ε_k among classes). Constants differ from the proof here (g = 2⌈6h⌉, j = ⌊εh/600⌋, a type-A threshold of about m/8, ε₁ = 1/64); k₁(δ) not explicit; the class error term left as ε_k. No error found; Claim 1's proof gives Pr(¬S_i) → 0, more than its old heading (the Lean proof uses this stronger form; the proof here, with Hoeffding at 1/2, needs only the heading); the factor e^{m′} in the sum is unnecessary. Both carried into the proof above on 26 December 2026. By an AI session, not reviewed by a person; the Lean statement was read by the author.
