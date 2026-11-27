# The second-moment theorem: frame 215 as a general statement

*Written in November 2026 as a follow-up to `frame-215.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

`frame-215.md` proves that frame 215 is present for $p=\tfrac12$. This note states that proof as a theorem about a family of frames and about every $p$. Doing so brought out something the special case hid: **the answer depends on $p$**. For these frames there are three ranges of $p$, and in the middle one the probability of a partition has no limit.

| $q=1-p$ | $p$ | Frames of type E | Status |
|---|---|---|---|
| $q>0.2515$ | $p<0.7485$ | **present** | **proved** (Theorem E and Corollary 1) |
| $0.0491<q<0.2514$ | $0.7486<p<0.9509$ | **no limit**: the probability of a partition comes arbitrarily close to $0$ and to $1$ | **proved** (Corollary 2), with the same caveat as the rest: unreviewed |
| $q<0.0490$ | $p>0.9510$ | probably **absent** | **proved** for sizes whose position (defined below) stays away from $0$; **computed** for the others |

At $p=\tfrac12$ nothing changes: frame 215 is present, and so is every frame of the family.

## The family

**Definition.** A frame with a central point is of **type E** if its non-central points are $c$, $s$, $t$ and $r\ge0$ further points $b_1,\dots,b_r$, and the only absent arrows among the non-central points are

$$
c\to s,\qquad c\to t,\qquad s\to s .
$$

So $c$ and $t$ have loops, $s$ has none, and the points $b_i$ have all arrows. Frame 215 is the case $r=0$ (with $c=y_2$, $s=y_3$, $t=y_1$). The five-point frame 30207 is the case $r=1$.

In the language of Lemma 1 of `seed-lemma.md`: $N_s=\{c,s\}$, $N_t=\{c\}$, and $N_y=\emptyset$ for every other point. A partition is therefore a cover with

$$
P_s\text{ independent},\qquad Z(P_s)=P_c\cup P_s,\qquad Z(P_t)=P_c,\qquad Z(P_y)=\emptyset\ \text{ for all other }y .
$$

As in `frame-215.md`, call an independent set $S$ **suitable** if, with $C=Z(S)\setminus S$ and $P$ the set of points outside $S\cup C$ that receive no arrow from $C$: $C$ is non-empty, every point sends an arrow into $C$, and every point outside $C$ sends an arrow into $P$. Let $Y_n$ be the number of suitable sets.

**Lemma 1.** If a frame has a partition for a frame of type E, then $P_s$ is suitable, with $C=P_c$ and $P_t\subseteq P$.

*Proof.* As Lemma 1 (1) of `frame-215.md`. The points of the clusters $A$, $P_t$ and $P_{b_i}$ send an arrow into $P_s$, those of $P_c$ and $P_s$ do not; every point sends an arrow into $P_c$; no point of $P_c$ sends an arrow into $P_t$; and every point outside $P_c$ sends one into $P_t$. **Q.E.D.**

So $P(\text{partition})\le E[Y_n]$ for every frame of type E, with $E[Y_n]$ given by Proposition 2 of `frame-215.md` (whose proof does not use $q=\tfrac12$).

## The exponent

Let $L=\log_{1/q}n$. For an integer $i$ the number $nq^{i}$ is the expected number of points that send no arrow into a given set of $i$ points. Measured in units of $L$, these numbers form a lattice

$$
\Lambda_n=\Big\{\frac{n\,q^{i}}{L}:i\in\mathbb Z\Big\}=\big\{q^{\,i-\theta_n}:i\in\mathbb Z\big\},\qquad\theta_n=\text{the fractional part of }\log_{1/q}(n/L).
$$

Call $\theta_n$ the **position** of $n$. Neighbouring points of $\Lambda_n$ differ by the factor $q$. As $n$ grows, $\log_{1/q}(n/L)$ tends to infinity in steps that tend to $0$, so every interval of positions contains $\theta_n$ for infinitely many $n$.

Put

$$
\Phi_1(\gamma)=2+2\ln\gamma-\gamma,\qquad\Phi_2(\beta)=1+\ln\beta-2\beta,\qquad G(\beta)=\begin{cases}\Phi_2(\beta)&\beta\le1\\-\beta&\beta\ge1,\end{cases}
$$

$$
\Psi(n)=\max_{\gamma\in\Lambda_n}\Phi_1(\gamma)+\max_{\beta\in\Lambda_n}G(\beta),\qquad\Psi^{-}(n)=\max_{\gamma\in\Lambda_n}\Phi_1(\gamma)+\max_{\beta\in\Lambda_n,\ \beta\le1}\Phi_2(\beta).
$$

So $\Psi^{-}\le\Psi$, and both depend on $n$ only through the position $\theta_n$. The largest possible values are $\Phi_1(2)=2\ln2$ and $\Phi_2(\tfrac12)=-\ln2$.

**Where the terms come from.** Take an independent set $S$ of $k$ points with $nq^{k}=\gamma L$, and ask that $C$ has $c$ points with $nq^{c}=\beta L$ and $P$ about $L$ points.

- There are about $e^{L(1+\ln\gamma)}$ independent sets of this size.
- $|C|=c\approx L$, where about $\gamma L$ are expected: probability about $e^{L(1+\ln\gamma-\gamma)}$.
- Every point sends an arrow into $C$: probability about $e^{-\beta L}$.
- $|P|\approx L$, where about $\beta L$ are expected: probability about $e^{L(1+\ln\beta-\beta)}$.

The product is $e^{L(\Phi_1(\gamma)+\Phi_2(\beta))}$. An independent seed with its class is worth at most $e^{2\ln2\cdot L}$, and the link from $C$ to $P$ costs at least $e^{-\ln2\cdot L}$. What is left is at most $e^{\ln 2\cdot L}$, and only if $\gamma=2$ and $\beta=\tfrac12$ can both be taken. But $\gamma$ and $\beta$ have to be points of the lattice $\Lambda_n$. For $q$ close to $1$ the lattice is fine and nothing is lost. For small $q$ it is coarse, and at some positions every choice is bad.

## Theorem E

**Theorem E.** Let $\mathcal F$ be a frame of type E, let $0<q<1$ and $\delta>0$, and let $(n_i)$ be an increasing sequence of sizes.

- **(a)** If $\Psi^{-}(n_i)\ge\delta$ for all $i$, then the probability that a random frame of size $n_i$ has an $\mathcal F$-partition tends to $1$.
- **(b)** If $\Psi(n_i)\le-\delta$ for all $i$, then that probability tends to $0$. More precisely, $P(\text{partition})\le E[Y_n]\le\exp\big(L\,\Psi(n)+O(\log^{2}L)\big)$ for all $n$.

The smallest and largest value of $\Psi$ over all positions, computed by `scripts/frame215_exponent.py`:

| $q$ | $p$ | smallest $\Psi$ | largest $\Psi$ |
|---|---|---|---|
| $0.9$ | $0.1$ | $0.690$ | $0.693$ |
| $0.7$ | $0.3$ | $0.652$ | $0.693$ |
| $0.5$ | $0.5$ | $0.514$ | $0.693$ |
| $0.3$ | $0.7$ | $0.240$ | $0.682$ |
| $0.26$ | $0.74$ | $0.050$ | $0.693$ |
| $0.25$ | $0.75$ | $-0.009$ | $0.693$ |
| $0.2$ | $0.8$ | $-0.066$ | $0.677$ |
| $0.1$ | $0.9$ | $-0.545$ | $0.446$ |
| $0.05$ | $0.95$ | $-1.407$ | $0.014$ |
| $0.03$ | $0.97$ | $-2.233$ | $0$ |

In every row $\Psi^{-}$ has the same smallest and largest value as $\Psi$. The smallest value passes through $0$ at $q^{*}\approx0.25146$ and the largest at $q_0\approx0.04904$.

**Corollary 1 (present).** If $q>0.2515$, in particular if $p=\tfrac12$, every frame of type E is present.

*Proof.* Then $\Psi^{-}(n)\ge\delta$ for all $n$, for some $\delta>0$. For $q=\tfrac12$ one can see this by hand: some $\gamma\in\Lambda_n$ lies in $(\sqrt2,2\sqrt2\,]$ and some $\beta\in\Lambda_n$ in $(\frac1{2\sqrt2},\frac1{\sqrt2}]$, and $\Phi_1+\Phi_2\ge0.49$ there (Lemma 4 of `frame-215.md`). For the other values of $q$ it rests on the computation. **Q.E.D.**

**Corollary 2 (no limit).** If $0.0491<q<0.2514$, then for every frame $\mathcal F$ of type E

$$
\liminf_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=0\qquad\text{and}\qquad\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=1 .
$$

So $\chi_{\mathcal F}$ has no asymptotic probability: it is valid in almost all frames of some sizes and in almost none of others.

*Proof.* For such $q$ there is a position with $\Psi<0$ and a position with $\Psi^{-}>0$ (the table, and the two thresholds). As functions of the position, $\Psi$ is continuous and $\Psi^{-}$ is continuous wherever its maximising $\beta$ is not $1$. So each inequality holds on an interval of positions, with a margin $\delta$. Take sizes $n_i$ with positions in the one interval for (b) and in the other for (a). **Q.E.D.**

*An example that can be checked by hand: $q=0.1$ ($p=0.9$).*

- If $\Lambda_n$ contains $5.117$, its points are $\dots,51.17,\ 5.117,\ 0.5117,\ 0.0512,\dots$. The largest value of $\Phi_1$ is $0.148$, taken at $5.117$ and at $0.5117$ alike; the largest value of $G$ is $G(0.5117)=-0.693$. So $\Psi=-0.545$, and $E[Y_n]\approx n^{-0.24}$.
- If $\Lambda_n$ contains $2.5$, then $\Phi_1(2.5)=1.333$ and $\Phi_2(0.25)=-0.886$, so $\Psi^{-}=0.446$.

The two kinds of sizes alternate: $\log_{10}(n/L)$ has fractional part near $0.71$ in the first case and near $0.40$ in the second.

**The third range.** For $q<0.0490$, $\Psi\le0$ at every position, so by (b) the probability of a partition tends to $0$ along every sequence of sizes that stays away from the one position where $\Psi=0$. That position is $\theta=0$: the lattice contains $1$, and $\gamma=\beta=1$ gives $\Phi_1(1)+G(1)=1-1=0$. There the bound of (b) says nothing. The exact sum does: for $q=0.03$ its largest value over a period is $e^{-6.1}$, $e^{-6.6}$, $e^{-7.3}$ at $L\approx30,60,120$, falling roughly like $1/L$. So these frames are very probably absent for $p>0.951$, but this last step is computed, not proved.

## Numerical check

The exact sum of Proposition 2, evaluated at $40$ sizes per period of $L$ (`scripts/frame215_exponent.py`):

| $q$ | $L$ | largest $\ln E[Y_n]$ in the period | smallest |
|---|---|---|---|
| $0.5$ | $40$, $80$, $160$ | $12.5$, $37.8$, $90.9$ | $8.7$, $27.5$, $67.0$ |
| $0.2$ | $60$, $120$, $240$ | $28.2$, $67.1$, $147.0$ | $-11.4$, $-16.2$, $-23.2$ |
| $0.1$ | $30$, $60$, $120$ | $2.9$, $14.4$, $39.7$ | $-23.9$, $-41.3$, $-69.6$ |
| $0.03$ | $30$, $60$, $120$ | $-6.1$, $-6.6$, $-7.3$ | $-74.0$, $-140.1$, $-273.4$ |

This shows the three ranges directly. For $q=0.1$ and $n=10^{60.475}$ the probability of a partition is at most $e^{-41}$, while at $n=10^{60.175}$ the expected number of suitable sets is $e^{14}$. The slopes agree with the exponents: for $q=0.1$ the smallest value falls by about $0.47$ per unit of $L$ against a predicted $0.545$, the difference being the $O(\log^{2}L)$ term.

## Proof of (b): the first moment

By Lemma 1, $P(\text{partition})\le E[Y_n]$. Write $U_k=nq^{k}$, $\mu_c=nq^{c}$, $\nu_j=nq^{j}$ and $\ell=\ln\frac1q$. By Proposition 2 of `frame-215.md`,

$$
E[Y_n]=\sum_{k}a_k\sum_{c}b_{k,c}\,D_{k,c},\qquad a_k=\binom nkq^{k^{2}},\qquad b_{k,c}=\binom{n-k}{c}q^{ck}(1-q^{k})^{n-k-c},
$$

$$
D_{k,c}=(1-q^{c})^{n}\sum_{j}\binom{n-k-c}{j}q^{cj}(1-q^{c})^{n-k-c-j}\,(1-q^{j})^{n-c}.
$$

For fixed $k$ the $b_{k,c}$ are binomial probabilities, so $\sum_cb_{k,c}\le1$. Likewise $D_{k,c}\le(1-q^{c})^{n}\le e^{-\mu_c}$. Let $h(r;M)=r\,(1+\ln\frac Mr)$. As a function of $r$ it increases up to $r=M$, where it equals $M$, and decreases afterwards; and $M^{r}/r!\le e^{h(r;M)}$. Let $\lambda=3\log_{1/q}L$. "Negligible" means at most $e^{-\frac14L\ln L}$ in total, for large $n$.

**Step 0: $c>n/2$ is negligible.** Then $\mu_c\le nq^{n/2}$ and $D_{k,c}\le\sum_{j\ge1}\mu_c^{\,j}\le2nq^{n/2}$. Since $a_k\le n^{L}$ for $k\le L$ and $\sum_cb_{k,c}\le1$, these terms are negligible ($k>L$ is step 1). From now on $c\le n/2$.

**Step 1: $k>L$ is negligible.** Then $U_k<1$ and $a_k\le U_k^{k}/k!\le1/k!$. The sum over $k>L$ is at most $2/\lfloor L\rfloor!$.

**Step 2: $U_k>L^{3}$ is negligible.** Here $k\le L$ and $a_k\le U_k^{k}\le e^{L\ln U_k}$, also $a_k\le n^{L}=e^{\ell L^{2}}$.

- The $c<U_k/2$ together: $\sum b_{k,c}$ is the probability that a binomial variable with mean $(n-k)q^{k}$ is below about half its mean, at most $e^{-U_k/9}$ by Chernoff's bound. Since $L\ln U\le U/18$ for $U\ge L^{3}$, this part is at most $e^{-U_k/18}\le e^{-L^{3}/18}$.
- $c\ge U_k/2\ge L^{3}/2$: then $\mu_c\le q^{L^{3}/2-L}$. In $D_{k,c}$ the terms with $j\le L/2$ are at most $(1-q^{j})^{n-c}\le e^{-\sqrt n/2}$ together, and the others at most $\sum_{j>L/2}\mu_c^{\,j}\le2\mu_c^{L/2}\le e^{-\ell L^{4}/5}$. This beats $a_k\le e^{\ell L^{2}}$.

So from now on $L-\lambda\le k\le L$, that is $1\le U_k\le L^{3}$. Write $U_k=\gamma L$, so $\frac1L\le\gamma\le L^{2}$. For such $k$,

$$
h(k;U_k)=k(1+\ln\gamma)+k\ln\tfrac Lk\le L(1+\ln\gamma)+\lambda(2+2\ln L), \tag{3}
$$

because $k\ln\frac Lk\le L-k\le\lambda$, $k(1+\ln\gamma)\le L(1+\ln\gamma)+\lambda\,|1+\ln\gamma|$ and $|1+\ln\gamma|\le1+2\ln L$. In particular $a_k\le e^{4L\ln L}$.

**Step 3: $\mu_c>L^{3}$ is negligible.** Then $D_{k,c}\le e^{-L^{3}}$, against $a_k\le e^{4L\ln L}$ and $\sum_cb_{k,c}\le1$.

**Step 4: $c>L+1$ is negligible.** Then $\mu_c<q$. As in step 2, $D_{k,c}\le e^{-\sqrt n/2}+\sum_{j>L/2}\mu_c^{\,j}/j!\le e^{-\frac13L\ln L}$, and for $c>6L$ even $D_{k,c}\le e^{-2\ell L^{2}}$, which beats $a_k$. For $L+1<c\le6L$ use $b_{k,c}\le2\,e^{h(c;U_k)-U_k}$. If $\gamma\le6$ then $h(c;U_k)\le U_k$ and $a_kb_{k,c}\le2e^{h(k;U_k)}\le e^{3L}$ by (3). If $\gamma>6$ then $h(c;U_k)\le h(6L;U_k)$, and $a_kb_{k,c}\le\exp\big(L\,(7+7\ln\gamma-6\ln6-\gamma)+o(L)\big)\le e^{3L}$. Either way the product with $D_{k,c}$ is negligible.

**Step 5: the main range.** There remain $L-\lambda\le k\le L$ and $L-\lambda\le c\le L+1$; write $\mu_c=\beta L$, so $\frac qL\le\beta\le L^{2}$.

*The factor $a_kb_{k,c}$.* As in (3), $h(c;U_k)\le L(1+\ln\gamma)+\lambda(2+2\ln L)+1+2\ln L$ (for $L<c\le L+1$ the term $c\ln\frac Lc$ is negative). Since $(1-q^{k})^{n-k-c}\le2e^{-U_k}$,

$$
a_kb_{k,c}\le2\exp\big(h(k;U_k)+h(c;U_k)-U_k\big)\le\exp\big(L\,\Phi_1(\gamma)+O(\log^{2}L)\big).
$$

*The factor $D_{k,c}$.* The terms with $j\le L/2$ are at most $e^{-\sqrt n/2}$ and those with $j>L^{4}$ at most $(e\mu_c/j)^{j}\le e^{-L^{4}}$. For $L/2<j\le L^{4}$ the term is at most $2\exp\big(h(j;\mu_c)-2\mu_c-\nu_j\big)$, and we claim

$$
h(j;\mu_c)-2\mu_c-\nu_j\le L\,G(\beta)+O(\log L\cdot\log\log L).
$$

- If $\beta\ge1$: $h(j;\mu_c)\le\mu_c$, so the left side is at most $-\mu_c=L\,G(\beta)$.
- If $\beta<1$ and $j\ge L$: $h(\cdot\,;\mu_c)$ decreases beyond $\mu_c<L$, so $h(j;\mu_c)\le h(L;\mu_c)=L(1+\ln\beta)$, and the left side is at most $L\,\Phi_2(\beta)$.
- If $\beta<1$ and $j=L-x<L$: the derivative of $h(r;\mu_c)$ is $\ln\frac{\mu_c}r$, at most $\ln\frac Lq$ in absolute value for $\frac L2\le r\le L$. So $h(j;\mu_c)\le h(L;\mu_c)+x\ln\frac Lq$, while $\nu_j=e^{\ell x}$. And $x\ln\frac Lq-e^{\ell x}=O(\log L\cdot\log\log L)$ for all $x\ge0$.

*Together.* There are at most $L^{6}$ terms in the main range, $\gamma=U_k/L$ and $\beta=\mu_c/L$ are points of $\Lambda_n$, and so

$$
E[Y_n]\le e^{-\frac14L\ln L}+\exp\big(L\,\Psi(n)+O(\log^{2}L)\big).
$$

Since $\Lambda_n$ has a point in $[1,\frac1q)$, $\Psi(n)$ is bounded below by a constant that depends only on $q$, and the first term can be absorbed. This is (b). **Q.E.D.**

## Proof of (a): the second moment

This is the proof of Theorem 3 of `frame-215.md` with other sizes and with constants that depend on $q$ and $\delta$. We list the changes; everything not mentioned is as there.

**Sizes.** Let $\gamma^{*}$ be a point of $\Lambda_n$ where $\Phi_1$ is largest and $\beta^{*}\le1$ a point of $\Lambda_n$ where $\Phi_2$ is largest among the points $\le1$. Let $k$ and $c$ be the integers with $U=nq^{k}=\gamma^{*}L$ and $\mu=nq^{c}=\beta^{*}L$, and $j=\lceil L\rceil$, $\nu=nq^{j}\in(q,1]$. From $\Psi^{-}(n)\ge\delta$ and $\Phi_2\le-\ln2$, $\Phi_1\le2\ln2$:

$$
\Phi_1(\gamma^{*})\ge\ln2,\ \text{ so }\ \tfrac34\le\gamma^{*}\le4.2;\qquad\Phi_2(\beta^{*})\ge\delta-2\ln2,\ \text{ so }\ \beta_\delta\le\beta^{*}\le1
$$

for a constant $\beta_\delta>0$. Hence $U\le4.2L$, $1\le\mu\le L$, and $L-\log_{1/q}(4.2L)\le k\le L$, $c\le L$, $j\le L+1$: all three sizes are between $L/2$ and $2L$ for large $n$, and $q^{k},q^{c},q^{j}\le4.2L/n$.

**The count.** $W$, the events $G_{S,C,P}$ with (g1)–(g5), $\pi_0$, $\iota$, $N_\omega$ and $\sigma$ are defined as before. The points $b_1,\dots,b_r$ play no role in $W$.

**Lemma 4** becomes: $E[W]\ge L^{-C}e^{\delta L}$ and $\sigma\ge n^{-C}$, with $C$ depending on $q$. The lower bounds for the binomial probabilities hold as stated ($q^{k}\le\frac12$ for large $n$). Then

$$
E[W]\ge\frac{c_0}{L^{3/2}}\Big(\frac{eU}{k}\Big)^{k}\Big(\frac{eU}{c}\Big)^{c}\Big(\frac{e\mu}{j}\Big)^{j}e^{-U-2\mu}.
$$

Since $k\le L$, $(eU/k)^{k}\ge(e\gamma^{*})^{k}$, and $e\gamma^{*}>1$ with $k\ge L-\log_{1/q}(4.2L)$ gives $(e\gamma^{*})^{k}\ge L^{-C}(e\gamma^{*})^{L}$; the same for $c$. And $(e\mu/j)^{j}\ge(e\beta^{*})^{j}(L/j)^{j}\ge c_1(e\beta^{*})^{L}$, where $c_1$ depends on $\beta_\delta$. So $E[W]\ge L^{-C}e^{L(\Phi_1(\gamma^{*})+\Phi_2(\beta^{*}))}=L^{-C}e^{L\Psi^{-}(n)}$. The bound for $\sigma$ follows from $\binom nkq^{k^{2}}\le e^{U}\le n^{4.2/\ell}$.

**Lemma 5** holds for every $q$: in (a), $q^{-i^{2}}=(q^{-i})^{i}\le(\sqrt n)^{i}$ for $i\le L/2$; in (b), $kU^{2}\le18L^{3}$.

**Lemma 6** holds with the following replacements. A requirement of a point fails with probability at most $4.2L/n$ (instead of $3L/n$). A large overlap is defined with $2\log_{1/q}L$, so that $q^{|X'|-|X\cap X'|}\le L^{-2}$ without one; then $\Delta\le\exp(C/L+o(1))$ without a large overlap and $\Delta\le e^{CL}$ always. Steps 2 and 3 are unchanged. In step 4 the three cases use only $q^{-L}=n$, $i\le L/3$, $c\le L$ and $\mu\ge1$, and give the same bounds with $e^{121L}$ replaced by $e^{CL}$.

**Lemma 7** becomes $P(S\text{ good}\mid S,S'\text{ independent})\le3\,(3m)^{m}\sigma$, because $mc/U\le m/\gamma^{*}\le\frac43m$.

**The proof of the theorem** is unchanged except for constants: $n^{10}$ becomes $n^{2C}$, and $E[W]\to\infty$ along the sequence $(n_i)$ by the new Lemma 4.

**The central cluster and the points $b_i$.** Before looking at any arrow, divide the $n$ points into $r+1$ blocks $W_0,\dots,W_r$ of nearly equal size. With probability tending to $1$ every point has at least $\frac{pn}{2(r+1)}$ successors in every block. Given a good set $S$ with its $C$ and $P$, put $P_s=S$, $P_c=C$, $P_t=P$, $A=W_0\setminus(S\cup C\cup P)$ and $P_{b_i}=W_i\setminus(S\cup C\cup P)$. Since $|S\cup C\cup P|\le4L$, every point sends an arrow into $A$ and into every $P_{b_i}$. The points of $A$ and of the $P_{b_i}$ lie outside $S\cup C\cup P$, so by (g2), (g3) and (g5) each sends an arrow into $S$, into $C$ and into $P$. With Lemma 1 of `seed-lemma.md` this is an $\mathcal F$-partition: $Z(S)=C\cup S$ by (g1) and (g2); $Z(C)=\emptyset$ by (g3); $Z(P)=C$ by (g1) and (g5); $Z(A)=Z(P_{b_i})=\emptyset$. **Q.E.D.**

**How carefully this was checked.** Part (b) is written out in full above. Part (a) for $q=\tfrac12$ is the proof in `frame-215.md`, written out in full there. For other $q$ the list above was made by going through that proof line by line and noting where a number depends on $q$; it has not been written out a second time.

## What the theorem shows

- **Whether a frame is present can depend on $p$.** All earlier results in this repository are either proved for every $p$ or carry a restriction on $p$ that looked like a limitation of the proof (frame 221: $p<1-1/e$). For frames of type E the restriction is real. For frame 221 it is partly real: Theorem F below shows that frame 221 is present for all $p<0.9313$, well beyond $1-1/e\approx0.632$, and has no limiting probability for larger $p$.
- **A formula $\chi_{\mathcal F}$ need not have an asymptotic probability.** For $0.75<p<0.95$, $\chi_{215}$ is valid in almost all frames of some sizes and almost none of others. The cause is arithmetic: the partition needs three sets whose sizes are integers near $\log_{1/q}n$ and hit certain targets within a bounded factor, and for small $q$ a step of one point changes those targets by the large factor $1/q$.
- **For $p=\tfrac12$ nothing changes.** The set of almost surely valid formulae at $p=\tfrac12$ is not affected, and the classification in `classification.md` is for $p=\tfrac12$.
- **The proof gives a budget.** An independent seed with its class contributes at most $2\ln2$ to the exponent, and each further cluster whose size must be exact up to $O(1)$ costs at least $\ln2$.

## Frame 221 for every $p$ (Theorem F)

Theorem 5 of `open-frames.md` proves frame 221 present for $q>1/e$. After Theorem E the question was whether that restriction is real. It is not, up to a much smaller threshold; beyond that threshold frame 221 behaves like frame 215 and has no limiting probability.

| $q=1-p$ | $p$ | Frame 221 | Status |
|---|---|---|---|
| $q>0.0687$ | $p<0.9313$ | **present** | **proved** (Theorem F; for $q>1/e$ also Theorem 5) |
| $q<0.0686$ | $p>0.9314$ | **no limit** | **proved** (Theorem F) |

Recall Lemma 1 of `open-frames.md`: a 221-partition is an independent set $S=P_3$ together with $C=Z(S)\setminus S$ and $B=Z(C)$, such that $B$ is non-empty and disjoint from $S\cup C$, every point sends an arrow into $B$, and the rest $A$ is non-empty and receives an arrow from every point. Let $Y_n$ be the number of such sets $S$; it is the number of 221-partitions.

**The exponent.** For $|S|=k$ with $nq^{k}=\gamma L$ there are about $e^{L(1+\ln\gamma)}$ independent sets, and $C$ typically has $\gamma L$ points. The set $B=Z(C)$ must receive an arrow from every point, which is free as long as $C$ has somewhat fewer than $L$ points, since then $B$ is large. So for $\gamma<1$ nothing has to be paid. For $\gamma>1$ the set $C$ must have about $L$ points where $\gamma L$ are expected, at a cost of $e^{L(1+\ln\gamma-\gamma)}$. Put

$$
g(\gamma)=\begin{cases}1+\ln\gamma&\gamma\le1\\ \Phi_1(\gamma)=2+2\ln\gamma-\gamma&\gamma\ge1,\end{cases}\qquad\psi(n)=\max_{\gamma\in\Lambda_n}g(\gamma).
$$

$g$ is positive exactly for $\frac1e<\gamma<\gamma_+$, where $\gamma_+\approx5.357$ is the larger solution of $2+2\ln\gamma=\gamma$. Theorem 5 uses only the part $\frac1e<\gamma<1$ of this window, which is why it needs $\frac1q<e$. The whole window always contains a point of $\Lambda_n$ as soon as $\frac1q<e\gamma_+\approx14.56$.

**Theorem F.** Let $0<q<1$, $\delta>0$, and let $(n_i)$ be an increasing sequence of sizes.

- **(a)** If $\psi(n_i)\ge\delta$ for all $i$, the probability that a random frame of size $n_i$ has a 221-partition tends to $1$.
- **(b)** If $\psi(n_i)\le-\delta$ for all $i$, it tends to $0$. More precisely $P(\text{partition})\le E[Y_n]\le\exp\big(L\,\psi(n)+O(\log^{2}L)\big)$.

**Corollary 3.** Frame 221 is present for $q>1/(e\gamma_+)\approx0.0687$. For $q<0.0686$ the probability of a 221-partition has $\liminf0$ and $\limsup1$.

*Proof.* For $q>1/(e\gamma_+)$ every $\Lambda_n$ has a point in a closed subinterval of $(\frac1e,\gamma_+)$ that depends only on $q$, so $\psi\ge\delta$ throughout. For smaller $q$ there are positions where $\Lambda_n$ has no point in $[\frac1e,\gamma_+]$, so $\psi<0$; and positions where it contains $2$, so $\psi=2\ln2$. **Q.E.D.**

Unlike type E, frame 221 is never absent: the best position always has exponent $2\ln2$.

**Numerical check** (`scripts/frame221_exponent.py`; the exact sum for $E[Y_n]$, at 40 sizes per period of $L$):

| $q$ | smallest $\psi$ | $L$ | largest $\ln E[Y_n]$ in the period | smallest |
|---|---|---|---|---|
| $0.5$ | $1.27$ | $20$, $40$, $80$ | $18.3$, $43.5$, $95.9$ | $16.4$, $39.9$, $88.8$ |
| $0.3$ | $1.03$ | $20$, $40$, $80$ | $20.9$, $46.5$, $99.9$ | $14.8$, $33.9$, $74.8$ |
| $0.1$ | $0.29$ | $20$, $40$, $80$ | $22.2$, $49.2$, $102.6$ | $2.6$, $7.9$, $19.6$ |
| $0.05$ | $-0.25$ | $40$, $80$, $160$ | $49.2$, $103.9$, $214.2$ | $-12.1$, $-20.8$, $-43.1$ |
| $0.02$ | $-0.99$ | $20$, $40$, $80$ | $23.5$, $49.2$, $103.9$ | $-22.9$, $-41.8$, $-78.1$ |

A simulation at $p=0.75$ (where Theorem 5 does not apply) with $n=40,80,160$ found a mean number of partitions of $0.54$, $0.81$, $0.85$ against the exact $0.49$, $0.90$, $0.87$, which confirms the formula for $q\ne\frac12$. At these sizes $L=\log_4n$ is below $4$, and about half the frames have a partition.

### Proof of (b)

The expected number is

$$
E[Y_n]\le\sum_ka_k\sum_cb_{k,c}\,D'_{k,c},\qquad D'_{k,c}=(1-q^{c})^{k+c}\sum_{j\ge1}\binom{n-k-c}{j}q^{cj}(1-q^{c})^{n-k-c-j}(1-q^{j})^{n},
$$

with $a_k$ and $b_{k,c}$ as in the proof of Theorem E (b); the condition on $A$ is dropped. $D'_{k,c}\le1$ always, and for $c>L+1$ it satisfies the bounds used for $D_{k,c}$ in steps 2 and 4 there. So steps 1, 2 and 4 apply word for word (step 0 and step 3 are not needed), and what remains is $L-\lambda\le k\le L$ and $c\le L+1$, where we use $D'_{k,c}\le1$:

$$
E[Y_n]\le e^{-\frac14L\ln L}+\sum_{L-\lambda\le k\le L}a_k\sum_{c\le L+1}b_{k,c}.
$$

By (3), $a_k\le\exp(L(1+\ln\gamma)+O(\log^{2}L))$ with $\gamma=U_k/L$. If $\gamma\le1+\frac1L$ bound the inner sum by $1$. If $\gamma>1+\frac1L$ then $h(c;U_k)$ increases for $c\le L+1$, so the inner sum is at most $2(L+2)\exp\big(h(L+1;U_k)-U_k\big)\le\exp\big(L(1+\ln\gamma-\gamma)+O(\log L)\big)$. In both cases the term for $k$ is at most $\exp(L\,g(\gamma)+O(\log^{2}L))$, because $1+\ln\gamma-\gamma=O(L^{-2})$ for $1\le\gamma\le1+\frac1L$. **Q.E.D.**

### Proof of (a)

**Sizes.** Take $\gamma\in\Lambda_n$ with $g(\gamma)\ge\delta$; then $e^{\delta-1}\le\gamma\le\gamma_+$. Let $k$ be the integer with $U=nq^{k}=\gamma L$, so $L-\log_{1/q}(6L)\le k\le L$, and let

$$
c=\min\big(\lfloor U\rfloor,\ \lfloor L-2\log_{1/q}L\rfloor\big).
$$

Then $c\le U$, $L/3\le c\le L$ for large $n$, and $\mu:=nq^{c}\ge L^{2}$.

**Two counts.** Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c$, and $W$ the number of those that are the cluster $P_3$ of a 221-partition. So $W\le W''$, and $W\ge1$ gives a partition. Let $\sigma''$ be the probability that $|Z(S)\setminus S|=c$ given that $S$ is independent; it is the probability that a binomial variable with $n-k$ trials and success probability $q^{k}$ equals $c$. $E[W'']=\binom nkq^{k^{2}}\sigma''$.

**Step 1: $E[W'']\ge L^{-C}e^{\delta L}$, and $\sigma''\ge n^{-C}$.** As in Lemma 4 of `frame-215.md`, $E[W'']\ge\frac{c_0}{L}\big(\frac{eU}k\big)^{k}\big(\frac{eU}c\big)^{c}e^{-U}$, and $(eU/k)^{k}\ge(e\gamma)^{k}\ge L^{-C}(e\gamma)^{L}$ because $e\gamma>1$. If $c=\lfloor U\rfloor$, then $(eU/c)^{c}e^{-U}\ge e^{c-U}\ge e^{-1}$, and $\gamma\le1$, so $E[W'']\ge L^{-C}e^{L(1+\ln\gamma)}=L^{-C}e^{Lg(\gamma)}$. Otherwise $c=\lfloor L-2\log_{1/q}L\rfloor<U$ and $(eU/c)^{c}\ge(e\gamma)^{c}\ge L^{-C}(e\gamma)^{L}$, so $E[W'']\ge L^{-C}e^{L\Phi_1(\gamma)}$; this is $L^{-C}e^{Lg(\gamma)}$ if $\gamma\ge1$, and if $\gamma<1$ then $1-\gamma\le\frac{2\log_{1/q}L+1}{L}$ and $L\,|\Phi_1(\gamma)-g(\gamma)|=L\,|1+\ln\gamma-\gamma|=o(1)$. The bound for $\sigma''$ follows from $\binom nkq^{k^{2}}\le e^{U}$.

**Step 2: $E[W]\ge(1-\varepsilon_n)E[W'']$.** Fix $S$ and a set $C$ of $c$ points and condition on $S$ being independent and $Z(S)\setminus S=C$. This involves only arrows that end in $S$. The remaining conditions of Lemma 1:

- Every point of $S\cup C$ sends an arrow into $C$: these arrows end in $C$, so the probability is $(1-q^{c})^{k+c}\ge1-2L\,q^{L/3}$.
- $B=Z(C)$: each of the other $n-k-c$ points is in $B$ with probability $q^{c}$, independently, so $|B|$ is binomial with mean about $\mu\ge L^{2}$. By Chernoff's bound $\frac12L^{2}\le|B|\le2\mu\le2n^{2/3}$ outside an event of probability $2e^{-L^{2}/9}$.
- Every point sends an arrow into $B$: these arrows end in $B$ and have not been looked at, so this fails with probability at most $n\,q^{L^{2}/2}$.
- $A$, the rest, has at least $n/2$ points, and the arrows that end in $A$ have not been looked at (membership of a point in $A$ depends on the arrows that *leave* it). So every point sends an arrow into $A$ outside an event of probability $n\,q^{n/2}$.

**Step 3: $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.** Let $B''_i$ be the probability that $|Z(S)\setminus S|=|Z(S')\setminus S'|=c$, given that $S$ and $S'$ are independent, when $|S\cap S'|=i$. Then $E[W''^{2}]/E[W'']^{2}=\sum_ih_iq^{-i^{2}}B''_i/\sigma''^{2}$, and Lemma 5 of `frame-215.md` applies (with $kU^{2}\le29L^{3}$).

- *$i\le L/3$.* The event is the disjoint union over pairs $(C,C')$ of: no arrow from $C$ to $S$, none from $C'$ to $S'$, and every other point sends an arrow into $S$, respectively into $S'$. For one $C$ this has probability $\pi_0=q^{ck}(1-q^{k})^{n-k-c}$. For a pair, keep the absent arrows and the requirements of the points outside $S\cup S'\cup C\cup C'$. With $x_1=|C\cap S'|$, $x_3=|C'\cap S|$, $x_5=|C\cap C'|$ and $A=x_1+x_3+x_5$, exactly $iA$ of the absent arrows are counted twice or lie inside $S$ or $S'$ (as in Lemma 6 of `frame-215.md`). An outside point sends arrows into both $S$ and $S'$ with probability at most $(1-q^{k})^{2}(1+4q^{2k-i})$, and $n\,q^{2k-i}=U^{2}q^{-i}/n\le29L^{2}n^{-2/3}$. So the pair has probability at most $(1+o(1))\,\pi_0^{2}\,q^{-iA}\le(1+o(1))\,\pi_0^{2}\,n^{A/3}$. The number of pairs with given $x_1,x_3,x_5$ is at most $\binom{n-k}c^{2}(2L^{2}/n)^{A}$. Summing, $B''_i\le(1+o(1))\,\sigma''^{2}\sum_{A\ge0}(A+1)^{2}(2L^{2}n^{-2/3})^{A}=(1+o(1))\,\sigma''^{2}$.
- *$L/3<i\le L/2$.* $B''_i\le1$, Lemma 5 (a) and $\sigma''\ge n^{-C}$.
- *$i>L/2$, $m=k-i\ge1$.* Then $m<L/2$. Compared with conditioning on $S$ alone, the $m$ points of $S'\setminus S$ now send no arrow into $S\cap S'$, which makes them more likely to lie in $Z(S)$; nothing else changes. So $B''_i$ is at most the largest probability that a binomial variable with $n-k-m$ trials and success probability $q^{k}$ takes a value $c-x$ with $0\le x\le m$. Since $c\le U$, going from $c$ to $c-x$ multiplies the binomial probability by at most $1+o(1)$, and so $B''_i\le2\sigma''$. With Lemma 5 (b) and $q^{-m}\le\sqrt n$ the term is at most $2\,(29L^{3}n^{-1/2})^{m}/E[W'']$.
- *$i=k$.* The term is $1/E[W'']$.

All ranges but the first add up to $o(1)$.

**Conclusion.** $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))(1-\varepsilon_n)^{-2}E[W]^{2}$, so $P(W=0)\to0$. **Q.E.D.**

**Remarks.**

- This proof is simpler than that of Theorem E because here everything after the choice of $C$ holds with probability near $1$. Only the event "$C$ has $c$ points" needs the second moment, and two sets $S$, $S'$ interfere in it only through $S\cap S'$.
- For $q>1/e$ it is a second proof of Theorem 5.
- Theorem A of `seed-lemma.md` has the same condition $q>1/e$ (A5), for the same reason. It is relaxed in the next section.

## Theorem A without the condition $q>1/e$ (Theorem A′)

Theorem A of `seed-lemma.md` has the hypothesis (A5): if the seed without a loop is $s_i$ with $i\in I$, then $q>1/e$. Frame 221 is the simplest such frame, and Theorem F relaxed the condition for it. The same works for the whole family.

**Theorem A′.** Let $\mathcal F$ satisfy (A1) to (A4) of Theorem A, and suppose the seed without a loop is $s_1$ with $1\in I$. Let $\psi$ be the exponent of Theorem F, $\delta>0$, and $(n_i)$ an increasing sequence of sizes.

- **(a)** If $\psi(n_i)\ge\delta$ for all $i$, the probability that a random frame of size $n_i$ has an $\mathcal F$-partition tends to $1$.
- **(b)** If $\psi(n_i)\le-\delta$ for all $i$, it tends to $0$.

So $\mathcal F$ is present for $q>0.0687$, and for $q<0.0686$ the probability of an $\mathcal F$-partition has no limit. (In the other cases of Theorem A, where all seeds have loops or the seed without a loop has its index outside $I$, there was no condition on $q$ to begin with.)

At five points this concerns the frames 30651 and 30655, besides frame 221 at four.

**Proof of (b).** Let $(P_y)$ be an $\mathcal F$-partition and $S=P_{s_1}$, $C=P_{c_1}$. By Lemma 1 of `seed-lemma.md` and (A1), (A2): $S$ is independent and $Z(S)=C\cup S$, since $N_{s_1}=\{c_1,s_1\}$. The points of $S\cup C$ send arrows into $C$, since $s_1\to c_1$ and $c_1\to c_1$ are present; so $Z(C)$ is disjoint from $S\cup C$. Because $1\in I$, some bulk point $b$ has no arrow to $c_1$, so $Z(C)\supseteq P_b\ne\emptyset$; and $N_b=\emptyset$, so every point sends an arrow into $P_b$ and hence into $Z(C)$. These are the conditions that define $Y_n$ for frame 221, without the one on the central cluster. So $P(\text{partition})\le E[Y_n]$ with the sum bounded in the proof of Theorem F (b). **Q.E.D.**

**Proof of (a).** We change the proof of Theorem A as follows.

*Sizes.* Take $\gamma\in\Lambda_n$ with $g(\gamma)\ge\delta$ and let $k_1$ be the integer with $U_1=nq^{k_1}=\gamma L$. Put

$$
c_1=\min\big(\lfloor U_1\rfloor,\ \lfloor L-3a\sqrt L\rfloor\big).
$$

For the other $i\in I$ (seeds with loops) let $k_i$ be the smallest integer with $U_i=nq^{k_i}\le\sqrt L$, so $q\sqrt L<U_i\le\sqrt L$. For $i\notin I$ keep $u_i=2L/q$. As before $\frac12L\le k_i\le L$ for large $n$.

*The seeds.* Fix disjoint sets $S_2,\dots,S_a$ of sizes $k_2,\dots,k_a$ in advance and let $V_0$ be their union. Let $S_1$ range over the $k_1$-subsets of the other $n_1=n-|V_0|$ points. For such a set let $C_1(S_1)$ be the set of points outside $V_0\cup S_1$ that send no arrow into $S_1$. Let $W''$ be the number of independent $S_1$ with $|C_1(S_1)|=c_1$, and $W$ the number of those for which the construction below gives an $\mathcal F$-partition.

*Steps 1 and 3 of the proof of Theorem F (a)* apply to $W''$ with $n_1$ in place of $n$ and $c_1$ in place of $c$: they concern only the arrows from points outside $V_0$ into $S_1$ and $S_1'$ and those inside these sets. The only change is in step 1, where now $c_1\ge L-3a\sqrt L-1$ in the second case, which gives $E[W'']\ge e^{\delta L-O(\sqrt L)}$. So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

*The construction for a given $S_1$.* Condition on $S_1$ being independent and on $C_1(S_1)=C_1$ for a fixed set $C_1$ of $c_1$ points. Now follow Lemma 2 of `seed-lemma.md`, with $\mathbf S=V_0\cup S_1$.

- Step 0 is unchanged; it uses arrows between points of $\mathbf S$, which the conditioning has not touched.
- Step 1 defines $C_i$ for $i\ge2$ as before. For $i\in I$, $\frac14U_i\le|C_i|\le2\sqrt L$ outside an event of probability $e^{-c\sqrt L}$; for $i\notin I$ as before. The $C_i$ are disjoint from each other and from $C_1$ outside an event of probability $O(L^{2}/n)$. In place of (2):
  $$
  \sum_{i\in I}|C_i|\le L-3a\sqrt L+2a\sqrt L=L-a\sqrt L,\qquad q^{|C_i|}\le q^{\frac q4\sqrt L}\ \text{ for all }i .
  $$
- Step 2 fails with probability $O\big(L\,q^{\frac q4\sqrt L}\big)$.
- Step 3: a point of $R$ is in $R_J$ with probability at least $\frac12q^{L-a\sqrt L}=\frac1{2n}q^{-a\sqrt L}$. So outside an event of probability $2^{a}\exp(-q^{-a\sqrt L}/32)$ every $R_J$ has at least $\frac18q^{-a\sqrt L}$ points.
- Steps 4 and 5 are unchanged, with $\ell=q^{-a\sqrt L}/(8(m+1))-1$; since $\ell\ge L^{2}$ for large $n$, $n(m+1)q^{\ell}\to0$.

The check that the result is a partition is as in Lemma 2. So $E[W]\ge(1-\varepsilon_n)E[W'']$, and as in Theorem F, $P(W=0)\to0$. **Q.E.D.**

The classes of the seeds with loops are now of size about $\sqrt L$ instead of a small multiple of $L$. This leaves the class of $s_1$ almost all of the $L$ points that the classes with index in $I$ may have together, and that is what makes the full window $(\frac1e,\gamma_+)$ usable.

## Relatives that the theorem does not cover

The same count can be set up for frames in which the chain of forced sets is longer. The exponents below are computed in the same way as $\Phi_1+\Phi_2$; for these frames neither direction is proved.

| Frame | Structure | Largest possible exponent |
|---|---|---|
| type E | $c$ misses $s$ and one point $t$ with a loop | $2\ln2-\ln2=\ln2$ |
| 29951 | $c$ misses $s$ and two points $t_1,t_2$ with loops | $0$ |
| 30191 | as type E, and $t$ misses a fourth point | $0$ |
| three or more such points, or a chain of three | (frames with six or more points) | negative |

- *Frame 29951* (absent arrows $c\to s$, $c\to t_1$, $c\to t_2$, $s\to s$). The set of points that receive no arrow from $C$ has to be divided between two clusters, each receiving an arrow from everybody. So it needs about $2L$ points where $\beta L$ are expected, which gives $2(1+\ln\frac\beta2)-2\beta$ in place of $\Phi_2$. Its largest value is $-2\ln2$, at $\beta=1$.
- *Frame 30191* (absent arrows $c\to s$, $c\to t$, $t\to u$, $s\to s$). A second link of exact size, from $P_t$ to $P_u$, costs another $\ln2$.

In both, the exponent is $0$ at the best position and negative elsewhere, so they are critical in the sense of `critical-frames-proof.md`: at the best position powers of $\log n$ decide, and at the other positions one expects the probability of a partition to tend to $0$. With three such points or links the exponent is negative everywhere. This suggests a general rule for frames built on one seed without a loop: **present if the forced sets of exact size number at most one, absent if they number three or more, critical at two.** It is a suggestion from the exponents, not a theorem.

Frames whose seed has a loop are different. There the number of candidate seeds is $\binom nk=n^{\Theta(L)}$, which pays for any bounded number of exact links (Theorems B and D of `seed-lemma.md` are instances). For them a second-moment argument would not need the careful count of this note, but several configurations can then belong to one seed, and the proof has to be organised differently.

## What it covers

`CentralFrames.secondMoment` checks whether a frame is of type E; the classifier gives such frames the status MOMENT, after the anchor and seed constructions.

| Points | Frames of type E |
|---|---|
| 4 | 215 |
| 5 | 30207 |
| $m+1$ | one for every $m\ge3$ |

So the theorem settles one of the 70 five-point frames that were open, leaving 69. It does not settle the other frames "in which a point misses two others": in most of them one seed does not determine the configuration (a forced set has to be divided between two clusters in a way that depends on a later cluster), and the count would have to run over pairs of sets. That is the next step if the method is to be taken further.

## Reproducing

```sh
python3 scripts/frame215_exponent.py            # the table of exponents, the thresholds, exact E[Y_n] over a period
python3 scripts/frame215_exponent.py 0.1 60     # exact E[Y_n] for q = 0.1, 60 <= L < 61
python3 scripts/frame221_exponent.py            # the same for frame 221 (Theorem F)
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 5 | head -1
```
