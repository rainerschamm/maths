# Theorem 151: A seed and a point with no arrows between them, and a cluster that both miss, is absent

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

The six-point class 3530231 (absent arrows 14 25 34 43 45 53 54 55) has the shape of [Theorem 139](139-anchor-seed-source-without-arrow-to-anchor.md) except that the anchor point $y$ and the seed point $s$ have no arrows between them. Every construction tried for it had a falling expected number (the remark "Why not $y\not\to s$" in Theorem 139: at best $e^{-0.118L}$). Here this is turned into a proof of absence: a union bound over the clusters $V=P_y$ and $S=P_s$ of a partition, in which the existence of the cluster $Q=P_z$ is capped at probability $1$ where that is needed. Only five arrow conditions and two covering conditions are used, so the theorem is stated for every frame that has them.

## Statement

**Theorem 151.** Let $p=\tfrac12$. Let $\mathcal F$ be a frame with a central point $x$ and three distinct non-central points $y,s,z$ (and any number of further points) such that

- (A1) $s$ has no loop;
- (A2) there is no arrow between $y$ and $s$, in either direction;
- (A3) there is no arrow between $y$ and $z$, in either direction, and $s\not\to z$;
- (A4) every point other than $y$ and $s$ (the central point included) has an arrow to $y$ or an arrow to $s$;
- (A5) every point other than $y$ and $s$ has an arrow to $z$.

Then $\mathcal F$ is absent: the probability that a random frame on $n$ points has an $\mathcal F$-partition tends to $0$. Explicitly, for large $n$ it is at most $e^{-0.117\log_2n}$.

The loop at $y$ is arbitrary; (A5) forces the loop at $z$, and (A4) with (A3) forces $z\to s$. In the notation of [Lemma 38](038-set-equations.md): $s\in N_s$, $y\in N_s$, $s\in N_y$, $z\in N_y$, $y,s\in N_z$, $N_y\cap N_s\subseteq\{y,s\}$ and $N_z\subseteq\{y,s\}$.

**Corollary 151.** The six-point class **3530231** (absent arrows 14 25 34 43 45 53 54 55) is absent at $p=\frac12$; take $y=y_4$, $s=y_5$, $z=y_3$. (Check: $y_5$ has no loop; $45,54,34,43,53$ are absent; $y_1\to y_5$, $y_2\to y_4$, $y_3\to y_5$; $y_1,y_2,y_3\to y_3$.) It was OPEN, so it has no kernel and no smaller absent image, and by [Corollary 12](012-minimal-absent-frames.md) it is a minimal absent frame: a new irredundant axiom of ML$^{as}$ at six points.

Among all frames with at most six points the classifier rule `CentralFrames.missedAnchorAndSeed` accepts 2 classes with four points, 96 with five and 9210 with six; all of them except 3530231 were already absent (5290 KERNEL, 3234 TRANSFER, 670 SPARSE, 14 MERGED, 1 LEAVES, and all the four- and five-point ones), and none is present, oscillating or almost absent. So the theorem is consistent with the classification and adds exactly one class.

## Proof

Let $L=\log_2n$. Take an $\mathcal F$-partition and put $V=P_y$, $S=P_s$, $Q=P_z$, with $a=|V|\ge1$, $b=|S|\ge1$. By Lemma 38 and (A1)-(A5):

- (c1) $S$ is independent ($s\in N_s$);
- (c2) there is no arrow between $V$ and $S$ ($y\in N_s$, $s\in N_y$);
- (c3) there is no arrow between $Q$ and $V$, and none from $S$ into $Q$ ($y\in N_z$, $z\in N_y$, $s\in N_z$);
- (c4) every point outside $V\cup S$ sends an arrow into $V\cup S$ ($Z(V)\cap Z(S)=\bigcup_{t\in N_y\cap N_s}P_t\subseteq V\cup S$ by (A4));
- (c5) every point outside $V\cup S$ sends an arrow into $Q$ ($Z(Q)\subseteq V\cup S$ by (A5)).

### The union bound

For disjoint sets $V,S$ let $\mathrm{pool}(V,S)$ be the set of points $u\notin V\cup S$ with no arrow between $u$ and $V$ and no arrow from $S$ to $u$, and let $A_{V,S}$ be the event (c1)$\wedge$(c2)$\wedge$(c4). A partition gives disjoint $V,S$ with $A_{V,S}$ and a non-empty $Q\subseteq\mathrm{pool}(V,S)$ with (c5). Let $\mathcal G$ be the $\sigma$-field of the arrows with at least one end in $V\cup S$. Then $A_{V,S}$ and $\mathrm{pool}(V,S)$ are $\mathcal G$-measurable, while (c5) for a given $Q\subseteq\mathrm{pool}(V,S)$ concerns only arrows between points outside $V\cup S$, which are independent of $\mathcal G$. So

$$
P(\exists\,Q\mid\mathcal G)\le\varphi(|\mathrm{pool}(V,S)|),\qquad \varphi(p):=\min\Big\{1,\ \sum_{\ell=1}^{p}\binom p\ell(1-2^{-\ell})^{\,n-a-b}\Big\},
$$

and $\varphi$ is non-decreasing. For each of the $n'=n-a-b$ points $u$ outside $V\cup S$ the arrows between $u$ and $V\cup S$ decide whether $u$ is *forbidden* (no arrow into $V\cup S$; probability $\pi_f=2^{-a-b}$) and whether it is in the pool (probability $\pi_p=4^{-a}2^{-b}$), independently for different $u$ and independently of the arrows inside $V\cup S$. On $A_{V,S}$ no point is forbidden; given that, the pool size is binomial with parameters $n'$ and at most $\pi_p/(1-\pi_f)$. Hence

$$
P(\mathcal F\text{-partition})\le\sum_{a,b\ge1}T(a,b),\qquad T(a,b)=\binom na\binom nb2^{-b^{2}-2ab}(1-\pi_f)^{n'}\,E\big[\varphi(X)\big],\quad X\sim\mathrm{Bin}\Big(n',\frac{\pi_p}{1-\pi_f}\Big). \tag{1}
$$

($2^{-b^{2}}$ is (c1) and $2^{-2ab}$ is (c2).) Two bounds for the last factor will be used, with $U=n2^{-b}$ and $\mu=n\pi_p=U4^{-a}$:

- *uncapped:* $(1-\pi_f)^{n'}E[\varphi(X)]\le\sum_{\ell\ge1}(1-\pi_f)^{n'-\ell}\frac{\mu^{\ell}}{\ell!}\exp\big(-(n-a-b)2^{-\ell}\big)$, since $E\binom X\ell\le\frac{\mu^{\ell}}{\ell!}(1-\pi_f)^{-\ell}$;
- *capped:* with $\ell_1=\lceil L-3\log_2L\rceil$, $E[\varphi(X)]\le P(X\ge\ell_1)+\varphi(\ell_1-1)$, and $\varphi(\ell_1-1)\le2^{\ell_1}\exp\big(-(n-a-b)2^{1-\ell_1}\big)\le2^{L}e^{-L^{3}}$ when $a+b\le n/2$. For $P(X\ge\ell_1)$ Chernoff's bound $e^{-\nu}(e\nu/\ell_1)^{\ell_1}$ is used, $\nu=E[X]\le\mu(1+2\pi_f)$, valid and increasing in $\nu$ for $\nu<\ell_1$.

Also $\binom nb2^{-b^{2}}\le U^{b}/b!$, $\binom na2^{-2ab}\le(U^{2}/n)^{a}/a!$ and $(1-\pi_f)^{n'}\le\exp(-n'2^{-a-b})$. Let $s_0=L-a-b$, so $n2^{-a-b}=2^{s_0}$. Pairs with $a+b>n/2$ contribute at most $2^{-n/10}$ in total, and are left out below: if $b>n/4$, $\binom nb2^{-b^{2}}\le2^{n-n^{2}/16}$ while $\binom na2^{-2ab}\le2^{n}$; if $b\le n/4$ then $a>n/4$, the uncapped factor is at most $\sum_\ell\mu^{\ell}/\ell!\cdot(1-\pi_f)^{-\ell}\le3\mu$ with $\mu=2^{L-2a-b}$, and $\binom na2^{-2ab}\mu\le2^{L}\,2^{nH(a/n)-4a}\le2^{L-0.18n}$ ($H$ the binary entropy, $b\ge1$), while $\binom nb2^{-b^{2}}\le U^{b}/b!\le e^{O(L^{2})}$. Three regions cover the rest.

### Region I: $s_0\ge2\log_2L$

Then $T(a,b)\le2^{L(a+b)}\exp(-n'2^{-a-b})\le\exp\big(L^{2}\ln2-(1-o(1))2^{s_0}\big)\le e^{-0.3L^{2}}$, as $2^{s_0}\ge L^{2}$. There are at most $L^{2}$ such pairs.

### Region II: $s_0<2\log_2L$ and $b\ge L/2$

Here $U\le\sqrt n$, so $U^{2}/n\le1$. Use the capped bound. The term with $\varphi(\ell_1-1)$ contributes at most $2^{L}e^{-L^{3}}\binom na\binom nb2^{-b^{2}-2ab}\le2^{L+2L^{2}}e^{-L^{3}}$. If $U<1$ (that is $b>L$), $T(a,b)\le\frac1{b!}\frac1{a!}$, negligible. Let $1\le U\le\sqrt n$ and $\gamma=U/L$.

*The function $h_a$.* Since $b=L-\log_2U\le L$ and $\xi\mapsto\xi(1+\ln(U/\xi))$ increases on $(0,U]$ with maximum $U$, $\ln(U^{b}/b!)\le b(1+\ln(U/b))\le L\,A(\gamma)$ with $A(\gamma)=1+\ln\gamma$ for $\gamma\ge1$ and $A(\gamma)=\gamma$ for $\gamma<1$. Further $\ln(U^{2}/n)^{a}=a(2\ln U-L\ln2)$, $\ln(1-\pi_f)^{n'}\le-\gamma L2^{-a}(1-o(1))$, and $\ln P(X\ge\ell_1)\le L\,T^{+}(\gamma4^{-a})+O\big(\log L\,(1+|\ln(\gamma4^{-a})|)\big)$ with $T^{+}(\lambda)=1+\ln\lambda-\lambda$ for $\lambda<1$ and $T^{+}(\lambda)=0$ for $\lambda\ge1$ (Chernoff with $\ell_1=L-O(\log L)$; for $\lambda L\ge\ell_1$ the bound $1$ is used, and $LT^{+}(\lambda)\ge-O(\log^{2}L/L)$ there). So, if $U\le e^{L^{0.6}}$,

$$
\ln T(a,b)\le L\,h_a(\gamma)+o(L)+O(a\log L),\qquad h_a(\gamma)=A(\gamma)-a\ln2-\gamma2^{-a}+T^{+}(\gamma4^{-a}).
$$

*Claim: $h_1\le-0.1178$, $h_2\le-0.446$ and $h_a\le(2-a)\ln2$ for $a\ge3$.*

- $a=1$: for $\gamma\ge4$, $h_1=1+\ln\gamma-\ln2-\gamma/2\le1+\ln2-2=-0.307$ (decreasing for $\gamma>2$); for $1\le\gamma<4$, $h_1=2+2\ln\gamma-3\ln2-\frac34\gamma$, maximal at $\gamma=\frac83$ with value $2\ln\frac83-3\ln2=-0.1178$; for $\gamma<1$, $h_1=1-3\ln2+\frac\gamma4+\ln\gamma\le-0.83$.
- $a\ge2$: for $\gamma\ge4^{a}$, $h_a\le1+a\ln2-2^{a}\le-1.6$ (decreasing in $\gamma$ beyond $2^{a}$); for $1\le\gamma<4^{a}$, $h_a=2+2\ln\gamma-3a\ln2-\gamma(2^{-a}+4^{-a})\le2\ln\frac2{2^{-a}+4^{-a}}-3a\ln2$, which is $-0.446$ for $a=2$ (at $\gamma=6.4$) and at most $(2-a)\ln2$ for every $a$; for $\gamma<1$, $h_a\le2-3a\ln2<0$.

So for $1\le U\le e^{L^{0.6}}$, $T(a,b)\le e^{-0.1178L+o(L)}$ for $a\le2$ and $\le e^{-(a-2)L\ln2/2}$ for large $a$.

*Large $U$.* Let $e^{L^{0.6}}<U\le\sqrt n$. If $2^{a}\le U/L^{2}$, then $(1-\pi_f)^{n'}\le e^{-L^{2}(1-o(1))}$ while $U^{b}/b!\le e^{b(1+\ln U)}\le e^{0.35L^{2}+L}$: negligible. If $2^{a}>U/L^{2}$, then $\mu\le L^{4}/U<1$, $P(X\ge\ell_1)\le(3L^{3}/U)^{\ell_1}$, and with $U^{b}/b!\le(eU)^{b}$ and $b-\ell_1\le3\log_2L+1-\log_2U\le-\frac12\log_2U$: $\ln T(a,b)\le-\frac12\log_2U\,\ln U+O(L\log L)\le-0.7L^{1.2}+O(L\log L)$.

Summing over $b$ (at most $L$ values with $U\ge1$) and $a$, Region II contributes at most $e^{-0.1177L}$ for large $n$.

### Region III: $s_0<2\log_2L$ and $b<L/2$

Then $a>L/2-2\log_2L$ and $\pi_f\le L^{2}/n$. Use the uncapped bound; with $(1-\pi_f)^{n'-\ell}\le\exp(-(n'-\ell)2^{-a-b})$ and $\mu=2^{L-2a-b}$, $T(a,b)\le\sum_\ell\tau(a,b,\ell)$ with

$$
\log_2\tau\le(a+b)L-b^{2}-2ab+\ell(L-2a-b)-\log_2(a!\,b!\,\ell!)-\log_2e\,\big[(n-a-b)2^{-\ell}+(n'-\ell)2^{-a-b}\big].
$$

*Small $\ell$.* For $\ell\le\ell_1$ (and $a\le n/2$) sum over $a$ first: $\sum_a\frac{n^{a}}{a!}2^{-2a(b+\ell)}\le\exp(n4^{-b-\ell})\le\exp(n2^{-\ell-2})$, so $\sum_a\tau\le n^{b}2^{\ell L}\exp(-n2^{-\ell-2})\le2^{2L^{2}}e^{-L^{3}/4}$.

*Large $\ell$.* Write $a=L-b-s_0$ and $\ell=L-r$ with $r\le3\log_2L$ ($s_0$ and $r$ may be negative). The polynomial part is

$$
(a+b)L-b^{2}-2ab+\ell(L-2a-b)=s_0L+rL-bL+b^{2}+2bs_0-rb-2rs_0 .
$$

For $a\le\sqrt n$ the exponentials are $-\log_2e\,(1-o(1))(2^{r}+2^{s_0})$. Use $\log_2m!\ge m\log_2(m/e)$.

- If $b\le L/10$: $a\ge0.9L-2\log_2L$, so $\log_2(a/e)\ge\log_2L-\log_2e-1.6(b+s_0^{+})/L$ and $a\log_2(a/e)\ge(L-b-s_0)(\log_2L-\log_2e)-1.6(b+s_0^{+})$; likewise $\ell\log_2(\ell/e)\ge(L-r)(\log_2L-\log_2e)-O(\log L)$. Then
  $$
  \log_2\tau\le\big[s_0(L+\log_2L)-\log_2e\,2^{s_0}\big]+\big[r(L+\log_2L)-\log_2e\,2^{r}\big]-2L\log_2L+2L\log_2e-bL+b^{2}+O(b\log L+\log^{2}L).
  $$
  Each bracket is at most $L\log_2L-L\log_2e+O(\log^{2}L)$ (maximum at $2^{t}\approx L$), so $\log_2\tau\le-bL+b^{2}+O(b\log L+\log^{2}L)\le-0.89L$ for large $n$. Negative $s_0$ or $r$ only lower the bound (the coefficients of $s_0$ and of $r$ in the polynomial part are at least $L/2-O(\log L)>0$).
- If $L/10<b<L/2$: $-bL+b^{2}\le-L^{2}/20$, and the same estimate with the cruder $\log_2(a/e)\ge\log_2L-2.6$ loses only $O(L\log L)$: $\log_2\tau\le-L^{2}/21$.

The sums over $r$ and $s_0$ converge geometrically outside a range of $O(\log L)$ values, and there are $O(L)$ values of $b$; pairs with $a>\sqrt n$ are negligible by the term $s_0L$. So Region III contributes at most $2^{-0.88L}$.

### Conclusion

By (1) and the three regions, $P(\mathcal F\text{-partition})\le e^{-0.3L^{2}}L^{2}+e^{-0.1177L}+2^{-0.88L}+2^{-n/10}\le e^{-0.117L}$ for large $n$. **Q.E.D.**

## Remarks and checks

- **Where the bound is tight.** The largest terms are $a=1$ (a single anchor point), $U\approx\frac83L$ (a seed of $L-\log_2L-1.4$ points whose class has about $\frac83L$ points) and a pool of about $\frac23L$ expected candidates that must reach $L$: exactly the best construction of the remark in Theorem 139 ($2+2\ln\gamma-3\ln2-\frac34\gamma\le-0.118$). The point of the proof is that capping the existence of $Q$ at $1$, given $V$ and $S$, costs nothing there: the configurations of that construction are, up to a factor $e^{O(\log^{2}L)}$, the only ones. Without the cap (counting every admissible $Q$) the sum grows, like $e^{0.5L}$ at $L=32$ (`scripts/thm151_union.py`), because a pool with more than $L$ points contains very many admissible $Q$.
- **The exact value of the bound (1)** (`scripts/thm151_capped.py`: $T(a,b)$ computed exactly for $a,b\le2.5L+10$, with the sum over the pool size taken until the terms fall $e^{-60}$ below the largest; pairs whose factor $\binom na\binom nb2^{-b^2-2ab}(1-\pi_f)^{n'}$ is below $e^{-200}$ are skipped). Natural logarithm of the sum, minimum and maximum over 8 positions in $L_0\le L<L_0+1$:

  | $L_0$ | 8 | 12 | 16 | 24 | 32 | 48 | 64 | 96 | 128 | 160 |
  |---|---|---|---|---|---|---|---|---|---|---|
  | min | $-2.18$ | $-3.49$ | $-4.64$ | $-6.56$ | $-8.46$ | $-12.20$ | $-16.05$ | $-23.49$ | $-31.26$ | $-38.62$ |
  | max | $-1.64$ | $-3.05$ | $-3.62$ | $-4.56$ | $-5.58$ | $-7.47$ | $-9.37$ | $-13.27$ | $-16.90$ | $-20.93$ |

  The largest term is always at $a=1$, $b\approx L-\log_2L-1$. So for 3530231 the probability of a partition is below $0.2$ already at $n=256$ and below $e^{-9}$ at $n=2^{64}$; the maximum falls like about $e^{-0.12L}$ (the limit of the rate is $-0.1178$), as the claim $h_1\le-0.118$ predicts.
- **Which conditions are used.** Only (c1)-(c5). In particular nothing is assumed about $Z(C)$, the clusters of the other points or the size of $Q$; (c4) contains the requirement that the class $Z(S)\setminus(S\cup V)$ sends arrows into $V$, which is what makes the anchor expensive.
- **Relation to Theorems 88 and 90.** The criterion fails for 3530231 because the set of small clusters $\{V,S\}$ is a tie at the quadratic order: the exponent is $-\beta(1-\beta)L^{2}$ with $\beta=b/L$, zero at both ends. The proof above resolves both ends at the linear order: $\beta\to1$ is Region II ($-0.118L$), $\beta\to0$ is Region III ($-bL$, a mutual pair $V,Q$ with a tiny seed, each seed point costing a factor $n^{-1}$).
- *Not reviewed by a person.* A referee should check hardest: the measurability step (the cap) in the union bound, the Chernoff/factorial estimates in Region III for small $b$ (where the margin is $-bL$ against terms of size $L\log L$ that cancel), and that the error terms in Region II are $o(L)$ uniformly.
- **Precisions from the check.** In the capped bullet the bound is $\varphi(\ell_1-1)\le2^Le^{-L^3/2}$ (with $n'\ge n/2$), and in region III for small $\ell$ it is $e^{-L^3/8}$; both are harmless. In region II, where $a$ is not bounded, use $\binom na2^{-2ab}\le(U^2/n)^a/a!\le1$ and $\binom nb2^{-b^2}\le U^b/b!\le2^{L^2}$ instead of $\binom na\binom nb\le2^{2L^2}$; the error terms are $o(L)+a\,o(L)$ (the factor $(U^2/n)^a$ contributes $2a\ln U$), which $-aL\ln2$ dominates, and for large $a$ the bound $n'\ge n/2$ gives $h_a\le(4-a)\ln2$, still enough since $a=O(1)$ whenever $\gamma\ge4^a$ in that range. In the large-$U$ case the constant $3$ in $(3L^3/U)^{\ell_1}$ should be about $4.1$, absorbed in $O(L\log L)$. In region III two cases are not written out: $\ell>\sqrt n$, negligible since then $rL\lesssim-\sqrt n\,L/2$; and $s_0<-b$, where an extra $1.6b|s_0|/L$ appears that the positive coefficient of $s_0$ absorbs.
- Checked by a second AI session, not reviewed by a person. It found no error in the argument: it checked that (A1)–(A5) force the conditions (c1)–(c5) in a frame of any size, that the union bound covers every partition, the measurability of the cap step (the pool and the event on $V\cup S$ depend only on arrows with an end in $V\cup S$; given them, the existence of $Q$ has probability at most $\varphi$ of the pool size), the polynomial identity and the brackets of region III and the values of $h_a$; it recomputed the capped sum for 3530231 exactly (at or below the table above; $\ln$ of the sum $-17.9$ to $-25.8$ at $L=128$), and with its own test of (A1)–(A5) it found that the theorem accepts 2, 96 and 9210 classes with 4, 5 and 6 points, none present, oscillating or almost absent, and only 3530231 open.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the cap step is measurable as stated ($A_{V,S}$ and the pool depend only on arrows with an end in $V\cup S$; (c5) for a fixed $Q$ only on arrows between points outside), the three regions and the pairs with $a+b>n/2$ check, and (c1) to (c5) use only (A1) to (A5), so further points do no harm. The exact capped bound for 3530231 was recomputed ($-3.62$, $-5.58$, $-9.37$, $-16.90$ at $L\approx16,32,64,128$; slope $-0.1176$). Precisions: in region II the sub-case $2^a\le U/L^2$ of the large-$U$ case is vacuous (it is region I); the points $y,s,z$ must be distinct (the proof needs $Q$ disjoint from $V\cup S$), and if $y$ has no loop then $\{y,s\}$ is a kernel, so the theorem adds something only when $y$ has a loop.
- *Added 12 December 2026, from the referee of chapter 5 of the monograph (an AI session):* the bounds $h_a\le(2-a)\ln2$ of Region II use $(1-\pi_f)^{n'}\le\exp(-\gamma L2^{-a}(1-o(1)))$, that is $n'=n(1-o(1))$ uniformly in $a$. This holds for $a\le L^2$, where $n'=n-O(L^2)$; for $a>L^2$, $(U^2/n)^a\le1$ and $U^b/b!\le2^{L^2}$ give $T(a,b)\le2^{L^2}/a!$, which is negligible. (The earlier note that $n'\ge n/2$ suffices is not right: it halves the term $\gamma2^{-a}$, and the resulting bound is positive for $a=1$ at $\gamma=4$.)
- *Lean: verified, with the rate (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S151`, `S151_rate`, `S151_chi`, `S151_cor` (`Maths/Statements/S148.lean`, `Maths/Random/S151{Sum,Final}.lean`), p = 1/2, Pr ≤ e^{-0.117 log₂ n}, by a union bound over the whole pool with a tangent-line bound in place of Chernoff (the same worst case ln(8/9)). Class 3530231 absent, χ in ML^as \ ML^r. **Not verified:** that it is an axiom frame. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claim verified (26 December 2026)* (`Maths/Statements/S151Ax.lean`; theorems `S151_axiom`, `S151_images`, `S151_independent`): class 3530231 is an axiom frame at p = 1/2, every proper congruence certified by a map from a frame proved present (14203 by Theorem 58, and smaller frames). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
