# Theorem 148: A seed, the points that miss its class, and a source cut off from them: absent

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Seven open six-point classes of the group "frame 16255" of [six-point-frames.md](../six-point-frames.md) have the shape of [Theorem 139](139-anchor-seed-source-without-arrow-to-anchor.md) except that the hosted point $y$ has **no arrow to $c$**. Then $N_c=\{y\}$, so the cluster of $y$ is $Z(C)$: it is determined by the seed, and the anchor of Theorem 64 is lost. When also $y\not\to z$ and $z\not\to y$ (two of the seven classes), the source cluster $Q$ must lie among the points that the seed and $Y=Z(C)$ both miss and that miss $Y$, and the first moment, counted honestly, falls like $e^{-0.146L}$. The five other classes are present ([Theorem 149](149-seed-chain-with-source.md)).

## Statement

**Theorem 148.** Let $p=\tfrac12$. Let $\mathcal F$ be a frame with a central point and non-central points $s,c,y,z$ (and possibly further points, about which nothing is assumed) such that

- **(A1)** $s$ has no loop, $c\not\to s$, and every other point of $\mathcal F$ (the central one included) has an arrow to $s$; so $N_s=\{s,c\}$;
- **(A2)** $y\not\to c$, and every other point ($c$ itself included) has an arrow to $c$; so $N_c=\{y\}$;
- **(A3)** $s\not\to z$, $y\not\to z$, and every other point ($z$ included) has an arrow to $z$; so $N_z=\{s,y\}$;
- **(A4)** $s\to y$, $c\to y$ and $z\not\to y$.

Then $P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le e^{-0.14L}$ for all large $n$ ($L=\log_2n$). In particular $\mathcal F$ is absent at $p=\tfrac12$ (at every size, not only at almost all).

**Corollary 148.** The open six-point classes 3667631 (absent arrows 15 22 24 32 45 53 54 55; $s,c,y,z=y_2,y_3,y_5,y_4$, $y$ without loop) and 8246779 (13 25 32 34 43 54 55; $s,c,y,z=y_5,y_2,y_3,y_4$, $y$ with a loop) are absent. In both the remaining point $y_1$ is a host for $y$; it plays no role in the proof.

*Proof of the corollary.* The classifier rule `CentralFrames.chainSourceAbsent` checks (A1) to (A4) over all assignments of $s,c,y,z$. It accepts no frame with four points, two with five points (6122 and 15783, both SPARSE), and 128 six-point classes: 3667631 and 8246779 (OPEN) and 126 that are absent already (KERNEL 8, SPARSE 12, TRANSFER 106). No accepted frame is present, oscillating or almost absent by any rule, which is a consistency check of the theorem. **Q.E.D.**

## Proof

Throughout $L=\log_2n$, "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants. Write $\ell(x)=1+\ln x$, $\Phi_1(\gamma)=2+2\ln\gamma-\gamma$ (as in [Theorem 64](064-anchor-with-seed.md)), $P_\lambda(m)=\lambda^me^{-\lambda}/m!$, and $g(r)=1+\ln r-r$ for $0<r<1$, $g(r)=0$ for $r\ge1$.

### Step 1: what a partition gives

Let $(P_t)$ be an $\mathcal F$-partition and put $S=P_s$, $C=P_c$, $Y=P_y$, $Q=P_z$, and

$$
\Pi=\{u\notin S\cup C\cup Y:\ \text{no point of }S\cup Y\text{ has an arrow to }u,\text{ and }u\text{ has no arrow into }Y\}.
$$

By [Lemma 38](038-set-equations.md) and (A1) to (A4):

- (B1) $S$ is independent, and (B2) no point of $C$ has an arrow into $S$, and (B3) every point outside $S\cup C$ has an arrow into $S$ ($Z(S)=S\cup C$);
- (B4) no point of $Y$ has an arrow into $C$, and every point outside $Y$ has an arrow into $C$ ($Z(C)=Y$);
- (B5) every point of $S\cup C$ has an arrow into $Y$ ($s,c\notin N_y$);
- (B6) every point outside $S\cup Y$ has an arrow into $\Pi$. Indeed $Z(Q)=S\cup Y$, so $S$ and $Y$ send no arrow into $Q$, and every other point sends one; $z\in N_y$, so the points of $Q$ send no arrow into $Y$; hence $Q\subseteq\Pi$, and every point outside $S\cup Y$ sends an arrow into $Q\subseteq\Pi$. In particular $\Pi\neq\emptyset$.

For four disjoint non-empty sets $\tau=(S,C,Y,\Pi)$ of sizes $k,c,j,e$ let $B_\tau$ be the event that (B1) to (B6) hold and that $\Pi$ is exactly the set displayed above, that is: (B7) no point of $S\cup Y$ has an arrow into $\Pi$ and no point of $\Pi$ has an arrow into $Y$; and (B8) every point $u\notin S\cup C\cup Y\cup\Pi$ receives an arrow from $S\cup Y$ or sends one into $Y$. So every partition gives a $\tau$ for which $B_\tau$ holds, and

$$
P(\text{partition})\le P(\neg G)+\sum_{\tau\text{ allowed by }G}P(B_\tau),
$$

for any event $G$.

**The probability of $B_\tau$.** Sort the arrows by their ends: (B1) $S\times S$; (B2) $C\times S$; (B3) arrows into $S$ from outside $S\cup C$; (B4) $Y\times C$ and arrows into $C$ from outside $Y$; (B5) arrows from $S\cup C$ into $Y$; (B6) arrows into $\Pi$ from outside $S\cup Y$; (B7) $(S\cup Y)\times\Pi$ and $\Pi\times Y$; (B8) for each $u$ outside the four sets, arrows from $S\cup Y$ to $u$ and from $u$ into $Y$. These sets of arrows are pairwise disjoint (the arrows into $Y$ in (B5), (B7), (B8) start in $S\cup C$, in $\Pi$, and outside $S\cup C\cup Y\cup\Pi$ respectively; the arrows from $S\cup Y$ in (B7), (B8) end in $\Pi$ and outside the four sets), so

$$
P(B_\tau)=2^{-k^{2}-ck-jc-(k+2j)e}(1-2^{-k})^{n-k-c}(1-2^{-c})^{n-j}(1-2^{-j})^{k+c}(1-2^{-k-2j})^{n-k-c-j-e}(1-2^{-e})^{n-k-j}.
$$

(The loop or independence of $Y$ is not used; it would only give a further factor at most $1$.) The number of $\tau$ with given sizes is at most $n^{k+c+j+e}/(k!\,c!\,j!\,e!)$. With

$$
U=n2^{-k},\qquad\mu=n2^{-c},\qquad\nu=n2^{-k-2j}=U4^{-j},\qquad\beta=1-2^{-j},
$$

we have $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{j}2^{-jc}=\mu^{j}$, $n^{e}2^{-(k+2j)e}=\nu^{e}$, so the sizes $(k,c,j,e)$ contribute at most

$$
T(k,c,j,e)=\frac{U^{k}\beta^{k}}{k!}\cdot\frac{U^{c}\beta^{c}}{c!}\cdot\frac{\mu^{j}}{j!}\cdot\frac{\nu^{e}}{e!}\cdot(1-2^{-k})^{n-k-c}(1-2^{-c})^{n-j}(1-2^{-k-2j})^{n-k-c-j-e}(1-2^{-e})^{n-k-j}. \tag{1}
$$

### Step 2: the event $G$ (sizes)

Let $G$ be the intersection of:

- $G_1$: no independent set has $\lceil2L\rceil$ points. $P(\neg G_1)\le\binom n{\lceil2L\rceil}2^{-\lceil2L\rceil^{2}}\le2^{-2L^{2}}$.
- $G_2$: there is no independent set $S$ with $|S|=k\le L-2\log_2L$ and a point $v\notin S\cup Z(S)$ that sends no arrow into $Z(S)\setminus S$. For fixed $S$, $v$: given that $S$ is independent, each $u\notin S\cup\{v\}$ is in $Z(S)$ and receives an arrow from $v$ with probability $2^{-k-1}$, independently (the arrows $u\to S$ and $v\to u$). So $P(\neg G_2)\le\sum_{k}\binom nk2^{-k^{2}}\,n\,(1-2^{-k-1})^{n-k-1}\le\sum_kU^{k}\,n\,e^{-U/2+1}$ with $U=n2^{-k}\ge L^{2}$; since $k\le L$, $U^{k}n\le e^{L\ln U+L}\le e^{U/4}$, and the sum is at most $Le^{-L^{2}/5}$.
- $G_3$: for every set $S$ of $k$ points with $L-2\log_2L<k<2L$, fewer than $L^{3}$ points send no arrow into $S$, and fewer than $L^{3}$ points receive no arrow from $S$. $P(\neg G_3)\le2\sum_kn^{k}\binom n{L^{3}}2^{-kL^{3}}\le4L\,n^{2L}(eU/L^{3})^{L^{3}}$ with $U=n2^{-k}<L^{2}$, which is at most $2^{2L^{2}}(e/L)^{L^{3}}\to0$.
- $G_4$: for all different points $a,b$, fewer than $0.3n$ points $u$ have $u\not\to a$ and $u\not\to b$. By Chernoff's bound $P(\neg G_4)\le n^{2}e^{-n/400}$.
- $G_5$: for every set $X$ of $x=\lceil L-3\log_2L\rceil$ points, fewer than $L^{4}$ points send no arrow into $X$. $P(\neg G_5)\le n^{x}\binom n{L^{4}}2^{-xL^{4}}\le2^{L^{2}}(e\,n2^{-x}/L^{4})^{L^{4}}\le2^{L^{2}}(2e/L)^{L^{4}}\to0$.

Under $G$, a partition gives a $\tau$ with: $k<2L$ ($G_1$); $k>L-2\log_2L$ ($G_2$, with $v\in Y$: $Y\cap Z(S)=\emptyset$ by (B3), and $Y$ sends no arrow into $C=Z(S)\setminus S$ by (B2), (B3), (B4)); $c<L^{3}$ (as $C\subseteq Z(S)$) and $e<L^{3}$ (as $\Pi$ receives no arrow from $S$) by $G_3$; $j<0.3n$ by $G_4$ ($Y\subseteq\{u:u\not\to c_0,\ u\not\to q_0\}$ for any $c_0\in C$, $q_0\in Q$, by (B4) and $Y\subseteq Z(Q)$); and $j<L^{4}$ if $c\ge L-3\log_2L$, by $G_5$ applied to a subset of $C$ (as $Y\subseteq Z(C)$). In particular $U<L^{2}$.

### Step 3: reduction to the main terms

Use $1-x\le e^{-x}$ in (1). Since $k+c<2L^{3}$ and $k>L-2\log_2L$, $(1-2^{-k})^{n-k-c}\le e^{-U+o(1)}$; by $j<0.3n$, $(1-2^{-c})^{n-j}\le e^{-0.7\mu}$ and $(1-2^{-e})^{n-k-j}\le e^{-0.69\,n2^{-e}}$; and $(1-2^{-k-2j})^{\dots}\le1$. Since $e\ge1$, $\nu^{e}=U^{e}4^{-je}\le U^{e}4^{-j}$, and $\beta\le1$. So, summing over $j$ first,

$$
\sum_{j}T(k,c,j,e)\le e^{o(1)}\,\frac{U^{k}}{k!}e^{-U}\cdot\frac{U^{c}}{c!}\cdot\frac{U^{e}}{e!}\cdot e^{-0.7\mu}\sum_{j\ge0}\frac{(\mu/4)^{j}}{j!}\cdot e^{-0.69\,n2^{-e}}\le e^{o(1)}\,\frac{U^{c}}{c!}\cdot\frac{U^{e}}{e!}\cdot e^{-0.45\mu}\,e^{-0.69\,n2^{-e}}, \tag{1'}
$$

using $U^{k}e^{-U}/k!\le1$.

- *(a) $k>L$.* Then $U<1$, and keeping $U^{k}/k!\le1/\lceil L\rceil!$ in (1') the terms are at most $e^{2+o(1)}/\lceil L\rceil!$; there are fewer than $2L\cdot L^{6}$ triples $(k,c,e)$. Contribution $o(1)$.
- *(b) $c<L-3\log_2L$.* Then $\mu>L^{3}$, and (1') is at most $e^{2U}e^{-0.45L^{3}}\le e^{2L^{2}-0.45L^{3}}$. Contribution $o(1)$.
- *(c) $e\le L-3\log_2L$.* Then $n2^{-e}\ge L^{3}$, and (1') is at most $e^{2L^{2}-0.69L^{3}}$. Contribution $o(1)$.

**What remains.** $L-2\log_2L<k\le L$ (so $1\le U<L^{2}$; write $U=\gamma L$, $\gamma\in[1/L,L)$), $L-3\log_2L\le c<L^{3}$, $L-3\log_2L<e<L^{3}$, and $1\le j<L^{4}$. All sets have fewer than $L^{4}$ points, so every exponent $n-\dots$ in (1) is $n-O(L^{4})$, and $L^{4}2^{-c}$, $L^{4}2^{-k}$, $L^{4}2^{-e}$ are $o(1)$. So

$$
T\le e^{o(1)}\ \frac{(U\beta)^{k}}{k!}\cdot\frac{(U\beta)^{c}}{c!}\,e^{-U}\cdot P_\mu(j)\cdot P_\nu(e)\cdot e^{-n2^{-e}}\le e^{o(1)}\ \frac{(U\beta)^{k}}{k!}\cdot\frac{(U\beta)^{c}}{c!}\,e^{-U}\cdot P_\mu(j)\cdot P_\nu(e). \tag{2}
$$

### Step 4: the main terms

Fix $k$ (so $\gamma$) and $j$; let $e_1=\lceil L-3\log_2L\rceil$ and $c_1=\lceil L-3\log_2L\rceil$.

*The factor of $e$.* $\sum_{e\ge e_1}P_\nu(e)=P(\mathrm{Po}(\nu)\ge e_1)\le\exp\big(e_1\,g(\nu/e_1)\big)$ (Chernoff's bound $e^{-\nu}(e\nu/x)^{x}$ for $x>\nu$, and $1$ otherwise).

*The factor of $k$.* $(U\beta)^{k}/k!\le\exp(k\,\ell(U\beta/k))$, and since $L-k<2\log_2L$ and $|\ell(\gamma\beta)|\le2+2\ln L$: $k\,\ell(U\beta/k)=L\ell(\gamma\beta)+(k-L)\ell(\gamma\beta)+k\ln(L/k)\le L\ell(\gamma\beta)+C_0\log^{2}L$.

*The factor of $c$.* For $c_1\le c<L$ use $P_\mu(j)\le1$ and, as for $k$ (now $L-c\le3\log_2L$), $(U\beta)^{c}/c!\le e^{L\ell(\gamma\beta)+C_0\log^{2}L}$. For $c\ge L$ use $P_\mu(j)\le\mu^{j}=2^{-j(c-L)}$; with $x=U\beta2^{-j}$,

$$
\sum_{c\ge L}\frac{(U\beta)^{c}2^{-j(c-L)}}{c!}=2^{jL}\sum_{c\ge L}\frac{x^{c}}{c!}\le\begin{cases}2^{jL}(ex/L)^{L}=e^{L\ell(\gamma\beta)}&x\le L,\\ 2^{jL}e^{x}=e^{L(j\ln2+\gamma\beta2^{-j})}&x>L.\end{cases}
$$

So $\sum_c\frac{(U\beta)^{c}}{c!}P_\mu(j)\le e^{L\,C_j(\gamma)+C_1\log^{2}L}$ with $C_j(\gamma)=\ell(\gamma\beta)$ if $\gamma\beta\le2^{j}$ and $C_j(\gamma)=j\ln2+\gamma\beta2^{-j}$ otherwise (in the second case this is the larger of the two bounds, as $x\ge1+\ln x$).

*Together.* For each $k$ and $j$ the remaining terms sum to at most $\exp\big(L[\ell(\gamma\beta)+C_j(\gamma)-\gamma]+e_1g(\nu/e_1)+C_2\log^{2}L\big)$. Three cases.

- **$j\le2$, $\gamma<8$.** Then $\nu=\gamma L4^{-j}\ge L/16\cdot\gamma$ and $|\ln(\nu/L)|\le C\log L$ for $\gamma\ge1/L$, so $e_1g(\nu/e_1)\le Lg(\gamma4^{-j})+C_3\log^{2}L$ (the derivative of $x\mapsto xg(\nu/x)$ is $\ln(\nu/x)$). The exponent per $L$ is

  $$
  \Psi_j(\gamma)=\ell(\gamma\beta)+C_j(\gamma)-\gamma+g(\gamma4^{-j}),
  $$

  which for $\gamma\beta\le2^{j}$ equals $\Phi_1(\gamma)+2\ln\beta+g(\gamma4^{-j})$. Its maximum over $\gamma>0$ is $-0.1462$ for $j=1$ (at $\gamma=2.4$: $\Phi_1(2.4)-2\ln2+g(0.6)=-0.0354-0.1108$) and $-0.2340$ for $j=2$ (`scripts/thm148_exponent.py`). Explicitly for $j=1$, $\gamma\le4$: $\Psi_1(\gamma)=3-4\ln2+3\ln\gamma-1.25\gamma$, maximal at $\gamma=2.4$; for $4<\gamma$: $\Psi_1(\gamma)=1+\ln\gamma-0.75\gamma\le-0.61$.
- **$j\ge3$, $\gamma<8$.** Then $x=U\beta2^{-j}<L$, so $C_j=\ell(\gamma\beta)\le\ell(\gamma)$, and $\nu\le L/8<e_1/e$, so $e_1g(\nu/e_1)\le e_1\ell(\nu/e_1)\le(1-\delta)L\,\ell(\gamma4^{-j}\cdot L/e_1)$ with $\delta=(L-e_1)/L\to0$ (as $\ell(\cdot)<0$ there). The exponent per $L$ is at most $\Phi_1(\gamma)+(1-\delta)\big(1+\ln\gamma-j\ln4\big)+o(1)\le3+3\ln3-3-(1-\delta)j\ln4+o(1)\le-0.8$ for large $L$ (the maximum of $3+3\ln\gamma-\gamma$ is $3\ln3=3.296$, and $3\ln4=4.159$).
- **$\gamma\ge8$, any $j$.** Use $\beta\le1$, $P_\nu$-sum $\le1$, and $P_\mu(j)\le\min(1,\mu)$, i.e. the bound for $c$ with $j=1$ but $\beta=1$: $\sum_c\frac{U^{c}}{c!}\min(1,2^{L-c})\le e^{L\max(\ell(\gamma),\,\ln2+\gamma/2)+C\log^{2}L}=e^{L(\ln2+\gamma/2)+C\log^{2}L}$. The exponent per $L$ is at most $\ell(\gamma)+\ln2+\gamma/2-\gamma\le1+\ln8+\ln2-4=-0.23$.

In the second case the bound falls geometrically in $j$, and in the other two cases there are at most $L^{4}$ values of $j$; summing also over the at most $2\log_2L$ values of $k$, the remaining terms contribute at most $\exp(-0.1462L+C_4\log^{2}L)\le e^{-0.145L}$, and with Steps 2 and 3, $P(\text{partition})\le e^{-0.14L}$ for large $n$. **Q.E.D.**

## Remarks and checks

- **Why the expected number misleads here.** The first-moment values of `six-point-bounds.txt` (removed in December 2026, in git history) for these classes grow ($\log_{10}$: $-1.13,-1.10,0.22,1.13$ at $L=12,16,20,24$). They count every subset $Q$ of the pool $\Pi$ as a separate candidate cluster; the expected number of $e$-subsets of a pool of Poisson size $\nu<e$ is $\nu^{e}/e!$, which can be large although a pool of $e$ points is rare. Taking the whole pool (B6, B7, B8 with the factor $e^{-\nu}$) counts every partition once per $(S,C,Y)$, which is determined by $S$.
- **Where $-0.146$ comes from.** As in the remark "Why not $y\not\to s$" of Theorem 139: the term $-2\ln2$ is the price of (B5) with $|Y|=1$ ($S\cup C$ must send an arrow to the single point of $Y$), the anchor's factor $\ln2$ of Theorem 64 is lost because $Y=Z(C)$ is determined, and $g(\gamma/4)$ is the price of a pool of mean $U/4$ having at least about $L$ points. A larger $Y$ makes (B5) cheap but shrinks the pool by $4^{-j}$.
- **The exact sum** (`scripts/thm148_window.py`): the terms (1) summed over $k\in[L-20,L+4]$, $c\in[L-8,L+10]$, $j\le8$, $e\in[L-12,L+25]$, at 32 positions per unit of $L$: $\ln(\text{sum})$ between $-10.2$ and $-9.2$ at $L_0=12$, $-13.7$ and $-11.0$ at $20$, $-20.7$ and $-14.9$ at $40$, $-34.6$ and $-21.7$ at $80$, $-61.0$ and $-34.5$ at $160$, $-110.0$ and $-59.0$ at $320$ (maximum$/L_0=-0.18$ at $L_0=320$, approaching $-0.146$). The terms outside the window are bounded in Steps 3 and 4, not computed. `scripts/thm148_upper.py` sums all $k,c,j\le2L+12$ and $e\le2L+12$ for a few integer $L$ (e.g. $-14.0$ at $L=20$, $-19.6$ at $L=60$, $-34.4$ at $L=80$; integer $L$ makes $U$ a power of $2$, away from the worst $\gamma$).
- **A new axiom?** Both classes are now absent with no absent image known before; whether they are irredundant (minimal absent frames) is for `Axioms.java` to decide once the classifier has the rule. (*Added 11 December 2026:* the rule is `CentralFrames.chainSourceAbsent` (status CUTOFF), and `Axioms 6` lists both classes as irredundant axioms ([axioms-six-points.txt](../axioms-six-points.txt), [axioms.md](../axioms.md)).)
- **Things a referee should check hardest.** (a) Step 1: that $\Pi$ as defined contains $Q=P_z$ (this uses $z\in N_y$ and $N_z=\{s,y\}$) and that (B8) is the right description of "exactly"; (b) the disjointness of the arrow sets in the product formula; (c) Step 3, in particular the summation over $j$ in (1') (it uses $e\ge1$, i.e. that $\Pi\ne\emptyset$) and the events $G_2$, $G_5$; (d) the bound $e_1g(\nu/e_1)\le Lg(\gamma4^{-j})+O(\log^{2}L)$ for $j\le2$.
- **Precisions from the check.** The contributions (a), (b), (c) of step 3 and $P(\neg G)$ are not only $o(1)$ but decay faster than any exponential in $L$ (about $L^{7}/\lceil L\rceil!$, $e^{2L^{2}-0.45L^{3}}$, $e^{2L^{2}-0.69L^{3}}$, and $e^{-L^{2}/5}$), so they are below $e^{-0.14L}$. The binomial parameters in G3 and G5 are $\lceil L^{3}\rceil$ and $\lceil L^{4}\rceil$. The two six-point classes have no kernel and no absent image, so they are minimal absent frames (new axioms). The exact window sums capture the bulk (full-range sums agree within about $0.5$); the ratio to $L$ is still $-0.16$ at $L=1000$ because of a negative $O(\log L)$ term, and tends to $-0.146$.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error: it derived the structure used in step 1 from Lemma 38 for a general frame with the hypotheses, checked that every partition gives exactly one configuration in the union bound, every estimate of steps 2 to 4 and the exponents ($\max\Psi_1=-0.14618$ at $\gamma=2.4$), recomputed the exact sum independently up to $L=1000$, and checked with its own predicate that none of the 130 frames with at most six points satisfying the hypotheses is present, oscillating or absent at almost all sizes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the product formula is exact (the eight sets of arrows are disjoint), every partition gives exactly one $\tau$, and the capped existence probability is the exact factor from (B8). The exponent is negative at every position of $n$ (the supremum is over all real $\gamma$): $\max\Psi_1=-0.1462$ at $\gamma=2.4$, $\max\Psi_2=-0.2340$. The exact sum, largest over a period, has logarithm $-9.27$, $-11.02$, $-14.86$, $-21.71$, $-34.47$, $-58.99$, $-106.93$ at $L\approx12,20,40,80,160,320,640$. Distinctness of $s,c,y,z$ is forced by the hypotheses.
- *Lean: verified, with a weaker rate (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S148`, `S148_rate`, `S148_cor` (`Maths/Statements/S148.lean`, `Maths/Random/S148Sum.lean`), p = 1/2, by a union bound over the whole pool; the rate is about e^{-0.069L}, not e^{-0.14L}. The corollary's two classes are absent and χ in ML^as \ ML^r. **Not verified:** the rate above; that they are axiom frames. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the axiom-frame claim verified (26 December 2026)* (`Maths/Statements/S148Ax.lean`; theorems `S148_axiom`, `S148_images`, `S148_independent`): classes 3667631 and 8246779 are axiom frames at p = 1/2, every proper congruence certified by a map from a frame proved present (15831 by Theorem 62, 30653 by Theorem 132, and smaller frames). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
