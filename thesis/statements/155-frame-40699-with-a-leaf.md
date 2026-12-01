# Theorem 155: Frame 40699 with a leaf below its last cluster (class 20904703) is present

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 20904703 has the absent arrows 24, 31, 42, 53, 54 and all loops. Write $r=y_2$, $q'=y_4$, $t=y_5$, $w=y_3$, $u=y_1$. Then $r$ and $q'$ have no arrows between them, $t$ has no arrow to $q'$ and none to $w$, $w$ has no arrow to $u$, and every other arrow among the non-central points is present. So

$$
N_r=\{q'\},\qquad N_{q'}=\{r,t\},\qquad N_t=\emptyset,\qquad N_w=\{t\},\qquad N_u=\{w\},
$$

and by [Lemma 38](038-set-equations.md), with $R,Q,T,V,X$ the clusters of $r,q',t,w,u$ and $A$ the central cluster, a partition is a cover with

$$
Z(R)=Q,\qquad Z(Q)=R\cup T,\qquad Z(T)=\emptyset,\qquad Z(V)=T,\qquad Z(X)=V,\qquad Z(A)=\emptyset .
$$

Without $u$ this is frame 40699 of [Theorem 79](079-mutual-pair-frames-present.md) (type B, with $w$ the fourth point); the class adds a leaf $X$ below $V$.

**Theorem 155.** For $p=\tfrac12$, class 20904703 is present.

**The idea.** As in Theorem 79, $R$ determines $Q=Z(R)$ and $T=Z(Q)\setminus R$. But $V$ is not determined: $Z(V)=T$ says only that $V$ lies in the region $NR(T)$ of the points that receive no arrow from $T$ and that every point outside $T$ sends an arrow into $V$. In Theorem 79 $V$ is the whole region; here that is impossible, because $V$ must have a leaf: about $L$ points that receive no arrow from $V$, which needs $|V|\approx L-\log_2L$, and then the requirement that nobody misses $V$ costs a large deviation (Lemma 154). A fixed choice of $V$ inside the region (the region itself, or its first $v$ points) has a falling count (remark below); what makes the count grow is the number of subsets of a region of about $1.4L$ points. So the proof has two stages:

1. **Cores.** $\kappa=(R,Q,T,D)$ with $D$ the whole region (minus $R\cup Q\cup T$), of a prescribed size $m=\lceil1.42L\rceil$. This is the configuration of Theorem 79, type B, with $V$ renamed $D$, enlarged to $m$ points, and without the requirement that everybody reaches it. $R$ determines the core, and the second moment of Theorem 79 goes through: with probability $\to1$ there are at least half as many good cores as expected, and the expected number is at least $e^{0.1L}$.
2. **A subset of the region.** Given a good core, the arrows into $D$ and into the outside points have not been looked at (except those from $T$). [Lemma 154](154-subset-of-a-region-with-a-leaf.md) shows that then, with probability $1-\varepsilon_n$, some $v$-subset $V\subseteq D$ is reached by everybody outside $T$ and has a whole leaf $X$ of prescribed size.

The two stages are joined by Markov's inequality: the expected number of good cores for which stage 2 fails is at most $\varepsilon_n$ times the expected number of good cores, so it is unlikely that *all* of at least half the expected number fail. Neither stage has to deal with the pairs (core, $V$) that share a core, which is where a one-stage second moment would be hard (remark below).

Throughout $L=\log_2n$, $M=L+1$, "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants. As in Theorem 79 the letter $q$ denotes the size of $Q$ (and $p=\frac12$).

### Sizes

Let $r$ be the smallest integer with $\rho:=n2^{-r}\le\sqrt2L$ and $q=r-1$, $\varsigma:=n2^{-q}=2\rho$, as in Theorem 79. Let $m:=\lceil1.42L\rceil$, and let $t$ be the smallest integer with $\tau:=n2^{-t}\le m/\sqrt2$. Let $x:=\lceil L+2\log_2L\rceil$ and let $v$ be the smallest integer with $\nu:=n2^{-v}\le x/\sqrt2$. So

$$
\frac L{\sqrt2}<\rho\le\sqrt2L,\qquad\sqrt2L<\varsigma\le2\sqrt2L,\qquad\frac m{2\sqrt2}<\tau\le\frac m{\sqrt2},\qquad\frac x{2\sqrt2}<\nu\le\frac x{\sqrt2}.
$$

Since $\tau\in(0.50L,1.01L]$ for large $n$, $r$, $q$, $t$ lie between $L-\log_2L-2$ and $M$, $|r-t|\le1$, and each of $2^{-r},2^{-q},2^{-t}$ is at most $3L/n$. $D$ will have $m\le1.5M$ points.

### Stage 1: the cores

A **core** is a tuple $\kappa=(R,Q,T,D)$ of disjoint sets of sizes $r,q,t,m$; $\mathcal U$ is their union, $s=r+q+t+m$, and $O$ the set of the other $n-s$ points. Let $G_\kappa$ be the event that

- (f) there is no arrow from $R$ to $Q$, from $Q$ to $R$, from $T$ to $Q$, or from $T$ to $D$;
- (d1) every point outside $Q$ sends an arrow into $R$;
- (d2) every point outside $R\cup T$ sends an arrow into $Q$;
- (d3) every point sends an arrow into $T$;
- (d5) every point of $O$ receives an arrow from $T$.

This is the event $G_\omega$ of Theorem 79, type B, with $V$ renamed $D$, $|D|=m$ instead of $v$, and **without (d4)**. Sorting the arrows by the set in which they end, the requirements concern disjoint sets of arrows (arrows into $R$: (f) and (d1); into $Q$: (f) and (d2); into $T$: (d3); into $D$: (f), from $T$ only; into $O$: (d5), from $T$ only), and

$$
\pi_1:=P(G_\kappa)=2^{-F}(1-2^{-r})^{n-q}(1-2^{-q})^{n-r-t}(1-2^{-t})^{n}(1-2^{-t})^{n-s},\qquad F=2rq+tq+tm .
$$

Let $W_1$ be the number of good cores; $E[W_1]=N_1\pi_1$ with $N_1=\dfrac{n!}{r!\,q!\,t!\,m!\,(n-s)!}$.

*$R$ determines the core:* $Q=Z(R)$ by (f), (d1); $T=Z(Q)\setminus R$ by (f), (d2); $D$ is the set of the points outside $R\cup Q\cup T$ that receive no arrow from $T$, by (f) and (d5). (As in Theorem 79, type B.)

**Claim 1.** $E[W_1]\ge e^{0.1L}$ for large $n$.

*Proof.* As in step 1 of Theorem 79 (type B), with $n^{m}2^{-tm}=\tau^{m}$ and $(1-2^{-t})^{2n-s}\ge\frac14e^{-2\tau}$:

$$
E[W_1]\ge C_0\cdot\frac{\rho^{q}e^{-\rho}}{q!}\cdot\frac{\varsigma^{r+t}e^{-\varsigma}}{(r+t)!}\binom{r+t}r\cdot\frac{\tau^{m}e^{-2\tau}}{m!}.
$$

The first three factors are bounded as there: by $L^{-C_1}e^{-0.068L}$, $L^{-C_1}e^{-0.136L}$ and $L^{-C_1}4^{L}$ ($r$ and $t$ differ by at most $1$, and $r+t$ differs from $2L$ by at most $2\log_2L+4$). For the last, with $\theta:=\tau/m\in(\frac1{2\sqrt2},\frac1{\sqrt2}]$ and $m!\le e\sqrt m\,(m/e)^{m}$,

$$
\frac{\tau^{m}e^{-2\tau}}{m!}\ge\frac1{e\sqrt m}\exp\big(m\,\Phi(\theta)\big)\ge L^{-C_1}e^{-0.76078\,(1.42L+1)},\qquad\Phi(\theta)=1+\ln\theta-2\theta\ge-0.76078,
$$

as in Lemma 154. The exponents add up to at least $2\ln2-0.068-0.136-1.0804=0.1019$. **Q.E.D.**

**Claim 2.** $E[W_1^{2}]\le(1+o(1))E[W_1]^{2}+(1+o(1))E[W_1]$; hence $P\big(W_1\le\frac12E[W_1]\big)\to0$.

*Proof.* Step 2 of Theorem 79 (type B), with the changes below; the changes are those of [Theorem 115](115-mutual-pair-doubled.md) (a fourth set larger than $M$) together with the removal of (d4).

- *Pairs with the same first set.* $R'=R$ forces $\kappa'=\kappa$, since $R$ determines the core. So only $R'\ne R$ remains, and near, swapped and far pairs are defined by $x_{RR'}$ and $x_{QR'}$ as there.
- *Lemma 80 with a larger fourth set.* [Lemma 80](080-coinciding-arrows-mutual-pair.md), type B, holds when $R,Q,T,R',Q',T'$ have at most $M$ points and $D,D'$ (in the place of $V,V'$) have any size. Its proof writes $Ma-\Lambda$ as a sum over the 16 cells, each cell times a bracket; in type B the brackets are $M-\xi$, $M-\alpha$, $M-b_1$, $M-a_1$, $M-d$, $M-f$, $M-c-\eta$, $M-e-\eta$, $M-\eta$ and $M$, none of which subtracts a cell of $D$ or $D'$. So every bracket is non-negative, and cases 1 and 2 use only bounds on the nine cells $\alpha,\xi,a_1,b_1,c,d,e,f,\eta$. (The same observation as in Theorem 115 for type A. Arrow-by-arrow test: `scripts/thm155_lemma80_check.py`, about 59,000 far pairs with $|D|,|D'|$ up to $\frac32M$, no failure.)
- *The far pairs, one pair.* A point $y\notin\mathcal U\cup\mathcal U'$ has four requirements for $\kappa$ (arrows into $R$, $Q$, $T$; an arrow from $T$) instead of five; for each of these sets $n2^{-|X|}\le3L$. A large overlap is defined with $X\in\{R,Q,T\}$ and $X'\in\{R',Q',T'\}$ and still has more than $L/3$ points. The forbidden arrows from $T$ to $D$ are forbidden arrows like any other and enter only through $\Lambda$. So (1) of Theorem 79 holds.
- *Counting and summing.* A set of $\kappa$ or $\kappa'$ has at most $2M$ points, so the number of $\kappa'$ with cells of sum $a$ is at most $(1+o(1))N_1(4M^{2}/n)^{a}$, and $a\le|\mathcal U'|\le5M$. The sums are then exactly those of Theorem 115: $(8M^{2}n^{-1/4})^{a}\Delta$ in the first alternative, $(8M^{2})^{5M}2^{-M^{2}/8}e^{C_4L}\le n^{-L/9}$ in the second, at most $(5M+1)^{16}$ patterns. The far pairs with $a\ge1$ contribute $o(E[W_1]^{2})$ and those with $a=0$ at most $(1+o(1))E[W_1]^{2}$.
- *The device.* Unchanged, with $|U|\le5M$ and at most four requirements ((d1), (d2), (d3), (d5)) per point; each dropped requirement had probability at least $1-3L/n$.
- *The near pairs.* The forbidden arrows of $\kappa$ named there are the same: an arrow from $z\in R'\setminus R$ to $Q\cap Q'$ is forbidden only if $z\in T$; arrows between $Q'\setminus Q$ and $R$ only for points of $Q$; the forbidden arrows from $T$ to $D$ meet neither $Q$ nor $R$. In the sum over $J'$ the points outside $O$ number at most $|\mathcal U|\le5M$, and $5M\cdot4^{m'}\le n$ for $m'<L/4$ (here $m'$ is the $m$ of Theorem 79). So the near pairs contribute at most $27L^{3}n^{-1}E[W_1]$.
- *The swapped pairs.* Arrows between $Q$ and $D$ are not forbidden, so (W1), (W2) and the factors $\gamma''_y$ are as there with $y\in Q\cup D$, at most $3M$ points; the bound $\frac1{j!}(3L^{2}2^{m'}/n)^{j}$ for the sum over $J'$ holds as in Theorem 115. So the swapped pairs contribute at most $17L^{3}n^{-1}E[W_1]$.

With Claim 1 and Chebyshev's inequality, $P(W_1\le\frac12E[W_1])\le4\big(E[W_1^{2}]/E[W_1]^{2}-1\big)\to0$. **Q.E.D.**

### Stage 2: a subset of the region

Fix a core $\kappa$ and condition on $G_\kappa$. The event $G_\kappa$ is determined by the arrows that end in $R\cup Q\cup T$, the arrows from $T$ to $D$ (all absent), and the arrows from $T$ to $O$, of which it says only (d5): every $o\in O$ receives at least one. Hence, given $G_\kappa$,

- (i) the arrows that end in $D\cup O$ and begin outside $T$ are still independent with probability $\frac12$ each;
- (ii) the arrows from $T$ to $O$ are independent of them; for different $o$ the families "arrows from $T$ to $o$" are independent, each uniform on the non-empty patterns, so that $P(\text{no arrow }t\to o)=\frac{2^{t-1}-1}{2^{t}-1}\le\frac12$.

Moreover $|D|=m\in[1.42L,2L]$, $|T|=t\le2L$, $|O|=n-s\ge n-6L$, and $x$, $v$ are those of Lemma 154. Let $N_\kappa$ be the number of $v$-sets $V\subseteq D$ for which (A), (B), (C) of [Lemma 154](154-subset-of-a-region-with-a-leaf.md) hold with these $D,T,O$ (so $X_V$ is the set of points of $O$ that receive no arrow from $V$). By the lemma,

$$
P(N_\kappa=0\mid G_\kappa)\le\varepsilon_n\qquad\text{for every core }\kappa,\quad\varepsilon_n\to0. \tag{2}
$$

### Step 3: a partition

Let $\mathcal E$ be the event that every point has more than $n/4$ successors; $P(\mathcal E)\to1$.

**A good core with $N_\kappa\ge1$ gives a partition on $\mathcal E$.** Let $G_\kappa$ hold and let $V\subseteq D$ satisfy (A), (B), (C), with $X=X_V$. Put $R,Q,T,V,X$ as the clusters of $r,q',t,w,u$ and $A$ = all other points (that is, $(D\setminus V)\cup(O\setminus X)$). These sets are disjoint and non-empty ($V\subseteq D$, $X\subseteq O$). The equations of Lemma 38:

- $Z(A)=\emptyset$: on $\mathcal E$, since the other five sets have at most $6L<n/4$ points;
- $Z(R)=Q$: no arrow from $Q$ to $R$ by (f), and every point outside $Q$ sends one into $R$ by (d1);
- $Z(Q)=R\cup T$: no arrow from $R\cup T$ to $Q$ by (f), and (d2);
- $Z(T)=\emptyset$: (d3);
- $Z(V)=T$: $V\subseteq D$ and there is no arrow from $T$ to $D$ by (f); every point outside $T$ sends an arrow into $V$ by (A);
- $Z(X)=V$: no point of $V$ sends an arrow into $X=X_V$ by definition; every point outside $V$ sends one into $X$ by (C).

So the cover is a partition.

**The probability.** Let $F$ be the number of good cores $\kappa$ with $N_\kappa=0$. By (2),

$$
E[F]=\sum_\kappa P(G_\kappa)\,P(N_\kappa=0\mid G_\kappa)\le\varepsilon_n\,E[W_1].
$$

If there is no partition and $\mathcal E$ holds, then every good core has $N_\kappa=0$, so $F=W_1$; hence either $W_1\le\frac12E[W_1]$ or $F>\frac12E[W_1]$. By Claim 2 and Markov's inequality,

$$
P(\text{no partition})\le P(\neg\mathcal E)+P\big(W_1\le\tfrac12E[W_1]\big)+\frac{E[F]}{\frac12E[W_1]}\le o(1)+2\varepsilon_n\to0 .
$$

**Q.E.D.**

## Remarks and checks

- **How fully this is written out.** Stage 2 (Lemma 154), the conditioning that leads to (2), and step 3 in full; stage 1 as a list of changes to Theorems 79 and 115, which are written out in full there (Theorem 79) or as changes (Theorem 115).
- **Why a fixed choice of $V$ fails.** Count the cores with a region of $sL$ points: the exponent of their expected number is at most $2\ln2+s\max_\theta\Phi(\theta)=2\ln2-s\ln2$. A fixed $v$-subset of the region (for example its first $v$ points, as in Theorems 130 and 153) satisfies (A) and (B) with probability about $e^{x\Phi(\nu/x)}\le e^{-L\ln2}$. So the count of the cores for which one fixed subset works has exponent at most $(1-s)\ln2\le0$, since $s\ge1$ (the region must contain $V$); $s=1$ is the choice $V=$ the whole region, the falling count "Vfull" of `class20904703_capped.py`. The factor $\binom{sL}{v}\approx e^{h(s)L}$, the number of subsets, is what makes the count grow.
- **Why two stages, and not one second moment.** The pairs (core, $V$) have expected number $\sum_s e^{(\mathrm{core}(s)+h(s)-c_V)L}$ with $\mathrm{core}(s)\approx\mathrm{RQ}+s\Phi$ and $c_V\approx0.69$ to $0.76$; its maximum lies near $s=2$ (where $\frac d{ds}(h(s)-s\ln2)=0$), but the expected number of cores with a region of $2L$ points is at most $e^{(2-s)L\ln2+o(L)}=e^{o(L)}$, and falls exponentially except at the best positions of $n$ (by the bound $2\ln2+s\max\Phi$ of the previous remark). A second moment over the pairs would then be dominated by many subsets $V$ of a few large regions, and would need a cap on the region and a treatment of the pairs with the same core and overlapping subsets, besides the near and swapped pairs with a different $V'$. The two stages avoid all this: stage 1 counts objects that $R$ determines, stage 2 is a second moment over subsets of one fixed region, and Markov's inequality joins them without any rate.
- **Why $m=\lceil1.42L\rceil$.** Stage 1 needs $2\ln2-0.204-0.76078\,m/L>0$, i.e. $m<1.55L$; stage 2 needs $h(m/L)>0.76078$, i.e. $m>1.34L$ (at the worst positions of $n$). $1.42$ makes both exponents about $0.10$. At a given $n$ a better $m$ can be chosen; this is not used.
- **The exact expected numbers.** `scripts/thm155_two_stage.py first` evaluates $\ln E[W_1]=\ln(N_1\pi_1)$ exactly and the lower bound (1) of Lemma 154 for $\ln E[N_\kappa]$, with the sizes above, at 16 positions per period $L_0\le L<L_0+1$; smallest and largest values (`two-stage-first.txt`):

| $L_0$ | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 |
|---|---|---|---|---|---|---|---|
| $\ln E[W_1]$ | −14.8, 4.1 | −5.7, 23.6 | 15.9, 65.1 | 63.6, 150.5 | 161.8, 323.9 | 362.0, 673.2 | 765.4, 1373.9 |
| $\ln E[N_\kappa]$ | −3.7, 1.1 | 2.9, 11.2 | 16.0, 31.2 | 45.4, 74.2 | 97.0, 159.7 | 200.5, 331.8 | 409.0, 676.8 |

  On a grid of $0.01$ in $40\le L<400$, the last $L$ with $E[W_1]\le1$ is $159.82$ and the last with $E[N_\kappa]\le1$ is $112.48$. The smallest values per $L$ at $L_0=4096$ are $0.187$ and $0.100$; the bounds of Claim 1 and Lemma 154 are $0.1019$ and $0.1015$ (for $W_1$ the worst positions of the four factors do not coincide). The bounds for the pairs in Claim 2 take effect later, as in Theorem 79 (for frame 40699 itself, $E[W]>1$ from about $L=75$). Nothing was simulated.
- **Comparison with the capped first moment.** `class20904703_capped.py` (in `thesis/scripts/`) gives an upper bound for the probability of a partition with five small clusters that grows from about $L=32$; it allows every subset of $NR(T)$ as $V$ and every region size. The two stages here use one region size and one leaf size, so they need larger $n$; the rates (about $0.29L$ to $0.46L$ for the capped sum, $0.10L$ to $0.19L$ here) are consistent with that.
- **Points that receive no arrow from $V$ but are not in $X$.** Points of $D\setminus V$ (and of $R\cup Q\cup T$) may receive no arrow from $V$; they stay in their clusters or in $A$, which is allowed, since Lemma 38 only asks $X\subseteq NR(V)$, not equality. Only inside $O$ is $X$ the whole set of such points, which is what makes $X$ determined by $V$ in Lemma 154.
- **The predicate.** The classifier rule `CentralFrames.pairRegionLeaf` accepts a frame if its non-central points can be labelled $r,q',t,w,u$ with all loops and exactly the absent arrows $r\to q'$, $q'\to r$, $t\to q'$, $t\to w$, $w\to u$. Among all classes with four, five and six points it accepts exactly class 20904703 (status OPEN); see `predicate-run.txt`.
- **Relation to class 16121695.** The other open class has the same obstacle (a cluster that is a free subset of a region, with a leaf). Lemma 154 and the Markov step of step 3 are written so that they can be reused, provided the first stage there counts objects that one set determines and leaves the arrows into the region and into the outside points unexamined (except from a small set, with the per-point structure (ii)).
- **What a referee should look at hardest.** (i) The conditioning in stage 2: that $G_\kappa$ involves no arrow ending in $D\cup O$ except those from $T$, and only through (d5) for those into $O$. (ii) The transfer of Theorem 79's second moment with $|D|=m\approx1.42L>M$ (the far-pair counting with sets of up to $2M$ points, and the near and swapped pairs with $|\mathcal U|\le5M$), as in Theorem 115. (iii) The bound on the leaf part in step 2 of Lemma 154 (the multinomial ratio).

- **Precisions from the check.** In the near pairs there is one new interaction: an arrow from $z\in M'\cap T$ to $y\in J'\cap O$ is constrained by (d5); it is harmless, since $y\in\mathcal U$ and (d5) for $y$ is dropped in $G^{-\mathcal U}$. In "Why a fixed choice of $V$ fails", the region needs only about $L-\log_2L$ points, so $s$ may be slightly below $1$; the exponent is negative because of the $-0.204$ from the part $R,Q$. The minima of $\ln E[N_\kappa]$ in the table, taken at 16 positions per period, miss the dips at the jumps of $\lceil1.42L\rceil$ and $\lceil L+2\log_2L\rceil$; with 64 positions they are $-4.05,1.66,14.8,38.7,92.6,191.4,409.0$ at $L_0=64,128,\dots,4096$ (the maxima and the thresholds $159.82$, $112.48$ are confirmed).
- Checked by a second AI session, not reviewed by a person. It found no error or gap: it checked the class and every Lemma 38 equation (with the central cluster $(D\setminus V)\cup(O\setminus X)$), that $R$ determines the core without (d4), the exponent $0.1020$ of stage 1, Lemma 80 of type B for $D$ of any size (the brackets subtract no cell of $D$; about 39,000 far pairs tested), each change to the far, near and swapped pairs of Theorems 79 and 115 (the list is complete), the conditioning in stage 2, the Markov step, and the numbers. No absence rule of the classifier holds for 20904703.
