# Theorem 158: A seed, its class, and a common leaf of the class and of a reached set with its own leaf (class 16121695)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 16121695 has the absent arrows 21, 23, 43, 45, 55; the loops at $y_1,\dots,y_4$ are present. So $y_5$ has no loop, $y_4$ has no arrow to $y_5$ and none to $y_3$, $y_2$ has no arrow to $y_1$ and none to $y_3$, and every other arrow among the non-central points is present:

$$
N_{y_5}=\{y_4,y_5\},\qquad N_{y_4}=\emptyset,\qquad N_{y_3}=\{y_2,y_4\},\qquad N_{y_2}=\emptyset,\qquad N_{y_1}=\{y_2\}.
$$

Write $S,C,T,B,V$ for the clusters of $y_5,y_4,y_3,y_2,y_1$ and $A$ for the central cluster. By [Lemma 38](038-set-equations.md) a cover is a partition iff

$$
S\text{ independent},\quad Z(S)=S\cup C,\qquad Z(C)=\emptyset,\qquad Z(T)=B\cup C,\qquad Z(B)=\emptyset,\qquad Z(V)=B,\qquad Z(A)=\emptyset .
$$

So $S$ is a seed without a loop with class $C=Z(S)\setminus S$, which everybody reaches; $T$ lies in the *region* of $C$ (the points that receive no arrow from $C$); the points outside $C$ that miss $T$ form the set $B$, which everybody reaches; and $V$ is a leaf of $B$. $T$ is a common leaf of $C$ and $B$.

**Theorem 158.** For $p=\tfrac12$, class 16121695 is present.

**The idea.** Every set that can be determined by the seed gives a configuration whose expected number does not grow: if $T$ is the whole region of $C$, or a part of it chosen by a fixed rule, the leading exponent is at most $0$ at every size $n$ (see the remarks). The growth comes from the freedom of choosing $T$ among the subsets of the region. So the proof has two stages.

1. **Cores.** A core is a triple $(S,C,R)$: an independent set $S$, its class $C$, and the whole region $R$ of $C$, with the size of $R$ prescribed ($|R|=\lceil\frac32L\rceil$). The seed determines the core, and the number of cores is handled exactly as the configurations of [Theorem 153](153-seed-with-two-reached-parts-and-leaves.md) (one part instead of two, the region instead of a leaf), with [Lemma 156](156-coinciding-arrows-seed-class-region.md) for the far pairs.
2. **Completions.** Given a core, a completion is a $y$-subset $T$ of $R$ with $B=Z(T)\setminus C$ and $V$ the whole region of $B$; $T$ determines it. [Lemma 157](157-completions-inside-a-region.md) is a second moment over the subsets $T\subseteq R$ and shows that some completion exists with probability near $1$. The requirements of a completion use no arrow that the core has looked at, except arrows from $C$, which enter only through increasing events.

Throughout $L=\log_2n$, $M=L+1$; "for large $n$" is understood; $C_0,C_1,\dots$ are absolute constants.

### Sizes

Let $y$ be the smallest integer with $\nu:=n2^{-y}\le\sqrt2\,L$, and write $\nu=xL$, so $x\in(\frac1{\sqrt2},\sqrt2]$. Put

$$
k=y-1\ (U:=n2^{-k}=2\nu),\qquad a=y+1\ (\mu_2:=n2^{-a}=\tfrac12\nu),\qquad m=\lceil L\rceil\ (\mu_1:=n2^{-m}\in(\tfrac12,1]),\qquad s=\lceil\tfrac32L\rceil,
$$

and let $c$ be the smallest integer with $\mu_4:=n2^{-c}\le L$. Since $\mu_4/\nu$ is a power of $2$ and $\mu_4\in(\frac L2,L]$, $\mu_4=\nu$ if $x\le1$ and $\mu_4=\nu/2$ if $x>1$; write $\mu_4=\eta_4L$. The sizes $k,c,y,a$ lie between $L-\log_2L-2$ and $L$, $m\le M$, $s\le2M$, and $2^{-k}\le3L/n$, $2^{-y},2^{-a},2^{-c}\le2L/n$, $2^{-m}\le1/n$.

### Stage 1: cores

A **core** is a triple $\omega=(S,C,R)$ of disjoint sets of sizes $k,c,s$; $\mathcal U$ is their union and $O$ the set of the other $n-k-c-s$ points. The **forbidden pairs** are $S\to S$ (loops included), $C\to S$, $C\to R$; $F_1=k^{2}+ck+cs$. $G_\omega$ is the event that

- (f) no forbidden arrow is present;
- (d0) every point outside $S\cup C$ sends an arrow into $S$;
- (d1) every point sends an arrow into $C$;
- (m) every point of $O$ receives an arrow from $C$.

These requirements concern disjoint sets of arrows ((f) arrows inside $\mathcal U$ ending in $S$ or beginning in $C$ and ending in $S\cup R$; (d0) arrows from $R\cup O$ into $S$; (d1) arrows into $C$; (m) arrows from $C$ to $O$), so

$$
\pi_1:=P(G_\omega)=2^{-F_1}(1-2^{-k})^{\,n-k-c}\,(1-2^{-c})^{\,n}\,(1-2^{-c})^{\,n-k-c-s}
$$

exactly. Let $W''$ be the number of cores with $G_\omega$; the number of cores is $N_1=n!/(k!\,c!\,s!\,(n-k-c-s)!)$ and $E[W'']=N_1\pi_1$.

**$S$ determines the core.** If $G_\omega$ holds, then $C=Z(S)\setminus S$ by (f) and (d0), and $R=\{w\notin S\cup C:\text{ no arrow from }C\text{ to }w\}$ by (f) and (m).

**The other requirements.** Let $e_1=(1-2^{-k})(1-2^{-c})^{2}$, the probability of the requirements of a point of $O$. A point of $\mathcal U$ has a subset of them, so $\pi_1=2^{-F_1}\prod_vp_v$ with every $p_v\ge e_1$, and $1-e_1\le7L/n$.

#### Step 1: the expected number of cores

**Claim.** $E[W'']\ge e^{0.20L}$ for large $n$.

$N_1\ge\frac12n^{k+c+s}/(k!\,c!\,s!)$, and $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{s}2^{-cs}=\mu_4^{s}$. Each factor $(1-2^{-j})^{n'}$ of $\pi_1$ is at least $\frac12e^{-n'2^{-j}}$. So $E[W'']\ge C_0\frac{U^k}{k!}\frac{U^c}{c!}\frac{\mu_4^s}{s!}e^{-U-2\mu_4}$. As in step 1 of Theorem 153: $\ln\frac{U^k}{k!}\ge k(1+\ln\frac Uk)-\ln(e\sqrt k)\ge L(1+\ln2x)-C\log L$, since $k\le L$, $1+\ln 2x>0$ and $k\ge L-\log_2L-2$; the same for $c$; and $\ln\frac{\mu_4^s}{s!}\ge s(1+\ln\frac{\mu_4}s)-\ln(e\sqrt s)\ge\frac32L\big(1+\ln\frac{2\eta_4}3\big)-C\log L$, since $s\mapsto s(1+\ln(\mu_4/s))$ is decreasing for $s>\mu_4$ and $s\le\frac32L+1$. So $\ln E[W'']\ge L\,T_1(x)-C_1\log L$ with

$$
T_1(x)=2(1+\ln2x)-2x+\tfrac32\big(1+\ln\tfrac{2\eta_4}3\big)-2\eta_4=\begin{cases}4.2781+3.5\ln x-4x,&x\le1\ (\eta_4=x),\\ 3.2384+3.5\ln x-3x,&x>1\ (\eta_4=x/2).\end{cases}
$$

Both branches are concave; at the ends of their intervals the values are $0.2367$, $0.2781$ ($x=\frac1{\sqrt2},1$) and $0.2384$, $0.2087$ ($x=1^{+},\sqrt2$). So $T_1\ge0.2087$, which proves the claim.

#### Step 2: the second moment of $W''$

This is step 2 of [Theorem 153](153-seed-with-two-reached-parts-and-leaves.md), with three sets instead of five; the changes are these.

- *Cells.* The nine cells $x_{PQ}=|P\cap Q'|$ for the sets $S,C,R$ numbered $0,1,2$; $h$ is their sum, $i=x_{00}$, $\Lambda$ the number of arrows forbidden for both cores. Far: $i\le\frac34M$; close: $i>\frac34M$.
- *The lemma.* [Lemma 156](156-coinciding-arrows-seed-class-region.md): if $i\le\frac34M$, then $\Lambda\le\frac1{14}Mh$ or $\Lambda\le Mh-\frac1{16}M^{2}$. It needs $|S|,|C|\le M$ but no bound on $|R|$.
- *Far pairs, one pair.* The requirements of a point $v\notin\mathcal U\cup\mathcal U'$ are: an arrow into $S$ and into $C$, and an arrow from $C$ to $v$ (event $E_v$), and the same for $\omega'$; $P(E_v)=P(E'_v)=e_1$. There are three failures; two of them for the two cores, in the same direction, have probability $2^{-|P\cup P'|}$, in opposite directions at most $(3L/n)^2$. The region $R$ carries no requirement of outside points. A *large overlap* is $|P\cap P'|>|P'|-2\log_2L$ for $P\in\{S,C\}$, $P'\in\{S',C'\}$. As there, $P(G_\omega\wedge G_{\omega'})\le(1+o(1))\pi_1^{2}2^{\Lambda}\Delta$ with $\Delta\le e^{C_2/L}$ without a large overlap and $\Delta\le e^{C_2L}$ always ($|\mathcal U\cup\mathcal U'|\le8M$).
- *Far pairs, counting.* The old points of $\omega'$ (those in $\mathcal U$) in at most $(4M)^{h}$ ways; the new points of $S'$, $C'$, $R'$ as sets. With $k,c\le M$, $s\le2M$ the number of $\omega'$ with given cells is at most $(1+o(1))N_1(8M^{2}/n)^{h}$, and at most $N_1$ for $h=0$.
- *Far pairs, summing.* $h=0$: $(1+o(1))E[W'']^2$. $\Lambda\le\frac1{14}Mh$, $h\ge1$: at most $2E[W'']^{2}(16M^{2}n^{-13/14})^{h}\Delta$ per pattern of cells (as $2^{M}=2n$); a large overlap has more than $L/3$ points, all in $h$, so $\Delta\le e^{C_2L}$ is absorbed. $\Lambda\le Mh-\frac1{16}M^{2}$: at most $2E[W'']^{2}(16M^{2})^{4M}2^{-M^{2}/16}e^{C_2L}\le E[W'']^{2}n^{-L/17}$, since $h\le|\mathcal U|\le4M$. With at most $(4M+1)^{9}$ patterns, the far pairs with $h\ge1$ contribute $o(E[W'']^{2})$.
- *Close pairs.* Word for word as in Theorem 153 (and [Theorem 125](125-frame-15831-second-moment.md)): a new point of $S'$ is of *kind a* if it lies outside $S\cup C$ (in $R$ or $O$) and of *kind u* if it lies in $C$. The cost arrows (from $O_S=S\cap S'$ to every new point, and from every new point of kind a to $O_S$) are not forbidden for $\omega$: a forbidden arrow that begins in $S$ ends in $S$; one that ends in $S$ begins in $S\cup C$; and the forbidden arrows $C\to R$ begin in $C$, while a cost arrow begins in $S$ or at a point of kind a. $G^{-}_\omega$ is $G_\omega$ without the requirements (d0), (d1), (m) of the points of $U_0=\mathcal U\cup S'$; the requirements of the other points concern arrows from them into $S\cup C$ and from $C$ to them, none of which begins and ends in $U_0$. The new points of kind u are chosen in at most $M^{B}$ ways. All close pairs contribute at most $n^{-1/3}E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}+(1+o(1))E[W'']$.

### Stage 2 and step 3: a core gives a partition, with probability near 1

Fix a core $\omega=(S,C,R)$ and condition on $G_\omega$. The event $G_\omega$ involves only arrows that end in $S$ or in $C$ and arrows that begin in $C$; on the arrows from $C$ to $O$ it is the increasing event (m).

*Completions.* With $O$ as above, let completions $\tau=(T,B,V)$ and the events $H^-_\tau$ be as in [Lemma 157](157-completions-inside-a-region.md) (with this $S,C,R$), and let $K_\tau$ be the event that every point of $C$ sends an arrow into $B$ and an arrow into $V$. Put $H_\tau=H^-_\tau\wedge K_\tau$ and $Y_K=\#\{\tau:H_\tau\}$.

- The arrows of $H^-_\tau$ (from points outside $C$ into $T\cup B\cup V$, with $T\subseteq R$ and $B,V\subseteq O$, and from $B$ into $O$) are disjoint from those of $G_\omega$ (into $S$, into $C$, out of $C$) and of $K_\tau$ (from $C$ to $B\cup V$). So $H^-_\tau$ is independent of $(G_\omega,K_\tau)$, and $H^-_\tau$ and $H^-_{\tau'}$ are jointly independent of $G_\omega$.
- $K_\tau$ is an increasing event in the arrows from $C$ to $O$; conditionally on all other arrows, $G_\omega$ is increasing in them too. By Harris's inequality $P(K_\tau\mid G_\omega)\ge P(K_\tau)\ge1-c(2^{-a}+2^{-m})\ge1-3L^{2}/n$.

Hence $E[Y_K\mid G_\omega]\ge(1-3L^{2}/n)E[Y]$ and $E[Y_K^{2}\mid G_\omega]\le E[Y^{2}\mid G_\omega]=E[Y^{2}]$, with $Y$ the number of Lemma 157, and by the lemma

$$
P(Y_K>0\mid G_\omega)\ge\frac{E[Y_K\mid G_\omega]^{2}}{E[Y_K^{2}\mid G_\omega]}\ge(1-o(1))\frac{E[Y]^{2}}{E[Y^{2}]}\ge1-\varepsilon_n,
$$

with $\varepsilon_n\to0$ not depending on $\omega$.

*The central cluster.* Let $E_A$ be the event that every point sends arrows to more than $n/4$ points of $O$. For a point outside $C$ these arrows are not involved in $G_\omega$, and by Chernoff's bound it fails with probability at most $e^{-n/40}$. For a point of $C$ the event "fewer than $n/4$ arrows into $O$" is decreasing in the arrows from $C$ to $O$, so by Harris's inequality its conditional probability is at most the unconditional one. So $P(\neg E_A\mid G_\omega)\le ne^{-n/40}$.

*The partition.* Suppose $G_\omega$, $E_A$ and $H_\tau$ hold for some completion $\tau=(T,B,V)$. Let $A$ be the set of the points outside $S\cup C\cup T\cup B\cup V$; it contains $(R\setminus T)\cup(O\setminus(B\cup V))$. The six sets are disjoint, non-empty and cover all points, and the equations of Lemma 38 hold:

- $S$ is independent and $Z(S)=S\cup C$: (f) and (d0);
- $Z(C)=\emptyset$: (d1);
- $Z(T)=B\cup C$: no point of $C$ sends an arrow into $T\subseteq R$ by (f), no point of $B$ by (h1), and every other point sends one by (h1);
- $Z(B)=\emptyset$: the points outside $C$ by (h2), the points of $C$ by $K_\tau$;
- $Z(V)=B$: no point of $B$ sends an arrow into $V$ by (h3), the points outside $B\cup C$ send one by (h4), the points of $C$ by $K_\tau$;
- $Z(A)=\emptyset$: by $E_A$, since $A$ contains all points of $O$ except at most $a+m\le2M<n/4$.

(The requirements (m) and the positive part of (h3) are not needed for the partition; they make $S$ determine $R$, and $B$ determine $V$.)

*Conclusion.* Let $W$ be the number of cores $\omega$ for which $G_\omega$ and $E_A$ hold and $Y_K>0$. Then $E[W]\ge(1-\varepsilon_n-ne^{-n/40})E[W'']$, and $W\le W''$. Since $E[W'']\to\infty$ by step 1, step 2 gives $E[W^{2}]\le E[W''^{2}]\le(1+o(1))E[W'']^{2}\le(1+o(1))E[W]^{2}$, and $P(W=0)\le E[W^{2}]/E[W]^{2}-1\to0$. If $W\ge1$ the random frame has a partition onto the frame. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** The sizes, the cores, step 1, stage 2 ([Lemma 157](157-completions-inside-a-region.md)), the lemma on coinciding arrows ([Lemma 156](156-coinciding-arrows-seed-class-region.md)) and step 3 in full; step 2 of stage 1 as a list of changes to Theorem 153, which has the same structure (a seed that determines the configuration, a region of prescribed size, requirements of the kinds (d) and (m)).
- **Why one stage does not work.** If $T$ is the whole region of $C$ (so that the seed determines everything), the leading exponent per $L$ of the expected number of configurations is
  $$\big(2(1+\ln\gamma)-\gamma\big)+\big(1+\ln\eta_4-2\eta_4\big)+\big(1+\ln x-x\big)+\big(1+\ln\eta_2-2\eta_2\big)\ \le\ 2\ln2-\ln2+0-\ln2=0,$$
  with equality only at $\gamma=2$, $\eta_4=\eta_2=\frac12$, $x=1$ (seed, region of $C$ of exactly $L$ points, the Poisson count of $Z(T)$, and the reached set $B$ with its leaf). With $T$ chosen inside a larger region by a fixed rule the exponent is lower still (at most $-0.003$ in an exploratory computation that is not kept). The binomial $\binom sy\approx e^{H(3/2)L}=e^{0.955L}$ for the choice of $T$ is what makes the count grow; it is paid for by the second moment over the subsets $T$ inside one core, which is cheap because those subsets are only $e^{O(L)}$ in number and each determines its completion.
- **The choice $s=\lceil\frac32L\rceil$.** The two exponents $T_1$ (cores) and $T_2$ (completions per core) trade off through $s=\sigma L$: $T_1$ contains $\sigma(1+\ln(\eta_4/\sigma))$ and $T_2$ contains $H(\sigma)$. With the best $\sigma$ at each position the smaller of the two is at least $0.174$ (`scripts/thm158_leading.py`, `scripts/thm158_leading2.py`); the fixed $\sigma=\frac32$ gives $\min(T_1,T_2)\ge0.126$, which is enough.
- **The exact expected numbers.** `scripts/thm158_expected.py` evaluates $\ln E[W'']$ and $\ln E[Y]$ exactly from the formulas for $\pi_1$, $\pi_2$ and the numbers of configurations (no approximation except floating point), over $L_0\le L<L_0+10$ on a grid of $0.002$ in $L$:

| $L_0$ | 40 | 80 | 160 | 320 | 640 | 1000 |
|---|---|---|---|---|---|---|
| $\ln E[W'']$ (min, max) | −13.5, −0.2 | −7.9, 10.3 | 5.9, 33.1 | 36.5, 80.7 | 100.5, 178.0 | 173.7, 288.7 |
| $\ln E[Y]$ (min, max) | −2.4, 7.3 | 2.5, 17.9 | 12.3, 38.8 | 32.1, 80.6 | 72.0, 164.2 | 117.3, 257.7 |

  Both exceed $0$ at all $L$ from $127.5$ on (the last $L$ in $[20,1000)$ with one of them $\le0$ is $127.494$). The smallest values per $L$ at $L_0=1000$ are $0.174$ and $0.117$, approaching the bounds $0.2087$ and $0.1263$ of step 1 and Lemma 157 (a). The bounds for the pairs take effect later. Nothing was simulated.
- **The predicate.** The classifier rule `CentralFrames.seedClassSharedLeaf` accepts a frame with six points if its non-central points can be labelled $s,c,t,b,v$ with exactly the absent arrows $s\to s$, $c\to s$, $c\to t$, $b\to t$, $b\to v$. Among all classes with four, five and six points it accepts exactly the class 16121695 (status OPEN before this theorem); see `predicates-run.txt`.
- **Relation to other frames.** The pattern "a free set chosen inside a fixed pool of about $\frac32L$ points, with a second moment over the subsets inside one core" may help with other classes in which a cluster lies in the region of a class and is not determined by the seed.
- **What a referee should look at hardest.** (i) The conditioning in step 3: that the arrows of $H^-_\tau$ are disjoint from those of $G_\omega$ and $K_\tau$, and the two uses of Harris's inequality (for $K_\tau$ and for the points of $C$ in $E_A$). (ii) The far pairs of Lemma 157: the formula $\Lambda=b(j+w)$, the bound (1) on $\sum_v\delta_v$, and the split at $b=L/2$. (iii) The close pairs of Lemma 157, which use only that $T'$ determines the completion and that $E[Y]$ grows exponentially while fewer than $e^{O(\log^2L)}$ sets $T'$ are close. (iv) Lemma 156 with an unbounded third set.

- **Precisions from the check.** $T$ lies in the region of $C$ and is a leaf of $B\cup C$ ($Z(T)=B\cup C$); "a common leaf of $C$ and $B$" in the introduction means this. The conclusion $(1+o(1))E[W'']^2\le(1+o(1))E[W]^2$ absorbs the factor $(1-\varepsilon_n-ne^{-n/40})^{-2}$, which is $1+o(1)$. In stage 1, $\pi_1$ is exact, and the one-pair inequality reads $P(G\wedge G')\le e_1^{-2|\mathcal U\cup\mathcal U'|}\,2^{-(2F_1-\Lambda)}\prod_vP(E_v\wedge E'_v)$; the factor $(4M)^h$ for the old points may be $(2M)^h$. The value "at most $-0.003$" for $T$ fixed by a rule, cited in a remark, comes from an exploratory computation that is not kept.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error or gap: it checked the class and every Lemma 38 equation, stage 1 item by item against Theorem 153, the independence of the stage-2 events from the core event and the directions of monotonicity for Harris's inequality (there is no conditioning on a random core: $W$ is a sum over fixed configurations and the ratio $E[Y^2]/E[Y]^2$ depends only on the sizes), and recomputed the numbers (threshold $L\approx127.49$). No absence rule of the classifier holds for 16121695.
