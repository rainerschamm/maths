# The last twenty five-point frames: eleven settled, nine not

*Written in November 2026 as a follow-up to `absent-frames.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

`absent-frames.md` left 20 five-point frames open and warned that the earlier sorting of them could not be trusted. This note goes through all 20 again, with every way of realising a cluster in mind. Eleven are settled. Nine are not, and for those the note says exactly what is known.

| Result | Frames | Statement | Status |
|---|---|---|---|
| **Theorem M** | 7607, 15671, 38845, 40375 | absent, probability $O(n^{-0.8})$ | **proved**, every $p$ |
| **Theorem N** | 13655, 13783, 14715, 15675, 15739, 30141 | absent, probability at most $3/\log_2n$ | **proved**, $p=\tfrac12$; exact count computed |
| **Theorem H**, fifth frame | 15831 | present | **proved**, $p=\tfrac12$; exact count computed; simulation |
| **Theorem O** | 13111, 14139, 15159, 30077 | the probability of a partition tends to $0$ along a set of sizes of density $1$; at the remaining sizes the expected number of configurations *grows* like $\sqrt{\log n}$ | **proved** as stated; whether these frames have a limiting probability is **open** |
| | 15799, 29951 | expected absent, with probability decaying like a power of $1/\log n$ | first moment **computed**, not proved |
| | 40699, 46973 | expected present | **heuristic** |
| | 30191 | exponent within $0.02$ of zero | **heuristic**; nothing can be said |

Five-point frames after this note: **2964 absent, 71 present, 4 almost absent, 5 open**.

Notation as in `absent-frames.md`: $q=1-p$, $L=\log_{1/q}n$, $a_k=\binom nkq^{k^{2}}$, $U_k=nq^{k}$, $\mu_c=nq^{c}$; given that a $k$-set $S$ is independent, $X=|Z(S)\setminus S|$ is binomial with mean about $U_k$; $N_t$ is the set of non-central points with no arrow to $t$.

## Theorem M: two isolated clusters with a common exception

**Theorem M.** Let $\mathcal F$ have non-central points $r,q',t$ such that

- $r$ and $q'$ have loops, no arrows between them in either direction, and no hosts;
- $N_r\subseteq\{q',t\}$ and $N_{q'}\subseteq\{r,t\}$;
- at least two of the arrows $t\to r$, $t\to q'$, $r\to t$, $q'\to t$ are absent.

Then for every fixed $0<p<1$ the probability of an $\mathcal F$-partition tends to $0$.

*Proof.* In a partition of a frame outside the event $E_A$ of Lemma A (`sparse-frames-proof.md`), the clusters $R,Q,T$ of $r,q',t$ satisfy: $|R|,|Q|\ge k_0=\lceil\lambda L\rceil$; no arrows between $R$ and $Q$; every point outside $R\cup Q\cup T$ sends an arrow into $R$ and into $Q$; and two of the four blocks of arrows between $T$ and $R$, $Q$ are empty. Count triples $(R,Q,T)$ of disjoint sets with these properties, with sizes $k_1,k_2,t$ and $a=n-k_1-k_2$:

$$
\frac{n!}{k_1!\,k_2!\,a!}\binom at\cdot q^{2k_1k_2}\,(1-q^{k_1})^{a-t}(1-q^{k_2})^{a-t}\cdot q^{2k_0t}.
$$

Since $(1-q^{k})^{-1}\le1/p$, the sum over $t\ge1$ of $\binom at(q^{2k_0}/p^{2})^{t}$ is at most $\exp(nq^{2k_0}/p^{2})-1\le2n^{1-2\lambda}/p^{2}$. What remains is the sum for pairs of type 2 in Proposition 2 of `host-frames-proof.md`, which is $O(1/\log n)$. With $\lambda=\frac9{10}$ the expected number of triples is $O(n^{-0.8}/\log n)$. **Q.E.D.**

| Frame | absent arrows | $r$, $q'$ | $t$ | absent between $t$ and the pair |
|---|---|---|---|---|
| 7607 | 14 23 32 42 43 44 | $y_2,y_3$ | $y_4$ | $t\to r$, $t\to q'$ |
| 40375 | 14 23 32 42 43 | $y_2,y_3$ | $y_4$ | $t\to r$, $t\to q'$ |
| 15671 | 14 23 24 32 43 44 | $y_2,y_3$ | $y_4$ | $r\to t$, $t\to q'$ |
| 38845 | 12 23 34 42 43 | $y_3,y_4$ | $y_2$ | $t\to r$, $q'\to t$ |

Two clusters with loops and no arrows between them are the situation of $K_9$, which is absent with probability about $1/\log n$. Here the two clusters also have to agree on a non-empty set of exceptions that is cut off from them twice, and each point of that set costs a factor $n^{-0.8}$.

## Theorem N: a chain whose last cluster is cut off

**Theorem N.** Let $p=\tfrac12$. Let $\mathcal F$ have non-central points $s,c,y$ such that

- $s$ has no loop and $N_s=\{s,c\}$;
- $N_c=\{y\}$;
- $s$ has no arrow to $y$, or $c$ has no arrow to $y$.

Then the probability of an $\mathcal F$-partition is at most $(3+o(1))/L$.

Without the third condition the statement is false: frames 221, 30653 and 15831 satisfy the first two and are present.

*Proof.* In a partition, with $S,C,Y$ the clusters of $s,c,y$: $S$ is independent, $C=Z(S)\setminus S$, and $Y=Z(C)$. Further, either no point of $S$ sends an arrow into $Y$ or every point of $S$ does, and the same for $C$; and at least one of the two is "none". Let $N$ be the number of triples $(S,C,Y)$ with these properties.

Given $S$ independent and $Z(S)\setminus S=C$, with sizes $k$ and $c$, the remaining conditions concern arrows ending in $C$ or in $Y$. A given set $Y$ of $y$ points is $Z(C)$ with probability $2^{-cy}(1-2^{-c})^{n-y}$, and the conditions on the arrows from $S$ and $C$ to $Y$ then have probability $W_y$, where

$$
W_1=2^{-k-c},\qquad W_2\le4^{-m}\big(\tfrac34\big)^{m'}\ \text{ with }\{m,m'\}=\{k,c\},\qquad W_y\le2^{-y\min(k,c)} .
$$

(For $y=1$ each of the two blocks is "all present" or "all absent".) So

$$
E[N]=\sum_{k,c}a_k\,P(X=c)\sum_{y\ge1}\binom{n-k-c}{y}2^{-cy}(1-2^{-c})^{n-y}\,W_y .
$$

**The terms outside the main range.** Since $W_y\le2^{-y}$, the inner sum is at most $E[2^{-|Z(C)|}]\le e^{-\mu_c/3}$, and also at most $\mu_c$. As in the proof of Theorem E (b) of `second-moment-theorem.md`: the $k>L$ contribute at most $2/\lfloor L\rfloor!$; for $U_k>L^{3}$ either $c<U_k/2$, which has probability $e^{-U_k/9}$, or $\mu_c\le n2^{-L^{3}/2}$; and for $L-3\log_2L\le k\le L$ and $c<L-2\log_2L$ the inner sum is at most $e^{-L^{2}/3}$ against $a_k\le e^{4L\ln L}$. All this is $o(1/L)$.

**A bound for $a_kP(X=c)$.** Since $a_k\le U^{k}/k!$ and $P(X=c)\le(1+o(1))U^{c}e^{-U}/c!$ in the main range, Stirling's formula gives

$$
a_k\,P(X=c)\,2^{-k-c}\le\frac{1+o(1)}{2\pi\sqrt{kc}}\Big(\frac{eU}{2k}\Big)^{k}\Big(\frac{eU}{2c}\Big)^{c}e^{-U}.
$$

As a function of $U>0$ the product on the right is largest at $U=k+c$, where it equals $\big(\frac{k+c}{2k}\big)^{k}\big(\frac{k+c}{2c}\big)^{c}\le1$; and it falls off at least like $\exp\big(-\frac{(U-k-c)^{2}}{2\max(U,k+c)}\big)$. In particular $a_kP(X=c)\le2^{k+c}$.

**The term $y=1$.** It is $(1+o(1))\,a_kP(X=c)\,\mu_ce^{-\mu_c}\,2^{-k-c}$, so by the bound above at most

$$
\frac{1+o(1)}{2\pi\sqrt{kc}}\;\mu_ce^{-\mu_c}\;\exp\Big(-\frac{(U_k-k-c)^{2}}{2\max(U_k,k+c)}\Big).
$$

The numbers $\mu_c=2^{L-c}$ form a geometric sequence with ratio $2$, so $\sum_c\mu_ce^{-\mu_c}\le3$. The numbers $U_k=2^{L-k}$ do too, and $k+c\ge2L-5\log_2L$, so for each $c$ at most three values of $k$ have $U_k$ between $\frac12(k+c)$ and $2(k+c)$; for the others the exponential is at most $e^{-L/5}$. With $\sqrt{kc}\ge L-3\log_2L$ the sum over the main range is at most $\frac{9}{2\pi L}(1+o(1))$.

**The terms $y\ge2$.** With $a_kP(X=c)\le2^{k+c}$ and $\mu_ce^{-\mu_c}\le1$: the term $y=2$ is at most $\mu_c\,2^{k+c}4^{-m}(\frac34)^{m'}$, which is $\mu_c\,(U_k/\mu_c)(\frac34)^{c}$ or $\mu_c\,(\mu_c/U_k)(\frac34)^{k}$, in both cases $n^{-0.41+o(1)}$ and summable over $c$. The terms $y\ge3$ are smaller still.

Together $E[N]\le\frac{9}{2\pi L}(1+o(1))<\frac3L$. **Q.E.D.**

| Frame | absent arrows | $s$ | $c$ | $y$ | cut |
|---|---|---|---|---|---|
| 15739 | 13 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | $s\not\to y$ |
| 15675 | 13 23 24 32 43 44 | $y_4$ | $y_2$ | $y_3$ | both |
| 14715 | 13 24 32 33 43 44 | $y_4$ | $y_2$ | $y_3$ | $s\not\to y$ |
| 30141 | 12 23 32 34 44 | $y_4$ | $y_3$ | $y_2$ | $c\not\to y$ |
| 13655 | 14 22 24 32 34 43 44 | $y_2$ | $y_3$ | $y_4$ | both |
| 13783 | 14 22 32 34 43 44 | $y_2$ | $y_3$ | $y_4$ | $c\not\to y$ |

**Numerical check** (`scripts/critical_frames_expected.py`, the exact sum for frame 15739): the largest value of $L\cdot E[N]$ over a period of $L$ is $0.16$, $0.17$, $0.19$, $0.20$, $0.21$, $0.21$ at $L\approx20,40,\dots,640$. So $E[N]\approx0.2/\log_2n$, within the bound $3/L$.

**Why.** $Y=Z(C)$ is a forced set, and the cut makes every one of its points cost a factor $1/n$. So $Y$ is a single point, and then $S$, $C$ and that point are tied together in the way of $K_9$: the count is of order $1$ at the level of powers of $n$, and a factor $1/\log n$ is left from the two cluster sizes having to match. Like $K_5$ and $K_9$, these frames are absent, but only just.

## Theorem H, fifth frame: 15831

Frame 15831 has the absent arrows 14, 22, 32, 43, 44. With $S=P_2$, $C=P_3$, $T=P_4$: $N_{y_2}=\{y_2,y_3\}$, $N_{y_3}=\{y_4\}$, $N_{y_4}=\{y_1,y_4\}$, so a partition is

$$
S\text{ independent},\qquad C=Z(S)\setminus S,\qquad T=Z(C)\text{ independent},\qquad P_1=Z(T)\setminus T .
$$

It satisfies the first two conditions of Theorem N but not the third: $s$ and $c$ both have arrows to $y=y_4$. So $T$ is not cut off, and it can have about $2\log_2L$ points, enough for every point of $S\cup C$ to send an arrow into it. The only price is that this forced set must be independent, which has probability $2^{-|T|^{2}}=e^{-O(\log^{2}L)}$: small, but nothing against the $n^{1.8}$ candidates for $S$.

**Theorem.** For $p=\tfrac12$, frame 15831 is present.

*Proof.* Let $k$ be the smallest integer with $U=n2^{-k}\le2\sqrt2\,L$, $y=\lceil2\log_2L\rceil$, and $c$ the smallest integer with $\mu=n2^{-c}\le2y$. For disjoint $S,C,T$ of sizes $k,c,y$ let $G_\omega$ be: no arrows from $C$ to $S$ or from $T$ to $C$, and none inside $T$; every point outside $S\cup C$ sends an arrow into $S$; every point outside $T$ sends an arrow into $C$; every point of $S\cup C$ sends an arrow into $T$. Let $W$ be the number of independent $k$-sets $S$ for which $G_\omega$ holds for some $C,T$; these are determined by $S$.

*A good set gives a partition.* Put $P_1=Z(T)\setminus T$ and let $A$ be the rest. With probability tending to $1$, for every set $T$ of $y$ points and every point $u$, $u$ has more than $3L$ successors among the points that send no arrow into $T$ and among those that send one (whether a point sends an arrow into $T$ does not depend on the arrows that end in it, and there are only $n^{y+1}$ pairs $(T,u)$). Then every point sends an arrow into $P_1$ and into $A$, and Lemma 1 of `seed-lemma.md` holds.

*The expected number.* $E[W]$ is the product of $a_k$, the probability that $C$ has $c$ points, and the probability of the conditions on $T$: that $Z(C)$ has exactly $y$ points, at least $e^{-2y}y^{y}/y!\ge L^{-C}$; that $T$ is independent, $2^{-y^{2}}$; and that $S\cup C$ sends arrows into it, $(1-2^{-y})^{k+c}\ge1-2/L$. Since $c=L-O(\log\log L)$, the first two factors give $L^{-C}e^{L\Phi_1(\gamma)}$ as in Lemma 4 of `frame-215.md`, and

$$
E[W]\ge e^{1.25L-O(\log^{2}L)}\to\infty .
$$

`scripts/critical_frames_expected.py` evaluates the exact expected number of partitions (all sizes): it passes $1$ near $n=2^{11.5}$ and is $e^{28}$ at $n=2^{40}$.

*The second moment.* As in Theorem K of `eight-frames.md`. In the analogue of Lemma K1, the pairs of clusters without arrows are $C\to S$, $T\to C$, $T\to T$ and $S\to S$. Every product in $\Lambda$ other than those with the factor $i=|S\cap S'|$ contains a factor that counts points of $T$ or of $T'$, at most $y$ of them:

$$
\Lambda\le i\,(x_{CC'}+x_{CS'}+x_{SC'})+12y\,a .
$$

So $q^{-\Lambda}\le n^{\varepsilon a}L^{24a}$, and the pairs with overlaps summing to $a\ge1$ contribute $o(\sigma^{2})$. The requirements dropped for the points inside the configurations cost a factor $1+o(1)$, because $y$ was chosen with $2^{-y}\le L^{-2}$. The other ranges of $i$ are as in Theorem K, with $3(4mL^{2})^{m}$ in place of $3(4m)^{m}$ (a point of $T$ in $S'\setminus S$ can also gain $2^{y}$ from the arrows inside $T$). **Q.E.D.**

**Simulation** (`scripts/chain_frames_sim.py 15831`): a partition in 3 of 200 frames at $n=40$, 8 of 120 at $n=80$, 8 of 60 at $n=160$, 2 of 24 at $n=320$. The exact expected number at these sizes is between $0.07$ and $0.15$, in agreement; it exceeds $1$ only from about $n=3000$.

## Theorem O: absent at almost all sizes

**Theorem O.** Let $p=\tfrac12$. Let $\mathcal F$ have non-central points $s,c,y$ such that

- $s$ has no loop and $N_s=\{s,c,y\}$;
- $N_c=\emptyset$;
- $c$ has no arrow to $y$.

Then

$$
P(\text{an }\mathcal F\text{-partition exists})\le\exp\Big(L\,\psi_O(n)+O(\log^{2}L)\Big)+o(1),\qquad\psi_O(n)=\max_{\gamma\in\Lambda_n}\big(1+\ln\gamma-\tfrac\gamma2\big)-\ln2\le0 .
$$

Here $\Lambda_n=\{n2^{-i}/L\}$ is the lattice of `second-moment-theorem.md`, and $\psi_O(n)=0$ only if $2\in\Lambda_n$. Near that position $\psi_O\approx-\frac18(\gamma-2)^{2}$ for the lattice point $\gamma$ nearest to $2$.

**Corollary.** The probability of a partition tends to $0$ along every sequence of sizes for which the lattice point nearest to $2$ stays outside $2\,(1\pm KL^{-1/2}\log L)$, for a suitable constant $K$. The sizes excluded by this have density $0$.

*Proof.* Outside an event of probability $e^{-L^{2}/2}$, no set of fewer than $L-2\log_2L$ points receives an arrow from every point. In a partition: $S$ is independent, $Z(S)\setminus S=C\cup Y$, $C$ receives an arrow from every point, no point of $C$ sends an arrow into $Y$, and either no point of $S$ sends an arrow into $Y$ or every one does. Count pairs $(S,Y)$ with $Y\subseteq Z'=Z(S)\setminus S$, $|Z'\setminus Y|\ge L-2\log_2L$. Given $S$ and $Z'$ with $|Z'|=z$, a set $Y$ of $y$ points qualifies with probability at most $2^{-y(z-y)}(1-2^{-y})^{k}$.

- *$y=1$.* The term is $z\,2^{-(z-1)}2^{-k}$, and $E[X2^{-X}]\le C(1+U_k)e^{-U_k/2}$. So this part is at most $\frac Cn\sum_ka_k(1+U_k)^{2}e^{-U_k/2}$. For $1\le U_k\le L^{3}$ the term is $\exp\big(L(1+\ln\gamma-\frac\gamma2-\ln2)+O(\log^{2}L)\big)$ with $\gamma=U_k/L\in\Lambda_n$; the other $k$ are negligible as in Lemma P of `absent-frames.md`.
- *$y=2$.* The term is at most $16z^{2}4^{-z}(\frac34)^{k}$, and $4^{-z}\le2^{-z}\,L^{2}/n$ because $z\ge L-2\log_2L$. By Lemma P this part is $n^{-1-0.415+1+o(1)}$.
- *$y\ge3$.* As in Theorem L1 the terms add up to at most $Cz^{3}8^{-z}\le Cz^{3}2^{-z}L^{4}/n^{2}$, and this part is $n^{-1+o(1)}$.

**Q.E.D.**

| Frame | absent arrows | $s$ | $c$ | $y$ |
|---|---|---|---|---|
| 14139 | 13 23 24 34 43 44 | $y_4$ | $y_2$ | $y_3$ |
| 13111 | 14 23 24 33 34 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 15159 | 14 23 24 33 43 44 | $y_3$ | $y_2$ | $y_4$ |
| 30077 | 12 24 32 34 44 | $y_4$ | $y_3$ | $y_2$ |

**What happens at the excluded sizes.** The exact expected number of configurations for frame 14139 (`scripts/critical_frames_expected.py`):

| $L\approx$ | 20 | 40 | 80 | 160 | 320 | 640 |
|---|---|---|---|---|---|---|
| largest over a period | $0.41$ | $0.72$ | $1.2$ | $2.0$ | $3.1$ | $4.7$ |
| smallest over a period | $0.11$ | $0.028$ | $1.2\times10^{-3}$ | $2\times10^{-6}$ | $3\times10^{-12}$ | $4\times10^{-24}$ |

The largest value grows like $0.18\sqrt L$. So at the sizes where the lattice contains a point very close to $2$, the first moment does not rule out a partition, and it does not show that one exists either. If the probability there stays away from $0$, these four frames have **no limiting probability at $p=\tfrac12$**: the formula $\chi_{\mathcal F}$ would be valid in almost all frames of most sizes, and fail in a positive fraction of the frames of the others. That would be a failure of convergence in the uniform case, which the results so far only showed for other $p$. It is not proved, and settling it needs a second-moment computation at a count that grows only like $\sqrt{\log n}$.

Because of this the four frames are **not** classified as absent. They have their own status, *almost absent* (`CentralFrames.almostAbsent`, status ALMOST_ABSENT), defined in `classification.md`: the probability tends to $0$ along a set of sizes of density $1$. If it also fails to tend to $0$ along the rest, they are *oscillating*.

**Why.** $Y$ is a single point $v$ chosen among the roughly $L$ points of the class, cut off from $C$ and tied to $S$; that costs $n^{-2}$ and gains the factor $L$ from the choice. In Theorem N the point was forced, not chosen, which is the difference between $1/\log n$ and $\sqrt{\log n}$.

## The five frames about which nothing is proved

The following is the result of going through each frame by hand with Lemma 1. The exponents are of the expected number of configurations. The earlier sorting was wrong once out of twenty; these estimates deserve no more trust than that.

**15799** (absent arrows 14 23 32 43 44). The clusters of $y_2$ and $y_3$ have loops and no arrows between them, and the cluster $T$ of $y_4$ is an independent set of points that send nothing into the cluster of $y_3$. This is $K_9$ with one more factor. Unlike in Theorem M, $T$ is cut off only once, so it can have about $\log_2L$ points, and the extra factor is a power of $1/L$ instead of a power of $1/n$. The exact count is about $0.1/(\log_2n)^{2}$ (`five-point-open.md`). Expected **absent**. A proof needs the argument for $K_9$ in `pattern-9-frame-proof.md` redone with the extra factor inside the sum.

**29951** (31 32 34 44). $S=P_4$ is independent, $C=Z(S)\setminus S$ receives an arrow from every point, and the points that receive no arrow from $C$ must be divided into two clusters, each receiving an arrow from every point outside $C$. A set of $j$ points can be divided in this way only with probability at most $2^{j}\exp(-2n2^{-j/2})$, so $j\ge2L-2\log_2L$ is needed, where about $L$ are expected. The exponent is $0$ at the best position and the powers of $L$ multiply to about $L^{-3/2}$. Expected **absent**. A proof needs a sharp first-moment bound of the kind in Theorem N.

**30191** (21 32 34 44). As frame 215, and in addition the cluster $P$ of $y_2$ must itself leave about $L$ points that receive no arrow from it. $P$ may be any suitable subset of the points that receive no arrow from $C$, and the number of subsets enters the count. The resulting exponent is about $+0.02$ at the best positions and negative at most. **Nothing can be said.**

**40699** (13 31 42 43) and **46973** (12 24 34 43). Both contain two clusters $R$, $Q$ with loops and no arrows between them, as in $K_9$. In both, one of the two is allowed a set of exceptions (points that send no arrow into it) which is another cluster of the frame, and that cluster is *not* cut off from the pair. The exceptions then contribute a factor that grows exponentially in $L$: the exponent is $\ln2$ for 40699 and up to about $1.3$ for 46973. Expected **present**. A proof needs a second moment for pairs of mutually isolated sets of about $L$ points each, which is harder than anything in this repository: neither set is determined by the other, and pairs of configurations that share most of both sets have to be controlled.

## What it covers

`CentralFrames.cutOff` returns 4 and 5 for Theorems M and N (status CUTOFF) and `chainSeed15831` recognises frame 15831 (status CHAIN).

- Theorems M and N apply to exactly these ten frames among those that were open, and to no frame with at most five points that is classified present (a unit test).
- None of the ten maps onto a smaller absent frame. Five-point frames now give **406** independent axioms.

Almost absent: 13111, 14139, 15159, 30077 (Theorem O). Open: 15799, 29951 (expected absent); 40699, 46973 (expected present); 30191.

## What was learned

- **Being absent has degrees.** Theorem M gives $n^{-0.8}$, Theorem N gives $1/\log n$, and Theorem O gives "at almost all sizes". The last is a new kind of answer: the first moment itself has no limit.
- **Forced or chosen.** The same small cluster costs $1/\log n$ when it is forced (Theorem N) and gains $\sqrt{\log n}$ when it is chosen among $L$ candidates (Theorem O). And when it is not cut off at all, it can be larger than one point and the frame is present (15831, 30653).
- **Three sizes of cluster were not enough either.** 15831 uses a cluster of about $2\log_2\log_2n$ points, a fourth size next to one point, a fraction of $\log n$, and about $\log n$.
- **A regime-free proof is the only safe conclusion.** Every time a frame was sorted by looking at ways of realising it, something was missed. The absence proofs here count a sub-configuration that every partition must contain, whatever the sizes.

## Reproducing

```sh
python3 scripts/critical_frames_expected.py     # exact counts for Theorems N and O and for frame 15831
python3 scripts/chain_frames_sim.py 15831       # simulation of frame 15831
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 5 | head -1
```
