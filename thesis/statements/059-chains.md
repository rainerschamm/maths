# Theorem 59: Five chains from a seed without a loop

*Formerly Theorem H of anchored-frames.md, with its fourth frame (absent-frames.md) and fifth frame (remaining-frames.md). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 59.** For $p=\tfrac12$, frames 16253, 30203, 30653, 30139 and 15831 are present.

The five frames are treated in three groups. In each, one independent set $S$ determines the whole partition, and the proof is a second moment for the number of sets $S$ whose class has a prescribed size.

### Frames 16253, 30203 and 30653

In all three, $y_4=s$ has no loop and $c$ is the only other point with no arrow to $s$; so $S=P_s$ is independent and $C=P_c=Z(S)\setminus S$. The remaining clusters are chosen as follows:

| Frame | absent arrows | $c$ | the other clusters | prescribed $\mu=nq^{|C|}$ |
|---|---|---|---|---|
| 30203 | $y_1\to y_3$, $y_3\to y_2$, $y_3\to y_4$, $y_4\to y_4$ | $y_3$ | $P_1=Z(C)$; $P_2$ = the points outside $S\cup C\cup P_1$ that receive no arrow from $C$ | $2L<\mu\le2L/q$ |
| 30653 | $y_1\to y_2$, $y_2\to y_3$, $y_3\to y_4$, $y_4\to y_4$ | $y_3$ | $P_2=Z(C)$; $P_1=Z(P_2)$ | $q\sqrt L<\mu\le\sqrt L$ |
| 16253 | $y_1\to y_2$, $y_2\to y_4$, $y_4\to y_3$, $y_4\to y_4$ | $y_2$ | $P_1=Z(C)$; $P_3$ = the points outside $S\cup C\cup P_1$ that receive no arrow from $S$ | $L^{2}<\mu\le L^{2}/q$ |

Frame 30653 is the chain mentioned after [Theorem 44](044-precise-link.md).

*Proof.* Let $c$ be the integer for which $\mu=nq^{c}$ lies in the interval of the table; then $L-2\log_{1/q}L-1\le c\le L$. Choose $k$ with $U=nq^{k}=\gamma L$ where $\gamma\in\Lambda_n$ has $\Phi_1(\gamma)\ge\delta>0$, and for frame 16253 in addition $\gamma\ge1.6$. For $q=\tfrac12$ such a $\gamma$ exists for every $n$: $\Lambda_n$ has a point in $[1.6,3.2)$, and $\Phi_1\ge1.12$ there. Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c$ and $W$ the number of those that give a partition.

*The second moment of $W''$.* This is steps 1 and 3 of the proof of [Theorem 55](055-frame-221-every-p.md) (a), with the following changes, needed because $c$ may now be larger than $U$.

- Step 1: since $c\le L$ and $c\ge L-2\log_{1/q}L-1$, $(eU/c)^{c}\ge(e\gamma)^{c}\ge L^{-C}(e\gamma)^{L}$ whether or not $e\gamma\ge1$. So $E[W'']\ge L^{-C}e^{L\Phi_1(\gamma)}\to\infty$.
- Step 3, first two ranges: unchanged.
- Step 3, range $i>L/2$: going from $c$ to $c-x$ multiplies the binomial probability by at most $(1+o(1))(c/U)^{x}\le(1+2/\gamma)^{m}$, so $B''_i\le2(1+2/\gamma)^{m}\sigma''$, and the term is at most $2\big(29\,(1+2/\gamma)\,L^{3}n^{-1/2}\big)^{m}/E[W'']$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

*Given $S$ and $C$, the rest works with probability near $1$.* Condition on $S$ being independent and $Z(S)\setminus S=C$, a fixed set of $c$ points. Only arrows ending in $S$ are involved. In each frame, every point of $S\cup C$ must send an arrow into $C$; this fails with probability at most $2L\,q^{L/3}$. Then:

- *30203.* $P_1=Z(C)$ has a binomial number of points with mean about $\mu>2L$, so at least $\frac32L$ outside an event of probability $n^{-c'}$; then every point sends an arrow into it, outside an event of probability $n^{-1/2}$. The set $P_2$ is defined by the arrows leaving $C$, which are new; it has at least $\frac32L$ points likewise, and every point outside $C$ sends an arrow into it.
- *30653.* $P_2=Z(C)$ has between $\frac q4\sqrt L$ and $2\sqrt L$ points outside an event of probability $e^{-c'\sqrt L}$. Every point of $S\cup C\cup P_2$ sends an arrow into $P_2$, except with probability $3L\,q^{\frac q4\sqrt L}$. $P_1=Z(P_2)$ then has at least $\frac12nq^{2\sqrt L}$ points, and every point sends an arrow into it.
- *16253.* $P_1=Z(C)$ has at least $\frac12L^{2}$ points and every point sends an arrow into it. $P_3$ is defined by the arrows leaving $S$, which are new; its size is binomial with mean about $U\ge1.6L$, so at least $\frac32L$ outside an event of probability $n^{-c'}$, and every point outside $S$ sends an arrow into it.

In each case the rest $A$ has at least $n/2$ points and receives an arrow from every point. Checking [Lemma 38](038-set-equations.md) for each frame shows that this is a partition; for instance in 30203, $Z(S)=C\cup S$, $Z(C)=P_1$, $Z(P_2)=C$ and $Z(P_1)=Z(A)=\emptyset$, which are the sets $N_t$ of that frame.

So $E[W]\ge(1-\varepsilon_n)E[W'']$, and $P(W=0)\to0$ as in [Theorem 55](055-frame-221-every-p.md). **Q.E.D.**

**How fully this is written out.** For the frames 16253, 30203, 30653 and 30139 the part of the proof that is specific to the frame (the sizes, and that a given $S$ with its class works with probability near $1$) is written out above. The second moment of $W''$ is that of [Theorem 55](055-frame-221-every-p.md) (a), which is written out there; only the listed changes are new. For frame 15831 the first moment is written out here, and the second moment only as a list of changes to [Theorem 62](062-frames-30639-16239-present.md) and [Lemma 63](063-determined-few-common.md); the complete proof is [Theorem 125](125-frame-15831-second-moment.md).

**Other values of $p$.** For 30203 and 30653 the proof needs only a point of $\Lambda_n$ with $\Phi_1>0$, that is in $(0.465,5.357)$. That exists for every $n$ when $q>0.087$. For 16253 the window is $(1.6,5.357)$ and the proof as written needs $q>0.3$. Only $p=\tfrac12$ is claimed.

**Simulation** (`scripts/chain_frames_sim.py`, all independent sets, $p=\tfrac12$): fraction of frames with a partition, and mean number of partitions.

| Frame | $n=40$ | $n=80$ | $n=160$ | $n=320$ |
|---|---|---|---|---|
| 30203 | 52 of 200; 0.34 | 88 of 120; 1.3 | 60 of 60; 6.2 | 24 of 24; 25 |
| 30653 | 34 of 200; 0.19 | 66 of 120; 0.95 | 60 of 60; 5.1 | 24 of 24; 20 |
| 16253 | 18 of 200; 0.12 | 52 of 120; 0.62 | 59 of 60; 3.6 | 24 of 24; 19 |

`CentralFrames.chainSeed` recognises the three frames (status CHAIN).

### Frame 30139

Frame 30139 has the absent arrows 13, 23, 32, 34, 44. So $N_{y_4}=\{y_3,y_4\}$, $N_{y_3}=\{y_1,y_2\}$, $N_{y_2}=\{y_3\}$, $N_{y_1}=\emptyset$, and a partition is a cover with

$$
S=P_4\text{ independent},\qquad Z(S)=S\cup T,\qquad Z(T)=P_1\cup Q,\qquad Z(Q)=T,\qquad Z(P_1)=\emptyset,
$$

where $T=P_3$ and $Q=P_2$. An earlier heuristic sorting of the open frames (see [HISTORY.md](../../HISTORY.md)) looked at this frame with $T$ a single point, in which case $S$ would have to receive an arrow from every other point, and concluded that it is absent. But $T$ can have about $0.45L$ points:

- an independent set $S$ whose class $T=Z(S)\setminus S$ has $0.45L$ points is not rare;
- the points that have no arrows to or from $T$ then number about $n^{0.1}$, and $Q$ can be any $2L$ of them;
- the points that send no arrow into $T$ number about $n^{0.55}$, and all of them except $Q$ form $P_1$.

*Proof for frame 30139.* As for the three frames above. Let $\gamma\in\Lambda_n\cap(\frac12,1]$, let $k$ be the integer with $U=n2^{-k}=\gamma L$, and $c=\min(\lfloor U\rfloor,\lfloor0.45L\rfloor)$. Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c$, and $W$ the number of those that give a partition.

*The second moment of $W''$.* Since $c\le U$, steps 1 and 3 of the proof of [Theorem 55](055-frame-221-every-p.md) (a) apply as they stand. In step 1,

$$
E[W'']\ge\frac{c_0}{L}\Big(\frac{eU}k\Big)^{k}\Big(\frac{eU}c\Big)^{c}e^{-U}\ge L^{-C}\exp\Big(L\big[1+\ln\gamma+\chi\,(1+\ln\tfrac\gamma\chi)-\gamma\big]\Big),\qquad\chi=\frac cL .
$$

For $\frac12<\gamma\le1$ and $\chi=0.45$ the bracket is at least $0.30$. So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

*Given $S$ and $T$, the rest works with probability near $1$.* Condition on $S$ being independent and $Z(S)\setminus S=T$, a fixed set of $c\ge0.44L$ points. Only arrows ending in $S$ are involved.

- Every point of $S\cup T$ sends an arrow into $T$, except with probability $2L\,2^{-0.44L}$.
- Let $Z_T$ be the set of points outside $S\cup T$ that send no arrow into $T$; $|Z_T|\ge\frac12n2^{-c}\ge\frac12n^{0.55}$ outside an event of probability $e^{-n^{0.5}}$. Among the points of $Z_T$, those that also receive no arrow from $T$ form a set whose size is binomial with mean at least $\frac12n^{0.55}\cdot n^{-0.45}$; so there are at least $2L$ of them outside an event of probability $e^{-n^{0.05}}$. Let $Q$ be the first $2L$.
- The arrows into $Q$ from points outside $T$ have not been looked at, so every point outside $T$ sends an arrow into $Q$, except with probability $n2^{-2L}$.
- Put $P_1=Z_T\setminus Q$. A point of $Z_T$ that receives an arrow from $T$ is in $P_1$. So a point of $T$ sends an arrow into $P_1$ as soon as it has a successor in $Z_T$, and whether a point lies in $Z_T$ depends only on the arrows that leave it. Every point outside $T$ sends an arrow into $P_1$ as well, since the arrows from such points into $Z_T$ have not been looked at.
- Let $A$ be the rest; it has at least $n/2$ points and every point sends an arrow into it.

Then $Z(S)=S\cup T$, $Z(T)=Z_T=P_1\cup Q$, $Z(Q)=T$ and $Z(P_1)=Z(A)=\emptyset$, which is a partition by [Lemma 38](038-set-equations.md). So $E[W]\ge(1-\varepsilon_n)E[W'']$, and $P(W=0)\to0$ as in [Theorem 55](055-frame-221-every-p.md). **Q.E.D.**

**Simulation** (`scripts/chain_frames_sim.py 30139`: all independent sets $S$, with $Q$ taken as *all* points that have no arrows to or from $T$, and a direct test of the definition): a partition was found in 6 of 200 frames at $n=40$, 8 of 120 at $n=80$, 21 of 60 at $n=160$, 10 of 24 at $n=320$ and 10 of 10 at $n=640$ (mean number of partitions $2.9$). The search is narrower than the theorem, since it does not try subsets for $Q$.

### Frame 15831

Frame 15831 has the absent arrows 14, 22, 32, 43, 44. With $S=P_2$, $C=P_3$, $T=P_4$: $N_{y_2}=\{y_2,y_3\}$, $N_{y_3}=\{y_4\}$, $N_{y_4}=\{y_1,y_4\}$, so a partition is

$$
S\text{ independent},\qquad C=Z(S)\setminus S,\qquad T=Z(C)\text{ independent},\qquad P_1=Z(T)\setminus T .
$$

It satisfies the first two conditions of [Theorem 70](070-cut-off-chain.md) but not the third: $s$ and $c$ both have arrows to $y=y_4$. So $T$ is not cut off, and it can have about $2\log_2L$ points, enough for every point of $S\cup C$ to send an arrow into it. The only price is that this forced set must be independent, which has probability $2^{-|T|^{2}}=e^{-O(\log^{2}L)}$: small, but nothing against the $n^{1.8}$ candidates for $S$.

*Proof for frame 15831.* Let $k$ be the smallest integer with $U=n2^{-k}\le2\sqrt2\,L$, $y=\lceil2\log_2L\rceil$, and $c$ the smallest integer with $\mu=n2^{-c}\le2y$. For disjoint $S,C,T$ of sizes $k,c,y$ let $G_\omega$ be: no arrows from $C$ to $S$ or from $T$ to $C$, and none inside $T$; every point outside $S\cup C$ sends an arrow into $S$; every point outside $T$ sends an arrow into $C$; every point of $S\cup C$ sends an arrow into $T$. Let $W$ be the number of independent $k$-sets $S$ for which $G_\omega$ holds for some $C,T$; these are determined by $S$.

*A good set gives a partition.* Put $P_1=Z(T)\setminus T$ and let $A$ be the rest. With probability tending to $1$, for every set $T$ of $y$ points and every point $u$, $u$ has more than $3L$ successors among the points that send no arrow into $T$ and among those that send one (whether a point sends an arrow into $T$ does not depend on the arrows that end in it, and there are only $n^{y+1}$ pairs $(T,u)$). Then every point sends an arrow into $P_1$ and into $A$, and [Lemma 38](038-set-equations.md) holds.

*The expected number.* $E[W]$ is the product of $a_k$, the probability that $C$ has $c$ points, and the probability of the conditions on $T$: that $Z(C)$ has exactly $y$ points, at least $e^{-2y}y^{y}/y!\ge L^{-C}$; that $T$ is independent, $2^{-y^{2}}$; and that $S\cup C$ sends arrows into it, $(1-2^{-y})^{k+c}\ge1-2/L$. Since $c=L-O(\log\log L)$, the first two factors give $L^{-C}e^{L\Phi_1(\gamma)}$ as in [Lemma 46](046-frame-215-first-moment.md), and

$$
E[W]\ge e^{1.25L-O(\log^{2}L)}\to\infty .
$$

`scripts/critical_frames_expected.py` evaluates the exact expected number of partitions (all sizes): it passes $1$ near $n=2^{11.5}$ and is $e^{28}$ at $n=2^{40}$.

*The second moment.* It is written out in full, by another method, in [Theorem 125](125-frame-15831-second-moment.md). The sketch that stood here first: as in [Theorem 62](062-frames-30639-16239-present.md). In the analogue of [Lemma 63](063-determined-few-common.md), the pairs of clusters without arrows are $C\to S$, $T\to C$, $T\to T$ and $S\to S$. Every product in $\Lambda$ other than those with the factor $i=|S\cap S'|$ contains a factor that counts points of $T$ or of $T'$, at most $y$ of them:

$$
\Lambda\le i\,(x_{CC'}+x_{CS'}+x_{SC'})+12y\,a .
$$

So $q^{-\Lambda}\le n^{\varepsilon a}L^{24a}$, and the pairs with overlaps summing to $a\ge1$ contribute $o(\sigma^{2})$. The requirements dropped for the points inside the configurations cost a factor $1+o(1)$, because $y$ was chosen with $2^{-y}\le L^{-2}$. The other ranges of $i$ are as in [Theorem 62](062-frames-30639-16239-present.md), with $3(4mL^{2})^{m}$ in place of $3(4m)^{m}$ (a point of $T$ in $S'\setminus S$ can also gain $2^{y}$ from the arrows inside $T$). **Q.E.D.**

**Simulation** (`scripts/chain_frames_sim.py 15831`): a partition in 3 of 200 frames at $n=40$, 8 of 120 at $n=80$, 8 of 60 at $n=160$, 2 of 24 at $n=320$. The exact expected number at these sizes is between $0.07$ and $0.15$, in agreement; it exceeds $1$ only from about $n=3000$.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for $p=\frac12$; the changes to Theorem 55 are complete for 16253, 30203, 30653 and 30139 (the sizes exist at every position of $n$). For 15831 the second moment here is a sketch; the full proof is [Theorem 125](125-frame-15831-second-moment.md). Precisions: the clusters $P_2$ in 30203 and $P_3$ in 16253 are the largest choice, not forced (a point that receives no arrow from $C$, resp. $S$, may also go into $A$); this is harmless, since $W$ counts the sets $S$. A point of $C$ (resp. $S$) sends an arrow into $A$ as soon as it has a successor outside $S\cup C\cup P_1$, because such a successor is by definition not in $P_2$ (resp. $P_3$); the phrase "new arrows" does not apply to these points. `CentralFrames.chainSeed`, `chainSeed5` and `chainSeed15831` test exactly the hypotheses.
- *Lean: verified for all five frames at p = 1/2 (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s200_present{30203,16253,30653,30139}_half` (`Maths/Statements/S200Apply.lean`, `Maths/Statements/S059.lean`, `Maths/Random/S059*.lean`) and `s062_present15831_half` (`Maths/Statements/S062Apply.lean`, with Theorem 125), the limit only; the partitions (Lemma 38) for all five. The classifier's chain rules accept exactly these frames among four-point frames (a scratch port). No error found. Only the standard axioms; the Lean statement was read by the author.
