# Sparse frames: one theorem for the fast decayers

*Written in November 2026 as a follow-up to `four-point-frames.md`, `frame-20-proof.md` and `cycle-frames-proof.md`. It is not part of the 2002 thesis and has not been reviewed by anyone else.*

This note gives a single sufficient condition, checkable by inspecting the frame, for the partitions of a frame with a central point to be almost surely absent. It covers all 18 "fast decayers" among the 4-point frames, and with them frame 20, the cycle frames, $K_3$, $K_4$ and $K_5$.

## Setting

$\mathcal F$ is a finite frame with a central point $x$ and $m\ge1$ other points $y_1,\dots,y_m$, called *non-central*. We write $y_i\to y_j$ if the arrow is present in $\mathcal F$ and $y_i\not\to y_j$ if not; $i=j$ is the loop.

A random frame $\mathcal G$ has $n$ points and each of the $n^{2}$ arrows independently with probability $p$; $q=1-p$ and $L=\log_{1/q}n$. An $\mathcal F$-partition of $\mathcal G$ consists of non-empty clusters $A$ (for $x$) and $P_1,\dots,P_m$ covering $\mathcal G$ such that for all points $s,t$ of $\mathcal F$: if $s\to t$, every point of the cluster of $s$ has a successor in the cluster of $t$; if $s\not\to t$, there is no arrow from the cluster of $s$ to the cluster of $t$ (Definition 3.31 of the thesis).

**Definition.** A non-central point $c$ is a **host** (for $y_j$) if $c\ne y_j$, the arrow $c\to y_j$ is absent, and every other arrow between $c$ and the non-central points is present: $c\to y_i$ for all $y_i\ne y_j$ (including the loop at $c$), and $y_i\to c$ for all $i$ (including $y_j\to c$).

So a host is a non-central point that misses exactly one of its $2m-1$ possible arrows to and from non-central points, and the missing one leads *out* of it.

## The theorem

**Theorem.** Let $\mathcal F$ be a frame with a central point and $m$ non-central points such that

- **(S1)** at least $m+1$ of the $m^{2}$ possible arrows among the non-central points (loops included) are absent, and
- **(S2)** $\mathcal F$ has no host.

Put $\lambda=\frac{2m+1}{2m+2}$ and $k_0=\lceil\lambda L\rceil$. Then for every fixed $0<p<1$ and all sufficiently large $n$,

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{k_0+m}\exp\!\Big(-\tfrac12\,p^{2m}\,n^{\frac{1}{2m+2}}\Big)+n^{-k_0/2}.
$$

The first term tends to $0$ faster than any power of $n$; the second is $e^{-c(\log n)^{2}}$. So $\mathcal F$-partitions almost surely do not exist and $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$.

Note that the theorem bounds the **probability** that a partition exists. It does not say that the expected number of partitions tends to $0$, and that can be false (see the remarks).

The proof has two parts. Lemma A says that without a host no cluster can be small. Lemma B says that with (S1) the clusters cannot all be large.

### Lemma A: no small clusters

**Lemma A.** Let $E_A$ be the event that there are a set $P$ of points with $1\le|P|<k_0$ and a set $U$ of $m-1$ points, disjoint from $P$, for which **no** point $w\notin P\cup U$ has all of the following properties:

- (a) no arrow from $w$ to a point of $P$;
- (b) an arrow from some point of $P$ to $w$;
- (c) a loop at $w$;
- (d) arrows $w\to u$ and $u\to w$ for every $u\in U$.

Then $P(E_A)\le n^{k_0+m}\exp\!\big(-\tfrac12p^{2m}n^{1-\lambda}\big)$ for large $n$. Moreover, if $\mathcal F$ has no host and $\mathcal G\notin E_A$, then in every $\mathcal F$-partition of $\mathcal G$ all clusters $P_1,\dots,P_m$ have at least $k_0$ points.

*Proof.* **The probability.** Fix $P$ with $|P|=k<k_0$ and $U$. For a point $w\notin P\cup U$, the four properties concern the $k$ arrows from $w$ to $P$, the $k$ arrows from $P$ to $w$, the loop at $w$, and the $2(m-1)$ arrows between $w$ and $U$. These are distinct arrows, so

$$
P(w\text{ has (a)–(d)})=q^{k}\,(1-q^{k})\,p\,p^{2(m-1)}\ge q^{k}p^{2m}\ge p^{2m}n^{-\lambda},
$$

using $1-q^{k}\ge p$ and $k<\lambda L$. For different $w$ the arrows involved are different, so the events are independent, and for $n$ large enough that $n-k_0-m\ge n/2$,

$$
P(\text{no }w\text{ has (a)–(d)})\le\big(1-p^{2m}n^{-\lambda}\big)^{n/2}\le\exp\!\big(-\tfrac12p^{2m}n^{1-\lambda}\big).
$$

There are at most $n^{k+m-1}$ pairs $(P,U)$ with $|P|=k$, and fewer than $k_0\le n$ values of $k$. A union bound gives the claim. Note that $1-\lambda=\frac1{2m+2}$.

**The consequence.** Let $(A,P_1,\dots,P_m)$ be an $\mathcal F$-partition of $\mathcal G\notin E_A$, and suppose $|P_j|<k_0$. Choose one point $u_i\in P_i$ for every $i\ne j$, and let $U$ be the set of these $m-1$ points. Since $\mathcal G\notin E_A$, there is a point $w\notin P_j\cup U$ with (a)–(d). In which cluster is $w$?

- Not in $P_j$, by choice.
- Not in $A$: since $x\to y_j$, every point of $A$ has a successor in $P_j$, contradicting (a).

So $w\in P_c$ for some $c\ne j$. Now read off the arrows of $y_c$ in $\mathcal F$:

- $y_c\not\to y_j$: otherwise $w$ would have a successor in $P_j$, contradicting (a).
- $y_j\to y_c$: by (b) there is an arrow from $P_j$ to $P_c$, which is not allowed if $y_j\not\to y_c$.
- $y_c\to y_c$: by (c) there is an arrow inside $P_c$.
- For $i\notin\{j,c\}$: by (d) there are arrows $w\to u_i$ and $u_i\to w$ between $P_c$ and $P_i$, so $y_c\to y_i$ and $y_i\to y_c$.

So $y_c$ is a host for $y_j$, contradicting (S2). **Q.E.D.**

In words: a small set $P$ leaves many points that send no arrow into it. In a random frame these points have every possible pattern of other arrows. They all have to live in clusters that are allowed to have no arrow into $P_j$, and the richest of them force such a cluster to have all its other arrows.

### Lemma B: not all clusters are large

**Lemma B.** Assume (S1). Let $E_B$ be the event that there are disjoint sets $S_1,\dots,S_m$, each of exactly $k_0$ points, with no arrow from $S_i$ to $S_j$ whenever $y_i\not\to y_j$ (including $i=j$). Then $P(E_B)\le n^{-k_0/2}$.

*Proof.* There are at most $n^{mk_0}$ such tuples. Let $f\ge m+1$ be the number of absent arrows among the non-central points. For a fixed tuple, each absent arrow $y_i\not\to y_j$ forbids $k_0^{2}$ arrows of $\mathcal G$, and these sets of arrows are disjoint for different $(i,j)$. So the tuple is as required with probability $q^{fk_0^{2}}$, and

$$
P(E_B)\le n^{mk_0}q^{fk_0^{2}}=q^{\,k_0(fk_0-mL)}.
$$

Now $fk_0\ge(m+1)\lambda L=\frac{2m+1}{2}L=mL+\frac L2$. Hence $P(E_B)\le q^{k_0L/2}=n^{-k_0/2}$. **Q.E.D.**

### Proof of the theorem

Suppose $\mathcal G\notin E_A\cup E_B$ has an $\mathcal F$-partition $(A,P_1,\dots,P_m)$. By Lemma A every $P_i$ has at least $k_0$ points. Choose $S_i\subseteq P_i$ with exactly $k_0$ points. If $y_i\not\to y_j$ there is no arrow from $P_i$ to $P_j$, so none from $S_i$ to $S_j$. Thus $\mathcal G\in E_B$, a contradiction. Therefore

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le P(E_A)+P(E_B).
$$

**Q.E.D.**

## Theorem 2: the subset version

The proof uses hypothesis (S2) only for one point at a time, and (S1) only for the clusters it is applied to. So it gives more.

**Theorem 2.** Let $\mathcal F$ be a frame with a central point and $m$ non-central points, and let $Y'$ be a non-empty set of $m'$ non-central points such that

- **(S1')** more than $m'$ of the possible arrows among the points of $Y'$ (loops included) are absent, and
- **(S2')** no point of $Y'$ has a host.

Then $\mathcal F$-partitions almost surely do not exist, with the same bound as in the theorem above.

*Proof.* The second part of the proof of Lemma A takes a cluster $P_j$ with fewer than $k_0$ points and produces a host for $y_j$; nothing else about $\mathcal F$ is used. So outside $E_A$, every cluster $P_y$ with $y\in Y'$ has at least $k_0$ points. Choose $S_y\subseteq P_y$ with exactly $k_0$ points for $y\in Y'$. As in Lemma B, the probability that there are $m'$ disjoint sets of $k_0$ points with no arrow from $S_y$ to $S_{y'}$ whenever $y\not\to y'$ is at most

$$
n^{m'k_0}q^{fk_0^{2}}=q^{\,k_0(fk_0-m'L)},
$$

where $f\ge m'+1$ is the number of absent arrows among the points of $Y'$. Now $fk_0\ge(m'+1)\frac{2m+1}{2m+2}L\ge m'L+\frac L2$, because $(m'+1)(2m+1)\ge(2m'+1)(m+1)$ is the same as $m\ge m'$. So the probability is at most $n^{-k_0/2}$. **Q.E.D.**

The theorem above is the case $Y'=$ all non-central points. The subset version allows the frame to have hosts, as long as some set of points without hosts is already too sparse. It adds nothing at three and four points, and settles 9 further five-point frames (`five-point-open.md`).

## What the theorem covers

`CentralFrames` in `../java` checks (S1) and (S2) (method `sparse`). Among the frames up to relabelling:

| Points | Classes | (S1) and (S2) hold | of these, not already absent by kernel or transfer |
|---|---|---|---|
| 3 | 10 | 3: patterns 0 ($K_3$), 1 ($K_5$), 2 ($K_4$) | 1: $K_5$ |
| 4 | 104 | 71 | **18** |
| 5 | 3044 | 2705 | 361 |

**The 18 four-point frames** are exactly the "fast decayers" of `four-point-frames.md`, found there numerically:

20, 21, 28, 29, 73, 82, 83, 89, 98, 99, 105, 113, 115, 121, 211, 214, 285, 309.

Earlier results that are special cases:

- $K_5$ (`one-loop-frame-proof.md`), with a better rate than the $O((\log n)^3/n)$ proved there.
- Frame 20 (`frame-20-proof.md`) and frame 98 $=C_3$.
- Theorem 1 of `cycle-frames-proof.md`: a loopless oriented graph on $m\ge3$ points has at least $m+\binom m2\ge m+1$ absent arrows, and no host, because a host has a loop.

**Corollary (18 independent axioms from four points).** None of the 18 frames has a kernel or maps onto $K_5$ or $K_9$. Since the 3-point classification is complete, none of them has a smaller absent image, so all 18 are minimal absent frames. By Corollary 2 of `frame-20-proof.md` (Proposition 4.4 of Goranko 2020), each $\chi_{\mathcal F}$ is in $ML^{as}\setminus ML^{r}$ and does not follow from $ML^{r}$ together with the formulae of all other frames that are not images of $\mathcal F$.

**What remained open at four points.** Seven frames. Frames 93 and 107 have since been proved absent in `host-frames-proof.md`, and 311 and 371 in `critical-frames-proof.md`, so three are open now.

| Frames | Which hypothesis fails | Numerics (`four-point-frames.md`) |
|---|---|---|
| 93, 107 (now proved absent) | (S2): $y_1$ is a host | decay like $(\log n)^2/n$ and $1/\sqrt{\log n}$, with one large and one small $y$-cluster |
| 311, 371 (now proved absent) | (S1): exactly $m=3$ absent arrows | slow oscillating decay |
| 215, 221 | (S1): exactly 3 absent arrows | growing expectation |
| 319 | (S1): only 2 absent arrows | growing expectation |

At five points, with `host-frames-proof.md` and `critical-frames-proof.md` taken into account, 89 of 3044 classes remain open (80 have a host). Of the 361 five-point frames that are absent by this theorem and not by kernel or transfer, 311 are certainly minimal. The other 50 map onto one of the three open 4-point frames, so they are minimal unless that frame turns out to be absent.

## Remarks

**Both hypotheses are sharp in the following sense.**

- *(S1).* With exactly $m$ absent arrows the theorem fails as stated: $K_6$ and $K_9$ ($m=2$, two absent arrows, no host) are absent, but only at rate $1/\log n$, and Lemma B breaks down because sets of size about $L$ with the required missing arrows do exist with probability of order $1/\log n$. The 2-point kernel frame has $m=1$ and one absent arrow. The frames 311 and 371 are the 4-point cases. These are the "critical" frames, and they need the Poisson technique of `pattern-6-frame-proof.md`.
- *(S2).* A host really does allow a small cluster. The present frames of pattern 10 and 11 have one ($y_2$ is a host for $y_1$), and the construction in `existence-proof.md` makes $P_1$ a single point with the host's cluster as the set of points that send no arrow to it. Frame 91 (present) and frames 93 and 107 (slow decay with a tiny cluster) are the 4-point examples.

**Probability, not expectation.** Frames 27 (arrows 11 12 21 22), 31 and 283 satisfy (S1) and (S2), so their partitions are almost surely absent, yet their first-moment sums *grow*. For frame 27 at $p=\tfrac12$, $\log_{10}$ of the sum is $1.2$, $1.6$, $1.9$ at $n=40,80,160$, which is about $n/2$. There is no contradiction, and the example shows what Lemma A is doing. Take a single point $v$ without a loop as $P_3$. Put the points with an arrow to $v$ into $A$, and split the points with no arrow to or from $v$ between $P_1$ and $P_2$ in any way. Counting these with their probabilities gives about $nq\,(p+2q^{2})^{n}$, which is $n/2$ for $p=\tfrac12$: the factor $2$ is the free choice between $P_1$ and $P_2$. But such a partition exists only if no point has "no arrow to $v$, but an arrow from $v$", which has probability $(1-pq)^{n}$. Those are exactly the points of Lemma A, and frame 27 has no host for them. The proof above never counts partitions; it uses two events about sets of points, so it is not misled by the count.

**The bound is asymptotic.** For $p=\tfrac12$ the right-hand side drops below $1$ only for $n$ beyond about $10^{40}$ ($m=2$), $10^{60}$ ($m=3$) and $10^{80}$ ($m=4$), because Lemma A trades $\exp(-n^{1/(2m+2)})$ against $n^{k_0}$. For the 18 four-point frames the exact first-moment sums in `four-point-frames.md` are below $10^{-14}$ already at $n=10^{3}$.

**Checks.**

- No frame with at most 5 points satisfies both this theorem and the anchor construction (Lemma 2 of `four-point-frames.md`), which would give opposite conclusions. This is a unit test (`CentralFramesTest`).
- The criterion selects exactly the 18 frames with fast numerical decay among the 25 that were open, and none of the 7 with slow decay or growth.
- For the three covered 3-point frames the conclusion agrees with the existing proofs.

**What the proof rests on.** Only the definition of an $\mathcal F$-partition and independence of the arrows. No estimate of the number of partitions and none of the earlier notes are used.

## Toward the general rule

Lemma A is the first half of a general principle: *a cluster can be small only if the frame provides somewhere for the points that miss it to go.* A host is the simplest such provision. Frames 93 and 107 show what happens next: the host's cluster becomes large, one cluster becomes tiny, and the remaining clusters have to be analysed again relative to these. Iterating Lemma A with "tiny" and "large" clusters fixed in advance, and replacing Lemma B by the Poisson estimates in the critical case, is the natural route to the general small/big rule discussed in `four-point-frames.md`. For frames 93 and 107 themselves a shortcut works, merging the host's cluster into the central one: see `host-frames-proof.md`.
