# Four-point frames

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This is the second of three documents that follow the work through the frame sizes; it comes after [three-point-frames.md](three-point-frames.md) and before [five-point-frames.md](five-point-frames.md). Statements are numbered globally and each has its own file, with its proof, in [statements/](statements/README.md).*

## Setting

A 4-point frame with central point $x$ has points $x,y_1,y_2,y_3$. The arrows to and from $x$ are fixed (including the loop at $x$), and the 9 possible arrows among $y_1,y_2,y_3$ are free. That gives $2^9=512$ frames, which fall into **104 classes** up to relabelling $y_1,y_2,y_3$.

In `java/`, `CentralFrames` encodes such a frame as an integer: bit $3(i-1)+(j-1)$ is the arrow $y_i\to y_j$. Each class is listed by its smallest code. In the tables below, a frame is also written by its arrows among the $y$'s: "13 22" means $y_1\to y_3$ and a loop at $y_2$, and nothing else among the $y$'s. For 3-point frames the same encoding gives the "pattern" numbers used so far.

As before, $\mathcal F$-partitions are the preimages of onto p-morphisms $\mathcal G\to\mathcal F$ (Definition 3.31). Random frames have $n$ points, with each of the $n^2$ arrows present independently with probability $p$, and $q=1-p$. The numerics use $p=\tfrac12$.

## The answer

For $p=\tfrac12$ all 104 classes are settled: **92 are absent and 12 are present**. `CentralFrames` applies the rules in the order of the table and gives each class the first that fits.

| Rule | Status in the classifier | Classes | Statement |
|---|---|---|---|
| the frame has a kernel | KERNEL (absent) | 47 | [Theorem 3](statements/003-frames-with-kernel.md) |
| it maps onto a smaller absent frame | TRANSFER (absent, redundant axiom) | 23 | [Lemma 9](statements/009-transfer-down.md) |
| sparse-frame theorem | SPARSE (absent) | 18 | [Theorem 17](statements/017-sparse-frames.md) |
| a merged host | MERGED (absent) | 2 | [Theorem 25](statements/025-merged-hosts.md) |
| a critical cycle | CYCLE (absent) | 2 | [Theorem 27](statements/027-critical-cycles.md) |
| anchor construction | ANCHOR (present) | 9 | [Lemma 10](statements/010-anchor-construction.md) |
| seed theorems | SEED (present) | 2 | [Theorem 39](statements/039-in-seeds.md), [Theorem 41](statements/041-out-seed.md) |
| second moment for frame 215 | MOMENT (present) | 1 | [Theorem 45](statements/045-frame-215-present.md) |

The 23 TRANSFER frames have no kernel but map onto $K_5$ or $K_9$. The 22 frames with status SPARSE, MERGED or CYCLE have no smaller absent image; they are the **new independent axioms** from four points.

Two of the present frames are proved for a restricted range of $p$ that includes $\tfrac12$: frame 221 for $p<0.9313$ and frame 215 for $p<0.7485$. For larger $p$ both have no limiting probability; see [five-point-frames.md](five-point-frames.md) and [classification.md](classification.md).

![The 104 four-point frames](four-point-frames.svg)

## Two lemmas that carry over from three points

- [Lemma 9](statements/009-transfer-down.md) (transfer down): a frame that maps p-morphically onto an absent frame is absent, and its formula follows from that of the image. So only frames without an absent image can give new axioms.
- [Lemma 10](statements/010-anchor-construction.md) (anchor construction): if some points of the frame can be realised as single points, and for every pattern of arrows into those points there is a large cluster to receive the points with that pattern, the frame is present. This generalises [Theorem 8](statements/008-three-point-present.md).

After these two lemmas and the kernel theorem, 25 of the 104 classes were open.

## Which absent frames give new axioms

- [Theorem 11](statements/011-independence-of-axioms.md): the formula of a frame with a central point does not follow from $ML^{r}$ together with the formulae of all frames that are not its images. This is Proposition 4.4 of Goranko (2020), reproved.
- [Corollary 12](statements/012-minimal-absent-frames.md): so an absent frame gives an axiom independent of the others exactly when it has no smaller absent image. Such frames are called **minimal absent**.

## Numerics for the 25 frames that were open

These computations were done before the theorems below and led to them. They are kept because they show what the first-moment sum looks like in each case.

Two new programs in `java/` compute the first-moment sum $\sum\Psi_{\mathcal F}$ at $p=\tfrac12$:

- `FullSum` evaluates all $\binom{n-1}{3}$ cluster-size combinations in log space (practical to $n\approx 3000$). It records the dominant combination $[k_x,k_1,k_2,k_3]$, which shows which clusters are large.
- `TruncatedSum` is a log-space version of `LargeN`. It keeps the three non-central clusters below $2\log_2 n+20$, which is valid when they are small in the dominant terms, and runs up to $n=10^{100}$.

Frames with identical rows from $n=10^9$ on are grouped; they share the same dominant structure.

**(a) 18 frames: fast decay.** In the dominant terms all three $y$-clusters have logarithmic size (6 or 7 points at $n=1600$), and $\log_{10}E$ falls at least as fast as $-c(\log n)^2$, the same behaviour as pattern 1 ($K_5$).

| Frames (code: arrows) | $n=10^3$ | $10^6$ | $10^{12}$ | $10^{30}$ |
|---|---|---|---|---|
| 20: 13 22 | $-50.4$ | $-272$ | $-1369$ | $-10200$ |
| 21: 11 13 22 · 28: 13 21 22 · 82: 12 22 31 | $-39.2$ | $-208$ | $-1035$ | $-7674$ |
| 98: 12 23 31 | $-39.9$ | $-212$ | $-1041$ | $-7697$ |
| 73: 11 21 31 | $-36.7$ | $-202$ | $-1022$ | $-7636$ |
| 113: 11 22 23 31 | $-28.5$ | $-145$ | $-702$ | $-5149$ |
| 99: 11 12 23 31 · 105: 11 21 23 31 | $-26.7$ | $-142$ | $-694$ | $-5132$ |
| 29: 11 13 21 22 · 83: 11 12 22 31 · 89: 11 21 22 31 | $-25.9$ | $-138$ | $-689$ | $-5110$ |
| 214: 12 13 22 31 32 · 285: 11 13 21 22 33 · 309: 11 13 22 23 33 | $-15.6$ | $-74.6$ | $-357$ | $-2585$ |
| 115: 11 12 22 23 31 · 121: 11 21 22 23 31 · 211: 11 12 22 31 32 | $-14.2$ | $-72.0$ | $-349$ | $-2568$ |

Values are $\log_{10}$ of the first-moment sum. The 3-frame groups agree to all printed digits only from about $n=10^9$; at $n=10^3$ they differ in the first decimal, and the value shown is for the first frame listed.

**All 18 are now proved absent** by the sparse-frame theorem ([Theorem 17](statements/017-sparse-frames.md)). (Frame 20 was first proved in [Theorem 13](statements/013-frame-20-absent.md) and frame 98, the directed 3-cycle $C_3$, in [Theorem 14](statements/014-cycle-frames-absent.md).) They are minimal absent frames, so by [Corollary 12](statements/012-minimal-absent-frames.md) each $\chi_{\mathcal F}$ is a **new axiom**, independent of $ML^r$ and of the formulae of all frames that are not its images. Four of them (20, 21, 28, 29) have no image with two or three points at all (their only proper image is the single reflexive point).

**(b) 2 frames: slow, kernel-like decay.** Both are now **proved absent** in [Theorem 27](statements/027-critical-cycles.md), with rate $(\log n)^{-3/2}$. Frames 311 (11 12 13 22 23 33) and 371 (11 12 22 23 31 33) give identical values: $\log_{10}E = -2.15,\ -2.98,\ -4.24,\ -3.83,\ -4.57,\ -6.72,\ -7.08$ at $n=10^3, 10^6, 10^{12}, 10^{18}, 10^{30}, 10^{50}, 10^{100}$. All clusters are small. The non-monotone values are the same oscillation as for patterns 6 and 9, which is handled by the Poisson sums of [Lemma 2](statements/002-poisson-sum.md).

**(c) 2 frames with a big cluster and a singleton or small set: both decay.** Both are now **proved absent** in [Theorem 25](statements/025-merged-hosts.md); the heuristics below are what that proof makes rigorous. In frames 93 (11 13 21 22 31) and 107 (11 12 21 23 31), the dominant terms have $x$ and $y_1$ of linear size, so neither `TruncatedSum` (all $y$-clusters small) nor `FullSum` (too slow beyond $n\approx 3000$) is enough. `HybridSum` lets clusters $0$ and $y_1$ take all sizes and enumerates $y_2,y_3$ up to $2\log_2 n+20$. The sum over $k_1$ is exact for the 2000 values at each end and uses the trapezoid rule around the single interior peak, since the terms are log-concave in $k_1$. It reproduces `FullSum` to 4 decimals at $n=300$ to $4500$ and is reliable to about $n=10^{13}$ in double precision.

| $\log_{10}n$ | 3.5 | 4 | 5 | 6 | 8 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|
| frame 93 | $-2.73$ | $-3.17$ | $-4.06$ | $-4.93$ | $-6.65$ | $-8.80$ | $-10.07$ | $-10.78$ | $-11.38$ |
| frame 107 | $-1.298$ | $-1.414$ | $-1.557$ | $-1.636$ | $-1.603$ | $-1.865$ | $-2.307$ | $-2.292$ | $-1.905$ |
| model $M(n)$ for 107 | $-1.298$ | $-1.414$ | $-1.557$ | $-1.636$ | $-1.603$ | $-1.865$ | $-2.307$ | $-2.292$ | $-1.906$ |

*Frame 93* falls by about $0.9$ per decade, so $E\approx n^{-0.9}$. That fits the count: a looped singleton $v$ for $y_2$ ($n$ choices), $x$ = the predecessors of $v$, $y_1$ = the rest, and a kernel-like $y_3$-cluster $T$ of size $k\approx\log_2 n$ with no arrows to or from $v$ (cost $4^{-k}\approx n^{-2}$ up to logarithms). So $E\approx n\cdot 4^{-k}\cdot\pi(k;u_k)$, which is about $(\log n)^2/n$. **Very likely tends to $0$.**

*Frame 107* does not decay like a power of $n$. It oscillates, slowly drifting down, like the kernel count itself. A first heuristic ($n^{-0.415}$, assuming a fixed pair for $y_3$) was wrong: the dominant $y_3$-cluster grows with $n$ (2 points up to $n\approx10^5$, then 3, then 4 from $n\approx10^{12}$). The correct structure is **a kernel inside a kernel**:

- $U$ = the $y_2$-cluster, of size $k\approx\log_2 n$, is a kernel of $\mathcal G$ minus $W$. It is independent, and every point of $x\cup y_1$ has an arrow into it.
- $W$ = the $y_3$-cluster, of size $w\approx\log_2\log_2 n$, is a kernel of $\mathcal G[U\cup W]$. It is independent, every point of $U$ has an arrow into $W$, and $W$ has no arrows into $U$.
- $y_1$ = the points outside $U\cup W$ with no arrow into $W$, and $x$ = the rest.

Counting exactly these configurations gives, with $u_k=n2^{-k}$ and $\pi(k;u)=u^ke^{-u}/k!$,

$$
M(n)=\sum_{k}\pi(k;u_k)\;\sum_{w}\frac{(u_k2^{-w})^{w}\,(1-2^{-w})^{k}}{w!} .
$$

The first factor is the kernel term from [Theorem 1](statements/001-no-kernels.md). The inner sum is a second Poisson-type sum one scale down, at "size" $u_k\approx\log n$ instead of $n$. As the table shows, $M(n)$ agrees with the full expectation to 4 decimals. The inner sum stays between $0.1$ and $0.5$ for all $n$ checked, so

$$
E[X^n_{107}]\approx M(n)\le C\sum_k\pi(k;u_k)=O\!\left(\frac{1}{\sqrt{\log n}}\right)\longrightarrow 0
$$

by [Lemma 2](statements/002-poisson-sum.md). The model alone continues the oscillation: $\log_{10}M=-3.20$, $-2.04$, $-3.26$ at $n=10^{20}$, $10^{30}$, $10^{50}$. **So frame 107's partitions almost surely do not exist, and frame 107 is another candidate new axiom.**

**(d) 3 frames: growing expectation.** Frames 215 (arrows 11 12 13 22 31 32), 221 (11 13 21 22 31 32) and 319 (11 12 13 21 22 23 33). For 215 and 221 all clusters are small and the sum grows roughly like $n^{1.9}$; for 319 it grows exponentially. A growing expectation decides nothing, as patterns 3, 7, 12 and 14 showed. All three turned out to be present, each for a different reason (below).

## Absence

**Frame 20, the first new axiom.** [Theorem 13](statements/013-frame-20-absent.md): frame 20 (arrows 13 22) is absent, by a direct bound on the expected number of partitions. It is now a case of the sparse-frame theorem.

**Cycle frames.** Let $C_m$ be a central point plus a directed cycle through $m$ other points.

- [Theorem 14](statements/014-cycle-frames-absent.md): $C_m$ is absent for $m\ge3$.
- [Theorem 15](statements/015-cycle-frame-images.md) determines all p-morphic images of $C_m$.
- [Corollary 16](statements/016-cycle-axioms.md): for odd primes $m$ the frames $C_m$ are minimal absent, so their formulae are infinitely many independent axioms. (The family $F_n$ of Proposition 4.7 in Goranko 2020 appears not to be independent, since each $F_n$ has a kernel; see the README.)

**Hosts and the sparse-frame theorem.** A non-central point $c$ is a **host** for $y$ if $c$ has no arrow to $y$ and every other arrow between $c$ and the non-central points is present. A point without a host cannot have a small cluster:

- [Lemma 18](statements/018-no-small-clusters.md): outside an event of negligible probability, in every partition the cluster of a point without a host has at least $k_0=\lceil\lambda L\rceil$ points, $\lambda=\frac{2m+1}{2m+2}$.
- [Lemma 19](statements/019-not-all-large.md): with more missing arrows than points, not all clusters can be that large.
- [Theorem 17](statements/017-sparse-frames.md) (the sparse-frame theorem): a frame with more than $m$ missing arrows among its $m$ non-central points and no host is absent. The bound is on the *probability* of a partition; the expected number can still grow.
- [Corollary 20](statements/020-eighteen-axioms.md): this settles the 18 "fast decayers" of the numerics, and all 18 are minimal absent.

**Merging the host into the centre.** Frames 93 and 107 have a host.

- [Lemma 21](statements/021-merging-clusters.md): unions of clusters inherit some of the conditions of a partition.
- [Proposition 22](statements/022-pairs-of-sets.md): three kinds of pairs of sets almost surely do not exist. Two are what the proofs for $K_5$ and $K_9$ really show; the third is [Theorem 23](statements/023-nested-kernels.md), *nested kernels* (a kernel inside the set that another kernel fails to dominate), which needs [Lemma 24](statements/024-inner-sum.md).
- [Theorem 25](statements/025-merged-hosts.md): a frame in which two sets of points form such a pair is absent. [Corollary 26](statements/026-frames-93-107.md): frames 93 and 107 are minimal absent.

**Critical cycles.** Frames 311 and 371 have exactly as many missing arrows as points, arranged in a cycle.

- [Theorem 27](statements/027-critical-cycles.md): such frames are absent, with probability $O((\log n)^{-3/2})$. The count is of the same critical kind as for $K_9$: polynomial factors decide.
- [Corollary 28](statements/028-frames-311-371.md): frames 311 and 371 are minimal absent.

## Presence

After the absence results three frames were open: 215, 221 and 319, the ones with a growing first-moment sum.

**Frame 221.** [Lemma 31](statements/031-frame-221-partitions.md) describes its partitions: one independent set $S$ determines everything. [Theorem 32](statements/032-frame-221-present.md): frame 221 is present for $p<1-1/e$, because an independent set of the right size exists ([Lemma 33](statements/033-independent-sets-exist.md)) and a given one works with probability near $1$ ([Lemma 34](statements/034-frame-221-given-set.md)). The restriction on $p$ is relaxed to $p<0.9313$ in [Theorem 55](statements/055-frame-221-every-p.md).

**Frame 319.** [Lemma 35](statements/035-frame-319-partitions.md) describes its partitions. [Theorem 36](statements/036-frame-319-present.md): frame 319 is present for every $p$, by a construction in five stages. The one stage that is more than a union bound is [Lemma 37](statements/037-covering.md), which finds a few points that cover a small set; it is reused in [Theorem 58](statements/058-anchored-out-seed.md) and [Theorem 61](statements/061-frame-40703-present.md).

**The seed theorems.** The two proofs are stated for general frames.

- [Lemma 38](statements/038-set-equations.md): a cover is a partition exactly when $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every point $t$ of the frame. Here $Z(X)$ is the set of points that send no arrow into $X$ and $N_t$ the set of points of the frame with no arrow to $t$. All later arguments read a frame through these equations.
- [Theorem 39](statements/039-in-seeds.md) (in-seeds, with the construction in [Lemma 40](statements/040-in-seeds-construction.md)), [Theorem 41](statements/041-out-seed.md) (an out-seed), [Theorem 42](statements/042-forests.md) (forests, with [Lemma 43](statements/043-forests-construction.md)) and [Theorem 44](statements/044-precise-link.md) (one link of precise size).

`CentralFrames.seed` checks the hypotheses of the four theorems; the classifier applies them after the anchor construction (status SEED).

| Points | Classes satisfying Theorem 39, 41, 42 or 44 | of these, not already present by anchors |
|---|---|---|
| 3 | 3 | 0 |
| 4 | 8 | 2: frames 221 (Theorem 39) and 319 (Theorem 41) |
| 5 | 19 | 10 |

- For the frames already known to be present, the theorems give a second construction, with seeds of about $L$ points where the anchor construction uses single points.
- The ten new 5-point frames have the codes 30651, 30655, 30703, 49135 ([Theorem 39](statements/039-in-seeds.md)), 36863, 40959 ([Theorem 41](statements/041-out-seed.md)), 30587, 30685, 48637 ([Theorem 42](statements/042-forests.md)) and 48623 ([Theorem 44](statements/044-precise-link.md)). After this, 79 of the 3044 five-point classes were open; [five-point-frames.md](five-point-frames.md) brings this down to none open, with 4 oscillating.
- No frame with at most 5 points satisfies one of the four theorems and also the hypotheses of one of the absence results (kernel, sparse, merged, critical cycle), and none is classified absent by transfer. This is a unit test.

**Frame 215.** Frame 215 has no host and only three missing arrows, so none of the theorems above applies.

- [Lemma 29](statements/029-frame-215-determined.md): a 215-partition is determined by one independent set, called *suitable*.
- [Proposition 30](statements/030-frame-215-expectation.md): the exact expected number $E[Y_n]$ of suitable sets. It is below $1$ up to about $n=2^{18}$ and then grows without bound.

| Statement | Status |
|---|---|
| A frame has a 215-partition iff it has a *suitable* independent set ([Lemma 29](statements/029-frame-215-determined.md)) | **proved**; also checked against brute force on 3000 random frames |
| The expected number $E[Y_n]$ of suitable sets is given by an explicit sum ([Proposition 30](statements/030-frame-215-expectation.md)) | **proved** |
| $P(\text{a 215-partition exists})\le E[Y_n]$. For $p=\tfrac12$ the sum is at most $0.06$ at $n=2^{5},\dots,2^{10}$ and $0.25$ at $n=2^{16}$ | **proved** (the numbers are computed from the sum, at powers of 2) |
| In simulation, $P(\text{partition})$ agrees with $E[Y_n]$: about $2$–$5\%$ for $n=16,\dots,1024$ | **simulation**, 1500–2000 frames per size (60 frames at $n=2048$: 6 with a partition) |
| $E[Y_n]\to\infty$, roughly like $n^{0.7}$ to $n$ divided by a power of $\log n$ | **computed** up to $n=2^{100}$, with a heuristic derivation |
| Frame 215 is present for $p=\tfrac12$: $P(\text{partition})\to1$ ([Theorem 45](statements/045-frame-215-present.md)) | **proved**, by a second-moment argument |

So frame 215 is **present**, but in a way no other frame so far is. At $n=1000$ about one random frame in twenty has a 215-partition. The probability should pass $\tfrac12$ only around $n\approx2^{18}$ and approach $1$ beyond $n\approx2^{25}$. No simulation can reach those sizes.

- [Theorem 45](statements/045-frame-215-present.md): for $p=\tfrac12$ frame 215 is present. The proof is a second moment for the number of suitable sets of prescribed sizes: [Lemma 46](statements/046-frame-215-first-moment.md) (the expected number tends to infinity), [Lemma 47](statements/047-pairs-of-independent-sets.md) (pairs of independent sets), [Lemma 48](statements/048-frame-215-few-common.md) (two sets that share few points) and [Lemma 49](statements/049-frame-215-many-common.md) (two sets that share many points).

| | 215 | 221 | 319 |
|---|---|---|---|
| absent arrows among $y_1,y_2,y_3$ | 3 | 3 | 2 |
| host | no | yes | no |
| cluster of $y_3$ | independent, nearly maximal | independent, nearly maximal | receives arrows from all |
| expected number of reduced configurations | $\to\infty$ slowly, below $1$ up to $n\approx2^{18}$ | $\approx n^{1.9}$ | super-polynomial |
| is there a regime where a fixed candidate works with probability near $1$? | no | yes | yes |
| seen in simulation | rarely | from $n\approx100$ always | from $n\approx48$ always |
| proof of presence | second moment ([Theorem 45](statements/045-frame-215-present.md), $p=\tfrac12$) | **[Theorem 32](statements/032-frame-221-present.md)** ($p<1-1/e$; $p<0.9313$ by [Theorem 55](statements/055-frame-221-every-p.md)) | **[Theorem 36](statements/036-frame-319-present.md)** |

So all three are present, and frame 215 is the extreme case. The last row of the table is the real difference. For 221 and 319 one can choose the sizes so that everything forced by the first cluster is typical, and then existence follows from a simple count. For frame 215 this is impossible: its cluster $P_2$ must receive an arrow from every point, which needs about $L$ points, and at the same time miss at least $L$ points, which needs fewer than $L-\log_{1/q}L$. Any partition has to pay for this with an event whose probability is a negative power of $n$, and that is why its second moment is genuinely harder ([Theorem 45](statements/045-frame-215-present.md)).

## What four points showed

- **The four-point classification is complete for $p=\tfrac12$**: 92 frames absent, 12 present (two of them with a restriction on $p$ that includes $p=\tfrac12$: frame 221 for $p<0.9313$ and frame 215 for $p<0.7485$, see [Theorem 52](statements/052-type-e.md)).
- **A new kind of present frame.** The nine present 4-point frames found first all come from the anchor construction, with clusters that are single points or large. In frame 215 all three clusters have about $\log_2n$ points, and no choice of sizes makes the forced sets typical: every suitable set pays for an event of probability $n^{-c}$.
- **Numerics can mislead in both directions.** Patterns 3, 7, 12 and 14 have a growing first-moment sum and are absent. Frame 215 has a growing first-moment sum for a reason that says little about existence, a probability of a few percent at every size that can be simulated, and is nevertheless present.
- **The right count.** The useful quantity is not the number of partitions but the number of configurations after everything forced has been removed: here the good sets.
- **The method carries over.** The scheme of the proof for frame 215 (count the seed sets, bound pairs with few common points crudely, dispose of the rest by counting) does not depend on the particular frame. At five points it is used again in Theorems [52](statements/052-type-e.md), [59](statements/059-chains.md), [62](statements/062-frames-30639-16239-present.md) and [64](statements/064-anchor-with-seed.md).
- **The answer depends on $p$**, and for some $p$ there is none ([Theorem 52](statements/052-type-e.md)).
- **The axioms.** For $p=\tfrac12$, $\chi_{215}$ is not an axiom of $ML^{as}$, although it is valid in about $95\%$ of all frames with $1000$ points.

## Reproducing

```sh
cd java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 4             # classification
java -cp target/classes com.corbalab.thesis.CentralFrames 4 all         # every class with its status
java -cp target/classes com.corbalab.thesis.FullSum open 50 200 800     # full first-moment sums (minutes)
java -cp target/classes com.corbalab.thesis.TruncatedSum 4 20 3 6 12 30 # log10 E for n = 10^3, 10^6, ...
java -cp target/classes com.corbalab.thesis.HybridSum 4 107 1 4 6 8 10 13
java -cp target/classes com.corbalab.thesis.OpenFrameSearch 221 128 500 # simulation for frame 221
python3 ../thesis/scripts/frame215_expected.py                          # E[Y_n] for frame 215
python3 ../thesis/scripts/frames_overview_svg.py 4 /tmp/classes4.txt ../thesis/four-point-frames.svg
```
