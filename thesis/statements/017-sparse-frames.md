# Theorem 17: The sparse-frame theorem

*Formerly Theorem of sparse-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

$\mathcal F$ is a finite frame with a central point $x$ and $m\ge1$ other points $y_1,\dots,y_m$, called *non-central*. We write $y_i\to y_j$ if the arrow is present in $\mathcal F$ and $y_i\not\to y_j$ if not; $i=j$ is the loop.

A random frame $\mathcal G$ has $n$ points and each of the $n^{2}$ arrows independently with probability $p$; $q=1-p$ and $L=\log_{1/q}n$. An $\mathcal F$-partition of $\mathcal G$ consists of non-empty clusters $A$ (for $x$) and $P_1,\dots,P_m$ covering $\mathcal G$ such that for all points $s,t$ of $\mathcal F$: if $s\to t$, every point of the cluster of $s$ has a successor in the cluster of $t$; if $s\not\to t$, there is no arrow from the cluster of $s$ to the cluster of $t$ (Definition 3.31 of the thesis).

**Definition.** A non-central point $c$ is a **host** (for $y_j$) if $c\ne y_j$, the arrow $c\to y_j$ is absent, and every other arrow between $c$ and the non-central points is present: $c\to y_i$ for all $y_i\ne y_j$ (including the loop at $c$), and $y_i\to c$ for all $i$ (including $y_j\to c$).

So a host is a non-central point that misses exactly one of its $2m-1$ possible arrows to and from non-central points, and the missing one leads *out* of it.

### The theorem

**Theorem 17.** Let $\mathcal F$ be a frame with a central point and $m$ non-central points such that

- **(S1)** at least $m+1$ of the $m^{2}$ possible arrows among the non-central points (loops included) are absent, and
- **(S2)** $\mathcal F$ has no host.

Put $\lambda=\frac{2m+1}{2m+2}$ and $k_0=\lceil\lambda L\rceil$. Then for every fixed $0<p<1$ and all sufficiently large $n$,

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{k_0+m}\exp\!\Big(-\tfrac12\,p^{2m}\,n^{\frac{1}{2m+2}}\Big)+n^{-k_0/2}.
$$

The first term tends to $0$ faster than any power of $n$; the second is $e^{-c(\log n)^{2}}$. So $\mathcal F$-partitions almost surely do not exist and $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$.

Note that the theorem bounds the **probability** that a partition exists. It does not say that the expected number of partitions tends to $0$, and that can be false (see the remarks).

The proof has two parts. [Lemma 18](018-no-small-clusters.md) says that without a host no cluster can be small. [Lemma 19](019-not-all-large.md) says that with (S1) the clusters cannot all be large.

### Proof

Let $E_A$ be the event of [Lemma 18](018-no-small-clusters.md) and $E_B$ the event of [Lemma 19](019-not-all-large.md); the two lemmas bound their probabilities by the two terms of the theorem. Suppose $\mathcal G\notin E_A\cup E_B$ has an $\mathcal F$-partition $(A,P_1,\dots,P_m)$. By [Lemma 18](018-no-small-clusters.md) every $P_i$ has at least $k_0$ points. Choose $S_i\subseteq P_i$ with exactly $k_0$ points. If $y_i\not\to y_j$ there is no arrow from $P_i$ to $P_j$, so none from $S_i$ to $S_j$. Thus $\mathcal G\in E_B$, a contradiction. Therefore

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le P(E_A)+P(E_B).
$$

**Q.E.D.**

## Remarks and checks

**Both hypotheses are sharp in the following sense.**

- *(S1).* With exactly $m$ absent arrows the proof and the rate fail: $K_6$ and $K_9$ ($m=2$, two absent arrows, no host) are absent, but only at rate $1/\log n$, and [Lemma 19](019-not-all-large.md) breaks down because sets of size about $L$ with the required missing arrows do exist with probability of order $1/\log n$. The 2-point kernel frame has $m=1$ and one absent arrow. The frames 311 and 371 are the 4-point cases. These are the "critical" frames, and they need the Poisson technique of [Theorem 6](006-pattern-6-absent.md).
- *(S2).* A host really does allow a small cluster. The present frames of pattern 10 and 11 have one ($y_2$ is a host for $y_1$), and the construction in [Theorem 8](008-three-point-present.md) makes $P_1$ a single point with the host's cluster as the set of points that send no arrow to it. Frame 91 (present) and frames 93 and 107 (slow decay with a tiny cluster; absent by [Theorem 25](025-merged-hosts.md)) are the 4-point examples.

**Probability, not expectation.** Frames 27 (arrows 11 12 21 22), 31 and 283 satisfy (S1) and (S2), so their partitions are almost surely absent, yet their first-moment sums *grow*. For frame 27 at $p=\tfrac12$, $\log_{10}$ of the sum is $1.2$, $1.6$, $1.9$ at $n=40,80,160$, which is about $n/2$. There is no contradiction, and the example shows what [Lemma 18](018-no-small-clusters.md) is doing. Take a single point $v$ without a loop as $P_3$. Put the points with an arrow to $v$ into $A$, and split the points with no arrow to or from $v$ between $P_1$ and $P_2$ in any way. Counting these with their probabilities gives about $nq\,(p+2q^{2})^{n}$, which is $n/2$ for $p=\tfrac12$: the factor $2$ is the free choice between $P_1$ and $P_2$. But such a partition exists only if no point has "no arrow to $v$, but an arrow from $v$", which has probability $(1-pq)^{n}$. Those are exactly the points of [Lemma 18](018-no-small-clusters.md), and frame 27 has no host for them. The proof above never counts partitions; it uses two events about sets of points, so it is not misled by the count.

**The bound is asymptotic.** For $p=\tfrac12$ the right-hand side drops below $1$ only for $n$ beyond about $10^{32}$ ($m=2$), $10^{51}$ ($m=3$) and $10^{73}$ ($m=4$) (recomputed in December 2026; before: $10^{40}$, $10^{60}$, $10^{80}$), because [Lemma 18](018-no-small-clusters.md) trades $\exp(-n^{1/(2m+2)})$ against $n^{k_0}$. For the 18 four-point frames the exact first-moment sums in `four-point-frames.md` are below $10^{-14}$ already at $n=10^{3}$.

**Checks.**

- No frame with at most 5 points satisfies both this theorem and the anchor construction ([Lemma 10](010-anchor-construction.md)), which would give opposite conclusions. This is a unit test (`CentralFramesTest`).
- The criterion selects exactly the 18 frames with fast numerical decay among the 25 that were open, and none of the 7 with slow decay or growth.
- For the three covered 3-point frames the conclusion agrees with the existing proofs.

**What the proof rests on.** Only the definition of an $\mathcal F$-partition and independence of the arrows. No estimate of the number of partitions and none of the earlier statements is used.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The proof is correct for every fixed $p$ and any number of non-central points. Precisions: "partition" is Definition 3.31 for an *onto* p-morphism (non-empty clusters are used in Lemma 18); that $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$ uses Theorem 3.30 of the thesis and its chain from partitions to $\chi_{\mathcal F}$, which this check did not cover. `CentralFrames.sparse` tests exactly (S1) and (S2); an independent implementation agreed on all frames with up to five points and all 291,968 six-point classes, and no frame it accepts satisfies a presence rule or is the image of a frame that does.
- *Lean: verified, with the explicit bound (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S017_bound`, `S017`, `S017_chi` (`Maths/Statements/S017.lean`, analysis in `Maths/Random/S017Sum.lean`), for 0 < p < 1. No error found; condition (c) of Lemma 18 is never used (it follows from (d)). Only the standard axioms; the Lean statement was read by the author.
