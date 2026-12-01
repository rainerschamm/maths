# Patterns among the axioms

*November 2026. An inspection of the irredundant axiom frames of [axioms.md](axioms.md) (the minimal absent frames) for regularities, at $p=\tfrac12$, with up to five non-central points. Proved: [Theorem 99](statements/099-frames-without-a-sink.md) and its strengthening [Theorem 102](statements/102-initial-components.md), which also explains most of section 3; joins in part ([Lemma 100](statements/100-join-lemma.md)). The rest are observations or conjectures, marked as such.*

Throughout, the frames have a central point $x$ and non-central points $y_1,\dots,y_k$. The **absent graph** of a frame is the digraph on $y_1,\dots,y_k$ whose arcs are the absent arrows $y_i\not\to y_j$ with $i\ne j$.

## 1. Proved: every frame that is not absent has a sink

A **sink** is a non-central point that receives an arrow from every non-central point, itself included. [Theorem 99](statements/099-frames-without-a-sink.md): a frame without a sink is absent, for every $p$. The proof is short and uses only the kernel theorem, the sparse-frame theorem, the critical-cycle theorem and $K_9$.

So the axioms fall into two kinds:

| Non-central points | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| axiom frames without a sink | 1 | 2 | 12 | 284 | 26,761 |
| axiom frames with a sink | 0 | 0 | 10 | 124 | 4,605 |

The first kind is explained by Theorem 99 together with minimality. More precisely (the corollary of Theorem 99, proved): with at least two non-central points, an axiom frame without a sink has a **strongly connected absent graph**, because a strong component that nothing enters would already give a smaller absent image. So the first kind consists exactly of the axiom frames with a strongly connected absent graph (12, 284, 26,761). The second kind is where the work is: every present, oscillating and open frame is of this kind too. With five non-central points, the axiom frames with sinks have one sink (3,906), two (695) or three (4).

Deleting a sink gives no pattern in either direction: there are frames whose sink-deleted frame is absent while the frame is present, and the other way round.

## 2. Conjecture: joins

If the absent graph is disconnected, with components $X_1,\dots,X_r$, then every arrow between different components is present, and the frame is the *join* of the frames $\mathcal F_{X_i}$ (the central point with the points of one component). Each $\mathcal F_{X_i}$ is an image of $\mathcal F$: send the other components to the central point. So if one part is absent, so is $\mathcal F$ ([Lemma 9](statements/009-transfer-down.md)).

**Observed:** in every case with at most five non-central points, the converse holds as far as it has been decided.

| Parts | Frame | Cases with 2, 3, 4, 5 non-central points |
|---|---|---|
| some part absent | absent | 2, 15, 211, 6,490 |
| all parts present | present | 1, 3, 15, 89 |
| all parts present | open before Theorem 101, now present | 0, 0, 0, 3 |
| oscillating and present | oscillating | 0, 0, 0, 4 |

**Conjecture (joins).** A join of present frames is present.

**What is proved** ([Lemma 100](statements/100-join-lemma.md), [Lemma 101](statements/101-three-joins-present.md)). The join of two present frames is present if one part has *plentiful small partitions* (a count of partitions with polylogarithmic clusters that is concentrated, as in every second-moment proof) and the other has *partitions that avoid any given small set of points*. The proof uses Harris's inequality: the conditions that tie the two parts together are all of the form "these arrows are present". This covers the frames proved present by a second moment over small configurations (215, 46973, 40699) and frames 5, 11 and 221, and it proves the three predictions below ([Theorem 101](statements/101-three-joins-present.md)). What it does not cover is a part that is present only through the anchor construction, with a single-point cluster and a host cluster of about $n/2$ points; that is the remaining gap.

It would explain why no axiom frame has a disconnected absent graph (this holds for all 31,836 axiom frames with up to five non-central points). It predicted that the three open six-point classes 16121789, 16121823 and 16244669 are present, and this is now proved (Theorem 101). In each of them one part is a frame with two non-central points, one of which has a host (codes 5 and 11, both anchor frames), and the other is frame 215 (in 16121789 and 16121823) or frame 221 (in 16244669), with three non-central points. The prediction is for $p=\tfrac12$ (frame 215 is proved present only for $p<0.7485$). Their anchor parts are not joined through the anchor construction (a single-point cluster would have to receive arrows from every point of the other part's clusters, at a cost $p$ per point) but through seed partitions with clusters of about $\log n$ points, which frames 5 and 11 also have.

## 3. Converses: mostly explained

The **converse** of a frame reverses all arrows. Being absent is not closed under converse: among the absent frames that are not axiom frames, 6 of 70, 54 of 2,558 and 539 of 259,887 (three, four and five non-central points) have a converse that is not absent. But **the converse of every axiom frame is absent** (1, 2, 22, 408 and 31,403 cases), though often not minimal:

| Non-central points | converse is the same class | converse is an axiom frame | converse absent, not an axiom frame | converse not absent |
|---|---|---|---|---|
| 2 | 2 | 0 | 0 | 0 |
| 3 | 9 | 4 | 9 | 0 |
| 4 | 60 | 104 | 244 | 0 |
| 5 | 883 | 8,516 | 22,004 | 0 |

**Why, for almost all of them** ([Theorem 102](statements/102-initial-components.md), proved). The converse of a frame has a sink exactly when the frame has a *source* (a non-central point with arrows to all non-central points, itself included). So the converse of a frame without a source has no sink and is absent by Theorem 99. More generally, it is absent if some terminal strong component of the absent graph is not a single source. This explains 1, 2, 20, 394 and 31,136 of the axiom frames with 1 to 5 non-central points; 31,071 of the last have no source at all (recounted in December 2026).

**The rest.** 2, 14 and 259 axiom frames have one or two sources, and every terminal component of their absent graph is a single source. Their converses are absent too, but by different theorems case by case (kernel, transfer, sparse frames, critical cycles, Theorem 91), and nothing common was found: removing the sources and reversing gives a present frame in some cases and an absent one in others. So for these the observation remains an observation.

A remark on the asymmetry: a source can be collapsed into the central point (an onto p-morphism), a sink cannot. That is why "no sink" forces absence and "no source" does not.

## 4. The axioms with a sink: hosts are the frontier

By Theorem 102, in an axiom frame every initial strong component of the absent graph is a single sink. So the 10, 124 and 4,605 axiom frames with a sink (three, four and five non-central points) have sinks "on top". Inspecting them:

- **Every host is a sink** (proved, trivially: a host $h$ for $y$ receives arrows from all non-central points and has a loop). So the frames with a host are among those with a sink.
- **No axiom frame has a complete point** (a sink that also sends arrows to everything): 0 of 4,737. A complete point can be collapsed into the central point, so an axiom frame with one would be absent although the frame without it is not. That this never happens is the special case of the join conjecture in which one part is the complete two-point frame $C_1$; [Lemma 100](statements/100-join-lemma.md) proves it whenever the rest satisfies (X) or (Y), because $C_1$ satisfies both (remark there).

Splitting all axiom frames by whether they have a host and by the number $f$ of absent arrows among the $k$ non-central points:

| | $k=2$ | $k=3$ | $k=4$ | $k=5$ | explained by |
|---|---|---|---|---|---|
| no host, $f\ge k+1$ | 1 | 18 | 361 | 29,836 | the sparse-frame theorem ([Theorem 17](statements/017-sparse-frames.md)) |
| no host, $f=k$ | 1 ($K_9$) | 2 | 5 | 6 | critical cycles ([Theorem 27](statements/027-critical-cycles.md)), $K_9$, frame 29951 ([Theorem 76](statements/076-class-feeding-two-clusters.md)), and the two frames of [Theorem 106](statements/106-two-leaves-tie.md) |
| no host, $f<k$ | 0 | 0 | 0 | 0 | |
| with a host | 0 | 2 | 42 | 1,524 | merged hosts, cut-offs, Theorems 88 to 91, the sparse-subset theorem |

(With one non-central point, $K_2$ has no host and $f=k=1$.) So **95% of the axioms with five non-central points are host-free sparse frames**, explained by one theorem, and the rest have a host. All the specialised absence theorems of this work are about frames with a host. Deleting the hosted point from an axiom frame with a host gives an absent frame in 1,210 of the 1,524 cases, a present one in 312, and (for two different hosted points) both in 2; no further pattern was found there.

**The open classes split the same way.** Of the 182 open six-point classes (before Theorem 103), 160 had a host. The other 22 were host-free with $f=k$ (21 of them) or $f=k-1$ (1): the *critical* regime, where the sparse-frame theorem just fails and the probability of a partition, when it tends to $0$, does so only like a power of $\log n$ (as for the critical cycles).

**The 22 host-free open classes** all have a *source* (a point with arrows to everything) that exactly one point misses; collapsing the source gives a present frame. [Lemma 103](statements/103-adding-a-source.md) shows that adding such a source keeps a frame present when the missed point's cluster leaves at least $(1+\delta)\log_{1/q}n$ points that receive no arrow from it and the presence proof places no condition on arrows out of that cluster; this settles three of the 22 (and one class with a host). For the others the missed point's cluster is too large, often because the missed point is a sink. One more, 16119775 (frame 30191 with a source missed by the cluster $D$), is present by a second-moment proof with two levels of choice ([Theorem 104](statements/104-frame-16119775-present.md)). Seven more are tree frames covered by [Corollary 105](statements/105-tree-frames.md).

**Observed, not proved:** a host-free frame with fewer than $k$ absent arrows is never an axiom frame (it has a kernel, maps onto a smaller absent frame, or is present; one six-point class is open).

## 5. Smaller observations

- **Twins are rare.** Two non-central points with the same arrows to and from every point other than the two (loops and the arrows between them not compared) occur in 12% of the axiom frames with four non-central points, against 40% of the other absent frames and 42% of the present ones.
- **No proper images at all.** Some axiom frames have no proper p-morphic image except the single reflexive point (4 of 22, 64 of 408, 4,296 of 31,403). (The cycle frames are not among them: every $C_r$ maps onto the complete two-point frame $C_1$.)
- **With at least two non-central points, the absent graph of a present frame is never strongly connected** (special case of Theorem 99), while that of 70% of the axiom frames with four non-central points is.
- **Number of absent arrows.** The axiom frames with three and four non-central points have between 3 and 7, respectively between 4 and 13, absent arrows among the non-central points; the present frames have at most 4 and 7. The ranges overlap substantially (with four non-central points, 45% of the axiom frames and 72% of the present frames have between 4 and 7), so the number of absent arrows does not decide.

## Reproducing

The counts come from short programs run against `CentralFrames.classify`, `Axioms.minimalAbsent` and `CentralFrames.status`; Theorem 99 is checked by a unit test.
