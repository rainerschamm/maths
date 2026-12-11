# The classification in pictures

*Written in November 2026. It is not part of the 2002 thesis and has not been reviewed by anyone else. This note contains no new proofs. It shows the state of the classification of the frames with a central point and up to four other points, and records the patterns that are visible in it.*

A frame with a central point and $m$ other points is determined by the arrows among those $m$ non-central points. Let $P_n$ be the probability that a random frame with $n$ points has an $\mathcal F$-partition.

## The categories

| Category | Definition | What it means for $\chi_{\mathcal F}$ |
|---|---|---|
| **absent** | $P_n\to0$ | almost surely valid: an axiom candidate for $ML^{as}$ |
| **present** | $P_n\to1$ | almost surely not valid |
| **oscillating** | $P_n$ has no limit. In all cases found, $\liminf P_n=0$. For the frames of [Corollary 74](statements/074-oscillating-at-half.md) and of [Theorem 83](statements/083-anchor-families.md), $\limsup P_n=1$. For the six frames of [Corollary 94](statements/094-no-limit-below-one.md), $\limsup P_n=1-e^{-0.0899}=0.0860$ ([Theorem 161](statements/161-poisson-limit.md), a Poisson limit) | no asymptotic probability; neither of the above |
| *almost absent* | $P_n\to0$ along a set of sizes of density $1$; nothing known at the other sizes | a holding label: such a frame is absent or oscillating (or has some other behaviour at the exceptional sizes), and which is not known. No frame with at most five points has this label now |
| *open* | none of these is proved | |

The first three exclude each other, but they are not exhaustive: $P_n$ could also converge to a number strictly between $0$ and $1$, or oscillate between other values. No frame is known to do that.

**Oscillating frames for $p\ne\tfrac12$.** The cause is arithmetic. A partition needs clusters whose sizes are integers near $\log_{1/q}n$ and whose sizes must hit certain targets within a bounded factor; changing a size by one point changes the target by the factor $1/q$. For some $q$ there are sizes $n$ at which no choice fits, and sizes at which one does ([Theorem 52](statements/052-type-e.md)).

**Four frames oscillate at $p=\tfrac12$.** For the five-point frames 13111, 14139, 15159 and 30077 the expected number of configurations tends to $0$ along most sizes and grows like $\sqrt{\log n}$ along the others. At the first kind of size $P_n\to0$ ([Theorem 71](statements/071-almost-absent.md)), at the second $P_n\to1$ ([Theorem 73](statements/073-present-at-exceptional-sizes.md); a narrow zone of sizes between the two kinds is covered by neither), so $P_n$ has no limit ([Corollary 74](statements/074-oscillating-at-half.md)). The second kind of size is rare (density $0$, roughly one size in $\sqrt{\log_2n}$). These four frames carried the label *almost absent* until Theorem 73 was proved. The proof of Theorem 73 is a second-moment argument with a small margin and has not been reviewed by a person (it has two AI checks); if it fails, the four frames fall back to *almost absent*.

**A frame with 16 points oscillates in the same way** (December 2026). The frame $\mathcal F_2$ of [Theorem 214](statements/214-an-oscillating-frame-for-the-critical-type.md) has a partition with probability tending to $1$ along the sizes $\lceil(2+\sqrt{2\ln s/s})s2^s\rceil$ and to $0$ outside a set of sizes of density $0$. It was found through a 3-type with one variable that it realises ([Theorem 209](statements/209-a-critical-type.md): a frame that realises this type is not present), not by the classifier, which is for frames with at most ten points.

The classification below is for $p=\tfrac12$, which is the uniform distribution on frames.

## The figures

- [three-point-frames.svg](three-point-frames.svg): the 16 frames with two non-central points (10 up to relabelling).
- [four-point-frames.svg](four-point-frames.svg): the 104 frames with three non-central points.
- [five-point-frames.svg](five-point-frames.svg): the 3044 frames with four non-central points. This file is large (3.4 MB); open it directly and zoom. Hovering over a frame shows its code.

In the last two figures only the non-central points are drawn, since the central point has all arrows in every frame. The frames are arranged in rows by the number of **missing arrows** among the non-central points (loops included), and inside a row by classification.

![The 104 four-point frames](four-point-frames.svg)

![The 3044 five-point frames](five-point-frames.svg)

The colours:

| Colour | Classification | Where proved |
|---|---|---|
| dark blue | absent: the frame has a kernel | [Theorem 3](statements/003-frames-with-kernel.md) |
| light blue | absent: it maps onto a smaller absent frame, so its axiom is redundant | [Lemma 9](statements/009-transfer-down.md) |
| purple | absent: sparse-frame theorem | [Theorem 17](statements/017-sparse-frames.md), [Theorem 50](statements/050-sparse-subset.md) |
| pink | absent: host merged into the centre | [Theorem 25](statements/025-merged-hosts.md) |
| ochre | absent: critical cycle | [Theorem 27](statements/027-critical-cycles.md) |
| brown | absent: first-moment theorems for a small sub-configuration | Theorems [66](statements/066-cut-off-piece.md) to [70](statements/070-cut-off-chain.md), [75](statements/075-isolated-pair-independent-exception.md), [76](statements/076-class-feeding-two-clusters.md) |
| green | present: anchor construction | [Lemma 10](statements/010-anchor-construction.md) |
| light green | present: seed theorems, and frame 40703 | [Theorem 39](statements/039-in-seeds.md), [Theorem 41](statements/041-out-seed.md), [Theorem 42](statements/042-forests.md), [Theorem 44](statements/044-precise-link.md), [Theorem 61](statements/061-frame-40703-present.md) |
| dark teal | present: second-moment theorems (215, 30207 and ten more) | [Theorem 45](statements/045-frame-215-present.md), [Theorem 52](statements/052-type-e.md), [Theorem 62](statements/062-frames-30639-16239-present.md), [Theorem 64](statements/064-anchor-with-seed.md), [Theorem 77](statements/077-frame-30191-present.md), [Theorem 79](statements/079-mutual-pair-frames-present.md) |
| pale teal | present: anchor with an out-seed | [Theorem 58](statements/058-anchored-out-seed.md) |
| lime | present: chain from a seed without a loop | [Theorem 59](statements/059-chains.md) |
| yellow | oscillating at $p=\tfrac12$ | [Theorem 71](statements/071-almost-absent.md), [Theorem 73](statements/073-present-at-exceptional-sizes.md) |
| orange | open (none at up to five points) | |

The purple, pink and ochre frames are the ones that give **new independent axioms**: they are absent and have no smaller absent image.

## The numbers

| Non-central points | 2 | 3 | 4 |
|---|---|---|---|
| frames up to relabelling | 10 | 104 | 3044 |
| absent | 7 | 92 | 2966 |
| present | 3 | 12 | 74 |
| oscillating | 0 | 0 | 4 |
| almost absent | 0 | 0 | 0 |
| open | 0 | 0 | 0 |
| absent with no smaller absent image | 2 | 22 | 408 |

## Pattern 1: the number of missing arrows

Let $f$ be the number of missing arrows among the $m$ non-central points, out of $m^{2}$ possible.

**Four points** ($m=3$):

| $f$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| absent | 0 | 1 | 4 | 12 | 23 | 24 | 17 | 8 | 2 | 1 |
| present | 1 | 1 | 4 | 5 | 1 | 0 | 0 | 0 | 0 | 0 |

**Five points** ($m=4$):

| $f$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14–16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| absent | 0 | 1 | 4 | 18 | 68 | 184 | 364 | 513 | 584 | 515 | 373 | 203 | 95 | 32 | 12 |
| present | 1 | 1 | 5 | 14 | 27 | 18 | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| oscillating | 0 | 0 | 0 | 0 | 0 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| open | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

What this shows:

- **Many missing arrows force absence.** With $m=2,3,4$, every frame with at least $3$, $5$, $8$ missing arrows is proved absent. The sparse-frame theorem explains the bulk of this: $m+1$ missing arrows suffice when there is no host.
- **Present frames have fewer missing arrows, but not as few as it first seemed.** The largest $f$ of a frame proved present is $2$, $4$, $7$ for $m=2,3,4$. Before [Theorem 58](statements/058-anchored-out-seed.md) it was $6$ for $m=4$, and the pattern $2m-2$ suggested itself; frame 5495, with seven missing arrows, ended that.
- **The frames not yet settled sit in between**: at five points nothing is open; the oscillating frames have $f=5$ to $7$.

So $f\ge2m-1$ does not force absence: it fails for $m=4$.

## Pattern 2: hosts

A non-central point $c$ is a *host* for $y$ if $c$ has every arrow to and from the non-central points except the arrow $c\to y$ ([Theorem 17](statements/017-sparse-frames.md)). A point *has a host* if some other point is a host for it.

| Points that have a host | absent | present | oscillating + open |
|---|---|---|---|
| **four points:** none | 85 | 3 | 0 |
| one | 7 | 9 | 0 |
| **five points:** none | 2769 | 9 | 0 + 0 |
| one | 196 | 56 | 4 + 0 |
| two | 1 | 9 | 0 |

- **Without a host a frame is almost always absent**: 2769 of 2778 at five points. Among the nine present exceptions are the complete frame, frames of the kind of [Theorem 41](statements/041-out-seed.md), where one cluster receives arrows from everybody, and the frames 30207 and 30191, which are frame 215 with one more point. At four points the three are the complete frame, frame 319 and frame 215.
- **Almost all present frames have a host** (65 of 74 at five points). A host is what allows a cluster to be small, and every construction of a partition so far uses a small cluster.

So the presence of a host is the best single indicator. It separates the "easy absent" frames from the rest much more sharply than the number of missing arrows does.

## Pattern 3: loops

| Non-central points without a loop | absent | present | oscillating + open |
|---|---|---|---|
| **four points:** 0 | 10 | 6 | 0 |
| 1 | 30 | 6 | 0 |
| 2 | 36 | 0 | 0 |
| 3 | 16 | 0 | 0 |
| **five points:** 0 | 187 | 31 | 0 + 0 |
| 1 | 712 | 38 | 2 + 0 |
| 2 | 1097 | 5 | 2 + 0 |
| 3 | 752 | 0 | 0 |
| 4 | 218 | 0 | 0 |

- **With enough points without a loop, every frame is absent**: two or more for $m=2$ and $m=3$, three or more for $m=4$. A cluster of a point without a loop is an independent set, which can have at most about $\log_{1/q}n$ points, and the frames cannot accommodate that many small clusters.
- Present frames have at most one point without a loop, with five exceptions at five points (three from [Theorem 64](statements/064-anchor-with-seed.md), where one of the two is a single-point anchor, and frame 15831).

## Six points

With five non-central points there are 291,968 classes. All of them are classified by the same rules ([six-point-frames.md](six-point-frames.md)): **291,290 absent, 648 present, 30 oscillating (16 with upper limit $1$, by [Theorem 83](statements/083-anchor-families.md), and 8 by [Theorem 147](statements/147-cut-off-cluster-reached-by-the-anchor.md); 6 by [Corollary 94](statements/094-no-limit-below-one.md), whose upper limit is exactly $0.0860$ by [Theorem 161](statements/161-poisson-limit.md)), none absent at almost all sizes only, and none open**. Of the absent ones, 337 are settled only by the first-moment criterion, which is stated for frames of any size: 101 by [Theorem 88](statements/088-first-moment-criterion.md) for every $p$ (classifier status CRITERION), 217 by [Theorem 90](statements/090-criterion-with-leaves.md), 5 by [Theorem 108](statements/108-jointly-forced-clusters.md), 11 by [Theorem 109](statements/109-joint-pairs.md) 1 by [Theorem 110](statements/110-pinned-leaves.md) and 2 by [Theorem 144](statements/144-merged-leaves-as-pins.md) for $p=\tfrac12$ (status LEAVES). A further 23 are absent by [Theorem 91](statements/091-chain-with-hosted-point.md) (16), [Theorem 106](statements/106-two-leaves-tie.md) (2), [Theorem 111](statements/111-seed-on-forced-cycles.md) (4) and [Theorem 145](statements/145-mutual-pair-two-leaves-tie.md) (1) (status TIE), and 11 by Theorems [146](statements/146-cut-off-cluster-missed-by-the-anchor.md), [148](statements/148-seed-chain-with-cut-off-source.md) and [151](statements/151-mutually-missed-anchor-and-seed-absent.md) (status CUTOFF). The last two classes to be settled (16121695 and 20904703, Theorems 158 and 155) have 5 missing arrows each. There is no figure for six points.

For seven or more points the classes cannot be listed in this way; `SampleFrames` (in `java/`) classifies a stratified random sample of labelled frames instead (1,000 per number of missing arrows; seed 11; November 2026, with all rules up to Theorem 94 and Corollary 94). Images with more than six points are classified on the fly.

**Seven points, December 2026, with all rules up to Corollary 166** (5,000 frames per number of missing arrows, seed 11; `seven-point-sample.txt` and `seven-point-sample-open.txt`, removed in December 2026 as superseded by the full enumeration below and kept in git history: 1,260 before Theorems 184 to 187, 1,103 after Theorems 184 to 186 (the 157 removed all having 6 missing arrows, where the unsettled share fell from $12.1\%$ to $9.0\%$) and 1,020 after Theorem 187 (unsettled shares at 5, 6, 7 missing arrows then $2.4\%$, $8.5\%$, $5.5\%$), 717 after Theorem 190 ($1.2\%$, $6.5\%$, $3.8\%$; of all labelled frames, weighted, about $0.003\%$), 649 after Theorem 191 (the 68 removed all having 6 missing arrows, where the unsettled share was then $5.1\%$), and 601 after Proposition 192 (27 removed with 5 and 21 with 6 missing arrows; shares now $0.6\%$ and $4.7\%$), and 597 after Theorem 210 (three removed with 8 and one with 9 missing arrows; Theorem 208 removed none); the figures in the rest of this paragraph are from before Theorems 184 to 187). The unsettled share of all labelled frames is $0.0048\%\pm0.0005\%$, as before: it is dominated by the frames with 9 to 12 missing arrows, which are many. Among the frames with few missing arrows much changed: with 4 missing arrows none of the sample is unsettled (before: $1.7\%$), with 5 missing $3.6\%$ ($11.8\%$), with 6 missing $12.1\%$ ($13.1\%$), with 7 missing $5.6\%$, 8 $2.7\%$, 9 $1.0\%$, 10 $0.2\%$. The difference is [Corollary 165](statements/165-presence-theorems-with-complete-points.md): 573 of the 1,833 frames unsettled before were a present six-point frame with one complete point. Of the 1,260 that remain, none has a complete point; 173 have no hosted point, 599 one, 467 two, 21 three; in 160 all six frames obtained by deleting a non-central point are present, in 735 five are present and one absent; 374 fail the first-moment criterion at one set only (the pattern of the ties and of the oscillating classes at six points). A further 16 frames of the sample satisfy Theorem 71 or 92 only (absent at almost all sizes), a status that no six-point class has any more (19 before Corollary 166 moved the frames of Theorem 147 with a complete point to oscillating), and 24 are oscillating.

*Note (December 2026):* [Theorems 184](statements/184-plain-determined-schemes.md), [185](statements/185-determined-schemes-with-leaf-groups.md) and [186](statements/186-determined-schemes-with-one-choice.md) show that 100 of the 4,923 open seven-point classes below are present (p = 1/2), all with 6 missing arrows. They are now a classifier rule (status MOMENT, placed after all other rules, so it changes only unsettled classes); [seven-point-classes.tsv](seven-point-classes.tsv) and [seven-point-unsettled.txt](seven-point-unsettled.txt) were updated in place: 3,964 present, 4,823 open (270 with 6 missing arrows instead of 370). The statistics of the next paragraph (shapes, uncovered sets) are from before this change. [Theorem 187](statements/187-tiny-hosted-points.md) shows that 32 more of the open classes are present (with 5, 6 or 7 missing arrows); it is part of the same rule, and the files were updated in place again: 3,996 present, 4,791 open. [Theorem 190](statements/190-out-forests-with-hosts.md) (out-forests with hosts, every $p$) shows that 1,244 more are present, with 5 to 13 missing arrows (6, 57, 198, 317, 323, 219, 96, 25, 3): the shapes with two hosted points over an out-forest and with a hosted point over an anchored out-forest, as far as the guest has at most one parent. Its rule comes after all others, and the files were updated in place: 5,240 present, 3,547 open. [Theorem 191](statements/191-determined-schemes-with-a-pair-root.md) (determined schemes whose root is a mutual pair, $p=\tfrac12$) settles 37 more, all with 6 missing arrows: 5,277 present, 3,510 open. [Proposition 192](statements/192-joins-of-schemes-and-out-forests.md) (joins of frames with determined schemes and of out-forests, $p=\tfrac12$) settles 15 more, 4 with 5 and 11 with 6 missing arrows: 5,292 present, 3,495 open. [Theorem 178](statements/178-two-leaves-with-a-hosted-leaf.md) proves two of the open classes present (33817100283 and 38621150199, 6 missing arrows), the images of its frames $\mathcal F_A$ and $\mathcal F_C$; it became a rule (`HostedLeafFrames`, placed after the rule of Theorem 210) only in the review of 11 December 2026, and the files were updated in place: 5,374 present, 3,412 open.

**All seven-point classes, by enumeration** (December 2026; all 96,928,992 classes classified, by two AI sessions with different enumerators whose class counts agree with Burnside's lemma at every number of missing arrows and whose lists of unsettled classes agree exactly; checked by a second AI session, not reviewed by a person; [seven-point-classes.tsv](seven-point-classes.tsv) has the counts by status, [seven-point-unsettled.txt](seven-point-unsettled.txt) lists the unsettled classes with their shapes). Of all classes, 96,919,897 are absent and 3,864 present (the last present classes have 13 missing arrows, the last unsettled 14; from 17 on only KERNEL, TRANSFER, SPARSE and MERGED occur). There are **4,923 unsettled seven-point classes**, all with 5 to 14 missing arrows (by number of missing arrows 5 to 14: 22, 370, 692, 1,112, 1,232, 904, 435, 132, 22, 2), besides 255 classes absent at almost all sizes only (one with 14 missing arrows by Theorem 209, since it realises the type $T_2$; of the other 254: Theorem 71 alone 208, Theorem 92 alone 38, both 8) and 54 oscillating. This is the whole count (the sample's estimate was $4{,}825\pm491$). By shape: three quarters have one or two hosted points over an anchor-type frame (two hosted points with an out-forest below them, 1,589; one hosted point whose remainder is an anchor with an out-forest, a forest or in-seeds, 1,632); 782 (16%) are a present six-point frame with a source that exactly one point misses (the shape of [Lemma 103](statements/103-adding-a-source.md), whose classifier table lists only four- and five-point frames); 132 have a host and its twin; 75 are joins; the rest have an absent or second-moment remainder. All 95 host-free unsettled classes have such a source. The first-moment criterion leaves exactly one set uncovered in 2,623 of the 4,923; in 2,528 of these it is the division in which everything is small except the central point and one host (the division of the anchor construction). At six points the classes with exactly this single gap split between present by the anchored families (Theorems 58, 85, 86: 188 classes; Theorem 142: 20) and absent by the general rules, with a tail settled one or a few at a time (Theorems 91, 146, 112/114, 147, 139, 107). Of the 200 shapes (in the sense of the file's key) among the unsettled classes, seven hold 70% of them; 1,288 classes have a shape with no six-point class at all. The largest shape, two hosted points over an anchored out-forest (1,206 classes, two to five gaps), has about twenty six-point counterparts, settled by six different rules. See [HISTORY](../HISTORY.md), step 100, for what this means for the effort. **Seven points are closed here, not complete** (step 101): no seven-point statements are planned, and the unsettled classes stay listed by shape. The two moves that could settle many at once are an extension of the table of Lemma 103 to six-point presence proofs and the anchored families with two hosted points. Of the 254 almost absent classes, 216 are the frames of Theorem 83 (b) with two further points; by analogy with Theorems 146 and 147 about 88 of them look oscillating and about 108 absent (a cluster forced into a pool of half the size, or a cut-off chain), not proved. (The table below is the November run; its unsettled shares are not affected by a bug, corrected in December, by which the program counted the statuses CRITERION, LEAVES and TIE as present in its split of the settled frames.)

| Points | Arrows among non-central points | Unsettled, share of all labelled frames | Largest unsettled share in one stratum (missing arrows) |
|---|---|---|---|
| 6 (exact) | 25 | $0.067\%$ | $11.5\%$ (5) |
| 7 | 36 | $0.005\%\pm0.002\%$ | $14.6\%$ (6) |
| 8 | 49 | about $6\times10^{-5}\%$, at most $2\times10^{-4}\%$ | $20.4\%$ (6) |
| 9 | 64 | about $10^{-6}\%$, at most $3\times10^{-5}\%$ | $24.5\%$ (7) |
| 10 | 81 | about $3\times10^{-9}\%$, at most $10^{-7}\%$ | $25.7\%$ (8) |

The two columns go in opposite directions. Almost all frames have about half of their arrows missing, and those are all absent (mostly by a kernel or a smaller absent image), so the unsettled share of *all* frames falls very fast. Among frames with few missing arrows, where the present and oscillating frames are, the unsettled share grows with the size: with ten points, a quarter of the frames with 7 to 9 missing arrows are unsettled. The "at most" values include a $95\%$ bound for strata next to the last one in which unsettled frames were found; the estimates for nine and ten points rest on the few strata with large weight that contain unsettled frames, and are rough.

## What the patterns suggest

1. **Absence is the rule, and it has a simple cause in most cases**: no host, and more missing arrows than a few logarithmic clusters can pay for. This is the sparse-frame theorem and its subset version.
2. **Presence needs a small cluster and a place for the points that miss it**, that is, a host. All the existence proofs (anchors, seed theorems) build on this.
3. **The open cases are mostly frames with a host in which the small cluster is still constrained from two sides.** In the language of [four-point-frames.md](four-point-frames.md), some cluster must lie in $Z(P_t)\cap Z(P_{t'})$. Frame 215, the last four-point frame to be settled, is of this kind (although it has no host), and its proof in [Theorem 45](statements/045-frame-215-present.md) is the model for them.

None of the three patterns is a theorem as stated. They are observations on the frames with at most five points.

## Other values of $p$

Most of the proofs hold for every fixed $p$, and then so does the category. Where the range of $p$ is known to matter:

| Frames | present | oscillating | absent | Where |
|---|---|---|---|---|
| 215 and 30207 (frames of type E) | $p<0.7485$ | $0.7486<p<0.9509$ | probably for $p>0.951$ (proved except near one position of $n$) | [Theorem 52](statements/052-type-e.md) |
| 221 | $p<0.9313$ | $p>0.9314$ | never | [Theorem 55](statements/055-frame-221-every-p.md) |
| 30651, 30655 ([Theorem 39](statements/039-in-seeds.md) with a seed without a loop that a bulk point misses) | $p<0.9313$ | $p>0.9314$ | never | [Theorem 57](statements/057-in-seeds-every-p.md) |

For the following results only $p=\tfrac12$ is claimed; their exponents depend on $p$ and the category may change: Theorems [59](statements/059-chains.md), [62](statements/062-frames-30639-16239-present.md) and [64](statements/064-anchor-with-seed.md) , [77](statements/077-frame-30191-present.md) and [79](statements/079-mutual-pair-frames-present.md) (present), [66](statements/066-cut-off-piece.md), [67](statements/067-cut-off-cluster.md), [70](statements/070-cut-off-chain.md) and [76](statements/076-class-feeding-two-clusters.md) (absent), [71](statements/071-almost-absent.md) and [73](statements/073-present-at-exceptional-sizes.md) (oscillating). Proved for every $p$: the kernel, sparse, merged-host and cycle results and Theorems [68](statements/068-two-seeds-one-class.md), [69](statements/069-isolated-pair.md) and [75](statements/075-isolated-pair-independent-exception.md) (absent); the anchor construction and Theorems [41](statements/041-out-seed.md), [42](statements/042-forests.md), [44](statements/044-precise-link.md), [58](statements/058-anchored-out-seed.md) and [61](statements/061-frame-40703-present.md) (present).

So the picture above, and with it the set of axioms, belongs to $p=\tfrac12$.

## Reproducing

```sh
cd ../java && ./mvnw -q compile
java -cp target/classes com.corbalab.thesis.CentralFrames 4 all > /tmp/classes4.txt
java -cp target/classes com.corbalab.thesis.CentralFrames 5 all > /tmp/classes5.txt
cd .. && python3 thesis/scripts/frames_overview_svg.py 4 /tmp/classes4.txt thesis/four-point-frames.svg
python3 thesis/scripts/frames_overview_svg.py 5 /tmp/classes5.txt thesis/five-point-frames.svg
cd java && java -cp target/classes com.corbalab.thesis.CentralFrames 6             # the six-point counts
```
