# Patterns among the axioms

*November 2026, with all counts refreshed for the final classification in December 2026. An inspection of the irredundant axiom frames of [axioms.md](axioms.md) (the minimal absent frames) for regularities, at $p=\tfrac12$, with up to five non-central points. Proved: [Theorem 99](statements/099-frames-without-a-sink.md) and its strengthening [Theorem 102](statements/102-initial-components.md), which also explains most of section 3; joins in part ([Lemma 100](statements/100-join-lemma.md)). The rest are observations or conjectures, marked as such.*

Throughout, the frames have a central point $x$ and non-central points $y_1,\dots,y_k$. The **absent graph** of a frame is the digraph on $y_1,\dots,y_k$ whose arcs are the absent arrows $y_i\not\to y_j$ with $i\ne j$.

## 1. Proved: every frame that is not absent has a sink

A **sink** is a non-central point that receives an arrow from every non-central point, itself included. [Theorem 99](statements/099-frames-without-a-sink.md): a frame without a sink is absent, for every $p$. The proof is short and uses only the kernel theorem, the sparse-frame theorem, the critical-cycle theorem and $K_9$.

So the axioms fall into two kinds:

| Non-central points | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| axiom frames without a sink | 1 | 2 | 12 | 284 | 26,761 |
| axiom frames with a sink | 0 | 0 | 10 | 124 | 4,642 |

The first kind is explained by Theorem 99 together with minimality. More precisely (the corollary of Theorem 99, proved): with at least two non-central points, an axiom frame without a sink has a **strongly connected absent graph**, because a strong component that nothing enters would already give a smaller absent image. So the first kind consists exactly of the axiom frames with a strongly connected absent graph (12, 284, 26,761). The second kind is where the work is: every present and oscillating frame is of this kind too. With five non-central points, the axiom frames with sinks have one sink (3,913), two (725) or three (4).

Deleting a sink gives no pattern in either direction: there are frames whose sink-deleted frame is absent while the frame is present, and the other way round.

## 2. Conjecture: joins

If the absent graph is disconnected, with components $X_1,\dots,X_r$, then every arrow between different components is present, and the frame is the *join* of the frames $\mathcal F_{X_i}$ (the central point with the points of one component). Each $\mathcal F_{X_i}$ is an image of $\mathcal F$: send the other components to the central point. So if one part is absent, so is $\mathcal F$ ([Lemma 9](statements/009-transfer-down.md)).

**Observed:** in every case with at most five non-central points, the converse holds (everything is decided for at most five non-central points).

| Parts | Frame | Cases with 2, 3, 4, 5 non-central points |
|---|---|---|
| some part absent | absent | 2, 15, 211, 6,490 |
| all parts present | present | 1, 3, 15, 92 |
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

**The rest.** 2, 14 and 267 axiom frames have one or two sources, and every terminal component of their absent graph is a single source. Their converses are absent too, but by different theorems case by case (kernel, transfer, sparse frames, critical cycles, Theorem 91), and nothing common was found: removing the sources and reversing gives a present frame in some cases and an absent one in others. So for these the observation remains an observation.

A remark on the asymmetry: a source can be collapsed into the central point (an onto p-morphism), a sink cannot. That is why "no sink" forces absence and "no source" does not.

## 4. The axioms with a sink: hosts are the frontier

By Theorem 102, in an axiom frame every initial strong component of the absent graph is a single sink. So the 10, 124 and 4,642 axiom frames with a sink (three, four and five non-central points) have sinks "on top". Inspecting them:

- **Every host is a sink** (proved, trivially: a host $h$ for $y$ receives arrows from all non-central points and has a loop). So the frames with a host are among those with a sink.
- **No axiom frame has a complete point** (a sink that also sends arrows to everything): 0 of 4,776. A complete point can be collapsed into the central point, so an axiom frame with one would be absent although the frame without it is not. That this never happens is the special case of the join conjecture in which one part is the complete two-point frame $C_1$; [Lemma 100](statements/100-join-lemma.md) proves it whenever the rest satisfies (X) or (Y), because $C_1$ satisfies both (remark there).

Splitting all axiom frames by whether they have a host and by the number $f$ of absent arrows among the $k$ non-central points:

| | $k=2$ | $k=3$ | $k=4$ | $k=5$ | explained by |
|---|---|---|---|---|---|
| no host, $f\ge k+1$ | 1 | 18 | 361 | 29,836 | the sparse-frame theorem ([Theorem 17](statements/017-sparse-frames.md)) |
| no host, $f=k$ | 1 ($K_9$) | 2 | 5 | 7 | critical cycles ([Theorem 27](statements/027-critical-cycles.md)), $K_9$, frame 29951 ([Theorem 76](statements/076-class-feeding-two-clusters.md)), the two frames of [Theorem 106](statements/106-two-leaves-tie.md) and 18841591 ([Theorem 145](statements/145-mutual-pair-two-leaves-tie.md)) |
| no host, $f<k$ | 0 | 0 | 0 | 0 | |
| with a host | 0 | 2 | 42 | 1,560 | at $k=5$ by theorem: 50 (851), 25 (311), 90 (217), 88 (101), 66 (21), 91 (16), 109 (11), 67 (9), 146 (8), 108 (5), 111 (4), 148 (2), 144 (2), 151 (1), 110 (1) |

(With one non-central point, $K_2$ has no host and $f=k=1$.) So **95% of the axioms with five non-central points are host-free sparse frames**, explained by one theorem, and the rest have a host. All the specialised absence theorems of this work are about frames with a host. Deleting the hosted point from an axiom frame with a host gives an absent frame in 1,217 of the 1,560 cases, a present one in 327, and (for two different hosted points) both in 16; no further pattern was found there.

**The open classes split the same way** (history: all are settled now). Of the 182 open six-point classes (before Theorem 103), 160 had a host. The other 22 were host-free with $f=k$ (21 of them) or $f=k-1$ (1): the *critical* regime, where the sparse-frame theorem just fails and the probability of a partition, when it tends to $0$, does so only like a power of $\log n$ (as for the critical cycles).

**The 22 host-free open classes** (history) all had a *source* (a point with arrows to everything) that exactly one point misses; collapsing the source gives a present frame. [Lemma 103](statements/103-adding-a-source.md) shows that adding such a source keeps a frame present when the missed point's cluster leaves at least $(1+\delta)\log_{1/q}n$ points that receive no arrow from it and the presence proof places no condition on arrows out of that cluster; this settles three of the 22 (and one class with a host). For the others the missed point's cluster is too large, often because the missed point is a sink. One more, 16119775 (frame 30191 with a source missed by the cluster $D$), is present by a second-moment proof with two levels of choice ([Theorem 104](statements/104-frame-16119775-present.md)). Seven more are tree frames covered by [Corollary 105](statements/105-tree-frames.md).

**Observed, not proved:** a host-free frame with fewer than $k$ absent arrows is never an axiom frame (it has a kernel, maps onto a smaller absent frame, or is present; this holds for all classes with at most five non-central points).

## 5. Smaller observations

- **Twins are rare.** Two non-central points with the same arrows to and from every point other than the two (loops and the arrows between them not compared) occur in 12% of the axiom frames with four non-central points, against 40% of the other absent frames and 42% of the present ones.
- **No proper images at all.** Some axiom frames have no proper p-morphic image except the single reflexive point (4 of 22, 64 of 408, 4,296 of 31,403). (The cycle frames are not among them: every $C_r$ maps onto the complete two-point frame $C_1$.)
- **With at least two non-central points, the absent graph of a present frame is never strongly connected** (special case of Theorem 99), while that of 70% of the axiom frames with four non-central points is.
- **Number of absent arrows.** The axiom frames with three and four non-central points have between 3 and 7, respectively between 4 and 13, absent arrows among the non-central points; the present frames have at most 4 and 7. The ranges overlap substantially (with four non-central points, 45% of the axiom frames and 72% of the present frames have between 4 and 7), so the number of absent arrows does not decide.

## 6. What can and cannot be said by a scheme (December 2026)

*Statements 167 to 170, checked by a second AI session, not reviewed by a person.*

- **Images are quotients by congruences** ([Proposition 167](statements/167-congruences-and-images.md)), with three necessary conditions for an axiom frame.
- **An axiom frame of every size, for every $p$** ([Theorem 168](statements/168-cycle-of-absent-arrows.md)): $Z_k$, with all arrows present except the cycle $y_1\not\to y_2\not\to\dots\not\to y_k\not\to y_1$. Every proper quotient of $Z_k$ is a complete frame. $Z_1=K_2$, $Z_2=K_9$, $Z_3=371$, $Z_4=48615$, $Z_5=25032655$. ([Corollary 16](statements/016-cycle-axioms.md) gives axioms only at the sizes of odd primes.) For $k\le5$, $Z_k$ is the only axiom frame without a sink in which each point has at most one absent out-arrow.
- **A scheme that needs no smaller classification** ([Proposition 169](statements/169-axioms-with-anchor-quotients.md)): a frame that satisfies the hypotheses of an absence theorem and all of whose proper quotients are anchor frames (Lemma 10) is an axiom frame. It covers 2 of 2, 22 of 22, 346 of 408 and 26,421 of 31,403 axiom frames (84%).
- **Almost no frame is an axiom frame** ([Theorem 172](statements/172-almost-no-frame-is-an-axiom-frame.md), for every $p$): a random frame almost surely has a proper quotient without a sink (about $\log_2k$ singleton blocks and groups of about $2\log_2k$ points), which is absent, so the share of axiom frames tends to $0$, among all frames, among those with all loops present, and among classes. The proof takes effect only for astronomically large $k$; at $k\le6$ the share is still about 11%. The frames with all loops present cannot give $(1-o(1))2^{k(k-1)}/k!$ of them.
- **Exponentially many axiom classes, proved** ([Theorem 174](statements/174-cycle-frames-with-loops-removed.md), for every $p$): $Z_k$ with the loops at any set $L$ of points removed is an axiom frame for $k\ge3$, every proper quotient is complete, and the classes are the binary necklaces of length $k$. So there are at least $2^k/k$ axiom classes with $k$ non-central points; the earlier bound proved for every $p$ was one per size ($Z_k$; two at odd prime sizes with the cycle frames). Checked by a second AI session, not reviewed by a person. The proof needs every point to be missed by at most one other point, so it cannot be pushed to $2^{ck^2}$.
- **$2^{ck^2}$ axiom classes, proved, through one-point extensions** ([Theorem 175](statements/175-one-point-extensions.md), for every $p$; checked by a second AI session, not reviewed by a person). Call a frame *simple* if it has no sink and no proper congruence; it is then an axiom frame. Adding a point $w$ that no old non-central point sees, that misses a non-empty set $O$ of old points, and that is not a twin of an old point, keeps a frame simple; starting from $K_2$ this gives at least $2^{k(k+1)/2-9}$ labelled simple frames, so at least $2^{k^2/2-k\log_2k+O(k)}$ axiom classes. With Theorem 172 this put the exponent constant between $\tfrac12$ and $1$; Theorem 181 (next item) shows that it is $1$. The same extension of a *rigid* frame (no sink, all proper quotients complete, such as $Z_k$) with $O\ne V$ is an axiom frame, its new quotients being anchor frames.
- **Attempts at $2^{ck^2}$ that failed before Theorem 175** (December 2026, scratch programs, not kept). (1) Frames whose absent arrows between distinct points form a tournament, all loops present: absent when the tournament has no source, but only 2 of 2, 0 of 32, 24 of 704 and about 3% (84 of 2,483 sampled) of them are axiom frames for $k=3,\dots,6$; most map onto the three-point frame 371 ($Z_3$). (2) Adding a point $w$ to a sink-free axiom frame: the new frame has no sink as soon as some old point misses $w$, so it is absent; but, over one representative of each sink-free axiom class and every way of attaching $w$ (arrows to and from the old points, loop) with at least one old point missing $w$, only 456 of 1,344 ($k=3\to4$) and 50,618 of 136,320 ($k=4\to5$) extensions are axiom frames, 34% and 37%. Restricting to frames all of whose proper quotients are complete (the class of Theorems 168 and 174) is worse: from $k=3$, only 72 of the 960 extensions in which exactly one old point misses $w$ stay in the class. A point that sees $w$'s block only through $w$ can join the central block, which gives quotients that are not complete (though not necessarily absent). If a fixed share $c>0$ of the $2^{2k+1}$ extensions of every axiom frame were axiom frames, the count would be $2^{k^2-O(k\log k)}$; Theorem 175 gets $2^{k^2/2-O(k\log k)}$ by fixing the arrows into $w$ (all absent) and keeping the frames simple.
- **$2^{k^2-O(k\log k)}$ axiom classes, proved** ([Theorem 181](statements/181-a-gadget-and-a-random-block.md), for every $p$; checked by a second AI session, not reviewed by a person). Take a simple frame on $m=\lceil24\log_2k\rceil$ points in which every point misses at least $m/4$ points (one of the family of Theorem 175), and add $k-m$ points that it does not see, with all their out-arrows random. With probability at least $1-5/k$ the result is simple ($k\ge181$). In a congruence the small frame stays apart, so each new point would have to copy one of its points (and miss $m/4$ points) or agree with others on its random arrows into the singleton blocks. So $\log_2$ of the number of axiom classes is $k^2-\Theta(k\log k)$, between $k^2-25k\log_2k$ and $k^2-k\log_2k+O(k)$; whether the share of axiom frames among the labelled frames is $2^{-o(k\log k)}$ is open.
- **Minimality is recursive** ([Proposition 170](statements/170-minimality-relative-to-theorems.md)): the candidate "no sink, strongly connected absent graph, no kernel" holds for 2, 23, 864 and 112,142 frames, of which 2, 12, 284 and 26,761 are axiom frames; testing the quotients against Theorems 102, 3, 17, 25, 27 and 50 leaves 27,548 at $k=5$, and the count becomes exact only with Theorems 66 to 76. At each size the theorems needed for the absent frames one size down enter.

### Observations, not proved

For $k\le5$ non-central points, $p=\tfrac12$:

1. **At least $k$ absent arrows.** Every axiom frame has at least $k$ absent arrows among the non-central points (loops included). Exactly $k$: 1, 1, 2, 5, 7 frames for $k=1,\dots,5$, none with a host; $Z_k$ is one of them for every $k$ (proved to be an axiom frame, [Theorem 168](statements/168-cycle-of-absent-arrows.md)).
2. **No disconnected absent graph, no complete point** (0 of 31,836). Would follow from the join conjecture of section 2, with the further assumption that no part is oscillating (the conjecture says nothing about a join with an oscillating part).
3. **Converses of axiom frames are absent** (all 31,836).
4. **One-point extensions.** 11 of 22, 364 of 408 and 29,985 of 31,403 axiom frames with 3, 4, 5 non-central points contain a point whose removal (the induced frame on the other points) leaves an axiom frame. Conversely, of the 2,816 and 208,896 labelled ways to add a point to an axiom frame with 3 and 4 non-central points, 715 (25.4%) and 65,579 (31.4%) give an axiom frame, 2,072 and 143,128 an absent frame that is not minimal, and 29 and 189 a frame that is not absent. *December 2026:* not every axiom frame has an axiom one-point extension. Frame 29951 has none at $p=\tfrac12$ ([Proposition 177](statements/177-frame-29951-has-no-axiom-extension.md): 3 classes of extensions are present, the other 314 have a smaller absent image). All other axiom frames with at most four non-central points have one, and so do 31,401 of the 31,403 with five; the two others (16241663, 18841591) have none either: their open extensions, where the new point hosts a leaf or the middle point of the chain, are present ([Theorems 178](statements/178-two-leaves-with-a-hosted-leaf.md) and [179](statements/179-chain-with-a-hosted-middle-point.md), $p=\tfrac12$). All three exceptions are frames that are absent only barely (through a tie or a $1/L$ bound): adding a point either tips them into presence or creates a smaller absent image. Two points suffice, for every $p$: all three have simple two-point extensions ([Proposition 183](statements/183-two-point-extensions-of-the-exceptions.md); 82, 368 and 1,232 simple classes, and at $p=\tfrac12$ 4,259, 82,771 and 162,050 certified axiom classes, in nearly all of which each new point alone would give an absent image), and every frame is an induced subframe of simple frames of every size from $k+O(\log k)$ on ([Theorem 182](statements/182-every-frame-inside-a-simple-frame.md): a simple gadget that sees nothing of the frame, and distinct small miss sets into the gadget). [Theorem 176](statements/176-extensions-of-axiom-frames.md) proves that an axiom frame has an axiom extension (a new point that no old point sees) whenever its proper images with a lone central point are complete, which holds for 9, 194 and 18,824 of the axiom classes with 3, 4, 5 non-central points.
5. **Removing a point never leaves only non-absent frames, with few exceptions:** 3, 8 and 13 axiom frames ($k=3,4,5$) have no point whose removal leaves an absent frame; among them all the frames with exactly $k$ absent arrows except frame 29951 (Theorem 76) and those of Theorems 106 and 145.

What a proof would need: (1) is the statement that a frame with fewer than $k$ absent arrows and no absent image is not absent, a presence statement for a family that contains every open problem of the critical regime; (2) is the join conjecture; (3) needs a reason for the frames with a source whose terminal components are single sources (2, 14, 267 frames); (4) and (5) are counts.

### Seven points (six non-central points): the same statements as predictions

From scratch programs (not kept): every labelled frame with at most 5 or at least 31 absent arrows (exhaustive), and 200,000 random labelled frames for each number of absent arrows from 6 to 30, classified by `CentralFrames.status`; classes are estimated by weighting each labelled frame with $|\mathrm{Aut}|/720$ (the estimate of the number of all classes is 96,917,358 ± 7,949; the true number is 96,928,992). "±" is one standard error. A frame is counted as an axiom frame if its status is absent and not KERNEL or TRANSFER; frames that the classifier leaves unsettled are not counted, so the numbers are lower estimates if some of those are absent.

- **Exact count from the full enumeration** (December 2026, [seven-point-classes.tsv](seven-point-classes.tsv); checked by a second AI session, not reviewed by a person): the classes with status SPARSE, MERGED, CYCLE, CUTOFF, CRITERION or LEAVES have no absent proper quotient (the classifier tests TRANSFER first, and all smaller frames are settled), so there are **at least 11,370,175 axiom classes** with six non-central points (11.7% of all classes), and at most 5,077 more among the unsettled ones (5,177 before Theorems 184 to 186); the sample estimate below agrees. With all loops present and no sink (absent by Theorem 99), 114,550 of 1,269,673 classes are axiom frames (9.0%; at five non-central points 647 of 6,874, 9.4%).
- [Theorem 168](statements/168-cycle-of-absent-arrows.md): $Z_6$ is in the sample with status CYCLE (an axiom frame), as proved.
- [Proposition 169](statements/169-axioms-with-anchor-quotients.md) covers an estimated 10,071,548 ± 20,388 of 11,368,494 ± 21,427 axiom classes (88.6%; 84.1% with five non-central points).
- [Proposition 170](statements/170-minimality-relative-to-theorems.md), frames with (S1), (S2) and no kernel (62.25 million classes): no quotient with the hypothesis of Theorem 102 or a kernel 22.18 million; or of Theorem 17 13.87 million; or 25 12.29 million; or 27 12.00 million; or 50 11.60 million; or 66 to 76 11.306 million; axiom frames 11.238 million. As predicted, the last test line no longer closes the gap (about 67,000 classes need the later theorems for their five-point quotients).
- the observations in [axiom-patterns.md](axiom-patterns.md): no sampled or enumerated axiom frame has fewer than 6 absent arrows (exhaustive for at most 5 absent arrows, apart from 22 unsettled classes with 5 absent arrows), a disconnected absent graph or a complete point, and the converse of every one of them is classified absent.

## Reproducing

The counts come from short programs run against `CentralFrames.classify`, `Axioms.minimalAbsent` and `CentralFrames.status`; Theorem 99 is checked by a unit test.
