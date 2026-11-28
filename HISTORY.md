# How this work developed

*A chronological account of the November 2026 follow-up to the 2002 thesis. The [README](README.md) describes the results as they stand; this file records the order in which they were found, the wrong turns, and the checks that were made. It was the "How we got here" section of earlier versions of the README.*

## The steps

1. Converted the thesis to Markdown ([thesis/zeroone.md](thesis/zeroone.md)) and ported the Java experiments.
2. Proved $K_5$ absent by the first-moment method, as an exercise extending Appendix 5.1.
3. Proved $K_6$ absent. Its expectation is of order $1/\log n$, so the proof needs Poisson estimates. This led to the 2-point frame and to kernels.
4. Proved that kernels are almost surely absent, which settled eight 3-point frames at once and explained the "growing" ones.
5. Proved $K_9$ absent (same technique, with an extra off-diagonal argument) and the five remaining frames present (explicit partitions). That completed three points.
6. Classified the 4-point frames, generalised the two constructions into lemmas, built evaluators for large $n$, and proved frame 20.
7. Wrote the first README, and for it did the literature check that should have come first.
8. Prompted by that check, proved the cycle frames absent and determined their images, which gives an infinite independent family.
9. Looked for one lemma covering the 18 fast-decaying 4-point frames. The first attempts, by first moments, failed because several of these frames have a looped point whose cluster could be large. The proof that worked asks instead where the points that send no arrow into a small cluster can go.
10. Settled the two frames with a host, 93 and 107, by merging the host's cluster into the central one. For 107 this made the "kernel inside a kernel" model from the numerics into a proof.
11. Settled 311 and 371 by combining "no small cluster without a host" with a cyclic version of the $K_9$ estimate.
12. For frame 215, found that one cluster determines the others, which allows an exact search. Simulation and an exact expectation point to "present, but only for very large $n$".
13. Did the same for 221 and 319. Both are plainly present in simulation. 319 could be proved present by a staged construction. For 221 the planned overlap analysis turned out to be unnecessary once the right sets were counted.
14. Stated the two existence proofs as general theorems, then extended them to forests of forced sets and to one link of precise size. Together they reach 10 of the 89 open five-point frames. That is fewer than hoped, and it shows where the general rule is still missing on the "present" side: two sets with a common $Z$.
15. Tried the critical-cycle method on the eleven open frames with a cycle of missing arrows. It applied to none directly, but led to a stronger sparse-frame theorem (9 more frames) and to an exact computation for one frame that corrected a first, wrong, guess of "no limit".
16. Consolidated: drew all four-point and five-point frames coloured by classification, recorded the patterns visible in them ([thesis/classification.md](thesis/classification.md)), and rewrote the README around the results.

17. Gave frame 215 an extended try and proved it present for $p=\tfrac12$. The step that made it work was to count independent sets instead of triples of clusters, so that configurations with the same independent set never appear as a pair; the rest is counting. This completed the four-point classification.

18. Stated the proof for frame 215 as a theorem for a family (frame 215 with further points that have all arrows) and for every $p$. The general statement is about an explicit exponent, and working it out showed that the answer depends on $p$: present for $p<0.7485$, no limiting probability for $0.7486<p<0.9509$, probably absent beyond. Confirmed with the exact expected count at $q=0.5,0.2,0.1,0.03$.

19. Double-checked frame 221 in the same way. Its restriction $p<1-1/e$ came from the proof, which used only typical configurations; a second-moment proof ([Theorem 55](thesis/statements/055-frame-221-every-p.md)) gives presence for $p<0.9313$ and no limiting probability beyond. Checked with the exact expected count and a simulation at $p=0.75$.

20. Relaxed the condition $q>1/e$ of [Theorem 39](thesis/statements/039-in-seeds.md) in the same way ([Theorem 57](thesis/statements/057-in-seeds-every-p.md)): present for $q>0.0687$, no limit below. The classes of the looped seeds are taken of size about $\sqrt L$ to leave room for the class of the seed without a loop.

21. Set out to prove a second-moment theorem for the open frames with loops at all points and to compute exponents for the others. Sorting the frames first showed that most have a hosted point and that the rest of the frame is then often an out-seed frame. That gave [Theorem 58](thesis/statements/058-anchored-out-seed.md) (an anchor with an out-seed, 26 frames, a construction, every $p$) and [Theorem 59](thesis/statements/059-chains.md) (three chains, second moment as in [Theorem 55](thesis/statements/055-frame-221-every-p.md)). 40 five-point frames remain, sorted by a heuristic exponent.

22. Proved the eight frames that the sorting expected to be present ([five-point-frames.md](thesis/five-point-frames.md)): 40703 by the out-seed construction applied twice, with a covering lemma for subsets of a set of $O(L)$ points; 30639 and 16239 by the second moment of frame 215, whose key estimate turned out to have a simpler and more general form; and five frames with an anchor and a seed without a loop by a second moment over pairs. Each prediction was checked by exact expected counts, and the five anchor frames by simulation, before the proof was written. 32 five-point frames remain.

23. Set out to prove the twelve "likely absent" frames absent. Eleven are, by three short first-moment theorems about a seed without a loop and its class ([five-point-frames.md](thesis/five-point-frames.md)). Working through the twelfth, 30139, showed that it is present, with the hosted cluster of size about $0.45L$; proved that, and confirmed it by simulation. 20 five-point frames remain.

24. Went through the 20 remaining five-point frames again, this time looking for a sub-configuration that every partition must contain and bounding its expected number, instead of sorting by ways of realising the frame. Ten are absent (Theorems [69](thesis/statements/069-isolated-pair.md) and [70](thesis/statements/070-cut-off-chain.md)), one more is present (15831, with a forced independent cluster of about $2\log_2\log_2n$ points). For four the first moment itself has no limit ([Theorem 71](thesis/statements/071-almost-absent.md)): it tends to $0$ along almost all sizes and grows like $\sqrt{\log n}$ along the rest. Nine frames remain open.

25. Introduced a third category, *oscillating* (no limiting probability), next to absent and present, and the holding label *almost absent* for the four frames of [Theorem 71](thesis/statements/071-almost-absent.md), which now have their own status in the classifier. `classification.md` defines the categories and lists the ranges of $p$ where they are known to change.

26. Restructured the notes for sharing. The twenty notes written along the way were replaced by three documents, one per frame size ([three-point-frames.md](thesis/three-point-frames.md), [four-point-frames.md](thesis/four-point-frames.md), [five-point-frames.md](thesis/five-point-frames.md)), and by one file per statement in [thesis/statements/](thesis/statements/README.md). Statements were renumbered globally from 1 to 72; duplicates were merged (the Poisson lemma, the lemma on small clusters, and the three parts of the chain theorem). The index there gives the former name of each statement. This file now cites statements by their new numbers, also where it describes steps taken under the old names.

27. Re-read all 72 statement files end to end (28 November 2026), checking each proof step, re-deriving the frame conditions from the arrow lists and recomputing the quoted constants. No result changed. Repairs: [Corollary 72](thesis/statements/072-almost-absent-density.md) had no proof and got one; a step in [Theorem 68](thesis/statements/068-two-seeds-one-class.md) that did not follow as written was replaced by a two-case bound; an exceptional probability in [Theorem 71](thesis/statements/071-almost-absent.md) was overstated ($e^{-L^{2}/2}$, now $e^{-L^{2}/4}$). Many references left dangling by the restructuring ("the theorem above", notation defined in another file, kernel citations to Theorem 1 instead of Theorem 3) were fixed, and the lemmas now say where their notation comes from. The README lists which proofs are written as changes to another proof, and those files say so. The legends of the four- and five-point figures cite statement numbers.

28. Wrote out the second moment of [Theorem 64](thesis/statements/064-anchor-with-seed.md) (an anchor with a seed without a loop) in full, as a test of the proofs that were only given as changes to another proof. The outline held. The full proof is self-contained and simpler than the outline: because the expected number is at least $n^{0.8}$, two ranges of the overlap $|S\cap S'|$ suffice besides $S=S'$, and the lemmas for frame 215 are not needed.

29. Took up the four *almost absent* five-point frames (13111, 14139, 15159, 30077). Seen from the anchor $v$ (the single point of the class that is cut off), the class of the seed has its typical size exactly when the lattice has the point $2$, and then every possible size of the class contributes an expected number of order $1$; that is where the growth like $\sqrt{\log n}$ comes from. A second moment in the manner of the rewritten Theorem 64 goes through at those sizes ([Theorem 73](thesis/statements/073-present-at-exceptional-sizes.md)): a partition exists with probability tending to $1$. With Theorem 71 this gives [Corollary 74](thesis/statements/074-oscillating-at-half.md): the four frames have no limiting probability at $p=\tfrac12$. They are now classified as *oscillating* (new status OSCILLATING in the classifier; ALMOST_ABSENT remains for frames that satisfy Theorem 71 only). The crude bounds of Theorem 64 were not enough here: for frame 13111 the set $S\cup\{v\}$ is itself independent, so each configuration comes with $k$ independent sets that share all but one point with $S$, and a separate argument (points that the second configuration would have to place in its class but cannot) was needed. A simulation confirms the expected number of configurations at $n\le512$ and that the count is not concentrated on few frames; it cannot show the limit, since even at the best sizes the expected number exceeds $1$ only for $n$ beyond about $2^{60}$. Unreviewed, and the claim with the smallest margin in this work.

## Wrong turns and corrections

These are recorded because they show where the reasoning was weakest.

- **The literature check came late** (step 7). Two results that had been written up as new were already known: kernels are almost surely absent (Le Bars 2002), and the criterion for a redundant axiom (Goranko 2020). The notes now say so.
- **Frame 107.** A first estimate of its expected number of partitions, $n^{-0.415}$, assumed a cluster of fixed size and was wrong. The numerics showed the cluster growing, which led to the "kernel inside a kernel" model and later to the proof.
- **The anchor rule in the classifier** was first too strict and missed four present frames; relaxing it changed the count of open four-point frames from 29 to 25.
- **Frame 319** was described as "plausibly absent" on the strength of a kernel-like heuristic. It is present; its exponentially growing count comes from configurations that almost never occur.
- **The fast-decaying four-point frames.** The first attempts at a common lemma, by first moments, failed. A first version of the argument that finally worked covered only 6 of the 18; strengthening the pattern that the "missing" points must have gave the host condition and all 18.
- **Frame 215.** Simulation alone would have suggested "absent" (a few percent of frames have a partition at every size that can be simulated). Only the exact expectation of the reduced count showed that it grows for very large $n$.
- **Frame 215, second moment.** The first attempt counted triples of clusters and was abandoned as too delicate, with the remark that the margin was thin. The second attempt showed the difficulty was an artefact of what was being counted.
- **Frame 215 and other $p$.** After the proof for $p=\tfrac12$ the summary said "a rough calculation suggests this holds for $q>0.3$". The careful calculation gives $q>0.2515$, and showed what had not been suspected: below that value the probability does not converge.
- **"The method should carry over" to the 55 five-point frames.** It carries over as written to one of them. In most of the others the seed does not determine the configuration.
- **"Most of the 17 frames with loops everywhere need a new second-moment theorem."** Wrong on the method: twelve of the 17 are present by a construction with an anchor, one more (40703) should yield to a repeated construction, and four look critical or absent.
- **"The nine frames with a cycle of missing arrows are candidates for slow decay."** Several of them (14203, 15735, 46971, 48503) are present by [Theorem 58](thesis/statements/058-anchored-out-seed.md).
- **"Combining anchors with seeds does not help below six points"** ([four-point-frames.md](thesis/four-point-frames.md)). True for forced classes, false for out-seeds.
- **The pattern "present frames have at most $2m-2$ missing arrows".** Frame 5495 has seven.
- **The sorting of the open five-point frames.** It considered a hosted cluster only as a single point, or all clusters of about $L$ points. Frame 30139, labelled absent, is present with a cluster of a fraction of $L$ points. The eight "present" predictions were right; the labels of the 20 frames still open are unreliable.
- **The labels "critical" and "absent or critical" for the last 20 frames.** Of the 13 "critical" ones, six are absent with probability about $1/\log n$, one is present (15831), four have a first moment without a limit, and two are still open. Of the 7 "absent or critical", four are absent with probability $n^{-0.8}$, two are expected present (40699, 46973) and one is open. The label had lumped together frames that behave in four different ways.
- **Frame 221.** A second-moment proof with a case analysis of overlapping configurations was planned and partly worked out for frame 215. For 221 it turned out to be unnecessary: counting sets of a slightly different size, for which everything is typical, makes the proof short.
- **The seed theorems** were expected to settle many of the open five-point frames and settled 10 of 89. Combining anchors with seeds, announced as a next step, cannot apply below six points.
- **Frame 15799** was briefly thought to be a candidate for a frame with no limiting probability. The estimate had dropped one factor; the exact computation shows the count tends to $0$. The script used for it also had a truncation error for $n>2^{66}$ in its first version, found when the peak values did not follow the expected pattern.
- **Bounds that are only asymptotic.** Several closed forms exceed $1$ for every $n$ one could compute with. The limit statements are unaffected, and each note has a table comparing its bound with exact values.

## What the claims rest on

- The programme is the one in Goranko (2020): determine the minimal absent frames. By Proposition 4.6 there, that is the combinatorial core of axiomatising $ML^{as}$.
- The completeness side (derivability, Kripke completeness, recursive axiomatisability) has not been touched.

## What to be careful about

- All proofs are unreviewed. The independent checks are: exact rational arithmetic for small $n$, exact sums against the bounds at many $n$, brute-force p-morphism searches, and for $n=4$ an exhaustive check over all 65,536 frames.
- Several closed-form bounds only become smaller than 1 for very large $n$ (frame 20: beyond $10^{12}$; the sparse-frame theorem at four points: beyond $10^{60}$; $K_9$: far beyond anything computable). The limit statements are unaffected, and the intermediate bounds are effective early.
- The numerics are for $p=\tfrac12$ in double precision, with stated ranges of validity.
- The 4-point classification depends on the 3-point proofs.

## Method

The work was done in conversation with Claude Code. A typical step was: compute first (exact sums, brute-force searches, simulation), look at which configurations dominate, guess the mechanism, write a proof, then compare the main inequalities of the proof with exact values at several $n$. Each general result was also added to the classifier as a rule, with a unit test that it never contradicts a result of the opposite kind on any frame with up to five points. Those tests never failed; it was the comparisons with exact values that caught several of the errors listed above.
