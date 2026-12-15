# Corollary 82: The second-moment frames with further complete points

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: as for the frame in question. First needed for frames with six and more points. [Index and notation](README.md).*

**Corollary 82.** Let $\mathcal F$ be one of the following frames, and let $\mathcal F^{+r}$ be $\mathcal F$ with $r\ge0$ further complete points ([Lemma 81](081-adding-complete-points.md)). Then $\mathcal F^{+r}$ is present, for the same values of $p$ as $\mathcal F$.

| Frame $\mathcal F$ | Proved present in | Range of $p$ | Size of the non-central clusters in the partition found |
|---|---|---|---|
| 221 | [Theorem 55](055-frame-221-every-p.md), [Corollary 56](056-frame-221-ranges.md) | $p<0.9313$ | $O(L)$, and one cluster of at most $2n^{2/3}$ points |
| 319 | [Theorem 36](036-frame-319-present.md) | every $p$ | $O(L)$ |
| 215 | [Theorem 45](045-frame-215-present.md), [Corollary 53](053-type-e-present.md) | $p<0.7485$ | $O(L)$ |
| 16253, 30203, 30653, 30139, 15831 | [Theorem 59](059-chains.md) | $p=\tfrac12$ | $O(L^{2})$, except one cluster of at most $n^{0.6}$ points in 30139, of at most $2n2^{-\sqrt L/8}$ points in 30653, and the cluster $Z(T)\setminus T$ of 15831, with between $n/(2L^2)$ and $n/L^2$ points (still $o(n)$) |
| 40703 | [Theorem 61](061-frame-40703-present.md) | every $p$ | $O(L)$ |
| 30639, 16239 | [Theorem 62](062-frames-30639-16239-present.md) | $p=\tfrac12$ | $O(L)$ |
| 30191 | [Theorem 77](077-frame-30191-present.md) | $p=\tfrac12$ | $O(L)$ |
| 46973, 40699 | [Theorem 79](079-mutual-pair-frames-present.md) | $p=\tfrac12$ | $O(L)$ |

*Proof.* Each of the proofs listed shows that with probability tending to $1$ there is an $\mathcal F$-partition of a particular kind, in which the non-central clusters have the sizes in the last column and the central cluster consists of all other points. Those sizes are $o(n)$, so for large $n$ the condition of [Lemma 81](081-adding-complete-points.md) holds, and the lemma gives an $\mathcal F^{+r}$-partition on the event $D_r$. **Q.E.D.**

## Remarks and checks

- **For frame 215** this is the family of type E, and the statement is part of [Theorem 52](052-type-e.md), where the same division into blocks is used. For the other frames it is new.
- **For other values of $p$** the frames 221 and 215 with complete points oscillate or are absent exactly as the frames themselves, by [Lemma 9](009-transfer-down.md) (noted before Lemma 81) and the remark "Oscillating frames" after it.
- **In the classifier.** `CentralFrames.withoutCompletePoints` removes the complete points of a frame, and the rules for the frames above are applied to what is left. For frames with at most five points this changes nothing: the only present frame that is one of the above with a complete point added is 30207, which is frame 215 with one.
- **What this does not give.** A six-point frame that contains one of these frames without the further point being complete is not covered. The families of [Theorem 83](083-anchor-families.md) are of that more general kind.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct. Precisions: the upper bounds on the cluster sizes that the table needs are one-line Chernoff bounds (the proofs of Theorem 59 state only lower bounds); frame 221 with a complete point is also a present five-point class, recognised by the seed rule directly, so 30207 is the only one that *needs* this rule. **The classifier applied `withoutCompletePoints` also to twelve rules whose theorems are not in the table above** (Theorems 104, 105, 115, 117, 119, 121, 123, 131, 133, 135, 136, 138). No frame with at most six points is affected, since those rules need six points after the removal; for seven or more points it was unjustified, and the classifier now passes the whole frame to those rules.
- *Lean: verified in part (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S082_S010`, `S082_S041`, `S082_S042`, `S082_S058`, `S082_215`, `S082_319_frames` (`Maths/Statements/S081.lean`): for the anchor, out-seed, forest and anchored out-seed theorems and frames 215 and 319. **Not verified:** the other frames of the list. No error found. Only the standard axioms; the Lean statement was read by the author.
