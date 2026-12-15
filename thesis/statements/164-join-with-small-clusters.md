# Lemma 164: The join lemma gives partitions with small clusters

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: as Lemma 100 (the frames below: p = 1/2). First needed for frames with seven and more points (Corollary 165). [Index and notation](README.md).*

[Lemma 100](100-join-lemma.md) proves that a join $\mathcal F_X\bowtie\mathcal F_Y$ is present, but its condition (Y) allows the clusters of the second part to have together up to $pn/8$ points. With the clusters of the first part this is less than $\frac{pn}{2(r+1)}$ only for $r\le2$, so [Lemma 81](081-adding-complete-points.md) could add at most two complete points. In fact the clusters that the proofs of (Y) produce are much smaller. This lemma records that, with the small change to Lemma 100 that it needs.

## Statement

Notation of Lemma 100: $V$, $D$, $s_n=(\log n)^{2}$, configurations $\omega$ with union $U_\omega$, conditions (X) and (Y), the events $H_U$.

For a sequence $\beta_n\le pn/8$ let $H^{\beta}_U$ be the event $H_U$ with "of total size at most $pn/8$" replaced by "of total size at most $\beta_n$", and let **(Y$_\beta$)** be the condition $\max_{|U|\le s_n}P(\neg H^{\beta}_U)\to0$.

**Lemma 164.**

- (a) If $\mathcal F_X$ satisfies (X) and $\mathcal F_Y$ satisfies (Y$_\beta$), then with probability tending to $1$ the random frame has an $\mathcal F_X\bowtie\mathcal F_Y$-partition whose non-central clusters have together at most $s_n+\beta_n$ points.
- (b) At $p=\frac12$, (Y$_\beta$) holds with $\beta_n=s_n$ for frames 215, 46973, 40699, 5 and 11, and with $\beta_n=(1+\theta_2)L+2n^{1-a}$, where $\theta_1,\theta_2$ are the constants of [Theorem 32](032-frame-221-present.md) and $a=q\theta_1/8>0$ is the constant of [Lemma 34](034-frame-221-given-set.md), for frame 221. These are the six frames that `CentralFrames.joinPresent` accepts as the part $\mathcal F_Y$.
- (c) Under the hypotheses of [Lemma 103](103-adding-a-source.md), with probability tending to $1$ the random frame has an $\mathcal F'+_ts$-partition whose non-central clusters have together at most $3s_n$ points.

## Proof

(a) The proof of Lemma 100 is used word for word with $H^{\beta}_U$ in place of $H_U$. In step 1, the central cluster $A$ misses at most $s_n+\beta_n\le s_n+pn/8<pn/2$ points, so $Z(A)=\emptyset$ on $D$ as before; and the non-central clusters are the $P_t\subseteq U_\omega$ and the $Q_u$, together at most $s_n+\beta_n$ points. In step 2 the only property of $H_U$ that is used is that, for fixed inner-out arrows, it is a union, over the families $(Q_u)$ of disjoint non-empty subsets of $V\setminus U$ that satisfy the conditions on the inner-out arrows, of events that are increasing in the cross arrows. Restricting the families to those of total size at most $\beta_n$ gives a union over fewer families of the same events; it is still increasing. Step 3 is unchanged, with $\delta_n$ the maximum of $P(\neg H^{\beta}_U)$.

(b) In each proof of (Y) the witnesses are named, and their sizes can be read off.

- *Frames 215, 46973, 40699* (Lemma 100, (a) of "When the hypotheses hold"): the witness is a configuration $\omega$ disjoint from $U$ with $G_\omega$, and the sets $Q_u$ are its clusters $P_t\subseteq U_\omega$. By (X), $|U_\omega|\le s_n$.
- *Frames 5 and 11* ([Lemma 101](101-three-joins-present.md), the extension step and "(Y) for frame 11"): the witnesses are $S$ and $C$ with $|S|=k\le L$ and $|C|\le3L/q$; together at most $L+3L/q\le s_n$ for large $n$.
- *Frame 221* (Lemma 101, "(Y) for frame 221"): the witnesses are $S$, $C$, $Q$ with $|S|=k\le L$, $|C|\le\theta_2L$ and $|Q|\le2n^{1-a}$, by (1) and (2) of Lemma 34. Together at most $(1+\theta_2)L+2n^{1-a}$ points, as is said there. (For $p<1-1/e$, in particular for $p=\frac12$.)

In each case the proof of (Y) shows that these witnesses exist outside an event of probability $o(1)$, uniformly in $|U|\le s_n$; that is (Y$_\beta$).

(c) In the proof of Lemma 103 the partition found on $G_\omega\cap K_\omega\cap D$ has the non-central clusters $P_u\subseteq U_\omega$ and $P_s=R$, with $|U_\omega|\le s_n$ and $|R|\le2s_n$ by the definition of $K_\omega$. **Q.E.D.**

## Remarks and checks

- **Not needed for $r\le2$.** With (Y) as stated in Lemma 100 the non-central clusters have together at most $s_n+pn/8\le pn/6$ points for large $n$, so Lemma 81 applies directly for $r=1$ and $r=2$. Part (a) is needed for $r\ge3$.
- **Another way to see the join.** $(\mathcal F_X\bowtie\mathcal F_Y)^{+r}$ is the join of $\mathcal F_X$ with $\mathcal F_Y^{+r}$. Proving (Y) for $\mathcal F_Y^{+r}$ would need the same bound on the sizes of the witnesses, so nothing is gained.
- Not reviewed by a person. Written by an AI session in December 2026; to be checked by a separate session before it is numbered. Point to check: in (b), that the witness of (Y) in Lemma 100 (a) consists of the clusters only (the auxiliary sets of a configuration lie in the central cluster and do not count).

- Checked by a second AI session, not reviewed by a person. Correct: restricting the witnesses keeps the event a union of events increasing in the cross arrows, so Harris's inequality in step 2 of Lemma 100 still applies; the sizes of the witnesses match the files.
- *Lean: verified (a) (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S164a`, `S164a_plus` (`Maths/Statements/S100.lean`), and (b) for frame 11 (`S101b`). **Not verified:** (b) for other frames, (c). No error found. Only the standard axioms; the Lean statement was read by the author.
