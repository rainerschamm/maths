# Corollary 165: The presence theorems from 100 on, with further complete points

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for frames with seven and more points. [Index and notation](README.md).*

[Corollary 82](082-families-with-complete-points.md) adds complete points to the second-moment frames known in November 2026. Since then the six-point classification has added many presence theorems, and the classifier applies each of them to frames with exactly six points. In a stratified sample of the unsettled seven-point frames, 573 of 1833 are a present or oscillating six-point frame with one complete point. This corollary settles all of them, by going through the partition that each proof constructs.

## Statement

$\mathcal F^{+r}$ is $\mathcal F$ with $r$ further complete points ([Lemma 81](081-adding-complete-points.md)).

**Corollary 165.** Let $p=\tfrac12$ and $r\ge1$. If $\mathcal F$ is a frame that is proved present by one of the statements in the table below (with the hypotheses of that statement), then $\mathcal F^{+r}$ is present.

The class says which lemma is used. **S**: in the partition that the proof constructs, the non-central clusters have together $o(n)$ points, with probability tending to $1$; then Lemma 81 applies. **L**: some non-central cluster has of the order of $n$ points; then Lemma 163 applies, with the anchor set $V$ and the exceptional set $X$ of the last column. **(own)**: the hypotheses of the statement already admit complete points, so $\mathcal F^{+r}$ satisfies them and nothing is needed (the class S argument applies as well).

"$\subseteq Z(X)$, $|X|=j$" means that the cluster is contained in the set of points that send no arrow into $X$, so that it has at most $2n2^{-\min(j,L)}+L^{3}$ points by Lemma 162. $M=L+1$.

| Statement (rule of `CentralFrames`) | Class | Non-central clusters and their sizes | Where in the proof |
|---|---|---|---|
| Lemmas 100, 101 (`joinPresent`) | S | the clusters of the two parts, together at most $2s_n+2n^{1-a}$, $s_n=(\log n)^2$ | Lemma 164 (a), (b) |
| Lemma 103 (`sourceAdded`) | S | $P_u\subseteq U_\omega$, $P_s=R$; together at most $3s_n$ | Lemma 164 (c); proof of Lemma 103, "$K_\omega$ gives a partition" |
| Theorem 104 (`chainWithTwoChoices`) | S | $S,C,P,D,E$; $\lvert\mathcal U\rvert\le8L$ | "A good configuration gives a partition" |
| Theorem 105 (`treeFrame`) | S | five clusters of at most $M\max(1,\rho)$ points each ($\rho$ a constant) | "Sizes"; the paragraph after the list of requirements ("$A$ has all but $O(L)$ points") |
| Theorem 107 (`anchorSeedSource`) | L | $P_y=\{v\}$, $S,C,Q$ with $\lvert T\cup Q\rvert<5L$, $P_h=\mathrm{Zv}(v)\setminus T$ (about $n/2$); $A=\mathrm{Pre}(v)\setminus(T\cup Q)$. $V=\{v\}$, $X=T\cup Q$ | "A configuration gives a partition" |
| Theorems 112, 114 (`seedClass`) | S (own) | $S$ ($\le L$), $C$ ($\lfloor0.4L\rfloor$, resp. $\lfloor0.1L\rfloor$), $P_r=R_S$ ($\le4L$), $P_t$ of types B, D, N ($\lceil2L\rceil$), $P_a$ ($\lceil2L\rceil$), $P_b$ ($\rho\le L$, Lemma 113), type Z $\subseteq Z_C\subseteq Z(C)$: at most $4n^{0.6}+L^3$, resp. $4n^{0.9}+L^3$ | Stage 3, "The clusters"; a complete point is a third point of type N, and (T1)–(T5), (P1)–(P4) still hold |
| Theorem 115 (`mutualPairDoubled`) | S | $R,Q,T,V_1,V_2$; $\lvert\mathcal U\rvert\le5M$ | end of "Sizes and configurations" |
| Theorem 117 (`mutualPairBoth`) | S | $\lvert\mathcal U\rvert\le5M$ | "A good configuration gives a partition" |
| Theorem 118 (`mutualPairTyped`) | S (own) | $R,Q,T$ ($\le3M$), types B, D, N ($\lceil2L\rceil$), type Z $\subseteq Z(T)$, $\lvert T\rvert=\lfloor0.4L\rfloor$: at most $4n^{0.6}+L^3$ | Step 3, stage 2; a complete point is a further point of type N |
| Theorem 119 (`mutualPairMissed`) | S | $R,Q,T$ ($\le3M$), $P_u$ ($\le5L$), $P_w\subseteq Z(T)$, $\lvert T\rvert=\lfloor0.9L\rfloor$: at most $4n^{0.1}+L^3$ | Step 3, stages 1 and 2 |
| Theorem 121 (`threeCyclePendant`) | S | $R,Q,S,T$ ($\le4M$), $V\subseteq Z(T)$, $\lvert T\rvert=\lfloor0.9L\rfloor$ | Step 3 |
| Theorem 123 (`trianglePendant`) | S | $X,Y,W,T$ ($\le4M$), $V\subseteq Z(T)$, $\lvert T\rvert=\lfloor0.9L\rfloor$ | Step 3 |
| Theorem 124 (`seedClassMissed`) | S | $S$, $C$ ($\lfloor0.4L\rfloor$), $P_r$ ($\lceil0.7L\rceil$), $P_g\subseteq Z(P_r)$: at most $2n^{0.3}+L^3$, $P_f\subseteq Z(C)$: at most $4n^{0.6}+L^3$ | Stages 1 to 3 |
| Theorems 126, 127, 128, 129 (`seedClassKernel`, `…Avoided`, `…IndependentMissed`, `…InnerSet`) | S | $S,C$ (resp. $X$), $T$ ($\le2M+y$), $V_1\subseteq Z(C)$ (resp. $Z(X)$): at most $8L+L^3$, $V_2\subseteq Z(T)$, $\lvert T\rvert=y$, $2^{-y}\le1/(2L^2)$: at most $n/L^2+L^3$ | Step 3 |
| Theorem 130 (`seedSplitClass`) | S (own) | $S$, the parts $C_c$ ($\lfloor\theta_cL\rfloor$), $P_r$ ($\le6L$), clusters of the first kind ($\lceil2L\rceil$), free clusters $\subseteq Z(C_c)$ for some $c$ with $\theta_c<1$: at most $4n^{1-\theta_c}+L^3$ | Stage 3; a complete point is a further point with $P_u=R_u=\emptyset$, and (S1)–(S4) still hold with the same $\theta_c$ |
| Theorem 131 (`mutualPairMissedFourth`) | S | case (i): $R,Q,T$, $V$ ($L/16\le\lvert V\rvert\le L/2$), $P_w\subseteq Z(V)$: at most $2n^{15/16}+L^3$; case (ii): $\lvert V\rvert=k$, $2^{-k}\le1/(L\log_2L)$, $P_w\subseteq Z(V)$: at most $2n/(L\log_2L)+L^3$ | Step 3, both cases |
| Theorem 132 (`seedClassTypedAtT`) | S (own) | $S,C,T$ ($\lvert T\rvert=y$, $2^{-y}\le L^{-2}$), types B, D, N ($\lceil2L\rceil$), type Z $\subseteq Z(T)$: at most $2n/L^2+L^3$ | Step 3, "The clusters"; a complete point is a further point of type N |
| Theorem 133 (`seedThreeLevelChain`) | S | $S,C,T,Y$ ($\le3M+y$), $P_w\subseteq Z(Y)$, $2^{-y}\le L^{-2}$: at most $2n/L^2+L^3$ | Step 3 |
| Theorem 135 (`mutualPairPendantMissed`) | S | $\lvert\mathcal U\rvert\le5M$ | "A good configuration gives a partition" |
| Theorem 136 (`bipartitePath`) | S | $P_1,\dots,P_5$, at most $M$ points each | Step 3 |
| Theorem 138 (`coreWithLeaf`) | S | $\lvert\mathcal U\rvert\le5M$ | Step 3 |
| Theorem 139 (`anchorSeedSourceFree`) | L | as Theorem 107 if $z\to y$; if $z\not\to y$: $P_h=\mathrm{Zv}(v)\setminus(T\cup Q)$, $A=\mathrm{Pre}(v)\setminus T$. $V=\{v\}$, $X=T\cup Q$, $\lvert X\rvert<5L$ | "A configuration gives a partition" |
| Theorem 140 (`anchorSeedSplitClass`) | L | $P_y=\{v\}$, $S,C,R$ ($\lvert T\rvert<3L+6$), $P_h=\mathrm{Zv}(v)\setminus T$; $A=\mathrm{Pre}(v)\setminus T$. $V=\{v\}$, $X=T$ | "A configuration gives a partition" |
| Theorem 141 (`mutualPairSeedHosts`) | S | $R,Q,S$ ($\le2.05L+2$), $P_1\subseteq Z(Q)$, $\lvert Q\rvert=\lceil0.45L\rceil$: at most $2n^{0.55}+L^3$; $P_2\subseteq Z(S)$, $\lvert S\rvert=\lceil0.6L\rceil$: at most $2n^{0.4}+L^3$ | Step 3 |
| Theorem 142 (`anchorSeedTwoParts`) | L | $P_y=\{v\}$, $S,C_1,C_2$ ($\lvert T\rvert\le3L+5$), $P_h=\mathrm{Zv}(v)\setminus T$; $A=\mathrm{Pre}(v)\setminus T$. $V=\{v\}$, $X=T$ | "A configuration gives a partition" |
| Theorem 143 (`thinAnchor215`) | S | $S,C,P,Y$ ($\lvert U_\omega\rvert\le4L$), $P_K=Z(Y)\cap O$: at most $2nq^{r}\le n/L$ by (E2) of its event $\mathcal E$ | Section 6, "The partition" |
| Theorem 149 (`chainSourcePresent`) | L | $S,C,Q$ and the anchor $T$ of three points ($\lvert\mathcal U\rvert<6L$), $P_h=Z(T)\setminus(T\cup Q)$ (about $n/8$); $A$ = the points outside $\mathcal U\cup Z(T)$. $V=T$ ($a=3$), $X=S\cup C\cup Q$ | "A configuration gives a partition" |
| Theorem 150 (`anchorSetInSeedClass`) | L | $S$, $C$ ($\le17.5L$), the anchor $V$ of three points, $P_z$ ($Q$, or $Q^{*}$ of about $n/64$ points), $P_h=\mathrm{Zv}(V)\setminus(T\cup P_z)$; $A=\mathrm{Pre}(V)\setminus T$. Anchor set $V$ ($a=3$), $X=S\cup C$, $\lvert X\rvert<19L$ | "A configuration gives a partition" |
| Theorem 153 (`seedTwoPartsTwoLeaves`) | S | $S,C_1,C_2,V_1,V_2$; at most $5M$ points | Step 3 |
| Theorem 155 (`pairRegionLeaf`) | S | $R,Q,T,V,X$; at most $6L$ points | Step 3, "A good core with $N_\kappa\ge1$ gives a partition" |
| Theorem 158 (`seedClassSharedLeaf`) | S | $S,C,T,B,V$; at most $5M$ points | "The partition" in stage 2 and step 3 |

No statement in the list had to be left out. The two oscillating families (Theorem 147; Corollary 94 with Theorems 93 and 159 to 161) are in Corollary 166.

## Proof

Each of the proofs cited shows that, with probability tending to $1$, the random frame has an $\mathcal F$-partition of the particular shape described in the place named in the last column. The rows are of three kinds.

**Class S.** The third column lists every non-central cluster of that partition. Each is of one of two kinds:

- its size is fixed by the construction, or bounded on the event on which the construction succeeds (for example $1.5L\le|R_S|\le4L$ in stage 1 of Theorem 112 is one of the conditions for $S$ to be counted); all these bounds are $O(L)$;
- it is contained in $Z(X)$ for another cluster $X$ of the same partition whose size is fixed and at least $j_n\to\infty$. (Read off the definitions: $Z_C$ is the set of points outside $S\cup C$ that send no arrow into $C$; $V$ in Theorems 121 and 123 is the set of points of $O$ that send no arrow into $T$; and so on. In Theorems 112, 114, 118, 130 and 132 the cluster of the first point of type Z, respectively of a free point, takes *all* remaining points of $Z_C$, $Z_T$ or of a pattern, which is why it is bounded by the whole set $Z(\cdot)$.) By Lemma 162, with probability tending to $1$ every such set has at most $2n2^{-\min(j_n,L)}+L^{3}$ points, whatever the configuration.

The proofs state only the lower bounds for these clusters; the upper bounds are the ones just given. So, on the intersection of the event of the proof, the event of Lemma 162 and (for Theorem 143) the event $\mathcal E$ there, the non-central clusters have together at most

$$
O(L^{3})+O\big(n^{15/16}\big)+\frac{2n}{L\log_2L}+\frac{2n}{L^{2}}+\frac nL=o(n)
$$

points (the largest term that occurs in the table is $n/L$, in Theorem 143). For $n\ge n_0(r)$ this is at most $\frac n{4(r+1)}=\frac{pn}{2(r+1)}$, and on the event $D_r$ of Lemma 81 the frame has an $\mathcal F^{+r}$-partition. For the first two rows the partitions with small clusters are those of Lemma 164.

**Class L.** In each of these proofs the central cluster of the partition constructed is given by a formula, and it satisfies (1) of Lemma 163:

- Theorems 107, 139, 140, 142: $A=\mathrm{Pre}(v)\setminus X'$ with $X'\subseteq X$, and $\mathrm{Pre}(v)=\mathrm{Pre}^{*}(\{v\})$. So $A\supseteq\mathrm{Pre}^{*}(\{v\})\setminus X$, with $|X|<5L$.
- Theorem 149: $A$ is the set of points outside $\mathcal U=S\cup C\cup T\cup Q$ that are not in $Z(T)$, that is, that send *some* arrow into the three-point set $T$. A point of $\mathrm{Pre}^{*}(T)$ is outside $T$ and sends an arrow to every point of $T$, so it is not in $Z(T)\cup T$. Hence $A\supseteq\mathrm{Pre}^{*}(T)\setminus(S\cup C\cup Q)$, and $|S\cup C\cup Q|<6L$.
- Theorem 150: $A=\mathrm{Pre}(V)\setminus T$, where $\mathrm{Pre}(V)$ is the set of points outside $V$ with some arrow into $V$, and $T=S\cup V\cup C$. Again $\mathrm{Pre}^{*}(V)\subseteq\mathrm{Pre}(V)$, so $A\supseteq\mathrm{Pre}^{*}(V)\setminus(S\cup C)$, and $|S\cup C|\le L+17.5L$.

With $a=1$, respectively $a=3$, we have $\kappa n=n/(8(r+1))$, respectively $n/(32(r+1))$, which exceeds $19L$ for large $n$. So on the event $E_{r,a}$ of Lemma 163, which has probability tending to $1$, the frame has an $\mathcal F^{+r}$-partition. The large clusters ($P_h$, and $Q^{*}$ in Theorem 150) are kept as they are; Lemma 163 asks nothing of them.

**(own).** For Theorems 112, 114, 118, 130 and 132 the frame $\mathcal F^{+r}$ satisfies the hypotheses of the same theorem, with the new points among the third points (type N: arrows to and from $c$, respectively $t$), respectively among the further points of Theorem 130 with $P_u=R_u=\emptyset$ (the third condition of (S4) reads $0<1$). The other hypotheses do not mention the new points except through "all arrows among the third points are present", "$s$ has an arrow to every third point" and the like, which hold. So these theorems give the conclusion directly. **Q.E.D.**

## Remarks and checks

- **Statements that already allow further points and are not in the table.** [Lemma 10](010-anchor-construction.md) (a complete point joins the set $B$; (A1) and (A2) still hold), [Theorem 83](083-anchor-families.md) (a), which is Theorem 64 with further points, and Theorems 85 and 86 are stated for any number of points; their classifier rules (`anchors`, `anchorSeed`, `outForest`, `anchoredOutForest`, `anchoredInStar`) are applied to frames of any size. This draft did not re-examine them.
- **How slowly some bounds become small.** For Theorems 126 to 129, 131 (ii), 132, 133 and 143 the largest non-central cluster has about $n/L^{2}$, $n/(L\log_2L)$ or $n/L$ points. That is $o(n)$, but the size $n_0(r)$ from which Lemma 81 applies grows fast with $r$ (for Theorem 143 one needs roughly $L>4(r+1)$, that is $n>2^{4(r+1)}$). This does not affect the statement.
- **What was read.** For every row the construction of the partition and the definitions of the sizes were read in the statement file. The second-moment parts of the proofs were not re-examined; the corollary rests on those theorems as they stand (each has been checked by a second AI session only). For Theorem 105 the general construction was read ("Sizes" and the passage to a partition); the fourteen classes of Corollary 105 were not gone through one by one.
- **The proposed change to the classifier.** In `CentralFrames.status`, `e0 = withoutCompletePoints(e)` is already computed. Add one clause after the `OSCILLATING` line and before the `ALMOST_ABSENT` line:

  ```java
  else if (e0.length < e.length && (st0 = withCompletePoints(e0)) != null) st = st0;   // Corollaries 165, 166
  ```

  where `withCompletePoints(f)` returns the status of the first of the following rules that holds for `f`, in the order of `status`, and `null` if none does:
  MOMENT for `chainWithTwoChoices`, `treeFrame`, `mutualPairDoubled`, `mutualPairBoth`, `mutualPairTyped`, `mutualPairMissed`, `threeCyclePendant`, `trianglePendant`, `mutualPairMissedFourth`, `mutualPairPendantMissed`, `bipartitePath`, `coreWithLeaf`; JOIN for `joinPresent`; SOURCE for `sourceAdded`, `anchorSeedSource`, `anchorSeedSourceFree`; CHAIN for `seedClass > 0`, `seedClassMissed`, `seedClassKernel`, `seedClassAvoided`, `seedClassIndependentMissed`, `seedClassInnerSet`, `seedSplitClass`, `seedClassTypedAtT`, `seedThreeLevelChain`; ANCHORED for `anchorSeedSplitClass`; MOMENT for `mutualPairSeedHosts`; ANCHORED for `anchorSeedTwoParts`; MOMENT for `thinAnchor215`; CHAIN for `chainSourcePresent`; ANCHORED for `anchorSetInSeedClass`; CHAIN for `seedTwoPartsTwoLeaves`; MOMENT for `pairRegionLeaf`; CHAIN for `seedClassSharedLeaf`; and OSCILLATING for `(anchoredMutualPair(f) && criterionWithTies(f)) || cutOffReachedByAnchor(f)` (Corollary 166).

  (*Added 11 December 2026:* this clause is in `CentralFrames.status`, as `withCompletePoints(e0, almostAbsent(e) || criterionWithTies(e))`. The second argument, `almostAbsentItself`, is true when Theorem 71 or 92 holds for the frame with its complete points; then only OSCILLATING is returned, since presence would contradict those theorems. The seven-point counts in [seven-point-classes.tsv](../seven-point-classes.tsv) were computed with it.)

  No rule method has to be changed. The methods that test `e.length == 6` (all of the above except `joinPresent`, `sourceAdded`, `seedClass`, `mutualPairTyped`, `seedSplitClass`, `seedClassTypedAtT`) then accept exactly the frames that are an accepted six-point frame with any number of complete points, because they are handed the six-point frame. `joinPresent` applied to the whole frame rejects it (a complete point is a third component of the absent graph), and `sourceAdded` applied to the whole frame collapses the source to a six-point frame that is not in its list; applied to `e0` both work as for six points. `seedClass`, `mutualPairTyped`, `seedSplitClass` and `seedClassTypedAtT` already accept frames of any size with complete points, by the hypotheses of their theorems.

  Because the clause comes after all other presence rules and after `OSCILLATING`, it can only change a status that would otherwise be ALMOST_ABSENT or OPEN. No frame with at most six points has either, so the counts for three to six points do not change. An equivalent change is to pass `e0` to each of the calls in place; then the labels of some frames with at most six points could change (for example a five-point frame that `joinPresent(e0)` accepts and that is now SEED), which the separate clause avoids.
- **Check on the sample** (scratch programs, not kept; the clause is now `CentralFrames.withCompletePoints`). Of the 1833 unsettled seven-point frames of the sample (all have status OPEN, so no absence rule applies to any of them), 573 have a complete point; in all 573 the frame without it has six points and is settled by the clause: MOMENT 328, JOIN 87, SOURCE 74, CHAIN 58, ANCHORED 23, OSCILLATING 3, and the status given by the clause equals the classifier's status of the six-point frame in all 573. By rule: `treeFrame` 90, `joinPresent` 87, `thinAnchor215` 60, `trianglePendant` 46, `coreWithLeaf` 43, `sourceAdded` 43, `mutualPairMissedFourth` 23, `anchorSeedSource` 21, `bipartitePath` 19, `seedThreeLevelChain` 18, `seedClassMissed` 15, `anchorSeedTwoParts` 15, `chainWithTwoChoices` 13, `mutualPairPendantMissed` 13, `seedClassSharedLeaf` 13, `anchorSeedSourceFree` 10, `pairRegionLeaf` 7, `mutualPairMissed` 6, `chainSourcePresent` 6, `threeCyclePendant` 5, `anchorSeedSplitClass` 4, `anchorSetInSeedClass` 4, `seedTwoPartsTwoLeaves` 4, `mutualPairSeedHosts` 3, `seedClassAvoided` 2, and 3 by `anchoredMutualPair` with `criterionWithTies`. So 63 of the 573 rest on Lemma 163 (60 of class L and the three oscillating frames) and 510 on Lemma 81 with Lemmas Lemma 162 and Lemma 164. For frames with three to five points the clause accepts 16 classes, all of which the classifier already has as present.
- **What this does not give.** A seven-point frame that contains a present six-point frame without the seventh point being complete. And nothing for other values of $p$.
- Not reviewed by a person. Written by an AI session in December 2026; to be checked by a separate session before it is numbered.

- Checked by a second AI session, not reviewed by a person. Correct, and no theorem needs to be left out: the construction of the partition was read in every listed statement file. Class L: the central cluster is as the table says in each case, and the proof's own event $E_*$ is part of the event of probability tending to $1$. Class S: every non-central cluster is $o(n)$ (for Theorem 105 the general construction and three of the fourteen classes were checked; Theorem 143 is rightly in class S, its largest cluster having at most $n/L$ points). Precisions: in the row of Theorem 105 read "the non-central clusters"; in the row of Theorem 158 the bound is $O(L)$; in the row of Theorem 150 the file's own bound is $|D_\omega|<40L$. An exhaustive check of all 194 six-point classes that the classifier clause accepts, with one complete point added, found no absence rule holding for any of them and no frame with a presence result for which Theorem 71 or 92 holds.
- *Corrected 12 December 2026, from the referee of chapter 7 of the monograph (an AI session):* for $a=1$ at $p=\frac12$, $\kappa n=n/(8(r+1))$, not $n/(4(r+1))$ (which is the threshold $pn/(2(r+1))$ of Lemma 81). Only $\kappa n>40L$ for large $n$ is used, so nothing changes.
- *Lean: partly verified (26 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S165*.lean`; theorems `S165_<row>`): at p = 1/2 and every r for the rows 100/101, 107, 112, 114, 115 (through 118), 118, 121, 123, 130 (the case without the point r), 132, 136, 138, 139, 140, 142, 149, 150, 153; row 149 with t = 0 by class S, since the Lean configuration has |T| → ∞. Not verified: the rows 104, 126–129, 131, 133, 141, 143, 155, 158, and the rows of theorems not in Part 1 (103, 105, 119, 124, 135). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: the remaining rows (26 December 2026)* (`Maths/Statements/S165S104.lean`, `S165S126`–`S165S129`, `S165S131`, `S165S133`, `S165S141`, `S165S143`, `S165S155`, `S165S158`; summary `S165.lean`): the rows 104, 126–129, 131, 133, 141, 143, 155 and 158. So every row of the monograph's table is verified at p = 1/2 for every r, row 130 only for the case without the point r (the only case of Theorem 130 in Lean). The rows 103, 105, 119, 124, 135 of this file are not in the monograph's table and not in Lean. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
