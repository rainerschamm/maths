# Theorem 187: A tiny hosted point in a determined scheme

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. Extends [Theorems 185](185-determined-schemes-with-leaf-groups.md) and [186](186-determined-schemes-with-one-choice.md) by one point whose cluster has only about $2\log_2L$ points. Computer-assisted: the hypotheses are checked by `scripts/thm187_check.py`. [Index and notation](README.md).*

Notation as in Theorems 184 to 186: $q=\tfrac12$, $L=\log_2n$, small points $K$, seed, source map, critical points and leaves, windows, the exponents and the overlap bound. A non-central point $h$ is a *host* for $t$ if $h\ne t$, $h\not\to t$, and every other arrow between $h$ and the non-central points is present.

## Definitions

A non-central point $t$ is *tiny-hosted* if:

- every point other than $t$ that misses $t$ is a host of $t$, and there is at least one (the *hosts* $h_1,\dots,h_r$, which are twins);
- $t$ misses at most one non-central point other than itself, its *source* $Y$ (if there is one).

The loop at $t$ is arbitrary. Let $\mathcal F'$ be $\mathcal F$ with $t$ deleted. A scheme of $\mathcal F'$ (as in Theorem 185, or with one choice as in Theorem 186) is *compatible with $t$* if:

- every host of $t$ is a large point of the scheme;
- if $Y$ exists, then $Y$ is a small point without a Z-child, and not the chosen point of Theorem 186;
- and $Y$ is either critical, or (Theorem 185 only) a single leaf, not in a group, whose source has $\beta\le1$ at every position (window start $a\le-1$), so that $Y$ has $\lceil L\rceil$ points.

**Theorem 187.** Let $p=\tfrac12$. Suppose $\mathcal F$ has a tiny-hosted point $t$ such that $\mathcal F'=\mathcal F\setminus t$ satisfies the hypotheses of Theorem 185 or of Theorem 186 with a scheme compatible with $t$. Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

## Proof

Constants depend on $\mathcal F$, the scheme and the windows. Let $j=\lceil2\log_2L\rceil$, so $2^{-j}\le L^{-2}$.

**A uniform property.** With probability tending to $1$:

- for every set $P$ of $j$ points, $\frac12n2^{-j}\le|Z(P)|\le2n2^{-j}$;
- for every such $P$, every set $D$ of at most $L^{2}$ points, every division of $Z(P)\setminus D$ by the indices of its points into $r$ consecutive parts of nearly equal size, and every point $v$, $v$ has at least $L^{2}$ successors in each part.

For a fixed $P$, $|Z(P)|$ is binomial with mean about $n2^{-j}\ge n/(4L^{2})$, so the first fails with probability $e^{-\Omega(n/L^{2})}$. Given the arrows into $P$ (which determine $Z(P)$ and its parts), the arrows from $v$ into a part of at least $n/(10rL^{2})$ points, other than $v$ itself, are independent fair coins; so $v$ has fewer than $L^{2}$ successors in the part with probability $2^{-\Omega(n/L^{2})}$. A union bound over the $n^{j}$ sets $P$, the at most $n^{L^{2}+1}=2^{O(L^{3})}$ sets $D$, the $n$ points and the $r$ parts gives the claim.

**Configurations and events.** Take the configurations, events and counts of the proof for $\mathcal F'$ (Theorem 184 with the changes of Theorem 185, or Theorem 186), and add a cluster $P_t$ of $j$ points. If $Y$ does not exist, also reserve the first $\lceil\sqrt n\rceil$ points (the set $R$), and require all other clusters to avoid $R$. The counts change by a factor $(1-n^{-1/2})^{O(L)}=1-o(1)$, and the bounds of Theorems 184 to 186 hold within the other points. $G_\omega$ changes as follows.

- (R1) gains the absent pairs $(t,Y)$ (if $Y$ exists) and $(t,t)$ (if $t$ has no loop).
- (R2) for $Y$ now excludes the points of $P_t$, so it says that $Z(P_Y)$ is exactly $P_t$ together with the other clusters of $N_Y$. ($N_Y$ in $\mathcal F'$ consists of $s$ if $Y=s$ and the D-source of $Y$, since $Y$ has no Z-child.)
- (R2) for $t$ is asked only of the points of the small clusters: each of them sends an arrow into $P_t$. The points outside the small clusters that send no arrow into $P_t$ will belong to the large clusters of the hosts.
- The points of $P_t$ have the requirements of a cluster of $t$: an arrow into every small cluster other than $P_Y$, and into $P_t$ if $t$ has a loop; and, as all points outside, the requirements of (R3).

**What a seed determines.** If $Y$ exists, $P_t$ is $Z(P_Y)$ minus the clusters of $N_Y$ of smaller depth, so it is determined like a Z-child. If $Y$ does not exist, $P_t$ is fixed by the arrows inside $R$: the first $j$ points of $R$ (in the order of indices) that have a loop if $t$ has one, or the first independent $j$-set of loopless points of $R$ if not. Among the about $\sqrt n/2$ loopless points of $R$, an independent set of $j=O(\log L)$ points exists with probability tending to $1$, since the independence number of such a set is about $\log_2\sqrt n=L/2$. So the uniqueness of Lemma A, and (1) of Theorem 186, hold as before. In Theorem 186, $P_t$ does not meet the source set $X$ of the choice:

- if the choice is in $Z(P_{Y'})$, then $Y'$ has Z-children, so $Y'\ne Y$;
- if the choice is in $D(P_{Y'})$ with $Y'=Y$, then $Y\to t$ (since $t$ is missed only by its hosts), so the points of $P_t$ receive an arrow from $P_Y$ by (R3) and are not in $D(P_Y)$.

**The partition.** As in Lemma A(b) of Theorem 184, with the following change. Let $Z_t$ be the set of points outside the small clusters that send no arrow into $P_t$. Here $\mathcal U$ denotes the union of the small clusters and $P_t$ (not $Q$). The points of $Z_t=Z(P_t)\setminus\mathcal U$ (including those of $Q$ in Theorem 186 that miss $P_t$) are divided by their indices into $r$ consecutive parts, the large clusters $P_{h_1},\dots,P_{h_r}$ of the hosts; this is the division of the uniform property with $D=\mathcal U$. The other large clusters, and the central one, are $B_g\setminus(Z_t\cup\mathcal U)$ for the blocks $B_g$ of the other large points and of $x$; the points of the hosts' blocks outside $Z_t$ go to the central cluster. Then:

- $Z(P_t)=P_{h_1}\cup\dots\cup P_{h_r}$, together with $P_t$ if $t$ has no loop. The points of the small clusters send an arrow into $P_t$ (by (R2) for $t$), the points of $P_t$ do so if $t$ has a loop and do not if it has none, and the other points outside $Z_t$ do so by definition.
- $N_{h_i}=\emptyset$: every point sends an arrow into $P_{h_i}$, by the uniform property (with $D=\mathcal U$, which has $O(L)$ points). The points of $P_{h_i}$ have the requirements of $h_i$: an arrow into every small cluster (they satisfy (R2) like all points outside), and an arrow into every large cluster (by the uniform property for the hosts' clusters, and by their out-degrees in the other blocks, which have linear size). The host misses only $t$.
- The other large clusters and the central one have linear size, since $|Z_t|\le2n2^{-j}=o(n)$, and their points send an arrow into $P_t$.
- The equations of Lemma 38 for $t$, for $Y$ and for the hosts hold; the others are those of $\mathcal F'$.

**The first moment.** Compared with the configurations of $\mathcal F'$:

- If $Y$ exists, the random part of $Z(P_Y)$ must have exactly $j$ points instead of none. The factor $e^{-\beta_YL}$ of (R2) for $Y$ becomes the Poisson probability $e^{-\beta_YL}(\beta_YL)^{j}/j!$: the number of configurations gains $\binom nj$, and (R1) for $(t,Y)$ costs $2^{-jk_Y}=(\beta_YL/n)^{j}$. For a leaf $Y$ with $\lceil L\rceil$ points the mean $\nu=n2^{-\lceil L\rceil}\in(\frac12,1]$ replaces $\beta_YL$.
- $2^{-j^{2}}=e^{-\Theta(\log^{2}L)}$ if $t$ has no loop (independence of $P_t$).
- The requirement that the $O(L)$ points of the small clusters send an arrow into $P_t$ fails with probability $O(L2^{-j})=O(1/L)$.
- The requirements of the points of $P_t$ fail with probability $O(j2^{-j}+L^{2}/n)\to0$.

These requirements are increasing events in arrows that the other events either do not involve or require to be present (for instance the arrows from $P_{Y'}$ into $P_t$ also serve (R3) for a D-source $Y'$), so by Harris's inequality the probabilities multiply up to the factors above. All of them are $e^{o(L)}$, so the exponents of Theorems 185 and 186 (and $\mathcal E$, $\vartheta$ in Theorem 186) are unchanged, and $E[W]\to\infty$, $\sigma\ge n^{-C}$, $\mathcal E\ge e^{\delta L}$ and $\binom b{k_c}\vartheta\ge e^{\delta L}$ hold as before.

**The second moment.** As for $\mathcal F'$, with $P_t$ an additional cluster of $j=o(L)$ points. If $Y$ does not exist, $P_t$ is the same set in all configurations: condition on the arrows inside $R$, which fix it, and treat $P_t$ as part of the frame, not as a cell of the overlaps.

- *Lemma C.* The new absent pairs are $(t,Y)$ and possibly $(t,t)$. Every product of $\Lambda$ that involves a cell of $P_t$ has a factor at most $j$ and vanishes when all overlaps other than the seed cell vanish. So these products add at most $C\,j\,\Sigma_x=o(L)\Sigma_x$ to $\Lambda$ (a product of a cell of $P_t$ with the seed cell $x_{ss}=i$ is covered by the term $2i\Sigma_x$ of Lemma C, since it still has exactly one factor $x_{ss}$), and the bound $\Lambda\le(\tau+2\varepsilon+o(1))L\Sigma_x$ remains. The outside points have no requirement concerning $P_t$. The covering of $P_t$ by the points of the small clusters fails with probability $o(1)$, so dropping it, as the requirements of the points of clusters are dropped in Lemma C, costs only a factor $1+o(1)$.
- *Lemma D.* A point of $P_t$ in $S'$ gains at most $2^{k}=n/U$ (through the pair $(t,Y)$, or through $(t,t)$ for at most $j$ points), against a count factor $mj/n$; the factor per point is $mj/U\le m$ for large $n$, since $j/U\to0$, so the bound of Lemma D holds as before.
- *Lemma E (Theorem 186).* $P_t$ does not depend on the choice $c$: $Y$ is critical and not $c$, and $c$'s children are leaves, so $Y$ is not in the subtree of $c$; and $P_t$ does not meet $X$ (see above). So the events $V(c)$ are unchanged.
- *The middle ranges* use only $W_S\le\binom b{k_c}$ (or $W_S\le1$) and $\sigma\ge n^{-C}$.

So $E[W^{2}]/E[W]^{2}\to1$; with the uniform property and the partition above, the theorem follows. **Q.E.D.**

## Remarks

- **The worked example.** Class 16 32 44 53 54 65 66 (presence code 16976437215; HISTORY step 117) has the tiny-hosted point $y_6$, with host $y_1$ and source $y_5$. Without $y_6$ the frame satisfies Theorem 186:
  - the seed is $y_4$, with $y_5$ its Z-child;
  - $y_3$ is chosen inside $D(P_5)$, with the rest of $D(P_5)$ in the bulk;
  - $y_2$ is a D-leaf of $y_3$.

  The margins are $0.209$, $0.180$, $0.155$ and the overlap constant is $\frac9{11}$, as for frame 30191. So the class is present.
- **Only one tiny point.** With two tiny-hosted points $t,t'$ about $n4^{-j}$ points would send an arrow into neither tiny cluster. Such a point fits no large cluster, since each host misses only its own point. A larger cluster for one of them would have to be independent if the point has no loop, at a cost of order $2^{-\Theta(L^{2})}$. So the theorem is restricted to one tiny point.
- **Why the source must not be a large leaf.** A leaf with more than $(1+\varepsilon)L$ points has essentially no random points in its Z-set. Containing a set of $j$ points would then cost $n^{-\varepsilon j}$, which is not $e^{o(L)}$. Hence the condition $a\le-1$ for a leaf source.
- **The seven-point classes it settles.** 32 open seven-point classes satisfy the theorem (`scripts/thm187_check.py seven`), none of them settled by Theorems 184 to 186 (they were in the list of unsettled classes before this rule was added). They have 5, 6 or 7 missing arrows (8, 14 and 10 classes). In 7 of them the tiny-hosted point has two hosts (codes 16976443359, 17171348414, 17171463931, 33688633083, 33688641533, 33814462205, 33818664957); in about two thirds the point has no source and its cluster is fixed in the reserved set. So 132 open seven-point classes are now present by Theorems 184 to 187.
- **Consistency.** No class with at most six points that the classifier settles as absent or oscillating satisfies the hypotheses (all statuses checked, `scripts/thm187_check.py classes`); the theorem applies to 0, 2 and 15 classes with four, five and six points, all already known to be present.
- **Classifier rule:** part of `DeterminedSchemes.present` (see Theorem 184); the Java port gives exactly the same 32 classes as the script, and no class with at most six points changes status.
- Checked by a second AI session, in two rounds, not reviewed by a person. The first round found an error in the partition (the hosts' clusters must be exactly the points that send no arrow into $P_t$, which needs the uniform property), two gaps (a constant-probability covering, now $j=\lceil2\log_2L\rceil$; a reserved set too small for an independent $j$-set, now $\lceil\sqrt n\rceil$ points with conditioning) and a checker that accepted twin hosts under a stricter definition (the definition is now generalised). The second round found the revised proof correct (the uniform property and its union bound, Lemma 38 for $t$, $Y$ and the hosts, the reserved set, the first and second moments), reproduced the 32 classes (22 without a source, 7 with two hosts) and the consistency counts 0, 2, 15, and asked for three wording points, which are made.
- *Corrected 12 December 2026, from the referee of chapter 6 of the monograph (an AI session):* the sentence "$(mj/U)^y$ is bounded" was wrong ($m$ goes up to $\varepsilon L$); the factor per point is $mj/U\le m$, which Lemma D already allows. The conclusion is unchanged.
- *Lean: verified in part (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S187_uniform`, `S187_classes` (`Maths/Statements/S187.lean`): the definition, the first half of the uniform property, the 32 classes. **Not verified:** the theorem (it needs Theorems 185, 186). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified without a source (16 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S187B`, `S187B_186`, `S187B_185`, `S187B_classes` (`Maths/Statements/S187B.lean`, `Maths/Random/S187B*.lean`), at p = 1/2, the limit only, over Theorems 184, 185 and 186 as in Lean: all 22 classes without a source present. Without a source the reserved set, its conditioning and the changes to Lemmas C, D, E are not needed (the cluster of t is chosen after the configuration). **Not verified:** the 10 classes where t has a source. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: with a source (22 December 2026, update)*, `Modal.Random.S187C`, `S187C_classes`, `S187C_all` (`Maths/Statements/S187C.lean`, `Maths/Random/S187C*.lean`): the theorem for a tiny-hosted point with a source over Theorem 184, at p = 1/2, limit only, with the cluster of $t$ as an extra cluster of the configuration (no reserved set, no conditioning); 9 of the 10 classes with a source, so 31 of the 32 classes. **Not verified:** 16976437215 (the worked example; it needs Theorem 186 with a source). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
- *Lean: the worked example (22 December 2026, update)*, `Modal.GenSM.S187D`, `s187d_present16976437215`, `S187D_all` (`Maths/Statements/S187D.lean`, `Maths/Random/S187D*.lean`): the theorem with a source over Theorem 186, at p = 1/2, limit only; the class 16976437215, so **all 32 classes** are present in Lean. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
