# Proposition 192: Joins of frames with determined schemes and of out-forests

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: (a) and (c) p = 1/2; (b) every p. Supplies the hypotheses of [Lemma 100](100-join-lemma.md) for the frames of Theorems [184](184-plain-determined-schemes.md), [185](185-determined-schemes-with-leaf-groups.md) and [191](191-determined-schemes-with-a-pair-root.md) and for the out-forests of [Theorem 85](085-out-forests.md) (a). The hypotheses are checked by `scripts/thm192_check.py`. [Index and notation](README.md).*

Notation as in Lemma 100: the join $\mathcal F_X\bowtie\mathcal F_Y$, $L=\log_{1/q}n$, $s_n=(\log n)^{2}$, the event $D$ that every point has more than $pn/2$ successors, the conditions (X) (plentiful small partitions, with (X1) to (X3)) and (Y) (partitions that avoid a small set: the events $H_U$, and $\delta_n=\max_{|U|\le s_n}P(\neg H_U)\to0$).

A frame is *connected* if its absent graph is connected: any two non-central points are linked by a chain of non-central points in which consecutive points miss each other in at least one direction. A connected frame with at least two non-central points has no non-central point with all arrows to and from all non-central points.

## Statement

**Proposition 192.** (a) Let $p=\tfrac12$. Let $\mathcal F$ satisfy the hypotheses of Theorem 184, 185 or 191 with a scheme in which every non-central point is small ($K$ is the set of all non-central points). Then $\mathcal F$ satisfies (X) and (Y).

(b) Let $0<p<1$. Let $\mathcal F$ be an out-forest (Theorem 85) in which every non-central point has a parent or a child. Then $\mathcal F$ satisfies (Y).

(c) Let $p=\tfrac12$. If $\mathcal F_X$ is as in (a), and $\mathcal F_Y$ is as in (a) or as in (b), then $\mathcal F_X\bowtie\mathcal F_Y$ is present.

In a connected frame with at least two non-central points the two side conditions hold by themselves: a large point of a scheme has all arrows to and from all non-central points (the conditions on the large points in Theorems 184 and 191), and so has a point of an out-forest without parent and child.

## Proof

(c) is Lemma 100 with (a) and (b).

**(a).** We go through the form of the proofs of Theorems 184, 185 and 191. Constants depend on $\mathcal F$, the scheme and the windows.

*The configurations.* In Theorems 184 and 185 a configuration is a family $\omega=(P_t)$ of disjoint sets of prescribed sizes, one for each critical point and each leaf or leaf group, with union $\mathcal U$ of at most $CL$ points; in Theorem 191 the same, with the two root sets. Let $G'_\omega$ be the event $G_\omega$ of those proofs together with "the seed set $P_s$ is independent" (Theorems 184, 185), respectively "the root is closed" (Theorem 191). The set $\Omega$ of all configurations is invariant under permutations of the points, and $P(G'_\omega)$ is the same for all $\omega$ (section 3 of each proof; in Theorem 185 the parts of a group are cut by the indices of its points, but have the same sizes for every $\omega$).

*(X1).* $G'_\omega$ consists of:

- the independence of $P_s$, or the closedness of the root, and (R1): certain arrows between points of $\mathcal U$ are absent;
- (R2), for each cluster or part $P$ of a group: every point outside certain clusters sends an arrow into $P$. For a point of $\mathcal U$ this concerns arrows inside $\mathcal U$. For a point outside $\mathcal U$ it asks for at least one arrow from that point into $P$;
- (R3), for each $Y$ with a D-child: every point outside certain clusters receives an arrow from $P_Y$. For a point of $\mathcal U$ this concerns arrows inside $\mathcal U$. For a point outside it asks for at least one arrow from $P_Y$ to that point.

So $G'_\omega$ is the intersection of an event determined by the arrows inside $\mathcal U$ and an event that is increasing in the arrows with exactly one end in $\mathcal U$. $|\mathcal U|\le CL\le s_n$ for large $n$.

*(X2).* On $G'_\omega$, $Z(P_t)=\bigcup_{c\in N_t}P_c$ for every $t\in K$ (the first sentence of the proof of Lemma A(a) in Theorems 184 and 191; for a leaf group, (R2) for its parts, as in the item "Lemma A" of Theorem 185). Since $K$ is the set of all non-central points, the only other cluster is the central one, $V\setminus\mathcal U$. On $D$ every point has more than $pn/2>|\mathcal U|$ successors, hence one in $V\setminus\mathcal U$; so $Z(V\setminus\mathcal U)=\emptyset$, and by [Lemma 38](038-set-equations.md) the sets $P_t$ and $V\setminus\mathcal U$ form an $\mathcal F$-partition.

*(X3).* Let $W=\sum_{\omega}\mathbf 1[G'_\omega]$. By Lemma A(a) of Theorems 184 and 191, and the item "Lemma A" of Theorem 185 (a group is determined by its source, its parts by the indices), a good seed (root) has exactly one configuration, so $W$ is the number of good seeds (roots), the variable called $W$ there. Those proofs show $E[W]\to\infty$ and $E[W^{2}]/E[W]^{2}\to1$. With $M_n=E[W]$ and $c=\tfrac12$, Chebyshev's inequality gives $P(W<\tfrac12M_n)\le4\big(E[W^{2}]/E[W]^{2}-1\big)\to0$.

*(Y).* Let $U$ be a set of at most $s_n$ points and $W^{U}$ the number of configurations $\omega$ with $\mathcal U\cap U=\emptyset$ and $G'_\omega$. Since all configurations have the same probability and $\Omega$ is invariant under permutations, the configurations that contain a given point carry the fraction $|\mathcal U|/n$ of $E[W]$; so those that meet $U$ carry at most the fraction $s_n\,CL/n$, and

$$
E[W^{U}]\ge\Big(1-\frac{CLs_n}n\Big)E[W],\qquad E\big[(W^{U})^{2}\big]\le E[W^{2}].
$$

A configuration with $G'_\omega$ and $\mathcal U\cap U=\emptyset$ gives the sets $Q_t=P_t\subseteq V\setminus U$ with $Z(Q_t)=\bigcup_{c\in N_t}Q_c$ for every non-central $t$, of total size at most $CL\le pn/8$: so $H_U$ holds. Hence

$$
P(\neg H_U)\le P(W^{U}=0)\le\frac{E[(W^{U})^{2}]}{E[W^{U}]^{2}}-1\le\frac{E[W^{2}]/E[W]^{2}}{(1-CLs_n/n)^{2}}-1\to0,
$$

and the bound does not depend on $U$.

**(b).** Let $m$ be the number of non-central points and $U$ a set of at most $s_n$ points. Run stages 0 to 2 of the proof of Theorem 85, case (a), with one change: in stage 0 the blocks $W_t$, one for each non-central point $t$, are a division of $V\setminus U$ (by the indices of its points, before any arrow is looked at) into sets of at least $\lfloor(n-s_n)/m\rfloor$ points. There is no point $v$, the pool of every point is the set of all points, and $\Pi_t=W_t$; $|\Pi_t|\ge\varepsilon n$ for large $n$, with $\varepsilon$ as there. The sets $M$ (stage 1) and $M_t$ (stage 2) are as there: all points, and all points outside the cluster of the parent of $t$. They contain the points of $U$.

Nothing else changes: stage 1 applies [Lemma 84](084-covering-general-constant.md) to the arrows from all points into the first $\lceil K_uL\rceil$ points of $\Pi_u$; stage 2 looks at the arrows from $P_u$ into $\Pi_t$, uses Chernoff's bound for $|D_t|$ (binomial with $|\Pi_t|\ge\varepsilon n$ trials), and then the arrows from $M_t$ into $D_t$. By hypothesis there are no free points, so stage 3 is not needed. Outside events whose probabilities tend to $0$, with bounds that do not depend on $U$ (those of Lemma 84 are uniform in $M$; the others depend only on $n$, $m$, the constants and the bounds $\varepsilon n\le|\Pi_t|\le n$):

- every cluster $P_t$ lies in its block, so in $V\setminus U$, and has at most $L^{2}$ points; the total size is at most $mL^{2}\le pn/8$;
- for a source $u$: every point sends an arrow into $P_u$, so $Z(P_u)=\emptyset$;
- for a point $t$ with parent $u$: no point of $P_u$ sends an arrow into $P_t\subseteq D_t$, and every point outside $P_u$ sends one; so $Z(P_t)=P_u$.

These are the equations $Z(Q_t)=\bigcup_{c\in N_t}Q_c$ of $H_U$ ($N_t$ is empty for a source and consists of the parent otherwise). So $P(\neg H_U)\to0$ uniformly in $|U|\le s_n$. **Q.E.D.**

## Remarks

- **Relation to Lemma 100.** Its section "When the hypotheses hold", (a), states the same argument for second-moment proofs in general and applies it to frames 215, 30191, 30639, 46973 and 40699. Part (a) here checks its conditions for the three theorems on determined schemes. Its section (c) says that the anchor construction is not covered; that concerns case (b) of Theorem 85 (a single-point cluster with a host cluster of about half of all points). Case (a) of Theorem 85 has only small clusters when there are no free points, and is covered by (b) here.
- **The frames of Lemma 101.** Frame 11 is an out-forest (one parent, one child), so (b) contains Lemma 101 (b). Frames 5, 215 and 221 satisfy Theorem 185 at $p=\tfrac12$, and 46973 and 40699 satisfy Theorem 191 (`scripts/thm192_check.py`, `scripts/thm191_check.py`); so at $p=\tfrac12$ the lists of the old rule are contained in (a) and (b).
- **The seven-point classes it settles.** 52 open seven-point classes are joins of two present frames. 15 of them satisfy (c), 4 with five and 11 with six missing arrows (presence codes 17171455995, 17171463871, 17171463933, 17171472123, 33688637439, 33688641275, 33688641471, 33814470395, 33818656509, 33818660863, 33818664699, 33818664895, 33821261819, 33821785595, 50994339579; `scripts/thm192_check.py seven` listed them when run on the list of unsettled classes before this rule, and finds none in the current list, from which they have been removed):
  - 4 are an out-forest with two children or a path (frames 319 and 375) joined with frame 215 or frame 221;
  - 9 are joins of two frames with three non-central points each that satisfy Theorem 185 or 191 (frames 123, 215, 219, 221 and 347, in the pairs 123 with 123, 215, 221, 347; 347 with 215, 219, 221, 347; 221 with 221);
  - 2 have a part with four non-central points and a pair root (Theorem 191; five-point frames 38907 and 46971) joined with frame 5.

  The first of them, missing arrows 31 32 54 56 66, is frame 319 joined with frame 215.
- **What is not covered.** The other 37 joins have a part whose known presence proofs use a single-point anchor (34 classes: 20 with a five-point part of status ANCHORED, 8 with one of the frames 15163, 15227, 16187, 30167 of [Theorem 64](064-anchor-with-seed.md), 6 with frame 91), or [Theorem 59](059-chains.md) (3 classes: frame 15831 joined with frame 5 and with frame 11, frame 30139 joined with frame 5). For the anchor, (Y) fails as explained in Lemma 100. Frame 15831 has a second moment written out in [Theorem 125](125-frame-15831-second-moment.md), but it does not have the form of Lemma 100 (a) (checked in December 2026, by the author session only): its configurations are triples $(S,C,T)$ with $|T|=\lceil2\log_2L\rceil$, and the cluster of the fourth point $w$ is the set of all outside points that send no arrow into $T$, about $n/L^{2}$ points. So the partition is not made of small sets together with the central cluster, as (X2) asks, and the clusters of the other part would have to avoid a set that is defined by absent arrows across the configuration. The events $G_\omega$ themselves do have the form (X1) (the conditions (d1) and (d2) on outside points ask for arrows into $S$ and $C$; (f) and (d3) are inside the configuration), and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$ is proved there. What would be needed is a version of Lemma 100 in which the configuration contains a thin set $T$ whose non-senders form a cluster: the other part must then have partitions that avoid a given small set and consist of $o(2^{|T|})$ points, each of which sends an arrow into $T$ (an increasing condition on the arrows across the configuration, so Harris's inequality still applies; frames 5 and 11 have such partitions, with $O(L)$ points against $2^{|T|}\ge L^{2}$), and the large cluster needs a uniform property as in [Theorem 187](187-tiny-hosted-points.md). This is not written out; it would settle the two joins with frame 15831. Joins of more than two parts are not treated: Lemma 100 joins two frames, and the join of two frames with (X) is not shown to satisfy (X) again.
- **Consistency.** No class with at most six points that the classifier settles as absent or oscillating satisfies (c) (`scripts/thm192_check.py classes`): it holds for 0, 2 and 12 classes with four, five and six points, all present already (three of the twelve by the old join rule). At seven points the script was run on all 3,818 classes that were unsettled before this rule: the 15 it finds were all open, so none of the 308 oscillating or almost absent seven-point classes satisfies (c).
- **Free points and one-point parts.** The hypothesis of (b) that there are no free points is not needed: a free point can be given the first $\lceil2L\rceil$ points of its block as cluster, into which every point sends an arrow with probability at least $1-1/n$ (the remark on complete points in Lemma 100). The script and the classifier rule are narrower than (c): they ask for exactly two components of the absent graph with at least two points each. Nothing is lost at seven points, where all 52 open joins have this form.
- **Classifier rule:** `CentralFrames.joinOfSchemes`, status JOIN, placed after all other rules, so that it changes only frames that would otherwise be OPEN. The Java rule gives the same 15 classes as the script. It also accepts the fixed lists of the old rule, which are contained in (a) and (b) (second remark), and does not test that every point is small, which holds for connected parts.
- Checked by a second AI session, not reviewed by a person. Correct: (X1) requirement by requirement for the three theorems (every requirement across the configuration asks for an arrow to be present), (X2), the identity of $W$ with the count of those theorems, the symmetry argument for (Y) (in Theorem 185 a permutation between two configurations can be chosen to respect the parts), part (b) (the points of $U$ lie in $M$ and $M_t$, so they are covered) and the side remark on connected frames. Independently, with its own components, out-forest test and canonical codes: exactly 52 of the 3,510 open classes are joins of two present frames; the 15 classes, their breakdown $4+9+2$ and the frames named; the consistency counts 0, 2, 12; and the Java rule on all 3,818 formerly unsettled classes gives the same 15. It asked for the citations of Theorem 185, the wording on uniformity and on "only", and the remarks on the script's input, on free points and on the redundant lists, all made. The scheme checkers of Theorems 184 and 191 were taken as refereed.
- *Lean: verified in part (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S192b`, `S192c_forest`, `S192_33688637439` (`Maths/Statements/S192.lean`): (b) for out-forests with hosts (it holds verbatim for them, which would avoid the reinterpretation in the remark), (c) with (X) as a hypothesis; the class 33688637439 = 215 ⋈ 319 present. **Not verified:** (a), the other 14 join classes. No error found. Only the standard axioms; the Lean statement was read by the author.
