# Theorem 139: An anchor with a seed and a source that need not send an arrow to the anchor

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 107](107-anchor-seed-source.md) adds to the anchor and seed of [Theorem 64](064-anchor-with-seed.md) a point $z$ that only the seed misses (and, optionally, the anchor point $y$). There $z$ has an arrow to every point, in particular to $y$, so its cluster lies among the points that send an arrow to the anchor $v$. Nothing in the proof needs that: if $z\not\to y$, the cluster of $z$ is taken among the points that send *no* arrow to $v$, with the same number of candidates, and the proof goes through word for word.

## Statement

**Theorem 139.** Let $p=\tfrac12$. Let $\mathcal F$ have the non-central points $y,h,s,c,z$ such that

- **(I1)–(I3)** $y,h,s,c$ satisfy the hypotheses of Theorem 64: $h$ is a host for $y$; among $h,s,c$ the only absent arrows are $c\to s$ and the loop at $s$; $y$ has arrows to $s$ and to $c$;
- **(I4\*)** $z$ has arrows to every point except possibly $y$; $s\not\to z$; and every point other than $s$ and $y$ has an arrow to $z$.

Then $\mathcal F$ is present. The arrows $z\to y$ and $y\to z$, the loop at $y$, and the arrows $s\to y$, $c\to y$ are arbitrary. The case $z\to y$ is Theorem 107; the new case is $z\not\to y$.

By [Lemma 38](038-set-equations.md): $N_z=\{s\}$ if $y\to z$ and $N_z=\{s,y\}$ otherwise; $N_s=\{s,c\}$; $N_c=N_h=N_x=\emptyset$; and $N_y$ consists of $h$, of $z$ if $z\not\to y$, of $s$ and $c$ if they have no arrow to $y$, and of $y$ if it has no loop.

**Corollary 139.** The following fourteen six-point classes, open before, are present at $p=\tfrac12$ (in all of them $z\not\to y$):

| Class | absent arrows | $y$ | $h$ | $s$ | $c$ | $z$ | $y\to z$ |
|---|---|---|---|---|---|---|---|
| **4054519** | 14 25 34 43 53 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | no |
| **8248827** | 13 25 34 43 54 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | no |
| 3792119 | 14 24 25 34 43 44 53 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | no |
| 3792375 | 14 25 34 43 44 53 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | no |
| 3923191 | 14 24 25 34 44 53 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | yes |
| 3923447 | 14 25 34 44 53 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | yes |
| 4054263 | 14 24 25 34 43 53 54 55 | $y_4$ | $y_1$ | $y_5$ | $y_2$ | $y_3$ | no |
| 4062587 | 13 23 25 43 53 54 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | yes |
| 7845551 | 15 22 24 32 35 45 54 55 | $y_5$ | $y_1$ | $y_2$ | $y_3$ | $y_4$ | no |
| 7847613 | 12 22 24 35 45 54 55 | $y_5$ | $y_3$ | $y_2$ | $y_1$ | $y_4$ | no |
| 8248699 | 13 23 25 34 43 54 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | no |
| 8252795 | 13 23 25 33 43 54 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | yes |
| 8252923 | 13 25 33 43 54 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | yes |
| 8256891 | 13 23 25 43 54 55 | $y_3$ | $y_1$ | $y_5$ | $y_2$ | $y_4$ | yes |

*Proof of the corollary.* For each class the classifier rule `CentralFrames.anchorSeedSourceFree` finds the labelling of the table, which satisfies (I1)–(I3) and (I4\*) with $z\not\to y$. Two further classes satisfy it and were known to be present: 4062715 and 8257019 (ANCHORED). With $z\to y$ the predicate finds exactly the sixteen classes of Theorem 107 (eleven SOURCE, five known before). **Q.E.D.**

(Of the fourteen, 4054519 and 8248827 belong to the group "frames 16255 and 46975" of [six-point-frames.md](../six-point-frames.md); 3792375 is in "frames 14207 and 16255", 3923447 in "frames 16255 and 30591", 7847613 in "frames 14207 and 16255" and 8252923 in "frames 16255 and 30591". All fourteen were in the list `six-point-open.txt` of the time, with status OPEN; the file was removed in December 2026 when it was empty and is in git history.)

## Proof

Everything is as in the proof of Theorem 107, with the following changes, which only concern the case $z\not\to y$. Notation as there: $\omega^{+}=(v,S,C,Q)$, $T=S\cup C$, $e=\lceil L\rceil$, and $d=\frac12$ if $y\to z$, $d=\frac14$ if $y\not\to z$.

**(h7) is replaced by (h7\*):** every point of $Q$ sends an arrow to $v$ if $z\to y$, and none if $z\not\to y$; no point of $S$ sends an arrow into $Q$; if $y\not\to z$, $v$ sends no arrow into $Q$; and every point $u\notin T\cup Q\cup\{v\}$ that has the arrows to and from $v$ prescribed for the points of $Q$ (that is, $u\to v$ iff $z\to y$, and, if $y\not\to z$, $v\not\to u$) receives an arrow from $S$.

So $Q$ is the set of points outside $T\cup\{v\}$ with the prescribed arrows to and from $v$ that receive no arrow from $S$; it is determined by $(v,S)$. In both cases a point has the prescribed arrows to and from $v$ with probability $d$, as in Theorem 107. (h8) is unchanged: every point outside $S$ (outside $S\cup\{v\}$ if $y\not\to z$) sends an arrow into $Q$.

**A configuration gives a partition.** Suppose $E_*$ and $H^{+}_\omega$ (with (h7\*)). If $z\not\to y$ put

$$
P_y=\{v\},\quad P_s=S,\quad P_c=C,\quad P_z=Q,\quad P_h=\mathrm{Zv}(v)\setminus(T\cup Q),\quad A=\mathrm{Pre}(v)\setminus T .
$$

(If $z\to y$ the sets are those of Theorem 107.) These sets are disjoint and cover all points; $|T\cup Q|<5L$, so by $E_*$ every point sends an arrow into $P_h$ and into $A$. $Z(S)=S\cup C$ and $Z(C)=\emptyset$ as in Theorem 64 (the points of $Q$ send into $S$ by (h5)). $Z(Q)=S$, respectively $S\cup\{v\}$ if $y\not\to z$, by (h7\*) and (h8). The points that send no arrow to $v$ are those of $P_h$, those of $S$ and $C$ as (h3) prescribes, $v$ iff it has no loop (h4), and the points of $Q$ (h7\*); this is $\bigcup_{t\in N_y}P_t$, as $z\in N_y$. By Lemma 38 this is an $\mathcal F$-partition.

**The expected number.** (h7\*) prescribes the same number of arrows as (h7): the $e$ arrows from $Q$ to $v$ (now absent instead of present), $ke$ arrows from $S$ to $Q$, and $e$ arrows from $v$ to $Q$ if $y\not\to z$; and its last part fails for a point $u$ with probability $d2^{-k}$, independently. So $P(H^{+}_\omega)$ is given by the same expression as in Theorem 107, the bound $E[W]\ge\frac1{2e}E[W_{64}]\frac{(dU)^{e}}{e!}e^{-dU}$ holds as it stands, and so does (1) of Theorem 107: $E[W]\ge c_2L^{-4}e^{0.19L}$.

**The second moment.** The set of prescribed arrows of $\omega^{+}$ is the same set as in Theorem 107,

$$
F^{+}_\omega=(T\times S)\cup(S\times Q)\cup\big((T\cup Q\cup\{v\})\times\{v\}\big)\ \big[\cup\,(\{v\}\times Q)\ \text{if }y\not\to z\big],
$$

only the state prescribed for $Q\times\{v\}$ differs. Every step of the four ranges uses only this set (the number $\Lambda$, the counting, range III's arrows inside $S'\times S'$), the probabilities $d$ and $2^{-k}$ of the requirements, and the fact that $Q$ is determined by $(v,S)$. The one requirement whose wording changes is the last part of (h7\*); in range I its failure for both configurations ("$u$ has the prescribed arrows to and from $v$ and $v'$ and receives no arrow from $S\cup S'$") still has probability at most $2^{-|S\cup S'|}$, and in range IV it is dropped for $u=v'$ exactly as there. If the two prescriptions disagree on an arrow, the probability is $0$, as before. So $E[W^{2}]\le(1+o(1))E[W]^{2}+O(L)E[W]$, and with (1) and $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** As a list of changes to Theorem 107, which is cited for everything else. A referee should go through the proof of Theorem 107 once more with $Q\subseteq\mathrm{Zv}(v)$ in mind; I found no step that uses $Q\subseteq\mathrm{Pre}(v)$ except the definition of $P_h$ and $A$, which is changed above.
- **The exact expected number** is that of Theorem 107 with the same $d$ (`scripts/thm139_140_expected.py`, 64 positions per unit of $L$). For $d=\frac14$ (4054519, 8248827 and the other classes with $y\not\to z$): minimum and maximum of $\ln E[W]$ over $L_0\le L<L_0+1$: $-4.7$ to $0.5$, $-1.4$ to $10.5$, $5.7$ to $31.3$, $20.5$ to $74.0$, $50.7$ to $160.3$, $111.6$ to $334.2$ for $L_0=20,40,80,160,320,640$, positive at every position from $L\approx51.2$ (as in the remark of Theorem 107). For $d=\frac12$: positive from $L\approx23$; $296.3$ to $429.7$ at $L_0=640$.
- **Why not $y\not\to s$.** Classes 3530231 and 8232443 have the shape of this theorem except that $y\not\to s$ ($v$ lies in $Z(S)$). That costs $k$ more prescribed arrows, a factor about $n^{-1}$: the exponent becomes $f_{1/4}(\gamma)-\ln2=3+3\ln\gamma-4\ln2-1.25\gamma$, at most $-0.146$ (at $\gamma=12/5$). Allowing the class to have its typical size raises this only to $2+2\ln\gamma-3\ln2-\frac34\gamma\le-0.118$ (at $\gamma=\frac83$). See the report of group A2.
- **The classifier.** The predicate (now `CentralFrames.anchorSeedSourceFree`; `A2.a22` in the scratch program of the time) accepts 32 six-point classes and no frame with four or five points: the sixteen of Theorem 107, the fourteen of the corollary and 4062715, 8257019. None is absent, oscillating or almost absent by any rule.
- Checked by a second AI session, not reviewed by a person. It found no error or gap: with its own predicate it found the same 32 six-point classes (the 16 of Theorem 107, the 14 new ones and 4062715, 8257019), checked that the labelling in the table is the only valid one for each of the 14, went through every range of the second moment of Theorem 107 with $Q\subseteq\mathrm{Zv}(v)$ (in range III the arrows $Q\cap S'\to v$ are now absent, consistent with $S'$ independent, and the bound there already counted them), and recomputed the expected numbers. Its simulations: the planted clusters gave a partition in 20 of 20 trials for each of the 14 classes at $n=120$ (the clusters of Theorem 107 used in the new case gave none in 10), and a direct search found partitions for 3923191 in 12 of 30 frames at $n=128$, for 8252923 in 11 of 30, and for 7845551 in 1 of 30 and 2 of 8 at $n=256$.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: all four ranges of Theorem 107 were gone through with $Q\subseteq\mathrm{Zv}(v)$. The prescribed set $F^+_\omega$ is unchanged, so $\Lambda$ and the counting of range I are unchanged. Precision: the pair of failures (the last part of (h7*) for $\omega$, with "no arrow into $X'\ni v$" for $\omega'$) is not a "mixed pair in opposite directions" and is no longer contradictory; it has probability at most $2^{-k-|X'|}$, which is enough.
- *Corrected 12 December 2026, from the referee of appendix A1 of the monograph (an AI session):* the maximum of $3+3\ln\gamma-4\ln2-1.25\gamma$ is $-0.1462$, not $-0.147$. Nothing else changes.
- *Lean: verified (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S139_count`, `S139_full`, `S139_full_chi`, `S139_classes` (`Maths/Statements/S139Full.lean`, `Maths/Random/S139SM{Defs,Close}.lean`, on the pattern engine and the files of Theorem 107): the theorem under (I1)–(I3), (I4*) as stated, at p = 1/2, limit only, and the fourteen classes of the corollary. As the book says, the proof of Theorem 107 goes through with only the prescribed value of the arrows Q → v changed: the per-point factor, the sizes, the far pairs and the first moment are those of 107; the deviations are those of 107. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
