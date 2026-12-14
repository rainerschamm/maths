# Theorem 25: Frames with a merged host are absent

*Formerly Theorem 5 of host-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Theorem 25.** Let $\mathcal F$ be a frame with a central point, and suppose there are disjoint non-empty sets $S,T$ of non-central points such that, with $R$ the set of all other points of $\mathcal F$ (the central point included), one of the following holds in $\mathcal F$:

1. $S$ is independent, there are no arrows between $S$ and $T$, and every point of $R$ has an arrow into $S$;
2. there are no arrows between $S$ and $T$, and every point of $R$ has an arrow into $S$ and an arrow into $T$;
3. $S$ and $T$ are independent, there is no arrow from $T$ to $S$, every point of $S$ has an arrow into $T$, and every point of $R$ has an arrow into $S$.

Then $\mathcal F$-partitions almost surely do not exist, and $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$.

*Proof.* Given an $\mathcal F$-partition of $\mathcal G$, [Lemma 21](021-merging-clusters.md) shows that $(P_S,P_T)$ is a pair of type 1, 2 or 3 in $\mathcal G$. The sets are disjoint and non-empty, and the points outside $P_S\cup P_T$ are exactly those of $P_R$. By [Proposition 22](022-pairs-of-sets.md) such pairs almost surely do not exist. **Q.E.D.**

**Frame 93** has the arrows $y_1\to y_1$, $y_1\to y_3$, $y_2\to y_1$, $y_2\to y_2$, $y_3\to y_1$ among the non-central points. Take $S=\{y_3\}$ and $T=\{y_2\}$, so $R=\{x,y_1\}$:

- $y_3$ has no loop;
- neither $y_2\to y_3$ nor $y_3\to y_2$ is present;
- $x\to y_3$ and $y_1\to y_3$.

This is case 1. The probability of a partition is $O((\log n)^{3}/n)$. The numerics in `four-point-frames.md` gave about $(\log n)^{2}/n$ for the expected number.

**Frame 107** has the arrows $y_1\to y_1$, $y_1\to y_2$, $y_2\to y_1$, $y_2\to y_3$, $y_3\to y_1$. Take $S=\{y_2\}$ and $T=\{y_3\}$, so $R=\{x,y_1\}$:

- $y_2$ and $y_3$ have no loops;
- $y_3\to y_2$ is absent;
- $y_2\to y_3$;
- $x\to y_2$ and $y_1\to y_2$.

This is case 3. The probability of a partition is $O(1/\sqrt{\log n})$.

In both frames $y_1$ is the host, and it ends up in $R$ with the central point: that is the merging. The cluster that the host has no arrow into ($y_2$ in frame 93, $y_3$ in frame 107) becomes $T$, the set on which no domination from outside is required.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every fixed $p$; `CentralFrames.merged` tests exactly the three cases. (That $\chi_{\mathcal F}\in ML^{as}\setminus ML^{r}$ uses Theorem 3.30 of the thesis.)
- *Lean: verified, limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S025_full` (`Maths/Statements/S025.lean`, `S025Final.lean`; case (3) via Theorem 23). No error found; the condition that S and T contain only non-central points is not used. **Not verified:** rates. Only the standard axioms; the Lean statement was read by the author.
