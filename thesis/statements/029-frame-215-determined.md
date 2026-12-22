# Lemma 29: A 215-partition is determined by one independent set

*Formerly Lemma 1 of frame-215.md. Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

Frame 215 has the non-central points $y_1,y_2,y_3$ with the arrows

$$
y_1\to y_1,\quad y_1\to y_2,\quad y_1\to y_3,\quad y_2\to y_2,\quad y_3\to y_1,\quad y_3\to y_2 .
$$

The absent arrows are $y_2\to y_1$, $y_2\to y_3$ and the loop at $y_3$. It has no host and only three absent arrows, so none of the theorems so far applies, and its first-moment sum grows like $n^{1.9}$.

For a set $S$ of points of a frame $\mathcal G$ write $Z(S)$ for the set of points that send **no** arrow into $S$.

**Definition.** A non-empty independent set $S$ of $\mathcal G$ is *suitable* if, with $C=Z(S)\setminus S$ and $P=\{v\notin S\cup C:\text{no point of }C\text{ sends an arrow to }v\}$:

- (a) $C$ is non-empty;
- (b) every point of $\mathcal G$ sends an arrow into $C$;
- (c) every point outside $C$ sends an arrow into $P$.

**Lemma 29.**

1. If $\mathcal G$ has a 215-partition $(A,P_1,P_2,P_3)$, then $P_3$ is a suitable independent set, with $C=P_2$ and $P_1\subseteq P$.
2. Conversely, let $S$ be suitable and put $A=\mathcal G\setminus(S\cup C\cup P)$. If $A$ is non-empty and every point of $\mathcal G$ sends an arrow into $A$, then $(A,P,C,S)$ is a 215-partition.

*Proof.* Recall what a 215-partition requires. Write $s\to t$ for "every point of the cluster of $s$ has a successor in the cluster of $t$" and $s\not\to t$ for "no arrow from the cluster of $s$ to that of $t$". Then: $x$ has $\to$ to and from all four clusters; $y_1\to y_1,y_2,y_3$; $y_2\to y_2$; $y_3\to y_1,y_2$; and $y_2\not\to y_1$, $y_2\not\to y_3$, $y_3\not\to y_3$.

(1) $P_3$ is independent because $y_3\not\to y_3$. Which points send no arrow into $P_3$? The points of $A$ and $P_1$ do send one ($x\to y_3$, $y_1\to y_3$); the points of $P_2$ and $P_3$ do not. So $Z(P_3)=P_2\cup P_3$ and $C=P_2$, which is non-empty. (b) holds because all four of $x,y_1,y_2,y_3$ have an arrow to $y_2$. Since $y_2\not\to y_1$, no point of $P_1$ receives an arrow from $P_2=C$, so $P_1\subseteq P$. Every point outside $P_2$ sends an arrow into $P_1$ ($x\to y_1$, $y_1\to y_1$, $y_3\to y_1$), hence into $P$; that is (c).

(2) Go through the requirements with $P_1=P$, $P_2=C$, $P_3=S$.

- $y_3\not\to y_3$: $S$ is independent. $y_2\not\to y_3$: $C\subseteq Z(S)$. $y_2\not\to y_1$: by definition of $P$.
- Arrows into $P_3=S$ are required from $A$ and $P_1$: these sets are disjoint from $Z(S)=C\cup S$.
- Arrows into $P_2=C$ are required from every cluster: (b).
- Arrows into $P_1=P$ are required from $A$, $P_1$, $P_3$, which are outside $C$: (c).
- Arrows into $A$ are required from every cluster: the assumption on $A$.

**Q.E.D.**

The assumption on $A$ in (2) matters only for small frames. If every point has more than $|S\cup C\cup P|$ successors it holds automatically, and in a random frame all out-degrees are about $pn$ while the three sets have $O(\log n)$ points. For small frames a subset of $P$ may be needed as $P_1$; the program `Frame215Search` tries all subsets, and it is this exact version that was tested against brute force.

**What the lemma shows.** The cluster of $y_3$ determines the cluster of $y_2$ completely and the cluster of $y_1$ up to a choice of subset. The first-moment sum counts every such subset. That is why it is large: there are few frames with a partition, and each has many.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct; both directions were also tested by brute force on random frames.
- *Lean: verified for (2) (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S045.mapsOnto_of_good` (`Maths/Statements/S045.lean`); (g4) is needed only for the uniqueness of C and P. **Not verified:** (1). Only the standard axioms; the Lean statement was read by the author.
- *Lean (22 December 2026)*: part (1) verified, `Modal.S030.s030_lemma29_1` (`Maths/Statements/S030.lean`), for every p. Only the standard axioms; the Lean statement is still to be read by the author.
