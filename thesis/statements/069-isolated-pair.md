# Theorem 69: Two isolated clusters with a common exception

*Formerly Theorem M of remaining-frames.md. Range of $p$: every p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 69.** Let $\mathcal F$ have distinct non-central points $r,q',t$ such that

- $r$ and $q'$ have loops, no arrows between them in either direction, and no hosts;
- $N_r\subseteq\{q',t\}$ and $N_{q'}\subseteq\{r,t\}$;
- at least two of the arrows $t\to r$, $t\to q'$, $r\to t$, $q'\to t$ are absent.

Then for every fixed $0<p<1$ the probability of an $\mathcal F$-partition tends to $0$.

*Proof.* In a partition of a frame outside the event $E_A$ of [Lemma 18](018-no-small-clusters.md), the clusters $R,Q,T$ of $r,q',t$ satisfy: $|R|,|Q|\ge k_0=\lceil\lambda L\rceil$; no arrows between $R$ and $Q$; every point outside $R\cup Q\cup T$ sends an arrow into $R$ and into $Q$; and two of the four blocks of arrows between $T$ and $R$, $Q$ are empty. Count triples $(R,Q,T)$ of disjoint sets with these properties, with sizes $k_1,k_2,t$ and $a=n-k_1-k_2$:

$$
\frac{n!}{k_1!\,k_2!\,a!}\binom at\cdot q^{2k_1k_2}\,(1-q^{k_1})^{a-t}(1-q^{k_2})^{a-t}\cdot q^{2k_0t}.
$$

Since $(1-q^{k})^{-1}\le1/p$, the sum over $t\ge1$ of $\binom at(q^{2k_0}/p^{2})^{t}$ is at most $\exp(nq^{2k_0}/p^{2})-1\le2n^{1-2\lambda}/p^{2}$. What remains is the sum for pairs of type 2 in [Proposition 22](022-pairs-of-sets.md), which is $O(1/\log n)$. With $\lambda=\frac9{10}$ the expected number of triples is $O(n^{-0.8}/\log n)$. **Q.E.D.**

| Frame | absent arrows | $r$, $q'$ | $t$ | absent between $t$ and the pair |
|---|---|---|---|---|
| 7607 | 14 23 32 42 43 44 | $y_2,y_3$ | $y_4$ | $t\to r$, $t\to q'$ |
| 40375 | 14 23 32 42 43 | $y_2,y_3$ | $y_4$ | $t\to r$, $t\to q'$ |
| 15671 | 14 23 24 32 43 44 | $y_2,y_3$ | $y_4$ | $r\to t$, $t\to q'$ |
| 38845 | 12 23 34 42 43 | $y_3,y_4$ | $y_2$ | $t\to r$, $q'\to t$ |

Two clusters with loops and no arrows between them are the situation of $K_9$, which is absent with probability about $1/\log n$. Here the two clusters also have to agree on a non-empty set of exceptions that is cut off from them twice, and each point of that set costs a factor $n^{-0.8}$.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every $p$ and every number of points, at every $n$.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S069`, `S069_frames` (`Maths/Statements/S066.lean`, `Maths/Random/S069Main.lean`), for every 0 < p < 1, the limit only, by the proof here; frames 7607, 40375, 15671, 38845. No error found. Only the standard axioms; the Lean statement was read by the author.
