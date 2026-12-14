# Lemma 31: What a 221-partition is

*Formerly Lemma 1 of open-frames.md. Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

Frame 221 has the arrows $y_1\to y_1$, $y_1\to y_3$, $y_2\to y_1$, $y_2\to y_2$, $y_3\to y_1$, $y_3\to y_2$. The absent ones are $y_1\to y_2$, $y_2\to y_3$ and the loop at $y_3$. ($y_1$ is a host for $y_2$.)

**Lemma 31.** $(A,P_1,P_2,P_3)$ is a 221-partition of $\mathcal G$ if and only if

- $P_3$ is a non-empty independent set,
- $P_2=Z(P_3)\setminus P_3$ and $P_1=Z(P_2)$, both non-empty, with $P_1$ disjoint from $P_2\cup P_3$,
- every point sends an arrow into $P_1$, and
- $A$ is the rest, non-empty, and every point sends an arrow into $A$.

*Proof.* Read off from the frame which clusters send arrows into which. Into $P_3$: $A$ and $P_1$ do, $P_2$ and $P_3$ do not; so $Z(P_3)=P_2\cup P_3$. Into $P_2$: $A$, $P_2$ and $P_3$ do, $P_1$ does not; so $Z(P_2)=P_1$. Into $P_1$ and into $A$: all four clusters do. And $P_3$ is independent because $y_3$ has no loop. These statements together are exactly the requirements of a partition, read once for each ordered pair of points of the frame. **Q.E.D.**

So the cluster of $y_3$ determines the whole partition, with no freedom left. The number of partitions equals the number of independent sets that pass the test, and the first-moment sum is the expected number of such sets.

## Remarks and checks

**Simulation.** `OpenFrameSearch` goes through all independent sets of a random frame. It agrees with brute force on 3000 small frames. With 2000 random frames per size:

| $n$ | fraction with a 221-partition | mean number of partitions | first-moment sum (`FullSum`) |
|---|---|---|---|
| 16 | $0.162$ | $0.20$ | $0.18$ |
| 32 | $0.446$ | $0.65$ | $0.64$ |
| 64 | $0.820$ | $2.1$ | $2.1$ |
| 128 | $0.989$ | $6.8$ | $7.0$ |
| 256 | $1.000$ | $21.6$ | $21.5$ |

Here the first-moment sum tells the truth: it counts partitions, they are not bunched, and they exist.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.s055_lemma31` (`Maths/Statements/S055.lean`), both directions; "P₁ disjoint from P₂ ∪ P₃" and "A non-empty" follow from the other conditions. No error found. Only the standard axioms; the Lean statement was read by the author.
