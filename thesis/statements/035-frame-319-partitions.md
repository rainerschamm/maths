# Lemma 35: What a 319-partition is

*Formerly Lemma 2 of open-frames.md. Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

Frame 319 has the arrows $y_1\to y_1,y_2,y_3$, $y_2\to y_1,y_2,y_3$ and $y_3\to y_3$. Only $y_3\to y_1$ and $y_3\to y_2$ are absent. The points $y_1$ and $y_2$ are interchangeable.

**Lemma 35.** $(A,P_1,P_2,T)$ is a 319-partition of $\mathcal G$, with $T$ the cluster of $y_3$, if and only if the four sets are non-empty, disjoint and cover $\mathcal G$, and

- (a) every point sends an arrow into $T$;
- (b) no point of $T$ sends an arrow into $P_1\cup P_2$;
- (c) every point outside $T$ sends an arrow into $P_1$ and an arrow into $P_2$;
- (d) every point sends an arrow into $A$.

*Proof.* Again read off the frame. Arrows into the cluster of $y_3$ are required from all four clusters: (a). Arrows into $P_1$ and into $P_2$ are required from $A$, $P_1$, $P_2$ and forbidden from $T$: (b) and (c). Arrows into $A$ are required from all: (d). **Q.E.D.**

## Remarks and checks

**Why the first-moment sum grows exponentially, and why that is irrelevant.** Take $T$ to be two points. The points that receive no arrow from $T$ (a quarter of all points for $p=\tfrac12$) can be split between $P_1$ and $P_2$ in any way. Counting these splits gives the growth $\big((1-q^{2})(1+2q^{2})\big)^{n}=1.125^{n}$. But (a) then asks every point to send an arrow to one of two given points, which has probability $(1-q^{2})^{n}$. Such configurations almost never occur. The partitions that do occur have $|T|\approx L$.

**Simulation.** `OpenFrameSearch` goes through all sets $T$ of at most a given size that satisfy (a) and tries to split the points they miss. With no bound on $|T|$ it agrees with brute force on 3000 small frames. A partition that is found is always genuine; with a bound on $|T|$, "none found" is not conclusive, so the fractions for $n\ge24$ are lower bounds.

| $n$ | frames | bound on $\lvert T\rvert$ | partition found |
|---|---|---|---|
| 16 | 2000 | none | $13.4\%$ |
| 24 | 1000 | 6 | $33.7\%$ |
| 32 | 300 | 5 | $74.0\%$ |
| 48 | 200 | 5 | $100\%$ |
| 64 | 100 | 5 | $100\%$ |

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S036.S035` (`Maths/Statements/S036.lean`), with the partition as the fibres of a map. No error found. Only the standard axioms; the Lean statement was read by the author.
