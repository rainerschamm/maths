# Theorem 41: An out-seed

*Formerly Theorem B of seed-lemma.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Theorem 41.** Suppose $\mathcal F$ has a non-central point $t$ such that:

- **(B1)** $t$ has a loop and every non-central point has an arrow to $t$;
- **(B2)** the set $\Gamma$ of non-central points that receive no arrow from $t$ is non-empty;
- **(B3)** all arrows among the non-central points other than $t$ are present, loops included.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$.

In terms of [Lemma 38](038-set-equations.md): $N_t=\emptyset$, $N_c=\{t\}$ for $c\in\Gamma$, and $N_b=\emptyset$ for the other points. Frame 319 is the case $t=y_3$, $\Gamma=\{y_1,y_2\}$.

*Proof.* This is the proof of [Theorem 36](036-frame-319-present.md) with two changes. Let $g=|\Gamma|$ and let $b_1,\dots,b_r$ be the non-central points other than $t$ and those in $\Gamma$.

*Constants.* Choose $j$ with (K1), (K2) and, instead of (K3), $\frac q8(1-q^{j})\,j\ln\frac1q\ge2(g+1)$.

*Stages 1 to 3* are unchanged. They give a set $T$ into which every point sends an arrow, and the set $D$ of points of $\Pi'$ that receive no arrow from $T$, with $E|D|\ge2(g+1)L$ and hence $|D|\ge\frac32(g+1)L$ outside an event of probability $n^{-c}$.

*Stage 4.* Split $D$ into $g$ parts $P_c$, $c\in\Gamma$, of sizes differing by at most one; each has at least $\frac32L$ points. The arrows from points outside $T$ into $D$ are new. So outside an event of probability $g\,n\cdot n^{-3/2}$, every point outside $T$ sends an arrow into every $P_c$.

*Stage 5.* Before looking at any arrow, fix a division of the $n$ points into $r+1$ blocks $W_0,\dots,W_r$ of nearly equal size. Put $A=W_0\setminus(T\cup D)$ and $P_{b_i}=W_i\setminus(T\cup D)$. Outside an event of probability $n(r+1)e^{-pn/(8(r+1))}$, every point of $\mathcal G$ has at least $\frac{pn}{2(r+1)}$ successors in every block. Since $|T\cup D|=O(L)$, every point then sends an arrow into $A$ and into every $P_{b_i}$.

*It is a partition.* With $P_t=T$: every point sends an arrow into $T$ (stage 2), as (B1) requires. No point of $T$ sends an arrow into a $P_c$, $c\in\Gamma$ (definition of $D$), and every other point does (stage 4), as (B2) and (B3) require. Every point, including those of $T$, sends an arrow into $A$ and into every $P_{b_i}$ (stage 5); these arrows are all required, because $t\to b_i$ by the definition of $\Gamma$ and the rest by (B3). **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S041.S041`, `outSeed_present`, `S041_frames` (`Maths/Statements/S041.lean`, `Maths/Random/S041Out.lean`), for every 0 < p < 1, the limit only, by the stages of the proof for path frames, not Theorem 36; (B2) is not needed for presence. Frames 319, 36863, 40959 present. No error found. Only the standard axioms; the Lean statement was read by the author.
