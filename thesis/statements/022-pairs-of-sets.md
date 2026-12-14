# Proposition 22: Three kinds of pairs of sets that almost surely do not exist

*Formerly Proposition 2 of host-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Proposition 22.** In a random frame the expected number of pairs $(S,T)$ of disjoint non-empty sets of points of each of the following three types tends to $0$. Hence almost surely there is no such pair.

- **Type 1.** $S$ is independent, there are no arrows between $S$ and $T$ in either direction, and every point outside $S\cup T$ has a successor in $S$. The expected number is $O((\log n)^{3}/n)$.
- **Type 2.** There are no arrows between $S$ and $T$ in either direction, and every point outside $S\cup T$ has a successor in $S$ and a successor in $T$. The expected number is $O(1/\log n)$.
- **Type 3 (nested kernel).** $S$ and $T$ are independent, there are no arrows from $T$ to $S$, every point of $S$ has a successor in $T$, and every point outside $S\cup T$ has a successor in $S$. The expected number is $O(1/\sqrt{\log n})$.

*Proof for types 1 and 2.* These are the proofs already written for $K_5$ and $K_9$.

For type 1, a fixed pair with $|S|=s$, $|T|=t$ has the three properties with probability $q^{s^{2}}\,q^{2st}\,(1-q^{s})^{n-s-t}$, so the expected number is

$$
\sum_{s\ge1}\binom ns q^{s^{2}}\sum_{t\ge1}\binom{n-s}{t}\left(q^{2s}\right)^{t}(1-q^{s})^{n-s-t}.
$$

This is the right-hand side of inequality (2) of [Theorem 5](005-k5-absent.md) (there the term $t=n-s$ is added in Step 1). Everything after (2) in that proof is a bound on this sum, and gives $O((\log n)^{3}/n)$.

For type 2, a fixed pair with sizes $k_1,k_2$ has the properties with probability $q^{2k_1k_2}(1-q^{k_1})^{a}(1-q^{k_2})^{a}$, where $a=n-k_1-k_2$. This is the middle expression of inequality (2) of [Theorem 7](007-k9-absent.md), and the number of pairs is the multinomial coefficient $M$ used there. The four cases of that proof bound the sum of $M$ times this probability by $\frac{2e}{\pi L}(1+o(1))$. (The proof there has $a\ge1$; the extra terms with $a=0$ fall under its cases A and B, whose bounds do not use $a\ge1$.)

Type 3 is [Theorem 23](023-nested-kernels.md). **Q.E.D.**

In the language of frames: type 1 is "what the $K_5$ proof really shows", type 2 is the same for $K_9$, and type 3 is new.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every fixed $p$ (types 1, 2 and 3; the extra terms of type 1 and the terms $a=0$ of type 2 are covered by the proofs of Theorems 5 and 7).
- *Lean: verified, types 1 and 2 limit only (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S022` (`Maths/Statements/S021.lean`): for each type the expected number of pairs and the probability tend to 0; type 3 with the rate of Theorem 23. **Not verified:** the rates O((log n)³/n) and O(1/log n) of types 1 and 2. No error found. Only the standard axioms; the Lean statement was read by the author.
