# Theorem 3: A frame with a kernel is absent

*Formerly Theorem 2 of kernel-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

**Theorem 3.** Let $\mathcal{F}$ be a finite frame that has a kernel. Then the existence of an $\mathcal{F}$-partition is almost surely false in the finite.

*Proof.* Let $Y$ be a kernel of $\mathcal{F}$. Let $\mathcal{G}=\langle S,R\rangle$ be any frame with an $\mathcal{F}$-partition, i.e. with a surjective p-morphism $f:\mathcal{G}\rightarrow\mathcal{F}$, and put $A=f^{-1}(Y)$. We show $A$ is a kernel of $\mathcal{G}$.

- $A$ is non-empty, because $f$ is onto and $Y$ is non-empty.
- $A$ is independent. If $s,t\in A$ and $\langle s,t\rangle\in R$, then by the forth condition $f(s)$ is related to $f(t)$ in $\mathcal{F}$, with both in $Y$. This contradicts the independence of $Y$.
- $A$ is dominating. Let $s\notin A$. Then $f(s)\notin Y$, so $f(s)$ has an arrow in $\mathcal{F}$ to some $y\in Y$. By the back condition there is $t$ with $\langle s,t\rangle\in R$ and $f(t)=y$, so $t\in A$.

Hence every frame with an $\mathcal{F}$-partition has a kernel, and

$$
P(\text{a random frame of size } n \text{ has an } \mathcal{F}\text{-partition})\leq P(Z_{n}\geq 1)\leq E[Z_{n}]\rightarrow 0
$$

by [Theorem 1](001-no-kernels.md). **Q.E.D.**

## Remarks and checks

**All eight formulas follow from one.** Let $F_2=\langle\{x,y\},\{\langle x,x\rangle,\langle x,y\rangle,\langle y,x\rangle\}\rangle$. A frame $\mathcal{F}$ with a central point $x$ and a kernel $Y$ maps p-morphically onto $F_2$ by sending $Y$ to $y$ and everything else to $x$: the forth condition is the independence of $Y$, and the back condition holds because every point outside $Y$ has arrows to $x$ and into $Y$, and every point of $Y$ has an arrow to $x$. So by Theorem 3.34, $\chi_{F_2}\models\chi_{\mathcal{F}}$. In particular $\chi_{K_3}$, $\chi_{K_4}$ and $\chi_{K_6}$ are consequences of $\chi_{F_2}$ and are not needed as separate axioms. This is noted in Goranko (2020), where $F_2$ is called $K_2$ and $K_3\twoheadrightarrow K_2$ is the running example.

**Why the expectation can grow while the probability vanishes.** Take pattern 7. If a random frame has a kernel $A$, the remaining points can be split between the $x$-cluster and the $y_1$-cluster in about $2^{n}$ ways, and almost every split is a valid partition. So the expected number of partitions is roughly $P(\text{kernel})\cdot 2^{n}$. The first-moment method applied to the 3-point frame only sees this product. "Growth" in the experiments therefore does not show that a partition is likely.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. The proof is correct for every fixed $p$ and needs no central point; `CentralFrames.hasKernel` tests exactly the hypothesis.

- Checked a second time in December 2026 by an independent AI session (a referee pass on the absence of the frames $Z_k$, on which [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md) depends), not reviewed by a person. Correct; this is the case $k=1$ ($Z_1=K_2$, the kernel $\{y_1\}$).
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, theorem `Modal.Random.S003` (`Maths/Statements/S001.lean`): for 0 < p < 1 a finite frame with a kernel is absent (a kernel of the image pulls back to a kernel of 𝒢_n), and so χ_F ∈ ML^as by (2.2) (`chi_mem_MLas_iff_absent`). Only the standard axioms; the Lean statement was read by the author. No error found.
