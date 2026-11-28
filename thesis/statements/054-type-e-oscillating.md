# Corollary 54: Frames of type E oscillate for 0.0491 < q < 0.2514

*Formerly Corollary 2 of second-moment-theorem.md. Range of $p$: 0.7486 < p < 0.9509. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Corollary 54.** If $0.0491<q<0.2514$, then for every frame $\mathcal F$ of type E

$$
\liminf_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=0\qquad\text{and}\qquad\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=1 .
$$

So $\chi_{\mathcal F}$ has no asymptotic probability: it is valid in almost all frames of some sizes and in almost none of others.

*Proof.* For such $q$ there is a position with $\Psi<0$ and a position with $\Psi^{-}>0$ (the table in [Theorem 52](052-type-e.md), and the two thresholds given there). As functions of the position, $\Psi$ is continuous and $\Psi^{-}$ is continuous wherever its maximising $\beta$ is not $1$. So each inequality holds on an interval of positions, with a margin $\delta$. Take sizes $n_i$ with positions in the one interval and apply part (b) of [Theorem 52](052-type-e.md), and in the other and apply part (a). **Q.E.D.**
