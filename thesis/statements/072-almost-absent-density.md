# Corollary 72: The exceptional sizes have density zero

*Formerly Corollary of remaining-frames.md (to Theorem O). Range of $p$: p = 1/2. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Corollary 72.** The probability of a partition tends to $0$ along every sequence of sizes for which the lattice point nearest to $2$ stays outside $2\,(1\pm KL^{-1/2}\log L)$, for a suitable constant $K$. The sizes excluded by this have density $0$.

Here the frames are those of [Theorem 71](071-almost-absent.md), $p=\tfrac12$, and the lattice $\Lambda_n$ and the exponent $\psi_O$ are as there.

*Proof.* Let $g(\gamma)=1+\ln\gamma-\frac\gamma2-\ln2$, so $\psi_O(n)=\max_{\gamma\in\Lambda_n}g(\gamma)$. The function $g$ is concave with $g(2)=0$, and $g''(\gamma)=-\gamma^{-2}\le-\frac19$ on $[1,3]$. So $g(\gamma)\le-\frac1{18}(\gamma-2)^{2}$ for $1\le\gamma\le3$ and $g(\gamma)\le-\frac1{18}$ elsewhere. Put $\varepsilon_n=KL^{-1/2}\log L$. If no point of $\Lambda_n$ lies in $2(1\pm\varepsilon_n)$, then $\psi_O(n)\le-\frac29\varepsilon_n^{2}$ for large $n$, and $L\,\psi_O(n)\le-\frac29K^{2}\log^{2}L$. Choose $K$ so that this exceeds the term $O(\log^{2}L)$ of Theorem 71 by at least $\log^{2}L$. Then the bound of Theorem 71 is $e^{-\log^{2}L}+o(1)\to0$.

For the density: $\Lambda_n$ has a point in $2(1\pm\varepsilon_n)$ only if $f(n)=\log_2(n/L)$ is within $2\varepsilon_n$ of an integer. The function $f$ is increasing, and $f(n+1)-f(n)=(1+o(1))/(n\ln2)$. So among the sizes $n$ with $j\le f(n)<j+1$, which form an interval $[n_j,n_{j+1})$ with $n_{j+1}=(2+o(1))\,n_j$, the excluded ones are at most $O(\varepsilon_{n_j}n_j)$ in number. Since $\varepsilon_n\to0$, the proportion of excluded sizes among the sizes up to $N$ tends to $0$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct: the density is natural density, and the excluded proportion of sizes up to $N$ is $O(\log L/\sqrt L)$.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S072`, `S072_MLd` (`Maths/Statements/S071.lean`), at p = 1/2: χ_F ∈ ML^d for these frames. No error found. Only the standard axioms; the Lean statement was read by the author.
