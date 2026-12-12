# Corollary 54: Frames of type E oscillate for 0.0491 < q < 0.2514

*Formerly Corollary 2 of second-moment-theorem.md. Range of $p$: 0.7486 < p < 0.9509. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Corollary 54.** If $0.0491<q<0.2514$, then for every frame $\mathcal F$ of type E

$$
\liminf_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=0\qquad\text{and}\qquad\limsup_{n\to\infty}P(\text{an }\mathcal F\text{-partition exists})=1 .
$$

So $\chi_{\mathcal F}$ has no asymptotic probability: it is valid in almost all frames of some sizes and in almost none of others.

*Proof.* For such $q$ there is a position with $\Psi<0$ and a position with $\Psi^{-}>0$. For the second: at the position whose lattice contains $\gamma=3/(1+2q)$, taking $\beta=q\gamma\le1$ gives $\Psi^-\ge\Phi_1(\gamma)+\Phi_2(q\gamma)=3\ln3-3\ln(1+2q)+\ln q=:v(q)$; $v'(q)=(1-4q)/(q(1+2q))$, so $v$ increases on $(0,\frac14)$, decreases to $v(1)=0$, and is positive exactly for $q>q_0$, the root of $(1+2q)^3=27q$, $q_0=0.0490381$. For the first: at the position whose lattice contains $\gamma_t=2\ell q/(1-q)$, $\ell=\ln(1/q)$, one has $\Psi=K(q):=\Phi_1(\gamma_t)+\max_j(\ldots)$ as in [Theorem 52](052-type-e.md), and $K(q)<0$ for $q<q^*=0.2514976$ (computed on a grid of step $10^{-6}$ in $q$, where $K$ is increasing; $K(0.2514)=-0.00059$). As functions of the position, $\Psi$ is continuous and $\Psi^{-}$ is continuous wherever its maximising $\beta$ is not $1$. So each inequality holds on an interval of positions, with a margin $\delta$. Take sizes $n_i$ with positions in the one interval and apply part (b) of [Theorem 52](052-type-e.md), and in the other and apply part (a). **Q.E.D.**

- Checked by a second AI session in December 2026 (the last statements without a recorded check, and Lemma 33 in full), not reviewed by a person. The result is correct for every $q$ in $(q_0,q^*)=(0.0490381,0.2514976)$, which contains the stated interval; the proof as written only cites the table and the thresholds, and needs the two additions made above. For the half "$\to1$" there is a closed form: at the position whose lattice contains $\gamma=3/(1+2q)$, with $\beta=q\gamma\le1$, $\Psi^-\ge v(q)=3\ln3-3\ln(1+2q)+\ln q$, which is positive exactly for $q_0<q<1$, where **$q_0=0.0490381$ is the root of $(1+2q)^3=27q$**; $v(0.0491)=0.00092$. For the half "$\to0$": at the kink position $\Psi=K(q)$, which on a grid of step $10^{-6}$ is increasing and negative on $[0.04,q^*)$ ($-0.00059$ at $q=0.2514$); this half is computed, not proved in closed form. Nothing is claimed for $q$ between $0.2514976$ and $0.2515$.
- *Added 12 December 2026, from chapter 8 of the monograph:* the half "$\liminf=0$" rests on a floating-point evaluation of $K(q)$ on a grid of step $10^{-6}$; that $K$ is increasing and negative between grid points is observed, not proved. The half "$\limsup=1$" is proved in closed form.
