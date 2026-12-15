# Lemma 2: A sum of Poisson probabilities

*Formerly Lemma of kernel-proof.md and of pattern-6-frame-proof.md. Range of $p$: every p. First needed for the three-point frames ([three-point-frames.md](../three-point-frames.md)). [Index and notation](README.md).*

Write $\pi(k;u)=u^{k}e^{-u}/k!$ and $u_k=n\,q^{k}$.

**Lemma 2.** Let $\varphi(r)=r-1-\ln r$ and $\delta=\min(\varphi(q),\varphi(1/q))>0$. Then

$$
\sum_{k>L/2}\pi(k;u_{k})\leq \frac{2}{\sqrt{\pi L}}+\frac{e^{-\delta L/2}}{1-e^{-\delta}}
$$

*Proof.* Fix $k\geq 1$ and write $u=rk$. Then

$$
\pi(k;rk)=\frac{k^{k}e^{-k}}{k!}\,e^{-k\varphi(r)}\leq \frac{e^{-k\varphi(r)}}{\sqrt{2\pi k}} \tag{1}
$$

using $k!\geq\sqrt{2\pi k}\,(k/e)^{k}$. The function $\varphi$ is non-negative, decreasing on $(0,1]$, increasing on $[1,\infty)$, and zero only at $r=1$.

Take $r_k=u_k/k=n\,q^{k}/k$. Since $r_{k+1}/r_k=q\,k/(k+1)<q$, the sequence shrinks by more than a factor $q$ at each step, so at most two values of $k$ have $r_k$ in the interval $(q,1/q)$. For every other $k$, $\varphi(r_k)\geq\delta$.

- For the at most two exceptional $k>L/2$, (1) gives $\pi(k;u_k)\leq 1/\sqrt{2\pi k}\leq 1/\sqrt{\pi L}$.
- For all other $k>L/2$, (1) gives $\pi(k;u_k)\leq e^{-\delta k}$, and $\sum_{k>L/2}e^{-\delta k}\leq e^{-\delta L/2}/(1-e^{-\delta})$.

**Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every fixed $p$ and every $n$; the bounds were also checked numerically for $q=0.1,0.5,0.9$ and $n$ up to $10^{15}$.

- Checked a second time in December 2026 by an independent AI session (a referee pass on the absence of the frames $Z_k$, on which [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md) depends), not reviewed by a person. Correct for every $q$: $r_{k+1}/r_k<q$, so at most two $k$ have $r_k$ in $(q,1/q)$, and for those $1/\sqrt{2\pi k}\le1/\sqrt{\pi L}$.
- *Lean: verified with the bound as stated (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S002`, `S002_tsum` (`Maths/Random/S002Poisson.lean`), for every 0 < q < 1 and n > 1 (needed for L > 0, implicit here). No error found. Only the standard axioms; the Lean statement was read by the author.
