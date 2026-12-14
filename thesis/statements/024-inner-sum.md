# Lemma 24: A bound for the inner sum of the nested-kernel count

*Formerly Lemma 4 of host-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

For $k\ge1$ and $u>0$ put

$$
a_w=a_w(k,u)=\frac{(u\,q^{w})^{w}\,e^{-k\,q^{w}}}{w!},\qquad D(k,u)=\pi(k;u)\sum_{w\ge1}a_w .
$$

**Lemma 24.** There is $k_*$, depending only on $q$, such that for all $k\ge k_*$ and $u>0$, with $\rho=u/k$:

- (a) if $\rho\le q$, then $D(k,u)\le C_1e^{-\delta k}$;
- (b) if $q<\rho<1/q$, then $D(k,u)\le\dfrac{2C_1+1}{\sqrt{2\pi k}}$;
- (c) if $\rho\ge1/q$, then $D(k,u)\le e^{-\delta k/2}$.

*Proof.* We use the bound from the proof of [Lemma 2](002-poisson-sum.md): for $w\ge1$ and $r>0$,

$$
\pi(w;rw)\le\frac{e^{-w\varphi(r)}}{\sqrt{2\pi w}}\le e^{-w\varphi(r)}\le1. \tag{1}
$$

**A basic sum.** Let $z>0$ and $z_w=z\,q^{w}$. Then

$$
\sum_{w\ge1}\pi(w;z_w)\le C_1. \tag{2}
$$

Indeed, put $r_w=z_w/w$. Since $r_{w+1}/r_w=q\,w/(w+1)<q$, at most two values of $w$ have $r_w$ in $(q,1/q)$; for them use $\pi\le1$. For all others $\varphi(r_w)\ge\delta$, so $\pi(w;z_w)\le e^{-\delta w}$ by (1), and $\sum_{w\ge1}e^{-\delta w}=1/(e^{\delta}-1)$.

**The case $u\le k$** (this covers (a) and part of (b)). Write $t_w=u\,q^{w}$. Then

$$
a_w=\pi(w;t_w)\,e^{(u-k)q^{w}}\le\pi(w;t_w),
$$

so $\sum_wa_w\le C_1$ by (2). Hence $D(k,u)\le C_1\pi(k;u)$. If $\rho\le q$, (1) gives $\pi(k;u)\le e^{-\delta k}$, which is (a). If $q<\rho\le1$, (1) gives $\pi(k;u)\le1/\sqrt{2\pi k}$, which is within (b).

**The case $k<u<k/q$** (the rest of (b)). Here $1<\rho<1/q$. Write $z_w=k\,q^{w}$, so that

$$
a_w=\rho^{w}\,\pi(w;z_w).
$$

Let $w_1=\lceil2\log_{1/q}k\rceil+1$.

- For $w\ge w_1$: $q^{w}\le q\,k^{-2}$, so $\rho\,z_w\le1/k$ and $a_w\le(\rho z_w)^{w}\le k^{-w}$. These terms add up to at most $1$.
- For $w<w_1$: $a_w\le\rho^{w_1}\pi(w;z_w)$, and by (2) these add up to at most $C_1\rho^{w_1}$.

So $\sum_wa_w\le C_1\rho^{w_1}+1$. For the Poisson factor we need a lower bound on $\varphi$. For $y\ge0$ one has $\ln(1+y)\le y-\frac{y^{2}}{2(1+y)}$ (both sides vanish at $0$ and the derivatives satisfy $\frac1{1+y}\le\frac{y^{2}+2y+2}{2(1+y)^{2}}$). With $y=\rho-1$ and $\rho\le1/q$ this gives $\varphi(\rho)\ge\frac q2(\rho-1)^{2}$. Also $\rho^{w_1}\le e^{w_1(\rho-1)}$. Therefore

$$
e^{-k\varphi(\rho)}\rho^{w_1}\le\exp\!\Big(-\frac{qk}2y^{2}+w_1y\Big)\le\exp\!\Big(\frac{w_1^{2}}{2qk}\Big)\le2
$$

as soon as $w_1^{2}\le2qk\ln2$, which holds for $k\ge k_*$ because $w_1=O(\log k)$. With (1),

$$
D(k,u)\le\frac{e^{-k\varphi(\rho)}}{\sqrt{2\pi k}}\big(C_1\rho^{w_1}+1\big)\le\frac{2C_1+1}{\sqrt{2\pi k}} .
$$

**The case $u\ge k/q$** (c). Drop $e^{-kq^{w}}$ and $w!$: $a_w\le u^{w}q^{w^{2}}=q^{w(w-\ell)}$ with $\ell=\log_{1/q}u>0$. Each term is at most $q^{-\ell^{2}/4}$, and for $w\ge\ell+1$ it is at most $q^{w}$. So

$$
\sum_{w\ge1}a_w\le(\ell+1)\,q^{-\ell^{2}/4}+\frac1p=:B(u),\qquad\ln B(u)\le c\,(1+\ln^{2}u)
$$

for a constant $c$ depending only on $q$. Now $\ln u=\ln\rho+\ln k$, so $1+\ln^{2}u\le(2+2\ln^{2}k)(1+\ln^{2}\rho)$. On the other hand $c'=\inf_{\rho\ge1/q}\varphi(\rho)/(1+\ln^{2}\rho)$ is positive, because the quotient is continuous, positive, and tends to infinity. So

$$
\ln B(u)\le c\,(2+2\ln^{2}k)\,(1+\ln^{2}\rho)\le\frac{c'k}{2}(1+\ln^{2}\rho)\le\frac{k\,\varphi(\rho)}2
$$

for $k\ge k_*$. With (1), $D(k,u)\le e^{-k\varphi(\rho)}B(u)\le e^{-k\varphi(\rho)/2}\le e^{-\delta k/2}$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct; the constants at $p=\frac12$ ($\delta\approx0.193$, $C_1\approx6.7$) were recomputed. (The symbol $a_w$ here is not the $a_k$ of the notation table.)
- *Lean: verified, with the constants (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S024` (`Maths/Random/S021InnerSum.lean`): cases (a)–(c) with C₁, δ as stated (only the existential k_* differs). No error found. Only the standard axioms; the Lean statement was read by the author.
