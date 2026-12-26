# Lemma 89: A cycle of absent arrows with forced clusters hanging on it

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is [Lemma 87](087-cycles-of-absent-arrows.md) for a cycle some of whose clusters carry, instead of their forcing $e^{-nq^{k}}$, a factor that comes from a chain of two further clusters ([Theorem 90](090-criterion-with-leaves.md)). Such a cluster is called *capped*. A second variant, a *tied* cluster, carries a factor that comes from one forced cluster hanging on it whose points are tied to further clusters.

Write $\omega=\ln(1/q)$. Let $r\ge1$, $c_0>0$ and $c_2\ge1$ be fixed, $K=\lfloor L-\log_{1/q}L\rfloor$, and let $A$ be an integer with $0\le A\le c_0\log_{1/q}L$. Let $k^{*}$ be an integer with $K<k^{*}\le K+c_2$, and let $h$ be a non-negative function with

$$
h(u)\le2e^{u}\ \text{ for }0<u\le nq^{K-A},\qquad h(u)\le2(k^{*}+1)\Big(\frac{eu}{k^{*}}\Big)^{k^{*}}\ \text{ for }k^{*}\le u\le nq^{K-A}. \tag{1}
$$

(Only these $u$ occur below, because the sizes are at least $K-A$.)

For $0<\theta\le\tfrac12$ let

$$
h_\theta(u)=\sum_{k\ge K-A}\frac{(\theta u)^{k}}{k!} .
$$

More generally, for an integer $m\ge1$ let

$$
h_{\theta,m}(u)=\sum_{k\ge m(K-A)}\frac{(\theta u)^{k}}{k!},\qquad\kappa_m=\frac{(1+m)^{1+m}}{m^{m}}\quad(\kappa_1=4,\ \kappa_2=\tfrac{27}4,\ \kappa_3=\tfrac{256}{27}).
$$

Each index $i\in\{1,\dots,r\}$ is *weighted*, with a fixed weight $\rho_i\in(0,1]$, or *capped*, or *tied* with a number $\theta_i\in(0,\tfrac12]$ (which need not be fixed: it may depend on $n$) and a fixed multiplicity $m_i\ge1$. For integers $k_1,\dots,k_r\ge1$ put $k_{r+1}=k_1$, $u_i=nq^{k_i}$ and

$$
T(k_1,\dots,k_r)=\prod_{i=1}^{r}\frac{n^{k_i}}{k_i!}\,\phi_i(u_i)\cdot q^{\,k_1k_2+\dots+k_rk_{r+1}},\qquad
\phi_i(u)=\begin{cases}e^{-\rho_iu}&i\text{ weighted}\\ e^{-u}h(u)&i\text{ capped}\\ e^{-u}h_{\theta_i,m_i}(u)&i\text{ tied.}\end{cases}
$$

**Lemma 89.** There are constants $C$ and $n_0$, depending on $q,r,c_0,c_2$, the weights and the multiplicities but not on the numbers $\theta_i$, such that for $n\ge n_0$

$$
\sum_{k_1,\dots,k_r\ge K-A}T(k_1,\dots,k_r)\ \le\ L^{C}\ \prod_{i\text{ weighted}}\rho_i^{-K}\ \prod_{i\text{ capped}}4^{K}\ \prod_{i\text{ tied}}\kappa_{m_i}^{K}\,\theta_i^{m_i(K-A)}.
$$

So a capped cluster costs at most a factor $4^{K}\le n^{\log_{1/q}4}$; for $p=\tfrac12$ this is $n^{2}$. A tied cluster with multiplicity $1$ costs the same, and returns the factor $\theta_i^{K-A}$; with multiplicity $m$ it costs $\kappa_m^{K}$ and returns $\theta_i^{m(K-A)}$.

*Proof.* We follow the proof of Lemma 87 and use its notation: $\Lambda=nq^{K}\in[L,L/q)$, $\mu=\Lambda/K\in[1,2/q]$, $k_i=K+a_i$ with $a_i\ge-A$. As there,

$$
T\le\prod_{i=1}^{r}\ \exp\!\Big(K(1+\ln\mu)+a_i\ln\mu-a_iK\omega+2\omega A|a_i|\Big)\ \phi_i(\Lambda q^{a_i}).
$$

(The first three terms come from $n^{k_i}/k_i!$ and from the part $rK^{2}+2K\sum a_i$ of the exponent of $q$; the term $2\omega A|a_i|$ bounds the part $\sum a_ia_{i+1}$.) For a weighted index the factor is $\rho_i^{-K}g_i(a_i)$ with the function $g_i$ of Lemma 87, and $\sum_{a\ge-A}g_i(a)\le L^{C}$. So it is enough to bound $\sum_{a\ge-A}G(a)$ for a capped and for a tied index. First, for a capped index we show that

$$
\sum_{a\ge-A}G(a)\le4^{K}L^{C},\qquad G(a)=\exp\!\Big(K(1+\ln\mu)+a\ln\mu-aK\omega+2\omega A|a|-u\Big)\,h(u),\quad u=\Lambda q^{a}.
$$

Put $x=\mu q^{a}$, so $u=Kx$ and $K(1+\ln\mu)-aK\omega=K(1+\ln x)$. Let $n$ be large.

*Case A: $u\le k^{*}$.* By (1), $e^{-u}h(u)\le2$, so $G(a)\le2\exp(K(1+\ln x)+(\ln\mu+2\omega A)|a|)$. Here $x\le k^{*}/K\le1+c_2/K$, so $K\ln x\le c_2$; and $x\le1+c_2/K<1/q$ forces $a\ge0$ (for $a\le-1$, $x\ge1/q$). So

$$
G(a)\le2e^{K+c_2}\exp\big((\ln(2/q)+2\omega A)\,a\big).
$$

Also $1+\ln x=1+\ln\mu-a\omega\le1+\ln(2/q)-a\omega$. Let $a_5=\lceil(1+\ln(2/q))/\omega\rceil$. For $a\ge2a_5$ this is at most $-a\omega/2$, and $G(a)\le2\exp(-Ka\omega/2+(\ln(2/q)+2\omega A)a)\le e^{-a}$.

*Case B: $u>k^{*}$.* Then $x>k^{*}/K>1$, so $a<\log_{1/q}\mu\le1+\ln2/\omega$; put $a_6=\lceil1+\ln2/\omega\rceil$. By (1): here $1+\ln(Kx/k^{*})>0$ because $u=Kx>k^{*}$, so $k^{*}$ may be replaced by the larger $K+c_2$ in front; and $Kx/k^{*}<x$ because $k^{*}>K$. So

$$
\ln h(u)\le\ln(2k^{*}+2)+k^{*}\Big(1+\ln\frac{Kx}{k^{*}}\Big)\le\ln(2k^{*}+2)+(K+c_2)(1+\ln x).
$$

So with $\Phi_1(x)=2+2\ln x-x$,

$$
G(a)\le(2k^{*}+2)\exp\!\Big(K\Phi_1(x)+c_2(1+\ln x)+(\ln\mu+2\omega A)|a|\Big).
$$

$\Phi_1$ has its maximum $2\ln2$ at $x=2$, so $e^{K\Phi_1(x)}\le4^{K}$. And for $x\ge16$, $\Phi_1(x)\le-x/2$ (it is $-8.4$ at $16$ and its derivative is below $-\tfrac12$ beyond $4$). Let $a_7=\lceil\ln16/\omega\rceil$. For $a\le-a_7$ we have $x\ge q^{-|a|}\ge16$, so $\Phi_1(x)\le-\tfrac12e^{|a|\omega}\le-\tfrac12|a|\omega$, and $\ln x\le\ln(2/q)+|a|\omega$; hence

$$
G(a)\le(2k^{*}+2)\exp\!\Big(-\tfrac12K|a|\omega+\big(c_2\omega+\ln(2/q)+2\omega A\big)|a|+c_2(1+\ln(2/q))\Big)\le e^{-|a|} .
$$

*The sum.* The terms with $a\ge2a_5$ (case A) and with $a\le-a_7$ (case B) add up to less than $2$. The remaining $a$ lie in $[-a_7,\max(2a_5,a_6)]$, a fixed number of values with $|a|\le a_8=\max(a_7,2a_5,a_6)$. For each of them

$$
G(a)\le4^{K}\,(2k^{*}+2)\,\exp\!\Big(c_2\big(2+\ln(2/q)+a_8\omega\big)+(\ln(2/q)+2\omega A)a_8\Big),
$$

in case A because $e^{K}\le4^{K}$. The last factor is at most a constant times $q^{-2Aa_8}\le L^{2c_0a_8}$, and $2k^{*}+2\le3L$. This settles the capped indices.

*A tied index of multiplicity $1$.* Let $0<\theta\le\tfrac12$, $s=1/\theta\ge2$, $K_1=K-A$, and now

$$
G(a)=\exp\!\Big(K(1+\ln x)+a\ln\mu+2\omega A|a|-u\Big)\,h_\theta(u),\qquad u=Kx,\ x=\mu q^{a}.
$$

We show $\sum_{a\ge-A}G(a)\le4^{K}\theta^{K_1}L^{C}$ with $C$ not depending on $\theta$. Two bounds for $h_\theta$: always $h_\theta(u)\le e^{\theta u}$; and if $\theta u\le K_1$, then $h_\theta(u)\le(e\theta u/K_1)^{K_1}$, because for $z\le K_1$, $\sum_{k\ge K_1}z^{k}/k!\le\sum_{k\ge0}(z^{k}/k!)(K_1/z)^{k-K_1}=(ez/K_1)^{K_1}$.

*Case 1: $\theta u\le K_1$.* Then

$$
\ln h_\theta(u)\le K_1\ln\theta+K_1\Big(1+\ln x+\ln\frac K{K_1}\Big)\le K_1\ln\theta+K(1+\ln x)+A\,|1+\ln x|+A,
$$

using $K_1\ln(K/K_1)\le A$. With $|1+\ln x|\le1+\ln(2/q)+|a|\omega$,

$$
G(a)\le\theta^{K_1}\exp\!\Big(K\Phi_1(x)+A\big(2+\ln(2/q)\big)+(\ln\mu+3\omega A)|a|\Big).
$$

As for the capped index: $\Phi_1\le2\ln2$; for $a\le-a_7$, $\Phi_1(x)\le-\tfrac12|a|\omega$; and for $a\ge a_9=\lceil(2+2\ln(2/q))/\omega\rceil$, $\Phi_1(x)\le2+2\ln(2/q)-2a\omega\le-a\omega$. So the terms of case 1 add up to at most $\theta^{K_1}4^{K}L^{C}$.

*Case 2: $\theta u>K_1$,* that is $x>x_0:=sK_1/K=s(1-A/K)$; note $x_0\ge1.9$. Here $e^{-u}h_\theta(u)\le e^{-(1-\theta)u}$, so with $f(x)=1+\ln x-(1-\theta)x$,

$$
G(a)\le\exp\!\Big(Kf(x)+(\ln\mu+2\omega A)|a|\Big).
$$

We compare $f$ with $2\ln2+\ln\theta=2\ln2-\ln s$. The function $f$ increases up to $x=1/(1-\theta)=s/(s-1)\le2$ and decreases after it.

- If $s/(s-1)\le x_0$: for $x\ge x_0$, $f(x)\le f(x_0)\le1+\ln s-(s-1)(1-A/K)=\Phi_1(s)-\ln s+(s-1)A/K$. So $f(x)-(2\ln2-\ln s)\le(s-1)A/K-(2\ln2-\Phi_1(s))$. For $s\le16$ this is at most $15A/K$. For $s>16$, $2\ln2-\Phi_1(s)\ge s/2$, and the difference is at most $-s/4$.
- If $s/(s-1)>x_0$: then $(s-1)(1-A/K)<1$, so $s<2+2A/K$; and $f(x)\le f(s/(s-1))=\ln\frac s{s-1}\le\ln2$, while $2\ln2-\ln s\ge\ln2-A/K$. So $f(x)-(2\ln2-\ln s)\le A/K$.

So in all cases $Kf(x)\le K(2\ln2+\ln\theta)+15A$, and for $s>16$ even $Kf(x)\le K(2\ln2+\ln\theta)-Ks/4$. Moreover, for $x\ge x_1:=\max(x_0,4)$ we have $f'\le\tfrac14-\tfrac12$, so $f(x)\le f(x_1)-\tfrac14(x-x_1)$.

It remains to absorb $(\ln\mu+2\omega A)|a|$. In case 2, $x>1$ gives $a\le a_6$, and $|a|\le a_6+\log_{1/q}x$, so this term is at most $c_3(A+1)(1+\ln x)$ for a constant $c_3$, and $\ln x\le\ln x_1+(x-x_1)^{+}$. The part $c_3(A+1)(x-x_1)^{+}$ is at most $\tfrac18K(x-x_1)^{+}$. The part $c_3(A+1)(1+\ln x_1)\le c_3(A+1)(1+\ln(4s))$ is at most a constant times $A+1$ for $s\le16$, and at most $Ks/8$ for $s>16$. Hence, with $\theta^{K}\le\theta^{K_1}$,

$$
G(a)\le4^{K}\theta^{K_1}\exp\!\Big(c_4(A+1)-\tfrac18K(x-x_1)^{+}\Big).
$$

The values $x=\mu q^{a}$ of case 2 grow by the factor $1/q$ from one $a$ to the next. So at most $\log_{1/q}(5/1.9)+2$ of them lie below $x_1+1$, and the others contribute less than $1$ in all. The terms of case 2 add up to at most $4^{K}\theta^{K_1}L^{C}$.

*A tied index of multiplicity $m\ge2$.* The same two cases, with $mK_1$ in place of $K_1$ in the lower limit of $h$. Write $\Phi_m(x)=1+m+(1+m)\ln x-x-m\ln m$; it has its maximum $\ln\kappa_m$ at $x=1+m$.

*Case 1: $\theta u\le mK_1$.* Now $h_{\theta,m}(u)\le(e\theta u/(mK_1))^{mK_1}$, so

$$
\ln h_{\theta,m}(u)\le mK_1\ln\theta+mK_1\Big(1+\ln\frac xm+\ln\frac K{K_1}\Big)\le mK_1\ln\theta+mK\Big(1+\ln\frac xm\Big)+mA\Big(2+\Big|\ln\frac xm\Big|\Big),
$$

and $K(1+\ln x)-Kx+mK(1+\ln\frac xm)=K\Phi_m(x)$. So $G(a)\le\theta^{mK_1}\exp\big(K\Phi_m(x)+mA(2+|\ln\frac xm|)+(\ln\mu+2\omega A)|a|\big)$. For $x\ge x_m$ (a constant depending on $m$) $\Phi_m(x)\le-x/2$, and for $a\to\infty$, $\Phi_m(x)\le1+m+(1+m)(\ln\frac2q-a\omega)$; so, as for multiplicity $1$, the terms of case 1 add up to at most $\theta^{mK_1}\kappa_m^{K}L^{C}$.

*Case 2: $\theta u>mK_1$,* that is $x>x_0:=ms(1-A/K)$, where $x_0\ge3.8$ because $m\ge2$ and $s\ge2$. Again $e^{-u}h\le e^{-(1-\theta)u}$ and $G(a)\le\exp(Kf(x)+(\ln\mu+2\omega A)|a|)$ with $f(x)=1+\ln x-(1-\theta)x$, which decreases for $x\ge x_0$ (as $1/(1-\theta)\le2$). So

$$
f(x)\le f(x_0)\le1+\ln(ms)-(s-1)m+(s-1)m\frac AK .
$$

The target is $\ln\kappa_m+m\ln\theta=(1+m)\ln(1+m)-m\ln m-m\ln s$, and

$$
\ln\kappa_m-m\ln s-\big(1+\ln(ms)-(s-1)m\big)=(1+m)\,\chi\Big(\frac{ms}{1+m}\Big),
$$

where $\frac{ms}{1+m}\ge\frac43$. Since $\chi(t)/t$ increases for $t>1$ and is $0.0342$ at $\frac43$ (where $\chi$ itself is $0.0457$), $\chi(t)\ge0.034\,t$ for $t\ge\frac43$; so this is at least $0.034\,ms$, which exceeds $2(s-1)mA/K$ for large $n$, uniformly in $s$. So $Kf(x)\le K(\ln\kappa_m+m\ln\theta)-0.017\,Kms$ for all $x\ge x_0$, and $\theta^{mK}\le\theta^{mK_1}$. The term $(\ln\mu+2\omega A)|a|$ is absorbed as for multiplicity $1$ (with $x_1=\max(x_0,4)$ and $f(x)\le f(x_1)-\frac14(x-x_1)$), and the terms of case 2 add up to at most $\kappa_m^{K}\theta^{mK_1}L^{C}$. **Q.E.D.**

**Addendum: the bound in terms of the position of $n$.** For a capped or tied index the factor $4^{K}$ is attained only when $nq^{k}$ is close to $2K$ for some integer $k$. Let

$$
g(n)=\min\Big(c_5,\ \min_{k\in\mathbb Z}\chi\Big(\frac{nq^{k}}{2K}\Big)\Big),\qquad\chi(t)=t-1-\ln t ,
$$

where $c_5>0$ is a constant depending on $q$ (specified below). Then, if at least one index is capped or tied with multiplicity $1$, the bound of the lemma holds with the additional factor $e^{-Kg(n)}$, provided that the numbers $\theta_i$ of the tied indices are powers $q^{m}$ with integers $m\ge1$.

(A tied index of multiplicity $m\ge2$ has its maximum at $nq^{k}=(1+m)K$, not at $2K$; the addendum does not apply to it.)

*Proof.* In the proof above, $x=\mu q^{a}=nq^{K+a}/K$, so $x/2$ runs through the numbers $nq^{k}/(2K)$, and $2\ln2-\Phi_1(x)=2\chi(x/2)$. For a capped index: in case B each term has the factor $e^{K\Phi_1(x)}=4^{K}e^{-2K\chi(x/2)}$; in case A each term is at most a constant times $e^{K}=4^{K}e^{-K(2\ln2-1)}$; and the terms that were bounded by $e^{-|a|}$ are at most $4^{K}e^{-K}e^{-|a|}$. For a tied index: in case 1 each term has the factor $\theta^{K_1}e^{K\Phi_1(x)}$, as before. In case 2 with $\theta=\tfrac12$: $f(x)=1+\ln x-\tfrac x2=\ln2-\chi(x/2)$, and $4^{K}\theta^{K}=e^{K\ln2}$, so each term has the factor $4^{K}\theta^{K}e^{-K\chi(x/2)}$; the term $(\ln\mu+2\omega A)|a|$ is absorbed as before for $x\le5$, and for $x\ge5$ by $\chi(x/2)\ge c_5+0.19+0.3(x-5)$ (convexity of $\chi$). In case 2 with $\theta<\tfrac12$: $s=1/\theta$ is one of the numbers $q^{-m}$ and is not $2$, so $2\ln2-\Phi_1(s)=2\chi(s/2)\ge c_6>0$ for a constant $c_6$ depending on $q$; for large $n$ the first sub-case applies and gives $Kf(x)\le K(2\ln2+\ln\theta)+15A-Kc_6$. So the statement holds with $c_5=\min(2\ln2-1,\,c_6,\,1)$. **Q.E.D.**

**Remarks.**

- *Where $h$ comes from.* In Theorem 90 a cluster $P_\ell$ hangs on the cycle cluster $P_t$ by one absent arrow, and a third forced cluster $P_w$ hangs on $P_\ell$. Summing over the sizes of $P_w$ cancels the forcing of $P_\ell$, but $P_w$ needs about $L$ points, which are found among the $nq^{|P_\ell|}$ points that $P_\ell$ misses; so $P_\ell$ cannot have many more than $K$ points ($k^{*}$ is that limit). Summing over the sizes of $P_\ell$ up to $k^{*}$ gives $h(u)\approx\sum_{k\le k^{*}}u^{k}/k!$ with $u=nq^{|P_t|}$: all of $e^{u}$ if $u\le k^{*}$, and only its part up to $k^{*}$ otherwise.
- *The exponent $\Phi_1$.* The cost $e^{K\Phi_1(x)}$ with $\Phi_1(x)=2+2\ln x-x$ is the expected number of chains: it is the first exponent of [Theorem 52](052-type-e.md). It is largest, $4^{K}$, when $nq^{|P_t|}=2K$. Frame 221 is this chain alone, and it is present.
- *Where $h_\theta$ comes from.* In Theorem 90 a forced cluster $P_\ell$ hangs on the cycle cluster $P_t$ by one absent arrow, and each point of $P_\ell$ must in addition have no arrows to or from certain other clusters, which has probability at most $\theta$ for each point. Then $h_\theta(u)$, $u=nq^{|P_t|}$, bounds the sum over the sizes of $P_\ell$, which are at least $K-A$ because $P_\ell$ is forced. If $P_t$ is small, $P_\ell$ can be large and $h_\theta\approx e^{\theta u}$ uses up only the fraction $\theta$ of the forcing of $P_t$. If $P_t$ is large, the at least $K-A$ points of $P_\ell$ must be found among the about $u$ points that $P_t$ misses, each at the price $\theta$: that is the factor $\theta^{K-A}$. In both regimes the count of the configurations is at most $4^{K}\theta^{K-A}$, as for a chain.
- *Where multiplicity $m$ comes from.* In Theorem 90, $m$ forced clusters hang on the same cycle cluster $P_t$. Their union is a set of at least $m(K-A)$ points that $P_t$ misses, and it is counted once, not once for every way of dividing it. The count is largest, $\kappa_m^{K}$, when $P_t$ misses about $(1+m)K$ points.
- *Lemma 87 is the case without capped and tied indices.*
- *Checked by a second AI session, not reviewed by a person* (the tied indices of multiplicity $1$ in a later session than the rest, and those of multiplicity $m\ge2$ later again; that session also found the sum with tied indices to stay below $4^{K}\theta^{K-A}$ numerically for $\theta$ from $\tfrac12$ down to $2^{-L^{2}}$, and pointed out that the restriction $\theta\le\tfrac12$ cannot be dropped). It recomputed the proof and evaluated the sum for the chain numerically ($q=\tfrac12$, $n=2^{12}$ to $2^{40}$): it stays below $2^{-5.9}\,n^{2}/L^{2}$, and grows on average like $n^{1.5}$ to $n^{2}$ depending on the position of $n$.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, with its addendum; the part for multiplicity $m\ge2$, written as a sketch, was filled in and holds. **A caveat for its use:** the sum factorises only if each $\theta_i$ does not depend on the summation variables $k_1,\dots,k_r$; "may depend on $n$" means: on $n$, but not on the sizes $k_j$. A $\theta$ that comes from the sizes of other clusters must first be bounded uniformly.
- *Lean: verified for (a), with an added hypothesis (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S089` (`Maths/Random/S090Sums.lean`). **Referee finding:** (a) is false without h ≥ 0 (two capped indices with h ≡ −M give a factor M²); "non-negative" was added above and in the monograph. In Theorem 90 h is a sum of non-negative terms, so nothing else changes. **Not verified:** (b) (not used by Theorem 90). Only the standard axioms; the Lean statement was read by the author.
- *Lean: (b) verified (26 December 2026)* (`Maths/Random/S089B.lean`; theorem `S089b`): the bound of (a) with the extra factor exp(−K g(n)) for one capped or tied index with m = 1. Finding: the hypothesis that the θ_i are powers of q is not needed. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
