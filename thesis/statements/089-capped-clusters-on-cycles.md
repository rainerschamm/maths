# Lemma 89: A cycle of absent arrows with a chain hanging on it

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is [Lemma 87](087-cycles-of-absent-arrows.md) for a cycle some of whose clusters carry, instead of their forcing $e^{-nq^{k}}$, a factor that comes from a chain of two further clusters ([Theorem 88](088-first-moment-criterion.md), section 6). Such a cluster is called *capped*.

Write $\omega=\ln(1/q)$. Let $r\ge1$, $c_0>0$ and $c_2\ge1$ be fixed, $K=\lfloor L-\log_{1/q}L\rfloor$, and let $A$ be an integer with $0\le A\le c_0\log_{1/q}L$. Let $k^{*}$ be an integer with $K<k^{*}\le K+c_2$, and let $h$ be a function with

$$
h(u)\le2e^{u}\ \text{ for }0<u\le nq^{K-A},\qquad h(u)\le2(k^{*}+1)\Big(\frac{eu}{k^{*}}\Big)^{k^{*}}\ \text{ for }k^{*}\le u\le nq^{K-A}. \tag{1}
$$

(Only these $u$ occur below, because the sizes are at least $K-A$.)

Each index $i\in\{1,\dots,r\}$ is either *weighted*, with a fixed weight $\rho_i\in(0,1]$, or *capped*. For integers $k_1,\dots,k_r\ge1$ put $k_{r+1}=k_1$, $u_i=nq^{k_i}$ and

$$
T(k_1,\dots,k_r)=\prod_{i=1}^{r}\frac{n^{k_i}}{k_i!}\,\phi_i(u_i)\cdot q^{\,k_1k_2+\dots+k_rk_{r+1}},\qquad
\phi_i(u)=\begin{cases}e^{-\rho_iu}&i\text{ weighted}\\ e^{-u}h(u)&i\text{ capped.}\end{cases}
$$

**Lemma 89.** There are constants $C$ and $n_0$, depending on $q,r,c_0,c_2$ and the weights, such that for $n\ge n_0$

$$
\sum_{k_1,\dots,k_r\ge K-A}T(k_1,\dots,k_r)\ \le\ L^{C}\ \prod_{i\text{ weighted}}\rho_i^{-K}\ \prod_{i\text{ capped}}4^{K}.
$$

So a capped cluster costs at most a factor $4^{K}\le n^{\log_{1/q}4}$; for $p=\tfrac12$ this is $n^{2}$.

*Proof.* We follow the proof of Lemma 87 and use its notation: $\Lambda=nq^{K}\in[L,L/q)$, $\mu=\Lambda/K\in[1,2/q]$, $k_i=K+a_i$ with $a_i\ge-A$. As there,

$$
T\le\prod_{i=1}^{r}\ \exp\!\Big(K(1+\ln\mu)+a_i\ln\mu-a_iK\omega+2\omega A|a_i|\Big)\ \phi_i(\Lambda q^{a_i}).
$$

(The first three terms come from $n^{k_i}/k_i!$ and from the part $rK^{2}+2K\sum a_i$ of the exponent of $q$; the term $2\omega A|a_i|$ bounds the part $\sum a_ia_{i+1}$.) For a weighted index the factor is $\rho_i^{-K}g_i(a_i)$ with the function $g_i$ of Lemma 87, and $\sum_{a\ge-A}g_i(a)\le L^{C}$. So it is enough to show, for a capped index, that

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

in case A because $e^{K}\le4^{K}$. The last factor is at most a constant times $q^{-2Aa_8}\le L^{2c_0a_8}$, and $2k^{*}+2\le3L$. **Q.E.D.**

**Remarks.**

- *Where $h$ comes from.* In Theorem 88 a cluster $P_\ell$ hangs on the cycle cluster $P_t$ by one absent arrow, and a third forced cluster $P_w$ hangs on $P_\ell$. Summing over the sizes of $P_w$ cancels the forcing of $P_\ell$, but $P_w$ needs about $L$ points, which are found among the $nq^{|P_\ell|}$ points that $P_\ell$ misses; so $P_\ell$ cannot have many more than $K$ points ($k^{*}$ is that limit). Summing over the sizes of $P_\ell$ up to $k^{*}$ gives $h(u)\approx\sum_{k\le k^{*}}u^{k}/k!$ with $u=nq^{|P_t|}$: all of $e^{u}$ if $u\le k^{*}$, and only its part up to $k^{*}$ otherwise.
- *The exponent $\Phi_1$.* The cost $e^{K\Phi_1(x)}$ with $\Phi_1(x)=2+2\ln x-x$ is the expected number of chains: it is the first exponent of [Theorem 52](052-type-e.md). It is largest, $4^{K}$, when $nq^{|P_t|}=2K$. Frame 221 is this chain alone, and it is present.
- *Lemma 87 is the case without capped indices.*
- *Checked by a second AI session, not reviewed by a person.* It recomputed the proof and evaluated the sum for the chain numerically ($q=\tfrac12$, $n=2^{12}$ to $2^{40}$): it stays below $2^{-5.9}\,n^{2}/L^{2}$, and grows on average like $n^{1.5}$ to $n^{2}$ depending on the position of $n$.
