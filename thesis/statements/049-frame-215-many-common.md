# Lemma 49: Two good sets that share many points

*Formerly Lemma 7 of frame-215.md. Range of $p$: p = 1/2. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The sizes $k,c,j$, the numbers $U,\mu,\nu$, the events $G_{S,C,P}$, the count $W$ of good sets and the quantities $\pi_0$, $N_\omega$, $\sigma$ are those defined in [Theorem 45](045-frame-215-present.md); $q=\tfrac12$ and $L=\log_2n$.

**Lemma 49.** Let $S,S'$ be $k$-sets with $|S\cap S'|=k-m$, where $1\le m\le L/4$. Then

$$
P(S\text{ good}\mid S,S'\text{ independent})\le3\,(2m)^{m}\,\sigma .
$$

*Proof.* Compared with conditioning on $S$ alone, the arrows inside $S'$ are now absent as well. For a fixed $(C,P)$ this can only help the requirement (g1), for the arrows of $C\times(S\cup P)$ that lie inside $S'$; there are $x_1(k-m+x_2)\le x_1k$ of them, where $x_1=|C\cap S'|$ and $x_2=|P\cap S'|$. Dropping the requirements of the at most $k$ points of $S'$ costs a factor $1+o(1)$. So $P(G_{S,C,P})\le(1+o(1))\,\pi_0\,q^{-x_1k}=(1+o(1))\,\pi_0\,(n/U)^{x_1}$. The points of $C$ and $P$ in $S'$ lie in $S'\setminus S$, which has $m$ points; the number of $(C,P)$ with given $x_1,x_2$ is at most $(1+o(1))N_\omega(mc/n)^{x_1}(mj/n)^{x_2}$. Summing,

$$
P(S\text{ good})\le(1+o(1))\,\sigma\sum_{x_1=0}^{m}\Big(\frac{mc}{U}\Big)^{x_1}\sum_{x_2\ge0}\Big(\frac{mj}{n}\Big)^{x_2}\le3\,(2m)^{m}\,\sigma,
$$

because $mc/U\le m$ and so the first sum is at most $(m+1)m^{m}\le(2m)^{m}$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct, for large $n$.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, inside `Maths/Statements/S045.lean` (`ex_pair_R1`), with e^{1+4d} in place of 3(2m)^m. No error found. Only the standard axioms; the Lean statement was read by the author.
