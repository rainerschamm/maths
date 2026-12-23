# Theorem 44: One link of precise size

*Formerly Theorem D of seed-lemma.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

In a forest, condition (C3) can fail in the following way: a point $t$ has a single child $c$, and $c$ has children. Then $P_c=Z(P_t)$ is forced as a whole and must have fewer than $L$ points (so that $Z(P_c)$ is not empty), which fixes $|P_t|$ up to a bounded error. If $t$ is itself the only child of a root $r$, then $P_t=Z(P_r)$ is forced as a whole too, and its size fluctuates by about $\sqrt L$. A given set $P_r$ then succeeds only with a small probability. But the event depends only on the arrows ending in $P_r$, so disjoint candidates for $P_r$ succeed or fail **independently**, and one can simply try many.

**Theorem 44.** Suppose (C1) and (C2) hold, and (C3) holds for all points except two, $r$ and $t$, where

- $r$ is a root with a loop and $t$ is its only child;
- $t$ has exactly one child, $c$.

Then the probability that a random frame has an $\mathcal F$-partition tends to $1$, for every fixed $0<p<1$.

(The point $c$ has children, and by (C3) one of them is a leaf.)

*Proof.* We describe the changes to the proof of [Theorem 42](042-forests.md). All other seeds and inner classes are treated as there.

*Target sizes.* Let $k^{*}$ be the smallest integer with $nq^{k^{*}}\le\frac9{10}L$; this will be $|P_t|$, and $\frac9{10}qL<nq^{k^{*}}\le\frac9{10}L$. Let $k_r$ be the smallest integer with $U_r:=nq^{k_r}\le k^{*}$, so $q\,k^{*}<U_r\le k^{*}\le L$.

*Candidates.* Put $\psi=1-\dfrac{1-q}{\ln(1/q)}$ and $\psi'=\frac12(1+\psi)$. Since $\ln(1/q)>1-q$, we have $0<\psi<\psi'<1$. Inside $V_0$, away from the fixed seeds, take $M=\lfloor n^{\psi'}\rfloor$ disjoint sets $S^{1},\dots,S^{M}$ of $k_r$ points each, and let $V^{*}$ be their union; $|V^{*}|\le n^{\psi'}L$. Call the candidate $S^{j}$ *successful* if

- (s1) every point of $S^{j}$ sends an arrow into $S^{j}$;
- (s2) every point of $V^{*}\setminus S^{j}$ and every point of the other seeds sends an arrow into $S^{j}$;
- (s3) exactly $k^{*}$ of the remaining points send no arrow into $S^{j}$.

These conditions concern only arrows ending in $S^{j}$, so the candidates are successful independently of each other.

A point sends no arrow into $S^{j}$ with probability $\pi=q^{k_r}=U_r/n\le L/n$. So (s1) and (s2) fail with probability at most $(n^{\psi'}L+mL)\,L/n\to0$. In (s3) the number of points is binomial with $N=n-o(n)$ trials, and

$$
P(\text{s3})=\binom N{k^{*}}\pi^{k^{*}}(1-\pi)^{N-k^{*}}\ge(1-o(1))\,\frac{\mu^{k^{*}}e^{-\mu}}{k^{*}!},\qquad\mu=N\pi\in\big((1-o(1))\,q\,k^{*},\,k^{*}\big].
$$

The function $\mu\mapsto\mu^{k^{*}}e^{-\mu}$ increases on $(0,k^{*}]$, and $k^{*}!\le e\sqrt{k^{*}}(k^{*}/e)^{k^{*}}$, so

$$
P(\text{s3})\ge(1-o(1))\,\frac{(q\,e^{1-q})^{k^{*}}}{e\sqrt{k^{*}}}\ge\frac{(q\,e^{1-q})^{L}}{3\sqrt L}=\frac{n^{-\psi}}{3\sqrt L},
$$

because $q\,e^{1-q}<1$, $k^{*}\le L$ and $(q\,e^{1-q})^{L}=e^{-L(\ln(1/q)-(1-q))}=n^{-\psi}$. (The factors $1-o(1)$ come from $(1-k^{*}/N)^{k^{*}}$, from $(1-\pi)^{N}\ge e^{-\mu(1+2\pi)}$ and from $(N/n)^{k^{*}}$; all tend to $1$ because $k^{*}\le L$ and $n-N\le n^{\psi'}L+O(L)$.) The three conditions concern different arrows, so a candidate is successful with probability at least $n^{-\psi}/(4\sqrt L)$, and

$$
P(\text{no candidate is successful})\le\Big(1-\frac{n^{-\psi}}{4\sqrt L}\Big)^{M}\le\exp\!\Big(-\frac{n^{\psi'-\psi}}{5\sqrt L}\Big)\to0 .
$$

*The chain.* Let $S_r$ be the first successful candidate and $P_t$ the set of $k^{*}$ points in (s3). So far only arrows ending in $V^{*}$ have been looked at, and $P_t$ is disjoint from $V^{*}$ and from the seeds. From here on the points of $V^{*}\setminus S_r$ are ordinary points, but arrows ending in them are never used again. Steps 0 and 1 are carried out for all seeds as before (the arrows from the other seeds into $S_r$ are covered by (s2)). Then, before the other inner classes:

- Look at the arrows into $P_t$. Require that every placed point sends one; there are $O(L)$ placed points and $q^{k^{*}}\le L/n$. Let $P_c$ be the set of all unplaced points that send no arrow into $P_t$. Its size is binomial with mean in $\big((1-o(1))\frac9{10}qL,\frac9{10}L\big]$, so outside an event of probability $n^{-c}$, $\frac25qL\le|P_c|\le\frac{19}{20}L$.
- Treat $c$ as an inner class with cluster $P_c$, as in step 2. The set $Z_c$ of unplaced points that send no arrow into $P_c$ has mean size at least $\frac12n^{1/20}$, so outside an event of probability $e^{-n^{1/20}/16}$ it has at least $\frac14n^{1/20}$ points. It is divided among the children of $c$ as before.

*Keeping $V^{*}$ out of the way.* Arrows ending in $V^{*}$ were looked at when the candidates were tested, so no later step may depend on them. Three small changes ensure this.

- Require that no point of $V^{*}\setminus S_r$ sends no arrow into $P_t$, so that $P_c$ contains no point of $V^{*}$. The arrows concerned end in $P_t$ and are new; this fails with probability at most $n^{\psi'}L\cdot L/n\to0$.
- In every division of a set $Z_t$, $Z_c$ or $Z_{c'}$, and in the distribution of $R$ in step 3, set the points of $V^{*}$ aside, carry out the division with the other points, and then add the points of $V^{*}$ to one of the leaf children (in step 3, to $A$). Then no seed, no inner class, and neither $P_t$ nor $P_c$ contains a point of $V^{*}$ other than those of $S_r$. The size bounds are unaffected, since they were derived from at least $n/2$ unplaced points and $|V^{*}|=o(n)$.
- In step 3, require that every point sends an arrow into the part of each cluster that lies outside $V^{*}$. These parts have the sizes used there.

A point of $V^{*}$ is treated like any other point as a *source* of arrows: the arrows from it into seeds, inner classes, $P_t$ and $P_c$ end outside $V^{*}$ and are new when they are looked at.

*Error terms.* In step 2 the number of placed points may now be as large as $|Z_c|\le2n^{1-2q/5}$, so the first requirement there fails with probability at most $3m\,n^{1-2q/5}\,n^{-(1-q/4)}=3m\,n^{-3q/20}$, which still tends to $0$.

*It is a partition.* As for [Theorem 42](042-forests.md), with two additions. Into $S_r$: arrows are required from every point except those of $P_t$; this is (s1), (s2) and (s3). Into $P_t$: arrows are required from every point except those of $P_c$; the placed points send one, and the unplaced points that send none form $P_c$. **Q.E.D.**

**Remarks.**

- *Where the luck is.* A given candidate succeeds with probability about $n^{-\psi}$, a negative power of $n$ and not just $1/\sqrt L$. The reason is the spacing of the possible values of $nq^{k_r}$: the mean size of $Z(S^{j})$ can be smaller than the required $k^{*}$ by a factor up to $1/q$. For $p=\tfrac12$, $\psi\approx0.28$.
- *Why the root must have a loop.* A root without a loop is an independent set of nearly maximal size. There are only polynomially many of those and they are not disjoint, so "try many disjoint candidates" is not available. This is the case of the five-point frame 30653; it is settled by a second-moment argument in [Theorem 59](059-chains.md).

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct for every $p$; the list of changes to Theorems 42 and 43 is complete after three additions: (1) in (s2) and (s3) the test of a candidate is part of the construction of Lemma 43 for a given tuple of seeds, valid conditionally on the tuple being independent, since those arrows do not end in $V^*$; (2) $P_t=Z_r$ must be disjoint from the sets $Z_{t'}$ of the other seeds, which fails with probability $O(L^2/n)$; (3) every placed point must send an arrow into $P_c$: there are $O(L)$ placed points and $q^{|P_c|}\le n^{-2q/5}$. "(C3) holds for all points except two" means that it fails at both $r$ and $t$, so that $c$ has children; the classifier reads it so.
- *Lean: verified for frame 48623 (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S044B.S044_48623`, `s044b_book_candidate`, `s044b_pr_none_le`, `s044b_point` (`Maths/Statements/S044B.lean`, `Maths/Random/S044B*.lean`), for every 0 < p < 1, the limit only, by the proof here (the candidates, their independence, the bound n^(−ω)/(4√L) for one candidate). Frame 48623 is the path frame P_4, so it is also present by [Theorem 85](085-out-forests.md)(a) (`S044_48623_of_paths`). **Not verified:** the general theorem. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified in general (22 December 2026, update)*, `Modal.S044C.S044C`, `S044C_chi` (`Maths/Statements/S044C.lean`, `Maths/Random/S044C*.lean`): the theorem as stated, for every fixed $0<p<1$, limit only, with "c has a child" as an explicit hypothesis; Lemma 43 redone for a seed $C=Z(P_t)$ whose size is known only in a window, and two bad events at the other seeds that the sketch does not mention. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
