# Lemma 40: The construction for given in-seeds

*Formerly Lemma 2 of seed-lemma.md. Range of $p$: as Theorem 39. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The frame $\mathcal F$, the seeds $s_i$, classes $c_i$, bulk points, the set $I$, the conditions (A1) to (A5) and the sizes $k_i$, $U_i$, $\theta_1$, $\theta_2$, $\rho$, $\tau$ are those of [Theorem 39](039-in-seeds.md). $S_1,\dots,S_a$ are disjoint sets of points with $|S_i|=k_i$, and $m$ is the number of non-central points.

**Lemma 40.** Conditionally on $S_i$ being independent for the seed $s_i$ without a loop (if there is one), the following construction yields an $\mathcal F$-partition with probability at least $1-\varepsilon_n$, where $\varepsilon_n\to0$ depends only on $n$, $q$ and $\mathcal F$.

*Proof.* The conditioning fixes only the arrows inside that one $S_i$. Each step looks at arrows not used before. Write $\mathbf S=\bigcup_iS_i$; it has at most $aL$ points.

*Step 0 (inside the seeds).* Look at the arrows between points of $\mathbf S$, except those inside the seed without a loop. Require: every point of $S_i$ sends an arrow into $S_j$ for all $j\ne i$, and into $S_i$ itself if $s_i$ has a loop. A point sends no arrow into $S_j$ with probability $q^{k_j}=U_j/n$, so this fails with probability at most $a^{2}L\cdot\frac{2L}{qn}$.

*Step 1 (the classes).* Look at the arrows from the points outside $\mathbf S$ into $\mathbf S$. Let $C_i$ be the set of points outside $\mathbf S$ that send no arrow into $S_i$. A point is in $C_i$ with probability $q^{k_i}$, independently for different $i$ and different points. So $|C_i|$ is binomial with mean $U_i'\in[\frac12U_i,U_i]$. By Chernoff's bounds, outside an event of probability $n^{-c}$:

- $\frac14U_i\le|C_i|\le2U_i\le2\tau L$ if $s_i$ has a loop and $i\in I$;
- $\frac14U_i\le|C_i|\le\theta_2L$ if $s_i$ has no loop and $i\in I$;
- $\frac32L\le|C_i|\le4L/q$ if $i\notin I$.

A point lies in two of the $C_i$ with probability at most $(2L/qn)^{2}$, so outside an event of probability $a^{2}(2L/q)^{2}/n$ the $C_i$ are disjoint. Put $\mathbf C=\bigcup_iC_i$. From the bounds above,

$$
\sum_{i\in I}|C_i|\le(1-\rho)L+a\cdot2\tau L=\big(1-\tfrac\rho2\big)L,\qquad q^{|C_i|}\le n^{-\beta}\ \text{ for all }i, \tag{2}
$$

with $\beta=\min(q\tau/4,\,q\theta_1/4)>0$.

*Step 2 (seeds and classes point into the classes).* Look at the arrows from $\mathbf S\cup\mathbf C$ into $\mathbf C$. Require that every point of $\mathbf S\cup\mathbf C$ sends an arrow into every $C_i$. By (2) this fails with probability at most $|\mathbf S\cup\mathbf C|\cdot a\,n^{-\beta}=O(L\,n^{-\beta})$.

*Step 3 (types of the remaining points).* Let $R$ be the set of points outside $\mathbf S\cup\mathbf C$; $|R|\ge n/2$. Look at the arrows from $R$ into $\mathbf C$. For $v\in R$ let $z(v)$ be the set of $i$ such that $v$ sends no arrow into $C_i$.

- If $i\notin I$, then $q^{|C_i|}\le n^{-3/2}$. Outside an event of probability $a\,n^{-1/2}$, no $z(v)$ contains an $i\notin I$.
- For $J\subseteq I$ let $R_J=\{v\in R:z(v)=J\}$. A point of $R$ is in $R_J$ with probability $\prod_{i\in J}q^{|C_i|}\prod_{i\in I\setminus J}(1-q^{|C_i|})\ge\frac12n^{-(1-\rho/2)}$, by (2). So $|R_J|$ has mean at least $\frac14n^{\rho/2}$, and outside an event of probability $2^{a}e^{-n^{\rho/2}/32}$ every $R_J$ has at least $\frac18n^{\rho/2}$ points.

*Step 4 (the clusters).* Put $P_{s_i}=S_i$ and $P_{c_i}=C_i$. For $J\subseteq I$, the points of $\mathcal F$ whose set of missed classes is exactly $\{c_i:i\in J\}$ are: the bulk points with that property and, for $J=\emptyset$, also $x$. By (A4) there is at least one for every $J$. Distribute the points of $R_J$ among their clusters in turn, in order of their indices. Every cluster formed here has at least $\ell=\frac{n^{\rho/2}}{8(m+1)}-1$ points.

*Step 5 (everybody points into the bulk).* Look at the arrows from all points into $R$. They are new: so far only arrows ending in $\mathbf S$ or $\mathbf C$ were used, and the clusters of step 4 were formed without looking at arrows ending in $R$. Require that every point sends an arrow into every cluster formed in step 4. This fails with probability at most $n(m+1)q^{\ell}$.

*It is a partition.* Outside the exceptional events, check each ordered pair of points of $\mathcal F$, using (A1) and (A2) to know which arrows are present.

- *Into a seed $s_j$.* Required from every point except $c_j$, and from $s_j$ itself iff it has a loop. Points of $S_i$: step 0. Points of $C_i$, $i\ne j$: they are outside $\mathbf S$ and not in $C_j$, so they send an arrow into $S_j$. Points of $R$: the same. Points of $C_j$ send none, by definition. Points of $S_j$: step 0, or independence.
- *Into a class $c_j$.* Required from all seeds and classes: step 2. Required from a bulk point or $x$ iff it does not miss $c_j$: a point of $R_J$ sends an arrow into $C_j$ iff $j\notin J$.
- *Into a bulk point or $x$.* Required from every point: step 5.

**Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct (see Theorem 39).
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.pr_seeds_fail_le` (`Maths/Random/S008Seeds*.lean`), for every 0 < p < 1, as part of Theorem 39. No error found. Only the standard axioms; the Lean statement was read by the author.
