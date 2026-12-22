# Theorem 57: In-seeds without the condition q > 1/e

*Formerly Theorem A' of second-moment-theorem.md. Range of $p$: every p (the conclusion depends on p). First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Theorem 57.** Let $\mathcal F$ satisfy (A1) to (A4) of [Theorem 39](039-in-seeds.md), and suppose the seed without a loop is $s_1$ with $1\in I$. Let $\psi$ be the exponent of [Theorem 55](055-frame-221-every-p.md), $\delta>0$, and $(n_i)$ an increasing sequence of sizes.

- **(a)** If $\psi(n_i)\ge\delta$ for all $i$, the probability that a random frame of size $n_i$ has an $\mathcal F$-partition tends to $1$.
- **(b)** If $\psi(n_i)\le-\delta$ for all $i$, it tends to $0$.

So $\mathcal F$ is present for $q>1/(e\gamma_+)\approx0.068677$, and for $q<1/(e\gamma_+)$ (*corrected 12 December 2026, in step with Corollary 56: it said $q>0.0687$ and $q<1/(e\gamma_+)$*) the probability of an $\mathcal F$-partition has no limit. (In the other cases of [Theorem 39](039-in-seeds.md), where all seeds have loops or the seed without a loop has its index outside $I$, there was no condition on $q$ to begin with.)

At five points this concerns the frames 30651 and 30655, besides frame 221 at four.

**Proof of (b).** Let $(P_y)$ be an $\mathcal F$-partition and $S=P_{s_1}$, $C=P_{c_1}$. By [Lemma 38](038-set-equations.md) and (A1), (A2): $S$ is independent and $Z(S)=C\cup S$, since $N_{s_1}=\{c_1,s_1\}$. The points of $S\cup C$ send arrows into $C$, since $s_1\to c_1$ and $c_1\to c_1$ are present; so $Z(C)$ is disjoint from $S\cup C$. Because $1\in I$, some bulk point $b$ has no arrow to $c_1$, so $Z(C)\supseteq P_b\ne\emptyset$; and $N_b=\emptyset$, so every point sends an arrow into $P_b$ and hence into $Z(C)$. These are the conditions that define $Y_n$ for frame 221, without the one on the central cluster. So $P(\text{partition})\le E[Y_n]$ with the sum bounded in the proof of [Theorem 55](055-frame-221-every-p.md) (b). **Q.E.D.**

**Proof of (a).** We change the proof of [Theorem 39](039-in-seeds.md) as follows.

*Sizes.* Take $\gamma\in\Lambda_n$ with $g(\gamma)\ge\delta$ and let $k_1$ be the integer with $U_1=nq^{k_1}=\gamma L$. Put

$$
c_1=\min\big(\lfloor U_1\rfloor,\ \lfloor L-3a\sqrt L\rfloor\big).
$$

For the other $i\in I$ (seeds with loops) let $k_i$ be the smallest integer with $U_i=nq^{k_i}\le\sqrt L$, so $q\sqrt L<U_i\le\sqrt L$. For $i\notin I$ keep $u_i=2L/q$. As before $\frac12L\le k_i\le L$ for large $n$.

*The seeds.* Fix disjoint sets $S_2,\dots,S_a$ of sizes $k_2,\dots,k_a$ in advance and let $V_0$ be their union. Let $S_1$ range over the $k_1$-subsets of the other $n_1=n-|V_0|$ points. For such a set let $C_1(S_1)$ be the set of points outside $V_0\cup S_1$ that send no arrow into $S_1$. Let $W''$ be the number of independent $S_1$ with $|C_1(S_1)|=c_1$, and $W$ the number of those for which the construction below gives an $\mathcal F$-partition.

*Steps 1 and 3 of the proof of [Theorem 55](055-frame-221-every-p.md) (a)* apply to $W''$ with $n_1$ in place of $n$ and $c_1$ in place of $c$: they concern only the arrows from points outside $V_0$ into $S_1$ and $S_1'$ and those inside these sets. The only change is in step 1, where now $c_1\ge L-3a\sqrt L-1$ in the second case, which gives $E[W'']\ge e^{\delta L-O(\sqrt L)}$. So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

*The construction for a given $S_1$.* Condition on $S_1$ being independent and on $C_1(S_1)=C_1$ for a fixed set $C_1$ of $c_1$ points. Now follow [Lemma 40](040-in-seeds-construction.md), with $\mathbf S=V_0\cup S_1$.

- Step 0 is unchanged; it uses arrows between points of $\mathbf S$, which the conditioning has not touched.
- Step 1 defines $C_i$ for $i\ge2$ as before. For $i\in I$, $\frac14U_i\le|C_i|\le2\sqrt L$ outside an event of probability $e^{-c\sqrt L}$; for $i\notin I$ as before. The $C_i$ are disjoint from each other and from $C_1$ outside an event of probability $O(L^{2}/n)$. In place of (2):
  $$
  \sum_{i\in I}|C_i|\le L-3a\sqrt L+2a\sqrt L=L-a\sqrt L,\qquad q^{|C_i|}\le q^{\frac q4\sqrt L}\ \text{ for all }i .
  $$
- Step 2 fails with probability $O\big(L\,q^{\frac q4\sqrt L}\big)$.
- Step 3: a point of $R$ is in $R_J$ with probability at least $\frac12q^{L-a\sqrt L}=\frac1{2n}q^{-a\sqrt L}$. So outside an event of probability $2^{a}\exp(-q^{-a\sqrt L}/32)$ every $R_J$ has at least $\frac18q^{-a\sqrt L}$ points.
- Steps 4 and 5 are unchanged, with $\ell=q^{-a\sqrt L}/(8(m+1))-1$; since $\ell\ge L^{2}$ for large $n$, $n(m+1)q^{\ell}\to0$.

The check that the result is a partition is as in [Lemma 40](040-in-seeds-construction.md). So $E[W]\ge(1-\varepsilon_n)E[W'']$, and as in [Theorem 55](055-frame-221-every-p.md), $P(W=0)\to0$. **Q.E.D.**

**How fully this is written out.** Part (b) is complete. Part (a) is a list of changes to the construction of [Lemma 40](040-in-seeds-construction.md) and to steps 1 and 3 of [Theorem 55](055-frame-221-every-p.md) (a), both of which are written out in full in their own files.

The classes of the seeds with loops are now of size about $\sqrt L$ instead of a small multiple of $L$. This leaves the class of $s_1$ almost all of the $L$ points that the classes with index in $I$ may have together, and that is what makes the full window $(\frac1e,\gamma_+)$ usable.

- Checked by a second AI session in December 2026 (the last statements without a recorded check, and Lemma 33 in full), not reviewed by a person. Correct: (b) is complete, and the list of changes of (a) was carried through Lemma 40 and steps 1 and 3 of Theorem 55 with no change missing. Precisions: in the sub-case $\gamma<1$ of step 1, $L|\Phi_1-g|$ is $O(1)$ (about $\frac92a^2$), not $o(1)$, which the stated $e^{\delta L-O(\sqrt L)}$ absorbs; the constant of step 0 is $\max(2/q,\gamma_+)L/n$; the range (present for $q>0.0687$, no limit for $q<1/(e\gamma_+)$) needs the lattice argument of [Corollary 56](056-frame-221-ranges.md). The theorem applies only in the case that (A5) of Theorem 39 restricts, and replaces $q>1/e$ there by $\psi\ge\delta$. Not checked: that the five-point frames 30651 and 30655 satisfy the hypotheses. (*Added 11 December 2026:* checked from the codes of `CentralFrames.frame`. Frame 30655 has the absent arrows 23, 34, 44 and frame 30651 has 13, 23, 34, 44. In both the seed is $y_4$ (no loop), its class is $y_3$, and the bulk points are $y_1,y_2$, of which $y_2$ (and in 30651 also $y_1$) misses $y_3$. So (A1) to (A4) hold with $1\in I$, and the classifier gives both the status SEED.)
- *Lean: verified for the presence part (14 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S057_present`, `S057_present_of_gt` (p < 0.908), `S057_30651_30655`: present when q > 1/e or Φ(1/(eq)) > 0; the room √L reduces to O(log L). **Not verified:** the sequence form of (a), part (b), and the identification Φ(1/(eq)) > 0 ⇔ q > 1/(eγ₊) (informal, as for Theorem 55). No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: the threshold and both sides (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S008.S057B`, `S057B_b_window`, `S057B_a_window`, `S057B_oscillating`, `S057B_30651_30655` (`Maths/Statements/S057B.lean`, `Maths/Random/S057B*.lean`), for every $p$: present for $q>1/(e\gamma_+)$ (the identification with $\gamma_+$ is now proved), $\liminf0$ and $\limsup1$ for $q<1/(e\gamma_+)$, $\limsup1$ for every $p$; unconditionally for 30651 and 30655. Parts (a) and (b) are verified in window form only (sizes with a lattice point in $[\frac34,\Gamma]$, $\Gamma<\gamma_+$; sizes with a gap of the lattice around $[\frac1e,\gamma_+]$), not along arbitrary sequences with $\psi(n_i)\ge\delta$ or $\le-\delta$. The reduction of (b) needs only one point of $Z(C)$ outside $S\cup C$, and of the hypotheses only (A2), the seed without a loop and $1\in I$. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
