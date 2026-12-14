# Lemma 18: A cluster of a point without a host is not small

*Formerly Lemma A of sparse-frames-proof.md; Lemma A (per point) of critical-frames-proof.md. Range of $p$: every p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The setting is that of [Theorem 17](017-sparse-frames.md): $\mathcal F$ has $m$ non-central points, $\lambda=\frac{2m+1}{2m+2}$ and $k_0=\lceil\lambda L\rceil$; (S2) is the hypothesis that $\mathcal F$ has no host.

**Lemma 18.** Let $E_A$ be the event that there are a set $P$ of points with $1\le|P|<k_0$ and a set $U$ of $m-1$ points, disjoint from $P$, for which **no** point $w\notin P\cup U$ has all of the following properties:

- (a) no arrow from $w$ to a point of $P$;
- (b) an arrow from some point of $P$ to $w$;
- (c) a loop at $w$;
- (d) arrows $w\to u$ and $u\to w$ for every $u\in U$.

Then $P(E_A)\le n^{k_0+m}\exp\!\big(-\tfrac12p^{2m}n^{1-\lambda}\big)$ for large $n$. Moreover, if $\mathcal F$ has no host and $\mathcal G\notin E_A$, then in every $\mathcal F$-partition of $\mathcal G$ all clusters $P_1,\dots,P_m$ have at least $k_0$ points.

*Proof.* **The probability.** Fix $P$ with $|P|=k<k_0$ and $U$. For a point $w\notin P\cup U$, the four properties concern the $k$ arrows from $w$ to $P$, the $k$ arrows from $P$ to $w$, the loop at $w$, and the $2(m-1)$ arrows between $w$ and $U$. These are distinct arrows, so

$$
P(w\text{ has (a)–(d)})=q^{k}\,(1-q^{k})\,p\,p^{2(m-1)}\ge q^{k}p^{2m}\ge p^{2m}n^{-\lambda},
$$

using $1-q^{k}\ge p$ and $k<\lambda L$. For different $w$ the arrows involved are different, so the events are independent, and for $n$ large enough that $n-k_0-m\ge n/2$,

$$
P(\text{no }w\text{ has (a)–(d)})\le\big(1-p^{2m}n^{-\lambda}\big)^{n/2}\le\exp\!\big(-\tfrac12p^{2m}n^{1-\lambda}\big).
$$

There are at most $n^{k+m-1}$ pairs $(P,U)$ with $|P|=k$, and fewer than $k_0\le n$ values of $k$. A union bound gives the claim. Note that $1-\lambda=\frac1{2m+2}$.

**The consequence.** Let $(A,P_1,\dots,P_m)$ be an $\mathcal F$-partition of $\mathcal G\notin E_A$, and suppose $|P_j|<k_0$. Choose one point $u_i\in P_i$ for every $i\ne j$, and let $U$ be the set of these $m-1$ points. Since $\mathcal G\notin E_A$, there is a point $w\notin P_j\cup U$ with (a)–(d). In which cluster is $w$?

- Not in $P_j$, by choice.
- Not in $A$: since $x\to y_j$, every point of $A$ has a successor in $P_j$, contradicting (a).

So $w\in P_c$ for some $c\ne j$. Now read off the arrows of $y_c$ in $\mathcal F$:

- $y_c\not\to y_j$: otherwise $w$ would have a successor in $P_j$, contradicting (a).
- $y_j\to y_c$: by (b) there is an arrow from $P_j$ to $P_c$, which is not allowed if $y_j\not\to y_c$.
- $y_c\to y_c$: by (c) there is an arrow inside $P_c$.
- For $i\notin\{j,c\}$: by (d) there are arrows $w\to u_i$ and $u_i\to w$ between $P_c$ and $P_i$, so $y_c\to y_i$ and $y_i\to y_c$.

So $y_c$ is a host for $y_j$, contradicting (S2). **Q.E.D.**

In words: a small set $P$ leaves many points that send no arrow into it. In a random frame these points have every possible pattern of other arrows. They all have to live in clusters that are allowed to have no arrow into $P_j$, and the richest of them force such a cluster to have all its other arrows.

**Per point.** Let $\mathcal G\notin E_A$ and let $(A,P_1,\dots,P_m)$ be an $\mathcal F$-partition of $\mathcal G$. If the non-central point $y_j$ has no host, then $|P_j|\ge k_0$.

*Proof.* The second part of the proof above assumes $|P_j|<k_0$ and produces a host for $y_j$. It uses no other hypothesis on $\mathcal F$. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct for every fixed $p$, also in its form for a single point. The event $E_A$ depends only on $m$, $p$ and $n$, not on the frame; Theorems 27 and 50 rely on this.

- Checked a second time in December 2026 by an independent AI session (a referee pass on the absence of the frames $Z_k$, on which [Theorem 171](171-not-finitely-axiomatisable-unconditionally.md) depends), not reviewed by a person. Correct for every fixed $p$: the properties (a) to (d) use distinct arrows for different $w$, so the events are independent; the union bound and the limit hold; $E_A$ depends only on $m$, $n$ and $p$; and a point $w$ as in the proof in the cluster of $y_c$ forces exactly the arrows of a host.
- *Lean: verified, with the explicit bound (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S018`, `s018_cluster` (`Maths/Statements/S017.lean`). Condition (c) is redundant: (d) at the representative of the point's own cluster gives the loop. Only the standard axioms; the Lean statement was read by the author.
