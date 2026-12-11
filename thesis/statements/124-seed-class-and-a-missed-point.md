# Theorem 124: A seed without a loop, its class, and a point missed by the seed and by one other point (class 8371963)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 8371963 has the absent arrows 13, 24, 35, 54, 55; all other loops are present. Write $s=y_5$, $c=y_3$, $f=y_1$, $r=y_4$, $g=y_2$. Then $s$ has no loop, $c$ is the only other point with no arrow to $s$, $f$ has no arrow to $c$, and both $s$ and $g$ have no arrow to $r$:

$$
N_s=\{s,c\},\qquad N_c=\{f\},\qquad N_r=\{s,g\},\qquad N_f=N_g=\emptyset .
$$

By [Lemma 38](038-set-equations.md), with $S,C,P_f,P_r,P_g$ the clusters, a partition is a cover with

$$
S\text{ independent},\qquad Z(S)=S\cup C,\qquad Z(C)=P_f,\qquad Z(P_r)=S\cup P_g,\qquad Z(P_f)=Z(P_g)=Z(A)=\emptyset .
$$

Without $g$ this is the frame of [Theorem 112](112-seed-class-and-typed-points.md) with the points $f$ (type Z) and $r$; there $P_r$ is the set of all points that receive no arrow from $S$, and it needs $1.5L$ points so that every other point sends an arrow into it. Here the points that send no arrow into $P_r$ form the cluster of $g$. So $P_r$ can be smaller, and then $P_g$ is large.

**Theorem 124.** For $p=\tfrac12$, class 8371963 is present.

### Sizes

$L=\log_2n$. Let $\gamma\in\Lambda_n\cap(0.8,1.6]$, let $k$ be the integer with $U=n2^{-k}=\gamma L$, $c_0=\lfloor0.4L\rfloor$ and $\varrho=\lceil0.7L\rceil$. Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c_0$, and $W$ the number of those for which the construction below gives a partition.

*The second moment of $W''$.* As in Theorem 112: since $c_0\le U$ and $kU^{2}\le29L^{3}$, step 3 of the proof of [Theorem 55](055-frame-221-every-p.md) (a) applies as it stands, and step 1 with the bound of [Lemma 46](046-frame-215-first-moment.md):

$$
E[W'']\ge L^{-C}\exp\Big(L\big[1+\ln\gamma+\chi\,(1+\ln\tfrac\gamma\chi)-\gamma\big]\Big),\qquad\chi=0.4 .
$$

The bracket is concave in $\gamma$; it is $0.654$ at $\gamma=0.8$ and $0.825$ at $\gamma=1.6$. So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

### Given $S$ and $C$, the rest works with probability near 1

Condition on $S$ being independent and $Z(S)\setminus S=C$, a fixed set of $c_0$ points. Only arrows that end in $S$ are involved. Write $V'$ for the set of points outside $S\cup C$.

**Stage 0.** Every point of $S\cup C$ sends an arrow into $C$, except with probability $2L\,2^{-c_0}\le4Ln^{-0.4}$.

**Stage 1 (the cluster of $r$).** Look at the arrows from $S$ to $V'$, and let $R_S$ be the set of points of $V'$ that receive none. $|R_S|$ is binomial with mean $(1-o(1))\gamma L\ge0.79L$, so $\varrho\le|R_S|\le4L$ outside an event of probability $e^{-(0.08L)^{2}/(2\cdot0.79L)}+e^{-L}\le n^{-0.005}$ (the bound is for the smallest mean, $0.79L$; for a larger mean the lower tail is smaller). Let $P_r$ be the set of the first $\varrho$ points of $R_S$. Look at the arrows from $P_r$ to $C$: every point of $P_r$ sends one, except with probability $\varrho\,2^{-c_0}$.

A point of $V'\setminus R_S$ is now known to receive an arrow from $S$; given this, the arrows from a fixed point of $S$ to different points of $V'\setminus R_S$ are independent, and each is absent with probability at most $\frac12$ (as in stage 1 of Theorem 112).

**Stage 2 (the cluster of $g$).** Look at the arrows that end in $P_r$ and begin in $C$ or in $V'$. They have not been looked at ($P_r$ was chosen by the arrows from $S$ and by the order of the points).

- Every point of $C\cup P_r$ sends an arrow into $P_r$, except with probability $2L\,2^{-\varrho}$.
- Let $P_g$ be the set of points of $V'\setminus P_r$ that send no arrow into $P_r$. Its size is binomial with mean at least $\frac12n2^{-\varrho}\ge\frac14n^{0.3}$, so $|P_g|\ge n^{0.29}$ outside an event of probability $e^{-n^{0.2}}$.

**Stage 3 (the cluster of $f$).** Look at the arrows from $V'\setminus P_r$ to $C$, and let $Z_C$ be the set of points that send none. A given point of $V'\setminus P_r$ lies in $P_g$ and in $Z_C$ with probability $2^{-\varrho-c_0}\le2n^{-1.1}$ (the two events concern different arrows), so outside an event of probability $2n^{-0.1}$

$$
P_g\cap Z_C=\emptyset .
$$

Put $P_f=Z_C$; $|P_f|\ge n^{0.59}$ outside an event of probability $e^{-n^{0.5}}$. Let $A$ be the set of the points of $V'$ in none of $P_r,P_g,P_f$. A point of $V'\setminus P_r$ lies in $A$ with probability $(1-2^{-\varrho})(1-2^{-c_0})\to1$, independently, so $|A|\ge n/2$ outside an event of probability $e^{-cn}$.

The arrows looked at are: those that end in $S$; those from $S\cup C$ to $C$; those from $S$ to $V'$; those into $P_r$; those from $V'$ to $C$. No arrow from a point of $C\cup V'$ to a point of $V'\setminus P_r$ has been looked at.

**The arrows that must be present.** Outside an event of probability $3n2^{-n^{0.28}}$, every point sends an arrow into each of $P_g$, $P_f$ and $A$:

- The points of each of these sets were selected by their own arrows (to $P_r$ and to $C$). Each of the three sets has at least $n^{0.29}-4L\ge n^{0.28}$ points outside $R_S$.
- A point of $C$ or of $V'$ sends arrows to these points independently with probability $\frac12$ (not looked at).
- For a point of $S$ the remark in stage 1 applies to the points outside $R_S$.

The other requirements hold by construction:

- *into $S$:* every point of $V'$ sends an arrow into $S$ (the conditioning);
- *into $C$:* the points of $S\cup C$ (stage 0), of $P_r$ (stage 1), and the points of $V'\setminus P_r$ outside $Z_C$, which are those of $P_g$ and $A$;
- *into $P_r$:* the points of $C\cup P_r$ (stage 2) and the points of $V'\setminus P_r$ outside $P_g$, which are those of $P_f$ and $A$.

**It is a partition.** The sets $S,C,P_r,P_g,P_f,A$ are disjoint, non-empty and cover all points. By Lemma 38:

- $Z(S)=S\cup C$: the conditioning.
- $Z(C)=P_f$: by the list above, the points that send no arrow into $C$ are exactly those of $Z_C$.
- $Z(P_r)=S\cup P_g$: the points of $S$ send no arrow into $P_r\subseteq R_S$; the points of $P_g$ send none by definition; all others send one.
- $Z(P_g)=Z(P_f)=Z(A)=\emptyset$.

So $E[W]\ge(1-\varepsilon_n)E[W'']$ and $P(W=0)\to0$, as in Theorem 55. **Q.E.D.**

## Remarks and checks

- **The sizes.** $P_r$ has $0.7L$ points and the class $0.4L$, so that no point misses both ($0.7+0.4>1$); and $\gamma>0.8$ so that at least $0.7L$ points receive no arrow from $S$. Then $P_g$ has about $n^{0.3}$ points and $P_f$ about $n^{0.6}$.
- **Slow convergence.** The event $|R_S|\ge\varrho$ fails with probability $n^{-0.005}$ at the sizes where $\gamma$ is just above $0.8$, by the bound used; so the proof's bound takes effect only for very large $n$.
- **A family.** The same construction should work for the frames of Theorem 112 that have a point $r$, with one further point whose only absent arrow goes to $r$, and with further points of the four types; only this class occurs with six points, and only it is claimed.
- **The classifier.** `CentralFrames.seedClassMissed` recognises the class (status CHAIN).
- *Added 11 December 2026:* the class also satisfies Theorems [184](184-plain-determined-schemes.md) to [187](187-tiny-hosted-points.md) (the classifier predicate `DeterminedSchemes.present` accepts it), computer-checked criteria with an independent proof. The rule of this theorem comes first, so the class keeps its status by it.
- Checked by a second AI session, not reviewed by a person. It found no error or gap; it checked all 36 pairs of clusters against the frame, and each claim about which arrows have been looked at. Its simulation (all independent sets $S$ in a range of sizes, $P_r$ the first points of $R_S$ for a range of sizes, a direct test of the definition) found a partition in 16 of 100 frames at $n=80$, 35 of 48 at $n=160$ and 16 of 16 at $n=320$; with $P_r$ any subset of $R_S$, in 15 of 100 at $n=40$, 40 of 60 at $n=80$ and in all frames at $n=160$ and $320$. The search ranges over the sizes instead of fixing them as the proof does. No absence rule of the classifier holds for the class.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: Theorem 55's step 3 applies as it stands; end values $0.654$ and $0.824$. In all of these, $W$ counts seeds or configurations for which one fixed construction succeeds, and only $W\ge1$ is used, so nothing is overcounted.
