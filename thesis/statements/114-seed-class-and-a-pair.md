# Theorem 114: A seed without a loop, its class, and one absent arrow among the other points

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

[Theorem 112](112-seed-class-and-typed-points.md) cuts every further cluster out of a pool of points with given arrows to and from the class $C$. If one third point $a$ has no arrow to another, $b$, then $P_a$ has to be the set of points that send no arrow into $P_b$ (apart from $C$), and it has to lie in the pool of $a$, which contains only a fraction $n^{-0.1}$ or $n^{-0.2}$ of the points. [Lemma 113](113-confined-covering.md) provides such a set $P_b$.

**The frames.** Let $\mathcal F$ have central point $x$ and non-central points $s$, $c$ and the points of a set $T$, such that:

- (P1) $s$ has no loop, $c$ has no arrow to $s$, and every point of $T$ has an arrow to $s$. So $N_s=\{s,c\}$.
- (P2) $c$ has a loop, and $s$ has arrows to $c$ and to all points of $T$.
- (P3) Every point of $T$ has a loop, and among the arrows between different points of $T$ exactly one is absent, $a\to b$.
- (P4) Some point $f\in T$ other than $a$ and $b$ has no arrow to $c$ and receives one from $c$.

Nothing else is assumed about the arrows between $c$ and the points of $T$. The types Z, B, D, N of the points of $T$ are those of Theorem 112. So $N_c$ consists of the points of types Z and B; $N_b$ consists of $a$, and of $c$ if $b$ has type B or D; and for every other $t\in T$, $N_t=\{c\}$ if $t$ has type B or D and $N_t=\emptyset$ otherwise.

**Theorem 114.** For $p=\tfrac12$, a frame with (P1) to (P4) is present.

With six points, $T=\{a,b,f\}$ and there are 16 such classes, one for each pair of types of $a$ and $b$. Two were known to be present (16119799 and 16244703) and 14 were open: 16045815, 16046071, 16047991, 16054263, 16111351, 16111607, 16113271, 16113403, 16119543, 16121463, 16121595, 16242423, 16242679, 16244475.

### Sizes

$L=\log_2n$. Let $\gamma\in\Lambda_n\cap(\frac12,1]$, let $k$ be the integer with $U=n2^{-k}=\gamma L$, and $c_0=\lfloor0.1L\rfloor$. Let $m$ be the number of points of $\mathcal F$. Let $W''$ be the number of independent $k$-sets $S$ with $|Z(S)\setminus S|=c_0$, and $W$ the number of those for which the construction below gives a partition.

*The second moment of $W''$.* As for frame 30139 in [Theorem 59](059-chains.md): since $c_0\le U$, step 3 of the proof of [Theorem 55](055-frame-221-every-p.md) (a) applies as it stands, and step 1 with the bound of [Lemma 46](046-frame-215-first-moment.md):

$$
E[W'']\ge L^{-C}\exp\Big(L\big[1+\ln\gamma+\chi\,(1+\ln\tfrac\gamma\chi)-\gamma\big]\Big),\qquad\chi=0.1 .
$$

The bracket is concave in $\gamma$; it is $0.068$ at $\gamma=\frac12$ and $0.33$ at $\gamma=1$. So $E[W'']\to\infty$ and $E[W''^{2}]\le(1+o(1))E[W'']^{2}$.

### Given $S$ and $C$, the rest works with probability near 1

Condition on $S$ being independent and $Z(S)\setminus S=C$, a fixed set of $c_0$ points. Only arrows that end in $S$ are involved. Write $V'$ for the set of points outside $S\cup C$.

**Stage 0.** Every point of $S\cup C$ sends an arrow into $C$, except with probability $2L\,2^{-c_0}\le4L\,n^{-0.1}$.

**Stage 1 (the pools).** As stage 2 of Theorem 112, with $R_S=\emptyset$: $m-2$ blocks $W_t$ ($t\in T$) and $W_0$ of $V'$; the set $Z_C$ of the points of $V'$ that send no arrow into $C$; for $t$ of type B or D also the arrows from $C$ to $W_t$; and the pools $\Pi_t\subseteq W_t$. A point of $W_t$ lies in $\Pi_t$ with probability at least $2^{-2c_0}\ge n^{-0.2}$, independently, so

$$
|\Pi_t|\ge n^{0.79}\qquad\text{for every }t\in T,
$$

outside an event of probability $e^{-n^{0.5}}$. The arrows looked at so far are those that end in $S$, those from $V'$ to $C$, and those from $C$ to the blocks of the points of types B and D.

**Stage 2 (the cluster of $b$).** Apply [Lemma 113](113-confined-covering.md) with $\beta=0.21$ and

$$
D=\Pi_b,\qquad Q=\Pi_a,\qquad M=\begin{cases}\text{all points outside }\Pi_a&\text{if }c\to b\text{ in }\mathcal F,\\ \text{all points outside }\Pi_a\cup C&\text{otherwise.}\end{cases}
$$

$D$ and $Q$ lie in different blocks, so they are disjoint, and $D\subseteq M$. The arrows from $M\cup Q$ into $D$ have not been looked at: those from $V'$ and from $S$ because no arrow from these points to a point of $V'$ has been looked at, and those from $C$, in the first case, because $b$ then has type Z or N and the arrows from $C$ into $W_b$ were not looked at. So outside an event of probability $\varepsilon_n$ there is a set $P_b\subseteq\Pi_b$ of $\rho$ points such that every point of $M$ sends an arrow into $P_b$ and exactly $\lceil2L\rceil$ points of $\Pi_a$ send none. Fix one by a rule that depends only on the arrows from $M\cup Q$ into $\Pi_b$, and let $P_a$ be the set of those $\lceil2L\rceil$ points.

All arrows looked at in this stage end in $W_b$.

**Stage 3 (the other clusters).** As stage 3 of Theorem 112:

- for $t\in T\setminus\{a,b\}$ of type B, D or N, $P_t$ is the set of the first $\lceil2L\rceil$ points of $\Pi_t$;
- with $f_1,\dots,f_j$ the points of type Z other than $a$ and $b$ ($j\ge1$ by (P4)), $P_{f_i}=\Pi_{f_i}$ for $i\ge2$, and $P_{f_1}$ is the set of all points of $Z_C$ that are in no other cluster;
- $A$ is the set of all points of $V'$ outside $Z_C$ that are in no cluster.

**The arrows that must be present.** Outside an event of probability $O(1/n)$:

- *Into $P_a$.* $P_a$ is a set of $\lceil2L\rceil$ points of $W_a$, chosen by arrows that leave $W_a$ (to $C$ and to $W_b$) and, for types B and D, by the arrows from $C$. The arrows into $W_a$ from $V'$ and from $S$, and for types Z and N those from $C$, have not been looked at. So every point of $V'\cup S$, and for types Z and N every point of $C$, sends an arrow into $P_a$, except with probability $n2^{-2L}=1/n$.
- *Into $P_t$, $t\in T\setminus\{a,b\}$ of type B, D or N; into $P_{f_i}$; into $A$.* As in Theorem 112: the arrows concerned end in $W_t$, $W_{f_i}$ or $W_0$, and the only arrows into these blocks that have been looked at are those from $C$ for types B and D.
- *Into $P_b$.* Every point of $M$, by stage 2.
- *Into $S$ and $C$.* As in Theorem 112.

**It is a partition.** The sets are disjoint, non-empty and cover all points. By [Lemma 38](038-set-equations.md):

- $Z(S)=S\cup C$ and $Z(C)=$ the union of the clusters of types Z and B: as in Theorem 112. ($P_a$ and $P_b$ lie in their pools, so they are in $Z_C$ exactly if their type is Z or B.)
- $Z(P_b)$. A point of $M$ is not in it. A point of $\Pi_a$ is in it exactly if it belongs to $P_a$. If $c\not\to b$, the points of $C$ send no arrow into $\Pi_b$, by the pool. So $Z(P_b)=P_a$, or $P_a\cup C$, as $N_b$ requires.
- $Z(P_a)$: the points of $C$ if $a$ has type B or D (by the pool), and no others.
- $Z(P_t)$ for the other points and $Z(A)$: as in Theorem 112.

So $E[W]\ge(1-\varepsilon_n)E[W'']$ and $P(W=0)\to0$, as in [Theorem 55](055-frame-221-every-p.md). **Q.E.D.**

## Remarks and checks

- **The sizes.** $P_b$ has $\rho=L-\log_2L-O(1)$ points and $P_a$ has $\lceil2L\rceil$; the class has $0.1L$ points, so that the pools contain at least $n^{0.79}$ points and Lemma 113 applies with $\beta<\frac14$. A typical set of $\rho$ points in $\Pi_b$ is missed by about $L$ to $2L$ points, of which a fraction $n^{-0.1}$ or $n^{-0.2}$ lies in $\Pi_a$; the set $P_b$ is one of the rare ones for which all of them do.
- **No simulation.** The argument is asymptotic: a single candidate for $P_b$ works with probability about $2^{-0.4L^{2}}$, against about $2^{0.8L^{2}}$ candidates, both up to factors $2^{O(L\log L)}$ (see the numerical check in Lemma 113: at $L=20$ the expected number is only $2^{32}$). Nothing was simulated.
- **The first-moment value** of these classes in `six-point-bounds.txt` (removed in December 2026, in git history) grows fast, as it must.
- **The classifier.** `CentralFrames.seedClass` returns 2 for these frames. None of the 16 six-point classes is absent by any rule (`CentralFramesTest`).
- Checked by a second AI session, not reviewed by a person. It found no error (fixed: wording of the citation of Theorem 55, a rounded value). It tested (P1) to (P4) with a program of its own and found the same 16 six-point classes and none with fewer points; none is absent or oscillating by any rule.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: Theorem 55's step 3 applies, the bracket has end values $0.068$ and $0.330$, and Lemma 113 is applied legitimately (with $\beta=0.21$, to pools of at least $n^{0.79}$ points, on arrows not yet examined). In all of these, $W$ counts seeds or configurations for which one fixed construction succeeds, and only $W\ge1$ is used, so nothing is overcounted.
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S114`, `S114_chi`, `S114_six` (`Maths/Statements/S114.lean`, `Maths/Random/S114*.lean`): the theorem under (P1)–(P4) as stated, at p = 1/2, limit only, and all sixteen six-point classes (checked against (P1)–(P4) by `decide`); sizes in a narrower window and class size ⌊3L/25⌋, Lemma 113 with β = 49/200. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
