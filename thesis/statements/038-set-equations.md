# Lemma 38: A partition is a solution of a system of set equations

*Formerly Lemma 1 of seed-lemma.md. Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

$\mathcal F$ is a finite frame with central point $x$ and non-central points $Y=\{y_1,\dots,y_m\}$. Random frames $\mathcal G$ have $n$ points and each arrow independently with probability $p$; $q=1-p$ and $L=\log_{1/q}n$. A *cover* of $\mathcal G$ is a family of non-empty disjoint sets $A$ and $P_y$ ($y\in Y$) whose union is $\mathcal G$; we also write $P_x=A$.

For a set $S$ of points of $\mathcal G$, $Z(S)$ is the set of points that send **no** arrow into $S$. For a point $t$ of $\mathcal F$, $N_t$ is the set of points of $\mathcal F$ that have no arrow to $t$. So $N_x=\emptyset$, and $t\in N_t$ exactly when $t$ has no loop.

**Lemma 38.** A cover $(P_t)$ of $\mathcal G$ is an $\mathcal F$-partition if and only if

$$
Z(P_t)=\bigcup_{c\in N_t}P_c\qquad\text{for every point }t\text{ of }\mathcal F. \tag{1}
$$

*Proof.* By Definition 3.31 of the thesis (read with an *onto* p-morphism, as in the [notation](README.md): every part non-empty), the cover is a partition iff for all points $c,t$ of $\mathcal F$: if $c\to t$, every point of $P_c$ sends an arrow into $P_t$; if $c\not\to t$, no point of $P_c$ does. In other words, $P_c\cap Z(P_t)=\emptyset$ when $c\to t$ and $P_c\subseteq Z(P_t)$ when $c\not\to t$. Since the $P_c$ are disjoint and cover $\mathcal G$, this says exactly that $Z(P_t)$ is the union of the $P_c$ with $c\in N_t$. **Q.E.D.**

**Reading a frame with Lemma 38.** In a random frame a set $P$ of $k$ points typically has $|Z(P)|\approx n\,q^{k}$. So the sizes in (1) are tied together, and four ranges of $k$ behave differently:

| $\lvert P\rvert=k$ | typical $\lvert Z(P)\rvert$ |
|---|---|
| bounded | a constant fraction of $n$ |
| $\theta L$ with $0<\theta<1$ | about $n^{1-\theta}$ |
| $L-\log_{1/q}(aL)$, exact up to $O(1)$ | about $aL$ |
| at least $(1+\varepsilon)L$ | empty |

A frame is easy to realise when (1) can be solved with sizes from this table, each set having its typical size. The third row is the delicate one: it requires $k$ to be right up to a bounded error, which can be arranged only for a set whose size we choose, not for a set that is itself defined as some $Z(\cdot)$. Such a chosen set is a *seed*.

Examples: for frame 221, $N_{y_3}=\{y_2,y_3\}$, $N_{y_2}=\{y_1\}$, $N_{y_1}=\emptyset$. So $P_3$ is independent with $Z(P_3)\setminus P_3=P_2$, $Z(P_2)=P_1$ and $Z(P_1)=\emptyset$: take $P_3$ in the third row with $a<1$, then $P_2$ is in the second row and $P_1$ in the fourth. For frame 215, $N_{y_1}=\{y_2\}$, $N_{y_3}=\{y_2,y_3\}$, $N_{y_2}=\emptyset$: the same set $P_2$ has to be $Z(P_1)$ and $Z(P_3)\setminus P_3$, and be in the fourth row. No choice of typical sizes does that, which is why frame 215 is hard.

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. It found both directions correct (disjointness is needed for the converse, now said in the proof), and confirmed the lemma by brute force on 340,032 pairs of an onto map and random frames. The central point plays no role: the lemma holds for any finite frame.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S038`, `S038_partition_iff` (`Maths/Statements/S038.lean`), both directions, for any frames (no finiteness or central point needed). No error found. Only the standard axioms; the Lean statement was read by the author.
