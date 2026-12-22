# Lemma 101 and Theorem 101: Three joins are present

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: Lemma 101 (a), (b) every p; (c) p < 1 - 1/e; Theorem 101 p = 1/2. First needed for [axiom-patterns.md](../axiom-patterns.md). [Index and notation](README.md).*

The frames with two non-central points $y_1,y_2$ used here (codes as patterns of the thesis):

- **frame 5**: arrows $y_1\to y_1$, $y_2\to y_1$; absent $y_1\to y_2$ and the loop at $y_2$. By Lemma 38, $N_{y_1}=\emptyset$ and $N_{y_2}=\{y_1,y_2\}$: a partition is an independent set $S=P_{y_2}$, $C=Z(S)\setminus S=P_{y_1}$, such that every point sends an arrow into $C$.
- **frame 11**: arrows $y_1\to y_1$, $y_1\to y_2$, $y_2\to y_2$; absent $y_2\to y_1$. $N_{y_1}=\{y_2\}$, $N_{y_2}=\emptyset$: a partition is a set $S=P_{y_1}$ whose points all send an arrow into $S$, with $C=Z(S)=P_{y_2}$, such that every point sends an arrow into $C$.

Frame 221 is described in [Lemma 31](031-frame-221-partitions.md). Notation as in [Lemma 100](100-join-lemma.md): $s_n=(\log n)^{C}$, $D$, $H_U$, conditions (X) and (Y).

**Sizes for frames 5 and 11.** Let $k$ be the smallest integer with $\Lambda:=nq^{k}\le2L/q$. Then $2L<\Lambda\le2L/q$ and $\frac12L\le k\le L$ for large $n$.

**Lemma 101.**

- (a) Frame 5 satisfies (X) and (Y), for every $p$.
- (b) Frame 11 satisfies (Y), for every $p$.
- (c) Frame 221 satisfies (Y), for $p<1-1/e$.

*Proof.* **The extension step for frame 5.** Let $U$ be a set of at most $s_n$ points and $S\subseteq V\setminus U$ a fixed set of $k$ points; condition on $S$ being independent, which fixes the arrows inside $S$ and nothing else. Let $C=Z(S)\setminus S$. Each point outside $S$ is in $C$ independently with probability $q^{k}=\Lambda/n$, so $|C|$ is binomial with mean $(n-k)q^{k}\in[1.9L,2L/q]$ for large $n$. By Chernoff's bounds, $\frac32L\le|C|\le3L/q$ outside an event of probability $e^{-cL}$, $c=c(q)>0$. The probability that some point of $U$ lies in $C$ is at most $s_n\Lambda/n$. Given $S$ and $C$, the arrows into $C$ have not been looked at; the probability that some point sends no arrow into $C$ is at most $nq^{3L/2}=n^{-1/2}$. Outside these events, whose probabilities add up to $\varepsilon_n\to0$ (uniformly in $U$ and $S$): $C$ is disjoint from $U$; $Z(S)=S\cup C$ ($S$ is independent, and the points outside $S\cup C$ send arrows into $S$ by the definition of $C$); and $Z(C)=\emptyset$. So the sets $S$, $C$ witness $H_U$ (their total size is at most $L+3L/q\le pn/8$).

**(Y) for frame 5.** Let $I^{U}$ be the number of independent $k$-sets in $V\setminus U$ and $B^{U}$ the number of those for which the extension step fails. [Lemma 33](033-independent-sets-exist.md), applied to the random frame on the $n'=n-|U|$ points of $V\setminus U$, gives $P(I^{U}\le\frac12E[I^{U}])\to0$, uniformly in $U$: its proof uses only $\frac12L\le k\le L$, $eU/k>1$ and $U\le L$; here $e\Lambda'/k\ge2e(1-s_n/n)>1$ with $\Lambda'=n'q^{k}$, and the bound $L^{3}/\sqrt n$ in its last step becomes $4L^{3}/(q^{2}\sqrt n)$ because $\Lambda'\le2L/q$. By the extension step $E[B^{U}]\le\varepsilon_nE[I^{U}]$. So $P(\neg H_U)\le P(I^{U}\le\frac12E[I^{U}])+P(B^{U}\ge\frac12E[I^{U}])\le o(1)+2\varepsilon_n$, uniformly in $|U|\le s_n$.

**(X) for frame 5.** Let $\Omega$ consist of the pairs $\omega=(P_{y_1},P_{y_2})=(C,S)$ of disjoint sets with $|S|=k$ and $\frac32L\le|C|\le3L/q$, and let $G_\omega$ be the event: $S$ is independent; no point of $C$ sends an arrow into $S$; every point outside $S\cup C$ sends an arrow into $S$; every point sends an arrow into $C$. (X1): independence, the condition on $C\to S$ and the arrows from $S\cup C$ into $C$ concern arrows inside $U_\omega=S\cup C$; the arrows from outside into $S$ and into $C$ are cross arrows and are required to be present (increasing). (X2): on $G_\omega\cap D$, Lemma 38 holds for frame 5 with central cluster $V\setminus U_\omega$ (every point sends an arrow into it, as it misses at most $s_n<pn/2$ points). (X3): for each $S$ at most one $C$ is possible ($C=Z(S)\setminus S$), so $W\le I$, the number of independent $k$-sets, and $E[W]\le E[I]=:M_n$. With $B$ the number of independent $k$-sets for which the extension step (with $U=\emptyset$) fails, $W\ge I-B$; so $P(W<\frac14M_n)\le P(I<\frac12M_n)+P(B>\frac14M_n)\le o(1)+4\varepsilon_n$.

**(Y) for frame 11.** Let $U$ have at most $s_n$ points and fix any set $S\subseteq V\setminus U$ of $k$ points. The probability that some point of $S$ sends no arrow into $S$ is at most $kq^{k}\le2L^{2}/(qn)$. Let $C=Z(S)$; as above, $\frac32L\le|C|\le3L/q$ and $C\cap U=\emptyset$ with probability $1-o(1)$, and then every point sends an arrow into $C$ with probability at least $1-n^{-1/2}$. Then $C$ is disjoint from $S$, $Z(S)=C$, $Z(C)=\emptyset$, and $(P_{y_1},P_{y_2})=(S,C)$ witnesses $H_U$. All error probabilities are uniform in $U$.

**(Y) for frame 221.** Take $k$, $\theta_1,\theta_2$ and $a$ as in [Theorem 32](032-frame-221-present.md) and [Lemma 34](034-frame-221-given-set.md). For a fixed $k$-set $S\subseteq V\setminus U$, conditionally on $S$ being independent, run the five steps of Lemma 34, with two more exceptional events: that a point of $U$ lies in $C=Z(S)\setminus S$ (probability at most $s_nq^{k}\le s_n\theta_1L/n$), and that a point of $U$ lies in $Q=Z(C)$ (probability at most $s_nq^{|C|}\le s_nn^{-a}$, by (1) of Lemma 34). Outside the exceptional events, $S$, $C$, $Q$ lie in $V\setminus U$, have total size at most $k+\theta_2L+2n^{1-a}\le pn/8$, and satisfy $Z(S)=S\cup C$, $Z(C)=Q$ and $Z(Q)=\emptyset$, which are the conditions of $H_U$ for frame 221 ($N_{y_3}=\{y_2,y_3\}$, $N_{y_2}=\{y_1\}$, $N_{y_1}=\emptyset$; Lemma 31). The failure probability is at most $\varepsilon_n+s_n\theta_1L/n+s_nn^{-a}$, uniformly. Count independent $k$-sets in $V\setminus U$ with Lemma 33 (on $n-|U|$ points, uniformly in $U$) as for frame 5. **Q.E.D.**

**Theorem 101.** Let $p=\tfrac12$. The six-point classes 16121789, 16121823 and 16244669 are present. (For 16244669 the proof works for every $p<1-1/e$.)

*Proof.* The absent graph of each has two components (absent arrows among the non-central points in brackets):

| Class | Absent arrows | Components | Parts | Roles in Lemma 100 |
|---|---|---|---|---|
| 16121789 | 12 22 43 45 55 | $\{y_1,y_2\}$, $\{y_3,y_4,y_5\}$ | frame 5 and frame 215 | (X) frame 215, (Y) frame 5 |
| 16121823 | 21 43 45 55 | $\{y_1,y_2\}$, $\{y_3,y_4,y_5\}$ | frame 11 and frame 215 | (X) frame 215, (Y) frame 11 |
| 16244669 | 12 22 34 45 55 | $\{y_1,y_2\}$, $\{y_3,y_4,y_5\}$ | frame 5 and frame 221 | (X) frame 5, (Y) frame 221 |

(The parts are identified by their canonical codes in `CentralFrames`; for example in 16121789, $y_1,y_2$ with absent $12$ and the loop $22$ is frame 5, and $y_3,y_4,y_5$ with absent $43$, $45$, $55$ is frame 215 with $y_4,y_5$ in the roles of the points without an arrow to $y_1$, respectively without a loop.) Frame 215 satisfies (X) at $p=\tfrac12$ by Lemma 100 (a) and Theorem 45; frames 5, 11 and 221 satisfy what is needed by Lemma 101. Lemma 100 gives the conclusion. **Q.E.D.**

## Remarks

- **What the partitions look like.** In 16121789: the 215-part has clusters of about $L$ points each; the frame-5 part has an independent set $S$ of $k\approx L-\log_2(2L)$ points and its class $C$ of about $2L$ to $4L$ points, placed away from the 215 clusters. No single-point cluster is used: frames 5 and 11 also have the anchor construction, but that one cannot be joined (Lemma 100, (c)).
- **Prediction confirmed.** These were the three open six-point classes that the join conjecture of [axiom-patterns.md](../axiom-patterns.md) predicted to be present. Classifier status JOIN.
- *Checked by a second AI session, not reviewed by a person.* It recomputed every step, confirmed the components and codes of the three classes with the classifier, and found no error.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the sizes, the extension step for frame 5, (X) and (Y) for frames 5, 11 and 221, Lemma 33 on $n-|U|$ points, and the three classes.
- *Lean: verified in part (15 December 2026)*, in the Lean project [`lean/`](../../lean), `S101b` and `S101_16121823`, `S101_16121823_plus` (`Maths/Random/S100T101.lean`): Lemma 101(b) (frame 11, every p) and the class 16121823 = 215 ⋈ 11 present at p = 1/2, also with complete points. **Not verified:** Lemma 101(a), (c), so the classes 16121789 and 16244669. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: verified in full (22 December 2026, update)*, `Modal.S101Ba_Y`, `S101Ba_X3`, `S101Bc`, `S101B_16121789`, `S101B_16244669`, `S101B` (`Maths/Statements/S101B.lean`, `Maths/Random/S101B*.lean`): Lemma 101(a) for every $p$, (c) for $p<1-1/e$, the class 16121789 present at p = 1/2 and 16244669 for every $p<1-1/e$, both also with complete points; with the earlier files all of Lemma 101 and Theorem 101. Uniform for $|U|\le L^{2}$; the class of frame 5 with at least $6L/5$ points instead of $\frac32L$. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
