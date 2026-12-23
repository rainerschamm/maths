# Theorem 136: Absent arrows that form a path from two sources (class 20971231)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

Class 20971231 has all loops and four absent arrows: 21, 24, 53, 54. So $y_2$ misses $y_1$ and $y_4$, and $y_5$ misses $y_3$ and $y_4$; the absent arrows form the path $y_1\leftarrow y_2\to y_4\leftarrow y_5\to y_3$, and every absent arrow goes from a *source* ($y_2$ or $y_5$) to a *target* ($y_1$, $y_3$ or $y_4$). With $P_1,\dots,P_5$ the clusters of $y_1,\dots,y_5$ and $A$ that of the central point, [Lemma 38](038-set-equations.md) says that a cover is a partition iff

$$
Z(P_1)=P_2,\qquad Z(P_3)=P_5,\qquad Z(P_4)=P_2\cup P_5,\qquad Z(P_2)=Z(P_5)=Z(A)=\emptyset .
$$

**Theorem 136.** For $p=\tfrac12$, class 20971231 is present.

The class is not a tree frame in the sense of [Theorem 105](105-tree-frames.md) (it has no point without a loop). Two facts make it easy. There are five small clusters and only four forbidden pairs between them, so the expected number of configurations is $2^{\Theta(L^{2})}$ and not only $e^{\Theta(L)}$. And only one target ($y_4$) is missed by both sources, while every cluster is a source or a target; from these two properties the lemma below shows that two configurations share at most $\frac45$ of the forbidden arrows that their common points could carry; so there are no "close" pairs to treat separately, and the second moment is the far-pairs argument of [Theorem 79](079-mutual-pair-frames-present.md) alone.

Throughout $L=\log_2n$, $M=L+1$, "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants.

### Sizes and configurations

Let $k$ be the smallest integer with $u:=n2^{-k}\le L$; so $\frac L2<u\le L$ and $L-\log_2L\le k\le L-\log_2L+1$. A **configuration** is a tuple $\omega=(P_1,\dots,P_5)$ of disjoint sets of $k$ points each; $\mathcal U$ is their union. For a cluster $P_i$ let $\mathcal N(P_i)$ be the union of the clusters with a forbidden pair into it: $\mathcal N(P_1)=P_2$, $\mathcal N(P_3)=P_5$, $\mathcal N(P_4)=P_2\cup P_5$, $\mathcal N(P_2)=\mathcal N(P_5)=\emptyset$. $G_\omega$ is the event that

- (f) there is no arrow from $P_2$ to $P_1$, from $P_2$ to $P_4$, from $P_5$ to $P_4$, or from $P_5$ to $P_3$;
- (d) for $i=1,\dots,5$, every point outside $\mathcal N(P_i)$ sends an arrow into $P_i$.

All these arrows end in $\mathcal U$; sorted by the cluster in which they end, the requirements concern disjoint sets of arrows, and

$$
\pi:=P(G_\omega)=2^{-4k^{2}}\prod_{i=1}^{5}(1-2^{-k})^{\,n-|\mathcal N(P_i)|}.
$$

Let $W''$ be the number of configurations for which $G_\omega$ holds; $E[W'']=N\pi$ with $N=\dfrac{n!}{(k!)^{5}(n-5k)!}$. If $G_\omega$ holds, then $Z(P_i)=\mathcal N(P_i)$ for every $i$, by (f) and (d).

### Step 1: the expected number

$N\ge\frac12n^{5k}/(k!)^{5}$, $(1-2^{-k})^{n}\ge\frac12e^{-u}\ge\frac12e^{-L}$, and $k!\le k^{k}\le L^{k}$. So

$$
E[W'']\ge C_0\,\frac{n^{5k}2^{-4k^{2}}}{L^{5k}}\,e^{-5L}=C_0\,2^{\,k(5L-4k-5\log_2L)}e^{-5L}\ge C_0\,2^{\,k(L-\log_2L-4)}e^{-5L}\ge2^{L^{2}/2},
$$

since $5L-4k\ge L+4\log_2L-4$.

### Step 2: the second moment

**Lemma.** Let $\omega=(P_1,\dots,P_5)$ and $\omega'=(P'_1,\dots,P'_5)$ be two tuples of disjoint sets, each set of at most $M$ points. Write $x_{ik}=|P_i\cap P'_k|$ for the $25$ cells, $a$ for their sum, and $\Lambda$ for the number of arrows that are forbidden (by (f)) for both. Then $\Lambda\le\frac45\,M\,a$.

*Proof.* Let $\mathrm{out}(2)=\{1,4\}$, $\mathrm{out}(5)=\{3,4\}$ (the targets of the sources) and $\mathrm{in}(1)=\{2\}$, $\mathrm{in}(3)=\{5\}$, $\mathrm{in}(4)=\{2,5\}$. An arrow forbidden for both goes from $P_i\cap P'_k$ to $P_{i'}\cap P'_{k'}$ with $i'\in\mathrm{out}(i)$ and $k'\in\mathrm{out}(k)$, so

$$
\Lambda=\sum_{i,k\in\{2,5\}}x_{ik}\sum_{i'\in\mathrm{out}(i),\,k'\in\mathrm{out}(k)}x_{i'k'}=\sum_{i',k'\in\{1,3,4\}}x_{i'k'}\,c_{i'k'},\qquad c_{i'k'}=\sum_{i\in\mathrm{in}(i'),\,k\in\mathrm{in}(k')}x_{ik}.
$$

Put $S=\sum_{i,k\in\{2,5\}}x_{ik}$ and $Y=\sum_{i',k'\in\{1,3,4\}}x_{i'k'}$. Then $S\le2M$ (the cells lie in the rows of $P_2$ and $P_5$), $Y\le3M$, and $a\ge S+Y$. Every $c_{i'k'}$ is at most $S$. If $(i',k')\ne(4,4)$, one of $\mathrm{in}(i')$, $\mathrm{in}(k')$ has a single element, so $c_{i'k'}$ is a sum of cells in one row or in one column, and $c_{i'k'}\le M$; and $c_{44}=S$. Hence

$$
\Lambda\le\min(S,M)\,(Y-x_{44})+S\,x_{44}.
$$

If $S\le M$: $\Lambda\le SY$, and $SY-\frac34M(S+Y)$ is bilinear in $(S,Y)\in[0,M]\times[0,3M]$, so it is at most its largest value at a corner, which is $0$ (at $(M,3M)$). So $\Lambda\le\frac34M(S+Y)$.

If $S>M$: $\Lambda\le MY+(S-M)x_{44}\le MY+(S-M)M=M(S+Y)-M^{2}\le\frac45M(S+Y)$, because $S+Y\le5M$.

In both cases $\Lambda\le\frac45M(S+Y)\le\frac45Ma$. **Q.E.D.**

(The bound is attained up to the factor $k/M$: $\omega'$ obtained from $\omega$ by exchanging $P_2\leftrightarrow P_5$ and $P_1\leftrightarrow P_3$ has $\Lambda=4k^{2}$ and $a=5k$.)

**The pairs.** $E[W''^{2}]=\sum_{\omega,\omega'}P(G_\omega\wedge G_{\omega'})$, over all ordered pairs, $\omega'=\omega$ included. This is the argument for the far pairs in Theorem 79, as restated in [Theorem 121](121-three-cycle-with-pendant.md) and [Theorem 123](123-triangle-with-pendant.md), with the lemma above in place of Lemma 80, for every pair.

- *One pair.* Keep of $G_\omega\wedge G_{\omega'}$ the forbidden arrows of both configurations, $8k^{2}-\Lambda$ arrows, and for every point $y\notin\mathcal U\cup\mathcal U'$ its requirements (d) for $\omega$ (event $E_y$) and for $\omega'$ (event $E'_y$). These concern disjoint sets of arrows (each requirement arrow has exactly one end, $y$, outside $\mathcal U\cup\mathcal U'$). With $e_0=(1-2^{-k})^{5}=P(E_y)$, we have $\pi\ge2^{-4k^{2}}e_0^{\,n}$, and $P(E_y\wedge E'_y)\le e_0^{2}+P(\neg E_y\wedge\neg E'_y)$ with $P(\neg E_y\wedge\neg E'_y)\le\sum_{i,j}2^{-|P_i\cup P'_j|}$, $25$ terms, each at most $\frac Ln2^{-(k-x_{ij})}$. Say that the pair has a *large overlap* if $x_{ij}>k-2\log_2L$ for some $i,j$. Since $|\mathcal U\cup\mathcal U'|\le10M$ and $e_0^{-20M}=1+o(1)$,
$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\,\Delta,\qquad\Delta=\exp\Big(2n\sum_{i,j}2^{-|P_i\cup P'_j|}\Big)\le\begin{cases}e^{C_1/L}&\text{without a large overlap,}\\ e^{C_1L}&\text{always.}\end{cases}
$$
- *Counting.* For a fixed $\omega$, the number of $\omega'$ with given numbers in the $25$ cells, of sum $a$, is at most $(1+o(1))\,N\,(M^{2}/n)^{a}$ (choose the common points inside the sets of $\omega$, at most $k^{x_{ik}}$ ways for each cell, and the other points of $\omega'$ among $n$; compare with $N\ge(1-o(1))n^{5k}/(k!)^{5}$).
- *Summing.* With the lemma, $2^{\Lambda}\le2^{\frac45Ma}$ and $2^{\frac45M}=2^{4/5}n^{4/5}$, so the pairs with a given pattern of cells of sum $a$ contribute at most $(1+o(1))E[W'']^{2}\,(2M^{2}n^{-1/5})^{a}\,\Delta$. If $a=0$ there is no large overlap, and these pairs contribute at most $(1+o(1))E[W'']^{2}$. A large overlap has $x_{ij}>k-2\log_2L>L/3$, so $a>L/3$ and its pattern contributes at most $E[W'']^{2}n^{-L/16}e^{C_1L}$. There are at most $(a+1)^{25}$ patterns with a given $a$, and $a\le5k$. So all pairs with $a\ge1$ (among them $\omega'=\omega$) contribute $o(E[W'']^{2})$.

So $E[W''^{2}]\le(1+o(1))E[W'']^{2}$, and $P(W''=0)\to0$.

### Step 3: the central cluster

Fix $\omega$ and condition on $G_\omega$, which involves only arrows that end in $\mathcal U$. Let $A$ be the set of the other points. No arrow that ends in $A$ has been looked at, so every point sends an arrow into $A$, except with probability $n2^{-(n-5k)}$. Then $P_1,\dots,P_5,A$ are disjoint, non-empty and cover all points, $Z(P_i)=\mathcal N(P_i)$ for every $i$ by (f) and (d), which are the equations above, and $Z(A)=\emptyset$; by Lemma 38 they form a partition. With $W$ the number of configurations for which $G_\omega$ holds and every point sends an arrow into $A$, $E[W]\ge(1-\varepsilon_n)E[W'']$ and $E[W^{2}]\le E[W''^{2}]$, so $P(W=0)\to0$. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full. The bound for one pair is derived as in step 1 of the proof of [Lemma 48](048-frame-215-few-common.md) and as in Theorems 121 and 123; it is restated here with the numbers of this proof.
- **Why no close pairs.** In the frames of Theorems 79, 121 and 123 some forbidden pairs form a cycle or a triangle of clusters, or a cluster without a loop, and a configuration close to $\omega$ (or to $\omega$ turned) shares about $Ma$ forbidden arrows with it; those pairs need the count of the arrows that cost. Here every forbidden pair goes from $\{P_2,P_5\}$ to $\{P_1,P_3,P_4\}$, and the lemma gives $\Lambda\le\frac45Ma$ for every pair, the nearly equal and the exchanged ones included. What the lemma uses is that only $P_4$ is missed by both $P_2$ and $P_5$, and that every cluster is a source or a target; being bipartite is not enough: class 20971135 (absent arrows 23 24 53 54, bipartite with $y_1$ complete) is absent, and there a configuration that differs only in $P_1$ shares all forbidden arrows. The pairs with $\omega'=\omega$ (total $E[W'']$) are the pattern $a=5k$ of step 2, bounded by $E[W'']^{2}n^{-k(1-o(1))}e^{CL}$; this works only because $E[W'']\ge2^{L^{2}/2}$ (in Theorems 79 and 123, where $E[W'']=e^{\Theta(L)}$, the diagonal and the close pairs need separate treatment).
- **The leaves are not a problem here.** $P_1$ and $P_3$ are each missed by a single cluster (leaf-like; the frame has no cycle of absent arrows, so they are not leaves in the sense of [Theorem 90](090-criterion-with-leaves.md)). In the configurations above they are chosen like the other clusters, and many configurations share $P_2,\dots,P_5$; the lemma shows that this does not spoil the second moment, because the forbidden arrows into a leaf are at most $\frac45$ of what the common points could carry. In Theorem 138, where the core has a triangle or a cycle, this fails and the leaf has to be taken as a whole set.
- **The exact expected number.** `scripts/thm136_expected.py` evaluates $\ln E[W'']=\ln(N\pi)$ from the formulas above over $L_0\le L<L_0+10$ on a grid of $0.002$: the smallest value is $20.9$, $163.4$, $833.8$, $3776.6$, $16197.2$, $67426.2$, $275899.1$ for $L_0=10,20,40,80,160,320,640$ ($0.19L^{2}$ to $0.67L^{2}$). The bounds for the pairs take effect much later ($2M^{2}n^{-1/5}<1$ needs $L\gtrsim100$). Nothing was simulated.
- **The lemma was tested** (`scripts/lemma136_137_check.py`, pattern `path`): $\Lambda$ counted arrow by arrow for 80,000 pairs of explicit configurations with $M=6,8,12,16$ (random pairs, nearly equal ones, ones with the sets permuted, sets of sizes $M-3$ to $M$): $\Lambda\le\frac45Ma$ in every pair, largest ratio $0.800$ (the exchange above). A numerical maximisation of $\Lambda/(Ma)$ over real cell matrices with row and column sums at most $M$ (`ratio_search.py`) found nothing above $0.8$.
- **The predicate.** `CentralFrames.bipartitePath` (all loops; the absent arrows are exactly $b\to a$, $b\to c$, $d\to c$, $d\to e$ for five distinct points) accepts no class with four or five points and only 20971231 with six (status OPEN before this theorem).
- Checked by a second AI session, not reviewed by a person. It found no mathematical error; it re-derived the lemma (and found a maximum of $0.762$ by hill-climbing, $0.8$ at permutation matrices), checked that applying the far-pairs bound to all pairs, the diagonal included, is legitimate here, recomputed the expected numbers and step 3, and found no absence rule of the classifier that holds for the class. It pointed out that the original explanation of why the lemma holds was false in general (the counterexample 20971135 above), now corrected.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct, in full. The lemma has no hypothesis and holds for every pair of configurations, including equal and exchanged ones (tested on 16,000 pairs, largest ratio $0.800$). What it says precisely is $\Lambda\le\frac45M\cdot a$, with $a$ the number of common points; it is not "at most four fifths of the forbidden arrows" (for $\omega'=\omega$ all $4k^2$ coincide, and the bound holds since $4k^2\le\frac45M\cdot5k$).
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S136`, `S136_lemma`, `S136_chi` (`Maths/Statements/S136.lean`, `Maths/Random/S136*.lean`): class 20971231 present at p = 1/2, limit only; the lemma as stated, every pair far, the second moment with $c=\frac45$. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
