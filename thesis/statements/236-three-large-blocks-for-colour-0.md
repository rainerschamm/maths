# Theorem 236: Three large blocks, with the exclusions for colour 0 only; 5,248 more 3-types that random frames do not realise

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. [Theorem 221](221-three-large-blocks.md) with hypothesis (ii) relaxed to the 2-types of colour 0: one more point in the lemma makes the successor found there have colour 0. Suggested by the referee of the scoping of the types with $g_1$ ([depth-three-types.md](../depth-three-types.md), last section), where these types form pattern (C). Not reviewed by a person. [Index and notation](README.md).*

Notation as in Theorem 221: $p=\frac12$, $L=\log_2n$, 1-types $g_0,g_1,d_1,e_0$, 2-types $(c,S)$, 3-types $\tau=(c,T)$, $t(\sigma)$ the 1-type of a 2-type $\sigma$, and $S^-_u=\{g_0,g_1,d_1,e_0\}\setminus\{u\}$.

**Theorem 236.** Let $\tau=(c,T)$ be a 3-type such that

- (i) each of $g_1$, $d_1$, $e_0$ occurs in $\tau$: as an element of some $S_\sigma$ ($\sigma\in T$), as $t(\sigma)$ for some $\sigma\in T$, or as the 1-type $(c,\mathrm{col}(T))$ of the point itself;
- (ii$'$) none of $(0,S^-_{g_1})$, $(0,S^-_{d_1})$, $(0,S^-_{e_0})$ is in $T$;
- (iii) $g_0\in S_\sigma$ for every $\sigma\in T$.

Then $p_n(\tau)\le2^{-(7/16+o(1))L^2}$.

**Counts.** Of the 65,761 normal forms, 8,192 satisfy (i), (ii$'$), (iii). They include the 2,048 of Theorem 221, whose (ii) also excluded $(1,S^-_{d_1})$ and $(1,S^-_{e_0})$, and 960 that Theorem 220 already shows never realised (64 of them among the 2,048 of Theorem 221). So $8{,}192-2{,}048-896=5{,}248$ are new: 4,752 open and 496 critical for Theorem 220. They are exactly the unclassified types of pattern (C) of the scoping. None of the 8,192 is realised by Theorems 223, 226 or 227, or by a frame known not to be absent.

**Corollary.** For each of the 5,248, $\neg\hat\tau\in ML^{as}$, and every finite frame with a central point that realises $\tau$ is absent. None of them is a kernel or complete type (kernel types have no $g_1$ and complete types have no $d_1$, so both fail (i)), so by [Theorem 225](225-l-at-depth-three-with-one-variable.md) each $\neg\hat\tau$ lies outside the logic $L$ of Conjecture 4.5: 5,248 more axioms of $ML^{as}$ at depth 3 with one variable that $L$ does not derive. In the table of [logic.md](../logic.md), section 7, the never-realised types go from 5,828 to 11,076 and the unclassified ones from 25,010 to 19,762.

## Proof

Let $r$ have the type $\tau$ under some valuation of $\mathcal G_n$, and let $G_1$, $D$, $E$ be the sets of the points of type $g_1$, $d_1$, $e_0$. Facts (1) to (4) of Theorem 221 hold with the same proofs:
- (1) the three sets are not empty, by (i);
- (2) there is no arrow from $D\cup E$ to a point of colour 1;
- (3) with probability at least $1-n^2(3/4)^n-n2^{-n}$, every point has one of the four 1-types;
- (4) there are points of type $g_0$, by (iii).

**Lemma.** Put $k_0=\lfloor\frac78L\rfloor$. With probability $1-o(1)$ the following holds. Take any point $r$, any set $X$ of at most $k_0$ points, any set $Y$ of at most 3 points disjoint from $X$, and any point $z$ (in $X$, in $Y$ or elsewhere). Then there is a successor $v\notin X\cup Y\cup\{r,z\}$ of $r$ such that:
- $v$ has no arrow into $X$;
- $v$ has an arrow to every point of $Y$;
- $z\to v$.

*Proof.* As in Theorem 221. For fixed $r,X,Y,z$ the events for different $v$ concern different arrows: $r\to v$, the arrows from $v$ into $X\cup Y$, and $z\to v$. (If $z=r$, the arrows $r\to v$ and $z\to v$ coincide and the probability is only larger; if $z\in X\cup Y$, the arrow $z\to v$ is distinct from the arrow $v\to z$ constrained by $X$ or $Y$.) Each event has probability at least $\frac12\cdot2^{-k_0}\cdot\frac18\cdot\frac12\ge\frac1{32}n^{-7/8}$. So none occurs with probability at most $\exp(-n^{1/8}/33)$ for large $n$. There are at most $n\cdot n^{k_0+1}\cdot n^3\cdot n\le2^{L^2+6L}$ choices, and $2^{L^2+6L}\exp(-n^{1/8}/33)\to0$. **Q.E.D.**

**All three sets are large.** Suppose $|B|\le k_0$ for one of the sets $B\in\{G_1,D,E\}$, of 1-type $u$. Let $Y$ consist of one point of each of the other two sets and one point of type $g_0$. Apply the lemma with $X=B$ and a point $z$ of type $d_1$:
- if $B=D$, take any $z\in D$ (so $z\in X$);
- otherwise take $z$ to be the point of type $d_1$ in $Y$.

The successor $v$ has colour 0, since $z\to v$ and by (2) a point of type $d_1$ has only successors of colour 0. Its 2-type contains the 1-types of the other two sets and $g_0$. It does not contain $u$, since $B$ is the set of all points of type $u$. By (3) it contains no other 1-type. So $\sigma_v=(0,S^-_u)\in T$, against (ii$'$). (For $B=G_1$ the colour of $v$ was already forced in Theorem 221; the point $z$ makes it uniform.) Hence $|G_1|,|D|,|E|\ge k_0+1=:k$.

**The first moment.** This is Theorem 221's, unchanged. Choose disjoint subsets $G'\subseteq G_1$, $D'\subseteq D$, $E'\subseteq E$ of $k$ points each. By (2), the $4k^2$ arrows inside $D'$, from $D'$ to $G'$, from $E'$ to $G'$ and from $E'$ to $D'$ are absent. The expected number of such triples is at most $n^{3k}2^{-4k^2}\le2^{-\frac7{16}L^2}$. With the lemma and (3),
$$p_n(\tau)\le2^{-\frac7{16}L^2}+2^{L^2+6L}e^{-n^{1/8}/33}+n^2(3/4)^n+n2^{-n}=2^{-(7/16+o(1))L^2}.\qquad\textbf{Q.E.D.}$$

The corollary follows as in Theorem 228(d): a frame validates $\neg\hat\tau$ iff no point has the type $\tau$, and a frame realising $\tau$ has a partition with probability at most $p_n(\tau)$. Theorem 225 places every normal form other than the two kernel types and the two complete types on simple frames of every size, which validate $L$.

## Remarks

- **Why Theorem 221 excluded the colour-1 versions.** Its lemma finds a successor $v$ that misses the small block, and the contradiction needs the colour of $v$. For $B=G_1$ the colour was forced, because $v$ sees a point of type $d_1$ and is not of type $g_1$. For $B=D$ and $B=E$ it was not, so (ii) also excluded $(1,S^-_{d_1})$ and $(1,S^-_{e_0})$. Asking in addition for an arrow from a point of type $d_1$ into $v$ costs a factor $\frac12$ per point and a factor $n$ in the union bound, and fixes the colour.
- **Pattern (C).** In the scoping of the types with $g_1$, pattern (C) is: the successors of $r$ include $X^e=(0,\{g_0,d_1,g_1,e_0\})$ but none of $X=(0,\{g_0,d_1,g_1\})$, $Y^e=(0,\{g_0,g_1,e_0\})$, $Z^e=(0,\{g_0,d_1,e_0\})$. These three are exactly $(0,S^-_{e_0})$, $(0,S^-_{d_1})$, $(0,S^-_{g_1})$. For a normal form satisfying (i), the 2-type of the central point, $(0,\Pi)$, lies in $T$, and $\Pi$ contains every 1-type that occurs (Proposition 219(b)), so $\Pi=\{g_0,g_1,d_1,e_0\}$ and $X^e\in T$. Conversely $X^e\in T$ gives (i), and (iii) holds for every normal form with both colours. So the types satisfying (i), (ii$'$), (iii) are exactly those of pattern (C), all 8,192, of which 5,248 were unclassified. The heuristic of the scoping, that $E$ must be large and then the classes missing $D$ or missing $G$ force $Y^e$ or $Z^e$, is replaced by this proof: all three blocks must have almost $\log n$ points, and then the forced absent arrows between them cost $2^{-4k^2}$.
- **What is left.** The unclassified types with $g_1$ are now patterns (A), 12,568 types, and (B), 7,189 types, plus the two that do not force $d_1$.

## Check

- [`scripts/thm236_check.py`](../scripts/thm236_check.py) (standard library, about 8 minutes, mostly computing the schemes of Theorem 223).
  - The hypotheses over all normal forms: 8,192 covered (6,626 open, 606 critical, 960 never by Theorem 220). They include all 2,048 of Theorem 221, and 5,248 are new. All are of pattern (C).
  - None of the 8,192 is realised by Theorems 223, 226, 227 or by the known frames.
  - The exponent $k(3L-4k)/L^2$ is $-0.50$, $-0.45$, $-0.44$ at $L=64,256,1024$. The union bound of the lemma is effective only for large $n$: its logarithm is positive at $L=64$ and $-1.3\cdot10^8$ at $L=256$.
- Checked by a second AI session (Claude Opus 5.5), not reviewed by a person. Verdict: correct, with wording corrections (made): the overlap of 64 types in the count; the case $z=r$ in the lemma; why (ii$'$) is exactly pattern (C) (the central point's 2-type); the reason kernel and complete types are excluded. The referee checked the lemma (the disjointness of the events for different $v$, $z$ in $X$, in $Y$ or equal to $r$), each case of the step that all three sets are large, the first moment, recomputed all counts with its own tests (also over all 131,520 types without normalising), the consistency with the types realised by Theorems 223, 226, 227 and the known frames, and the new table.
- *Lean: verified for every 0 < p < 1 (15 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.S236.S236_tendsto`, `negHat_mem_MLas`, `S236_absent` (`Maths/Statements/S236.lean`, `Maths/Random/S236{Types,Prob,Sum}.lean`), the limit only: every 3-type with one variable satisfying the hypotheses is almost surely not realised (this is Theorem 237(a) in general). The step "one more point forces colour 0" holds as stated; fact (3) needs no event of its own (the lemma with X = Y = ∅ gives it). `decide` checks the hypotheses for the witnesses of Theorems 217 and 237. **Not verified:** the counts of normal forms (8,192; 5,248 new), the rate. No error found. Only the standard axioms; the Lean statement was read by the author.
- *Lean: a corollary of Theorem 225 (23 December 2026)*, `Modal.S225Cor` (`Maths/Statements/S225Cor.lean`): for every type of the theorem, ¬τ̂ ∈ ML^as_p \ L_p for every p (`S225Cor_236`, which uses the `native_decide` certificate of Theorem 225; without it for an explicit frame, `S225Cor_236_of_check`). By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
