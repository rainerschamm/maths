# What the classification says about the logic

*November 2026. Not part of the 2002 text, not reviewed by a logician. The statements are in [statements/](statements/README.md) (95 to 98); this note gives the picture and the questions.*

The work in this repository is about probabilities: for which finite frames $\mathcal F$ does a random frame have an $\mathcal F$-partition. This note says what follows for the modal logic of almost sure frame validity, $ML^{as}$, and what does not. On the logic side it uses only elementary facts about p-morphisms and the formulae $\chi_{\mathcal F}$ (thesis, Lemma 3.26 and Theorems 3.30, 3.34), the inclusion $ML^{r}\subseteq ML^{as}$ and the recursive axiomatisation $AXIOM_r$ of $ML^{r}$ by Goranko and Kapron (2003). We have not worked through Goranko (2020) line by line; where a statement below is in substance in that paper we say so.

**The language.** We work in the basic modal language and read the modalities $\mathbf A$, $\mathbf E$ in $\chi_{\mathcal F}$ as $\Box\Box$, $\Diamond\Diamond$, as the thesis does. For this to work, the hypothesis the thesis calls "diameter 2" must be read as *2-step complete*: any two points, equal or not, are joined by a path of exactly two arrows. Random frames are almost surely 2-step complete, and so is every frame with a central point. The literal definition in the thesis is too weak (two points $a\leftrightarrow b$ without loops form a counterexample; [Proposition 95](statements/095-finite-frames-of-mlas.md)). The description of the finite frames with a central point (section 1) does not depend on the language; for other frames it does. Everything else below ($ML^{r}$, its axiomatisation, sections 3 and 4) is about the basic language.

## 1. The frames of $ML^{as}$

For a finite frame $\mathcal F$ with a central point, [Proposition 95](statements/095-finite-frames-of-mlas.md):

$$
\mathcal F\models ML^{as}\quad\Longleftrightarrow\quad\mathcal F\text{ is not absent.}
$$

So the classification of frames as absent or not is a description of the finite frames of $ML^{as}$ that have a central point. The frames that are neither absent nor present (the *oscillating* ones, and any frame for which the probability of a partition has a positive upper limit and a lower limit below $1$) are frames of $ML^{as}$. Their formulae $\chi_{\mathcal F}$ are not theorems of $ML^{as}$, but they are not refuted almost surely either. This is close to Proposition 4.6 of Goranko (2020).

| Non-central points | Classes | Validate $ML^{as}$ | Do not | Not decided |
|---|---|---|---|---|
| 1 | 2 | 1 | 1 | 0 |
| 2 | 10 | 3 | 7 | 0 |
| 3 | 104 | 12 | 92 | 0 |
| 4 | 3,044 | 78 | 2,966 | 0 |
| 5 | 291,968 | 678 | 291,290 | 0 |

($p=\tfrac12$. The 78 are 74 present and 4 oscillating frames; the 678 are 648 present and 30 oscillating frames; the five that were known only to be not absent, by Theorem 93, are now present.)

## 2. Not one almost sure logic, but several

$ML^{as}$ asks that the probability of validity tends to $1$. If every formula had a limiting probability, nothing would depend on how the limit is taken. That is not so (Le Bars 2002, as reported by Goranko 2020), and in the uniform case it already fails for formulae $\chi_{\mathcal F}$ of frames with four non-central points ([Corollary 74](statements/074-oscillating-at-half.md)). [Proposition 96](statements/096-almost-sure-logics-along-sizes.md) draws the consequences:

- for every infinite set $A$ of sizes, the formulae whose probability tends to $1$ along $A$ form a normal modal logic $ML^{as}_A\supseteq ML^{as}$;
- so do the formulae that are valid with probability tending to $1$ *at almost all sizes* (outside a set of density $0$): the logic $ML^{d}$;
- $ML^{as}$ is the intersection of all the $ML^{as}_A$, and $ML^{d}$ is the union of the $ML^{as}_A$ over the sets $A$ of density $1$;
- for $p=\tfrac12$ these are different logics. For an oscillating frame such as 14139, $\chi_{\mathcal F}$ is in $ML^{d}$ and not in $ML^{as}$; along one sequence of sizes it is almost surely valid and along another almost surely not valid.

$ML^{d}$ is in some respects the more natural object: among the frames with a central point and four non-central points, its frames are exactly the 74 present ones. For $p\ne\tfrac12$ the situation is coarser still, because frames 215 and 221 oscillate on sets of sizes of positive lower density for some $p$.

The six frames of [Corollary 94](statements/094-no-limit-below-one.md) may add a variant. On the sizes $\mathcal N_q$ of [Theorem 93](statements/093-mutual-pair-with-anchor.md) (a part of their exceptional sizes) the probability of a partition is at least a constant $c_*>0$. Its upper limit is exactly $1-e^{-0.0899}=0.0860$ ([Theorem 161](statements/161-poisson-limit.md); bounds first by [Theorem 159](statements/159-upper-limit-below-one.md) and [Corollary 160](statements/160-upper-limit-lower-bound.md)), and every value in $[0,0.0860]$ is a limit point. So it stays bounded away from $1$ at all sizes, and there is no sequence of sizes along which $\chi_{\mathcal F}$ is almost surely not valid; and none inside $\bigcup_q\mathcal N_q$ along which it is almost surely valid (this part is proved). In any case such a frame validates $ML^{as}_A$ for every infinite $A\subseteq\bigcup_q\mathcal N_q$; and it does so without being present along $A$ (proved by Theorem 159).

## 3. The axiomatisation

Goranko (2020, Conjecture 4.5) conjectures that $ML^{as}$ is axiomatised by $ML^{r}$ together with the formulae $\chi_{\mathcal F}$ of the absent frames. What this repository adds:

- **Which formulae.** Only the minimal absent frames matter, for frame consequence ([Corollary 12](statements/012-minimal-absent-frames.md)) and for derivability ([Corollary 97](statements/097-not-finitely-axiomatisable.md), first remark). At $p=\tfrac12$ there are 1, 2, 22 and 408 of them with 1, 2, 3 and 4 non-central points, and at least 31,366 with 5. There are infinitely many, of unbounded size: the cycles $C_r$, $r$ an odd prime ([Corollary 16](statements/016-cycle-axioms.md)).
- **Not finitely many.** The logic axiomatised in this way is not finitely axiomatisable over $ML^{r}$ ([Corollary 97](statements/097-not-finitely-axiomatisable.md)). So Conjecture 4.5 implies Conjecture 4.8 of Goranko (2020), that $ML^{as}$ is not finitely axiomatisable over $ML^{r}$. Without Conjecture 4.5 we cannot show this for $ML^{as}$ itself. A bounded-image property would suffice: for every formula of $ML^{as}$ there is a bound $b$ such that every finite frame with a central point that refutes it has an absent p-morphic image with at most $b$ points (the image need not refute the formula). That property follows from the conjecture.
- **A decidable part, unconditionally not finite.** [Theorem 88](statements/088-first-moment-criterion.md) is a condition on the arrows of a frame, checked by a program, that implies absence for every $p$. It holds for all cycle frames $C_r$, $r\ge3$ (three lines; Corollary 97, second remark), and for 286,025 of the 291,253 six-point classes known to be absent. So $ML^{r}\oplus\{\chi_{\mathcal F}:\mathcal F$ satisfies Theorem 88$\}$ is a recursively axiomatised logic, contained in $ML^{as}$ for every $p$, that is not finitely axiomatisable over $ML^{r}$. It is not all of $ML^{as}$, for any $p$: $K_2$ is a minimal absent frame for every $p$ and does not satisfy Theorem 88, and for such a frame $\mathcal F$ the frame itself validates this logic and refutes $\chi_{\mathcal F}\in ML^{as}$ ([Theorem 11](statements/011-independence-of-axioms.md)). At $p=\tfrac12$ the minimal absent classes that do not satisfy Theorem 88 number 1, 1, 3, 22 and 270 with 1, 2, 3, 4 and 5 non-central points. The six-point classes that are absent but do not satisfy Theorem 88 are those settled by critical cycles, the cut-off theorems and Theorems 90 and 91, 5 of the 311 settled by merged hosts, and many classes whose formulae follow from those of smaller frames.
- **No simple description of the absent frames is in sight.** The number of minimal absent frames grows with the number of classes, and they are found by a dozen different arguments. Whether the probability of a partition tends to $0$ can be decided by powers of $\log n$ (Theorem 91 against Theorem 71: the same balance of powers of $n$, opposite outcomes), and its value at a given size depends on the position of $n$ relative to powers of $2$.

**How complicated is $ML^{as}$?** [Proposition 98](statements/098-complexity.md), for computable $p$:

- $ML^{as}$ and the set $\mathfrak A$ of absent frames with a central point are $\Pi^0_3$ sets.
- $\mathcal F\mapsto\chi_{\mathcal F}$ reduces $\mathfrak A$ to $ML^{as}$. So if $ML^{as}$ is recursively enumerable, so is $\mathfrak A$; and by Craig's theorem $ML^{as}$ has a recursive axiomatisation iff it is recursively enumerable.
- **If $ML^{as}$ is finitely axiomatisable over $ML^{r}$, then absence is decidable**: a frame with a central point is absent iff it refutes the one extra axiom. So a proof that absence is undecidable would settle Conjecture 4.8 without Conjecture 4.5.
- Under Conjecture 4.5, $ML^{as}$ is recursively enumerable iff $\mathfrak A$ is.

What we see of $\mathfrak A$ (the previous points) does not suggest an easy answer in any direction.

## 4. What is not touched

- **Conjecture 4.5 itself.** It would follow if the logic axiomatised by $ML^{r}$ and the $\chi_{\mathcal F}$ of the absent frames had the finite model property with respect to frames with a central point, by Proposition 95. We have no result about that.
- **Formulae other than the $\chi_{\mathcal F}$.** A formula of $ML^{as}$ could, in principle, be refuted by finite frames with a central point in ways that do not reduce to absent images of bounded size. Roughly, the conjecture says that this does not happen.
- **Kripke completeness, decidability** of $ML^{as}$, $ML^{d}$, or of the logics $ML^{as}_A$.

## 5. Questions

1. Is the right object $ML^{as}$, or $ML^{d}$, or the family of the $ML^{as}_A$? For the purpose of a zero-one law the answer is that there is none for frame validity. For the purpose of axiomatising "what is true in almost all finite frames", the oscillating frames force a choice.
2. Does the bounded-image property hold: for every $\varphi\in ML^{as}$, is there a bound $b$ such that every finite frame with a central point that refutes $\varphi$ has an absent p-morphic image with at most $b$ points? It would give Conjecture 4.8 without Conjecture 4.5, and it follows from Conjecture 4.5. (Without "absent" the property is trivial, since every such frame maps onto the reflexive point. Asking the image to refute $\varphi$ makes it false, even for $\varphi\in ML^{as}$: $\chi_{K_2}\vee(q\to\Box\Diamond q)$ is refuted by $C_{2r}$ for every odd prime $r$, and by none of its smaller images; [Corollary 97](statements/097-not-finitely-axiomatisable.md), remarks.)
3. Is the set of absent frames decidable, or at least recursively enumerable, for $p=\tfrac12$? If it is not decidable, $ML^{as}$ is not finitely axiomatisable (Proposition 98). The examples at the margin (Theorems 71, 91, 92, 93) show that a first-moment calculation in powers of $n$ does not decide it.
4. Do the frames of Corollary 94 have a limit of the probability along their exceptional sizes, and is it $1-e^{-\lambda}$ for a constant $\lambda$ (a Poisson limit)? If so, the probability of validity of $\chi_{\mathcal F}$ has accumulation points strictly between $0$ and $1$, presumably a whole interval of them as the position of $n$ varies.
5. The family of frames in Proposition 4.7 of Goranko (2020) does not seem to be independent as stated (see the README, section 5); the cycles $C_r$ are.
