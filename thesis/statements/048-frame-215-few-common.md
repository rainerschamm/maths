# Lemma 48: Two good sets that share few points

*Formerly Lemma 6 of frame-215.md. Range of $p$: p = 1/2. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

The sizes $k,c,j$, the numbers $U,\mu,\nu$, the events $G_{S,C,P}$, the count $W$ of good sets and the quantities $\pi_0$, $N_\omega$, $\sigma$ are those defined in [Theorem 45](045-frame-215-present.md); $q=\tfrac12$ and $L=\log_2n$.

**Lemma 48.** There is a sequence $\varepsilon_n\to0$ such that for all $k$-sets $S,S'$ with $|S\cap S'|=i\le L/3$,

$$
P(S\text{ and }S'\text{ are good}\mid S,S'\text{ independent})\le(1+\varepsilon_n)\,\sigma^{2}.
$$

*Proof.* Condition on $S$ and $S'$ being independent. This fixes the arrows inside $S$ and inside $S'$ as absent and nothing else. The probability in question is the sum of $P(G_\omega\wedge G_{\omega'})$ over all $\omega=(S,C,P)$ and $\omega'=(S',C',P')$. Write $\mathcal U=S\cup C\cup P$ and $\mathcal U'=S'\cup C'\cup P'$.

**Step 1: a bound for one pair.** Keep only the following requirements of $G_\omega\wedge G_{\omega'}$:

- the absent arrows: none from $C$ to $S\cup P$, none from $C'$ to $S'\cup P'$;
- for every point $v$ outside $\mathcal U\cup\mathcal U'$, its four requirements with respect to $\omega$ (event $E_v$) and its four with respect to $\omega'$ (event $E'_v$).

These concern disjoint sets of arrows: the first kind lie inside $\mathcal U\cup\mathcal U'$, and the second kind join $v$ with $\mathcal U\cup\mathcal U'$.

*Absent arrows.* Let $f=c(k+j)$. The two sets of absent arrows have $2f-|F\cap F'|$ elements together, where $F=C\times(S\cup P)$ and $F'=C'\times(S'\cup P')$. Some of them lie inside $S'$ or inside $S$ and are absent already. Let $\Lambda$ be the number of arrows that are counted twice or are absent already. The absent arrows then have probability $q^{2f-\Lambda}$. Name the overlaps

$$
x_1=|C\cap S'|,\ x_2=|P\cap S'|,\ x_3=|C'\cap S|,\ x_4=|P'\cap S|,\ x_5=|C\cap C'|,\ x_6=|C\cap P'|,\ x_7=|P\cap C'|,\ x_8=|P\cap P'| .
$$

Then $F\cap F'=(C\cap C')\times\big((S\cup P)\cap(S'\cup P')\big)$ has $x_5(i+x_2+x_4+x_8)$ elements; the arrows of $F$ inside $S'$ are $(C\cap S')\times\big((S\cup P)\cap S'\big)$, $x_1(i+x_2)$ of them; and the arrows of $F'$ inside $S$ number $x_3(i+x_4)$. So

$$
\Lambda=i\,(x_1+x_3+x_5)+x_2(x_1+x_5)+x_4(x_3+x_5)+x_8x_5 .
$$

Put $A=x_1+x_3+x_5$ and $B=x_2+x_4+x_8$. Since $x_1+x_5\le c$, $x_3+x_5\le c$ and each is at most $A$,

$$
\Lambda\le i\,A+\min(A,c)\,B. \tag{1}
$$

*Outside points.* For $v$ outside $\mathcal U\cup\mathcal U'$, $P(E_v)=P(E'_v)=e_0\ge\frac12$, and

$$
P(E_v\wedge E'_v)\le P(E_v)P(E'_v)+P(\neg E_v\wedge\neg E'_v)\le e_0^{2}\,\big(1+4\,P(\neg E_v\wedge\neg E'_v)\big).
$$

(The first inequality is inclusion–exclusion: $P(E\wedge E')=1-P(\neg E)-P(\neg E')+P(\neg E\wedge\neg E')$.) The event $\neg E_v\wedge\neg E'_v$ means that one of the four requirements for $\omega$ fails and one of the four for $\omega'$. If both are of the kind "no arrow from $v$ into $X$", "no arrow from $v$ into $X'$", this has probability $q^{|X\cup X'|}=q^{|X|+|X'|-|X\cap X'|}$; the same holds for "no arrow from $C$", "no arrow from $C'$". In the six mixed cases the two failures concern arrows in opposite directions and have probability at most $(3L/n)^{2}$. Now

$$
n\,q^{|X|+|X'|-|X\cap X'|}=\big(n\,q^{|X|}\big)\,q^{\,|X'|-|X\cap X'|}\le3L\cdot q^{\,|X'|-|X\cap X'|}.
$$

Say that the pair has a **large overlap** if $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{S,C,P\}$, $X'\in\{S',C',P'\}$. Summing over the at most $n$ outside points and the ten pairs of failures:

$$
\prod_vP(E_v\wedge E'_v)\le e_0^{\,2|V_{\rm out}|}\cdot\Delta,\qquad\Delta\le\begin{cases}\exp(120/L+o(1))&\text{without a large overlap,}\\ e^{121L}&\text{in any case.}\end{cases}
$$

Here $V_{\rm out}$ is the set of outside points, and $|V_{\rm out}|\ge n_O-(k+c+j)$. Since $e_0\ge1-12L/n$, $e_0^{2|V_{\rm out}|}\le(1+o(1))\,e_0^{2n_O}$. Together with $\iota\ge1-o(1)$:

$$
P(G_\omega\wedge G_{\omega'})\le(1+o(1))\;\pi_0^{2}\;q^{-\Lambda}\;\Delta. \tag{2}
$$

The $o(1)$ depends only on $n$.

**Step 2: counting pairs.** Let $a=x_1+\dots+x_8$. The number of pairs $\big((C,P),(C',P')\big)$ with given $x_1,\dots,x_8$ is at most $(1+o(1))\,N_\omega^{2}\,(4L^{2}/n)^{a}$. Indeed, forcing one point of $C$ to lie in a given set of at most $2L$ points changes the number of choices of $C$ by a factor of at most $(2L)\cdot c/(n-3L)\le4L^{2}/n\cdot(1+o(1/L))$, and the same holds for each of the other seven kinds of overlap.

**Step 3: the pairs with $a=0$.** Then $\Lambda=0$, and the only overlap is $S\cap S'$ with $i\le L/3$ points, which is not large. By (2) each such pair has probability at most $(1+o(1))\pi_0^{2}$, and there are at most $N_\omega^{2}$ of them. Their total contribution is at most $(1+o(1))\,\sigma^{2}$.

**Step 4: the pairs with $a\ge1$.** Let $T(x)$ be the total contribution of the pairs with overlaps $x=(x_1,\dots,x_8)$, divided by $\sigma^{2}$. By (2) and step 2, $T(x)\le2\,(4L^{2}/n)^{a}\,q^{-\Lambda}\Delta$.

- *$A\le L/2$, no large overlap.* By (1), $q^{-\Lambda}\le q^{-iA}q^{-AB}\le n^{A/3}n^{B/2}$, because $q^{-L}=n$, $i\le L/3$ and $A\le L/2$. So
  $$
  T(x)\le3\,(4L^{2}/n)^{a}\,n^{a/2}=3\,\big(4L^{2}n^{-1/2}\big)^{a}.
  $$
- *$A\le L/2$, with a large overlap.* A large overlap other than $S\cap S'$ involves at least $L/2-2\log_2L$ of the points counted by $a$, so $a\ge L/3$. Then $T(x)\le3(4L^{2}n^{-1/2})^{a}e^{121L}\le n^{-L/8}$ for large $n$.
- *$A>L/2$.* By (1), $q^{-\Lambda}\le n^{A/3}q^{-cB}=n^{A/3}(n/\mu)^{B}$. So $T(x)\le2\,(4L^{2})^{a}\,n^{-a}\,n^{A/3}\,n^{B}\,e^{121L}\le2\,(4L^{2})^{6L}\,n^{-2A/3}\,e^{121L}\le n^{-L/4}$ for large $n$, using $a\le6L$ and $A>L/2$.

There are at most $(a+1)^{8}$ vectors $x$ with a given sum $a$ and at most $(2L+2)^{8}$ in all. Hence

$$
\sum_{x:\,a\ge1}T(x)\le3\sum_{a\ge1}(a+1)^{8}\big(4L^{2}n^{-1/2}\big)^{a}+2\,(2L+2)^{8}\,n^{-L/8}\longrightarrow0 .
$$

Steps 3 and 4 together prove the lemma. **Q.E.D.**

- Checked by a second AI session in December 2026 (a referee pass on the statements that carry the most classes), not reviewed by a person. Correct: the formula for $\Lambda$ (no triple counting, since $C'$ is disjoint from $S'$), the ten same-direction and six mixed pairs of failures, and the constants $120/L$ and $e^{121L}$.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, inside `Maths/Statements/S045.lean` (`pr_pair_le`, `pr_Eout_pair_le`, `pr_pair_linear`), Step 2 by symmetric-function bounds instead of overlap vectors. No error found. Only the standard axioms; the Lean statement was read by the author.
