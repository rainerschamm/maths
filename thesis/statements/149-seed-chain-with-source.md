# Theorem 149: A seed, its class, three points that miss the class, and a source

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

The open classes of the group "frame 16255" of [six-point-frames.md](../six-point-frames.md) that [Theorem 139](139-anchor-seed-source-without-arrow-to-anchor.md) leaves are frames of Theorem 139 in which the hosted point $y$ has **no arrow to $c$**. Then $N_c=\{y\}$, so the cluster of $y$ must be $Z(C)$, and the frame is no longer an anchor frame: it is frame 15831 (or 30653) of [Theorems 59](059-chains.md), [125](125-frame-15831-second-moment.md), [132](132-frame-15831-with-typed-points.md) — seed $S$, class $C$, third set $T=Z(C)$, and the host $h$ of $y$ as the last point — with the source $z$ of [Theorem 107](107-anchor-seed-source.md) added. As in Theorem 107 the source cluster $Q$ is taken to be the whole *pool* of candidates, so that the seed determines the configuration. Unlike Theorem 125, $T$ has a fixed size, three points: when one of the arrows $y\to z$, $z\to y$ is absent, the pool shrinks by the factor $2^{-|T|}$, and a set $T$ of $2\log_2L$ points would leave it empty. If both arrows are absent the frame is absent ([Theorem 148](148-seed-chain-with-cut-off-source.md)).

## Statement

**Theorem 149.** Let $p=\tfrac12$. Let $\mathcal F$ have central point $x$ and exactly five non-central points $s,c,y,h,z$ such that

- **(J1)** $s$ has no loop, $c\not\to s$, and every other point has an arrow to $s$; so $N_s=\{s,c\}$;
- **(J2)** $y\not\to c$, and every other point ($c$ included) has an arrow to $c$; so $N_c=\{y\}$;
- **(J3)** $h$ is a host for $y$: $h\not\to y$, $h$ has arrows to every other point (itself included), and every point has an arrow to $h$;
- **(J4)** $s\to y$ and $c\to y$; the loop at $y$ is arbitrary;
- **(J5)** $s\not\to z$, every point other than $s$ and $y$ has an arrow to $z$, and $z$ has arrows to $s$, $c$, $h$ and itself;
- **(J6)** at most one of the arrows $y\to z$, $z\to y$ is absent.

Then $\mathcal F$ is present.

So all arrows are fixed except the loop at $y$ and the two arrows between $y$ and $z$: six frames. Let $t\in\{0,1\}$ be the number of absent arrows among $y\to z$, $z\to y$. By [Lemma 38](038-set-equations.md):

$$
N_s=\{s,c\},\quad N_c=\{y\},\quad N_h=N_x=\emptyset,\quad N_y=\{h\}\cup\{y\text{ if }y\text{ has no loop}\}\cup\{z\text{ if }z\not\to y\},\quad N_z=\{s\}\cup\{y\text{ if }y\not\to z\}.
$$

**Corollary 149.** The following five six-point classes, open before, are present at $p=\tfrac12$ ($h=y_1$ in all of them):

| Class | absent arrows | $s$ | $c$ | $y$ | $z$ | $y\to z$ | $z\to y$ | loop at $y$ |
|---|---|---|---|---|---|---|---|---|
| 8251375 | 15 32 33 43 54 55 | $y_3$ | $y_4$ | $y_5$ | $y_2$ | yes | yes | no |
| 8250863 | 15 25 32 33 43 54 55 | $y_3$ | $y_4$ | $y_5$ | $y_2$ | yes | no | no |
| 8254971 | 13 25 32 43 54 55 | $y_5$ | $y_2$ | $y_3$ | $y_4$ | yes | no | yes |
| 4128559 | 15 22 23 42 53 54 55 | $y_2$ | $y_4$ | $y_5$ | $y_3$ | no | yes | no |
| 8371837 | 12 23 24 35 54 55 | $y_5$ | $y_3$ | $y_2$ | $y_4$ | no | yes | yes |

*Proof of the corollary.* The classifier rule `CentralFrames.chainSourcePresent` checks (J1) to (J6) over all labellings. It accepts no frame with four or five points and exactly six six-point classes: the five of the table (OPEN; for each the labelling of the table is the only one) and 8372093 ($t=0$, $y$ with a loop), which was present already (MOMENT). **Q.E.D.**

## Proof

Throughout $L=\log_2n$, "for large $n$" is understood, and $C_0,C_1,\dots$ are absolute constants. $\lambda=\ln\frac78$, $\Phi_1(\gamma)=2+2\ln\gamma-\gamma$ as in [Theorem 64](064-anchor-with-seed.md), and $g(r)=1+\ln r-r$.

### Sizes and configurations

Let $a=\sqrt2$ if $t=0$ and $a=2$ if $t=1$. Let $k$ be the smallest integer with $U:=n2^{-k}\le2aL$, and $c$ the smallest integer with $\mu:=n2^{-c}\le3$. Let $e=\lceil U\rceil$ if $t=0$ and $e=\lceil L\rceil$ if $t=1$, and $\nu=n2^{-k-3t}=U8^{-t}$. So, writing $U=\gamma L$,

$$
aL<U\le2aL,\quad\gamma\in(a,2a],\quad L-\log_2(4aL)<k<L,\quad\tfrac32<\mu\le3,\quad L-2<c<L,\quad L\le e<3L .
$$

A **configuration** is $\omega=(S,C,T,Q)$, four disjoint sets of sizes $k,c,3,e$; $\mathcal U$ is their union ($|\mathcal U|<6L$). Its **forbidden pairs** are

$$
S\to S,\qquad C\to S,\qquad T\to C,\qquad S\to Q,
$$

and in addition $T\to T$ if $y$ has no loop, $Q\to T$ if $z\not\to y$, and $T\to Q$ if $y\not\to z$ (at most one of the last two, as $t\le1$). Its *forbidden arrows* $F_\omega$ are the arrows from $X$ to $Y$ for the forbidden pairs $X\to Y$ (loops included); $|F_\omega|=F:=k^{2}+ck+3c+ke+9\,[\text{no loop}]+3e\,t$. Let $H_\omega$ be the event:

- (f) no forbidden arrow is present;
- (d1) every point outside $S\cup C$ sends an arrow into $S$;
- (d2) every point outside $T$ sends an arrow into $C$;
- (d3) every point of $S\cup C$, and if $z\to y$ every point of $Q$, sends an arrow into $T$;
- (d4) if $y$ has a loop: every point of $T$ sends an arrow into $T$;
- (q1) every point $u\notin\mathcal U$ receives an arrow from $S$, or sends one into $T$ (only if $z\not\to y$), or receives one from $T$ (only if $y\not\to z$);
- (q2) every point outside $S$, and outside $T$ if $y\not\to z$, sends an arrow into $Q$.

Call a point $u\notin S\cup C\cup T$ a *pool point* of $(S,T)$ if no point of $S$ has an arrow to $u$ and, if $z\not\to y$, $u$ has no arrow into $T$, and, if $y\not\to z$, no point of $T$ has an arrow to $u$. By (f) and (q1), **$Q$ is the set of pool points**.

**$S$ determines the configuration.** If $H_\omega$ holds, then $C=Z(S)\setminus S$ by (f), (d1); $T=Z(C)$ by (f), (d2); and $Q$ is the set of pool points of $(S,T)$. So for every $k$-set $S$ at most one configuration with first set $S$ has $H_\omega$. Let $W$ be the number of configurations with $H_\omega$.

**The probability.** The requirements concern disjoint sets of arrows: (f) the arrows of $F_\omega$; (d1) arrows into $S$ from outside $S\cup C$; (d2) arrows into $C$ from outside $T$; (d3) arrows from $S\cup C$ (and $Q$ if $z\to y$; then $Q\to T$ is not forbidden) into $T$; (d4) $T\times T$ (only if $T\to T$ is not forbidden); (q1) for each $u\notin\mathcal U$, the arrows $S\to u$, $u\to T$, $T\to u$; (q2) arrows into $Q$ from outside $S$ (and $T$). (The arrows into $T$ in (d3), (d4), (q1) start in $S\cup C\cup Q$, in $T$, and outside $\mathcal U$; the arrows from $S$ and $T$ in (q1) end outside $\mathcal U$, those in (f) inside.) With $r=k+c+e\,[z\to y]+3\,[\text{loop}]$, the number of points with a requirement (d3) or (d4),

$$
\pi:=P(H_\omega)=2^{-F}\big(\tfrac78\big)^{r}(1-2^{-k})^{n-k-c}(1-2^{-c})^{n-3}(1-2^{-k-3t})^{n-|\mathcal U|}(1-2^{-e})^{n-k-3[y\not\to z]},
$$

and $E[W]=N\pi$, $N=n!/(k!\,c!\,3!\,e!\,(n-|\mathcal U|)!)$.

### A configuration gives a partition

Let $E_*$ be the event that for every set $T_0$ of three points and every point $w$, $w$ has at least $10L$ successors in $Z(T_0)\setminus T_0$ and at least $10L$ successors outside $Z(T_0)\cup T_0$. For fixed $T_0$, $w$ and $u\notin T_0\cup\{w\}$, "$w\to u$ and $u\not\to T_0$" and "$w\to u$ and $u\to T_0$" have probabilities $\frac1{16}$ and $\frac7{16}$ and depend on the arrows $w\to u$, $u\to T_0$, which are different for different $u$. By Chernoff's bound and a union bound over $n^{4}$ choices, $P(\neg E_*)\le n^{4}e^{-n/200}$.

Suppose $E_*$ and $H_\omega$. Put

$$
P_s=S,\quad P_c=C,\quad P_y=T,\quad P_z=Q,\quad P_h=Z(T)\setminus(T\cup Q),\quad A=P_x=V\setminus(\mathcal U\cup Z(T)).
$$

By (d3), $S\cup C$ is disjoint from $Z(T)$, so these six sets are disjoint and cover all points. Every point $w$ has at least $10L-e>0$ successors in $P_h$ and at least $10L-|S\cup C\cup Q|>0$ in $A$; so $Z(P_h)=Z(A)=\emptyset$. Then:

- $Z(S)=S\cup C$ by (f) and (d1); $Z(C)=T$ by (f) and (d2);
- $Z(T)=P_h\cup T\cup Q$, where $T$ is there iff $y$ has no loop ((f) or (d4)), $Q$ iff $z\not\to y$ ((f) or (d3)), and $S$, $C$ are not there (d3), $A$ by definition; this is $\bigcup_{u\in N_y}P_u$;
- $Z(Q)=S$, together with $T$ if $y\not\to z$, by (f) and (q2); this is $\bigcup_{u\in N_z}P_u$.

By Lemma 38 this is an $\mathcal F$-partition. So it suffices to show $P(W=0)\to0$.

### The expected number

$N\ge\frac12n^{k+c+3+e}/(k!\,c!\,3!\,e!)$, and $n^{k}2^{-k^{2}}=U^{k}$, $n^{c}2^{-ck}=U^{c}$, $n^{3}2^{-3c}=\mu^{3}$, $n^{e}2^{-ke-3te}=\nu^{e}$. With $(1-x)^{n}\ge e^{-nx-nx^{2}}$, $(1-2^{-c})^{n}\ge e^{-4}$, $(1-2^{-e})^{n}\ge e^{-2}$:

$$
E[W]\ge C_0\,\frac{U^{k}}{k!}\cdot\frac{U^{c}}{c!}e^{-U}\cdot\mu^{3}\,2^{-9}\cdot\big(\tfrac78\big)^{k+c+3+e[z\to y]}\cdot\frac{\nu^{e}}{e!}e^{-\nu}.
$$

As in Theorem 64: $U^{k}/k!\ge(eU/k)^{k}/(e\sqrt k)\ge(e\gamma)^{k}/(e\sqrt k)\ge L^{-C}(e\gamma)^{L}$, because $k<L$, $L-k<\log_2(4aL)+1$ and $e\gamma>1$; and $U^{c}/c!\ge L^{-C}(e\gamma)^{L}$ because $L-2<c<L$. For $t=0$, $\nu^{e}e^{-\nu}/e!$ with $\nu=U$, $e=\lceil U\rceil$ is at least $1/(4e\sqrt{U+1})$. For $t=1$, $\nu=U/8\in(L/4,L/2]$ and $e=\lceil L\rceil$: $\nu^{e}e^{-\nu}/e!\ge(e\nu/e)^{e}e^{-\nu}/(e\sqrt e)\ge L^{-C}\exp\big(L\,g(\gamma/8)\big)$. Altogether $E[W]\ge L^{-C_1}e^{L\,F(\gamma)}$ with

| case | $F(\gamma)$ | window | minimum of $F$ |
|---|---|---|---|
| $t=0$ | $\Phi_1(\gamma)+(2+\gamma)\lambda$ | $(\sqrt2,2\sqrt2]$ | $0.606$ (at $2\sqrt2$; $0.823$ at $\sqrt2$) |
| $t=1$, $z\not\to y$ | $\Phi_1(\gamma)+2\lambda+g(\gamma/8)$ | $(2,4]$ | $0.312$ (at $4$; $0.483$ at $2$) |
| $t=1$, $y\not\to z$ | $\Phi_1(\gamma)+3\lambda+g(\gamma/8)$ | $(2,4]$ | $0.179$ (at $4$; $0.349$ at $2$) |

(each $F$ is concave, so the minimum is at an end of the window; `scripts/thm148_exponent.py` prints these numbers). For $t=0$ the term $\gamma\lambda$ is (d3) for the $e\approx\gamma L$ points of $Q$; this is why the window is lower for $t=0$. So

$$
E[W]\ge e^{0.17L}\quad\text{for large }n. \tag{1}
$$

### The second moment

$E[W^{2}]=\sum P(H_\omega\wedge H_{\omega'})$. If the first sets agree, $S=S'$, then $\omega=\omega'$ or the term is $0$; these pairs contribute $E[W]$. For $S\ne S'$ let $i=|S\cap S'|$, $m=k-i\ge1$, and $\varepsilon=10^{-3}$. For two configurations write $x_{XY'}=|X\cap Y'|$ for the sixteen cells ($X\in\{S,C,T,Q\}$, $Y'\in\{S',C',T',Q'\}$), $a$ for the sum of the fifteen cells other than $x_{SS'}=i$, and $\Lambda=|F_\omega\cap F_{\omega'}|$. Three ranges.

**Range I: $i\le\varepsilon L$.** Let $D=\mathcal U\cup\mathcal U'$ ($|D|<12L$). Keep of $H_\omega\wedge H_{\omega'}$ only:

- (f) for $\omega$ and for $\omega'$: $2F-\Lambda$ arrows, all inside $D$, all prescribed absent (so the two prescriptions never conflict);
- for every $u\in D$: its requirements (d3), (d4) for $\omega$ and for $\omega'$ (when they apply to $u$). These concern arrows from $u$ into $T\cup T'$;
- for every $u\notin D$: its requirements for $\omega$, $E_u=$ (d1) $\wedge$ (d2) $\wedge$ (q1) $\wedge$ (q2), and those for $\omega'$, $E'_u$. These concern arrows with one end $u\notin D$.

The three kinds concern disjoint sets of arrows. Condition on (f) for both. For $u\in D$ with a requirement for $\omega$ only, it asks that one of the at most three arrows from $u$ into $T$ that (f) leaves free be present: probability at most $\frac78$. For $u$ with requirements for both, the probability is at most $\frac78=(\frac78)^{2}\cdot\frac87$. Such $u$ lie in $\mathcal U\cap\mathcal U'$, which has $i+a$ points. Different $u$ involve different arrows. So the second kind has conditional probability at most $(\frac78)^{2r}(\frac87)^{i+a}$.

For $u\notin D$, $e_0:=P(E_u)=(1-2^{-k})(1-2^{-c})(1-2^{-k-3t})(1-2^{-e})=P(E'_u)\ge1-9L/n$, and, as in (2) of Theorem 64, $P(E_u\wedge E'_u)\le e_0^{2}\big(1+4P(\neg E_u\wedge\neg E'_u)\big)$. If both fail, then for some failing parts: "no arrow into $X\cup X'$" with $X\in\{S,C,Q\}$, $X'\in\{S',C',Q'\}$ (probability $2^{-|X\cup X'|}$); or $u$ is a pool point of $\omega$ and sends no arrow into $X'$ (at most $2^{-k-|X'|}$, as the arrows $S\to u$ are not among $u\to X'$), or the same with the roles exchanged; or $u$ is a pool point of both (at most $2^{-|S\cup S'|}$). With $n2^{-|X|}\le2aL$ for each of $X=S,C,Q$, $n2^{-|X\cup X'|}\le2aL\,2^{-(|X'|-|X\cap X'|)}$; the pool terms give $n2^{-k-|X'|}=U2^{-|X'|}=O(L^{2}/n)$ and $n2^{-|S\cup S'|}=U2^{-(k-i)}\le n^{-0.9}$. Put $\Delta=\exp(4n\sum)$ over these at most $16$ terms. Say that the pair has a *large overlap* if $|X\cap X'|>|X'|-2\log_2L$ for some $X\in\{S,C,Q\}$, $X'\in\{S',C',Q'\}$. Then $\Delta\le e^{C_2L}$ always, and $\Delta\le e^{C_2/L}$ without a large overlap.

Since $\pi\ge2^{-F}(\frac78)^{r}e_0^{\,n}$ (every point's factors other than (d3), (d4) multiply to at least $e_0$) and $e_0^{-2|D|}=1+o(1)$:

$$
P(H_\omega\wedge H_{\omega'})\le(1+o(1))\,\pi^{2}\,2^{\Lambda}\big(\tfrac87\big)^{i+a}\Delta. \tag{2}
$$

*The number $\Lambda$.* $\Lambda=\sum x_{XX'}x_{YY'}$ over the pairs of a forbidden pair $X\to Y$ of $\omega$ and a forbidden pair $X'\to Y'$ of $\omega'$ (at most $6\times6$). Call a cell in the row of $T$ or the column of $T'$ a *$T$-cell* (each is at most $3$). The nine products of pairs not involving $T$ or $T'$ are

$$
i^{2},\quad i\,x_{SC'},\quad i\,x_{SQ'},\quad i\,x_{CS'},\quad i\,x_{CC'},\quad i\,x_{QS'},\quad i\,x_{QQ'},\quad x_{CS'}x_{SQ'},\quad x_{SC'}x_{QS'}
$$

(from $(S{\to}S,S'{\to}S')$, $(S{\to}S,C'{\to}S')$, $(S{\to}S,S'{\to}Q')$, $(C{\to}S,S'{\to}S')$, $(C{\to}S,C'{\to}S')$, $(S{\to}Q,S'{\to}S')$, $(S{\to}Q,S'{\to}Q')$, $(C{\to}S,S'{\to}Q')$, $(S{\to}Q,C'{\to}S')$). Every other product contains a $T$-cell and does not contain $i$ (the cell $S\cap S'$ appears only when both pairs begin in $S$, $S'$ or both end in $S$, $S'$, and then neither involves $T$); so each of these at most $27$ products is at most $3a$. The two cross products are at most $\frac L2$ times the sum of their factors ($xy\le L\min(x,y)$ for $x,y\le k<L$), and their four cells are different. Hence

$$
\Lambda\le i^{2}+i\,a+\big(\tfrac L2+81\big)a. \tag{3}
$$

*Counting.* Fix $\omega$ and the sixteen cells. The points of $\omega'$ in $\mathcal U$ can be chosen in at most $(3L)^{i+a}$ ways, the others in at most $n^{k+c+3+e-i-a}/((k-a_{S'})!\cdots)$ ways, where $a_{S'}$ is the number of points of $S'$ in $\mathcal U$; and $k!/(k-a_{S'})!\le(3L)^{a_{S'}}$ etc. So there are at most $(1+o(1))N(9L^{2}/n)^{i+a}$ such $\omega'$.

*Summing.* By (2), (3) and the count, the pairs with given cells contribute, relative to $E[W]^{2}$, at most

$$
(1+o(1))\,\Delta\,\Big(\frac{11L^{2}2^{i}}n\Big)^{i}\Big(\frac{11L^{2}2^{\,i+L/2+81}}n\Big)^{a}\le(1+o(1))\,\Delta\,\big(11L^{2}n^{\varepsilon-1}\big)^{i}\big(C_3L^{2}n^{\varepsilon-1/2}\big)^{a}.
$$

There are at most $(a+1)^{15}$ patterns of cells with a given $a$. Without a large overlap the sum over $i\ge0$, $a\ge0$ is $1+o(1)$ (the term $i=a=0$ is at most $\Delta\le e^{C_2/L}$). A large overlap cannot be $S\cap S'$ (as $i\le\varepsilon L<k-2\log_2L$), so then $a>L/2$, and these pairs contribute at most $e^{C_2L}\sum_{a>L/2}(a+1)^{15}(C_3L^{2}n^{\varepsilon-1/2})^{a}\to0$. So range I contributes at most $(1+o(1))E[W]^{2}$.

**Range II: $\varepsilon L<i\le L/2$.** For given $S,S'$ at most one pair $(\omega,\omega')$ has $H_\omega\wedge H_{\omega'}$, and only if both $S$ and $S'$ are independent. So the contribution is at most $E[I]^{2}h_i2^{i^{2}}$, summed over $i$, where $I$ is the number of independent $k$-sets and $h_i$ is as in [Lemma 47](047-pairs-of-independent-sets.md). Lemma 47 (a) (which uses only $k\le L$) gives $h_i2^{i^{2}}\le(2L^{2}/\sqrt n)^{i}$. Since $E[I]\le U^{k}/k!\le e^{U}\le n^{6}$ and $E[W]\ge1$, the contribution relative to $E[W]^{2}$ is at most $2n^{12}(2L^{2}/\sqrt n)^{\varepsilon L}\to0$.

**Range III: $i>L/2$, $S'\ne S$** (so $1\le m<L/2$). Fix $\omega$ and $S'$. For the given $S'$ at most one $\omega'$ has $H_{\omega'}$, so the sum over these $\omega'$ is at most $P(H_\omega\wedge S'\text{ independent})$. The *new* points $S'\setminus S$ ($m$ of them) lie in $C$ ($a_C$ of them), $Q$ ($a_Q$), $T$ ($a_T\le3$), or outside $\mathcal U$. Let $H^{-}_\omega$ be $H_\omega$ without all requirements of the new points, without (d2) for the old points $S\cap S'$, and, if $a_T\ge1$, without (d3) for the old points. Every requirement of a point has probability at least $\frac78$ ((d3), (d4); a point has at most one of them) or at least $1-9L/n$ (the others), so

$$
P(H^{-}_\omega)\le(1+o(1))\,\big(\tfrac87\big)^{m+i[a_T\ge1]}\,\pi .
$$

The requirements left in $H^{-}_\omega$ concern no arrow of $S'\times S'$ outside $F_\omega$: (d1), (d2), (q1), (q2) are left only for points outside $S'$, and the arrows $S\to u$, $T\to u$ of (q1) end outside $S'$; (d3) is left for old points only if $T\cap S'=\emptyset$, and then its arrows end in $T$, outside $S'$; (d4) is left only for points of $T\setminus S'$. "$S'$ independent" prescribes the $k^{2}$ arrows of $S'\times S'$, of which those in $F_\omega$ are prescribed by (f) as well. So

$$
P(H^{-}_\omega\wedge S'\text{ independent})=P(H^{-}_\omega)\,2^{-k^{2}+|F_\omega\cap(S'\times S')|},\qquad|F_\omega\cap(S'\times S')|\le i^{2}+i(a_C+a_Q)+15m,
$$

where the $i^{2}$, $ia_C$, $ia_Q$ come from $S\to S$, $C\to S$, $S\to Q$, and the pairs with $T$ give at most $a_T(a_C+a_T+2a_Q)\le15m$. With $k^{2}-i^{2}=m(2k-m)$: the number of $S'$ with given $a_C,a_Q,a_T$ is at most $k^{m}c^{a_C}e^{a_Q}3^{a_T}n^{m-a_C-a_Q-a_T}$, and since $2^{i}\le2^{k}=n/U$, $c\,2^{i}/n\le c/U\le1$, $e\,2^{i}/n\le e/U\le2$, and $3(\frac87)^{i}/n\le1$. So, summing over $S'$ (at most $(m+1)^{3}\le8^{m}$ patterns),

$$
\sum_{S'}P(H_\omega\wedge S'\text{ indep.})\le(1+o(1))\,\pi\,\big(C_4\,k\,n\,2^{-2k}2^{m}\big)^{m}=(1+o(1))\,\pi\,\Big(\frac{C_4kU^{2}2^{m}}n\Big)^{m}\le\pi\Big(\frac{C_5L^{3}2^{m}}n\Big)^{m}.
$$

Summing over $\omega$ and $1\le m<L/2$ (with $2^{m}\le\sqrt n$ for $m\ge2$): range III contributes at most $E[W]\cdot C_6L^{6}/n=o(E[W]^{2})$.

**Conclusion.** $E[W^{2}]\le(1+o(1))E[W]^{2}+E[W]$; with (1) and Chebyshev's inequality $P(W=0)\to0$, and with $P(\neg E_*)\to0$ the theorem follows. **Q.E.D.**

## Remarks and checks

- **How fully this is written out.** In full, except for the step $P(E_u\wedge E'_u)\le e_0^{2}(1+4P(\neg E_u\wedge\neg E'_u))$ and the bound on $\Delta$, taken from (2) of [Theorem 64](064-anchor-with-seed.md) (there with two requirements per point, here with four, one of which, (q1), is a pool condition as in range I of [Theorem 107](107-anchor-seed-source.md)), and Lemma 47 (a). The three ranges are those of Theorem 107 without its range IV (here $S$ determines everything, there $S$ and the anchor $v$ did). The cross terms $x_{CS'}x_{SQ'}+x_{SC'}x_{QS'}$ in (3) are those of Theorem 107; they are why range I is restricted to $i\le\varepsilon L$.
- **Why $|T|=3$.** (d3) costs $\frac78$ per point of $S\cup C$ (and of $Q$ if $z\to y$): $2\lambda=-0.267$ per $L$. With $|T|=1$ it would cost $2\ln\frac12$ and the exponent would be $0$ at best (the anchor's factor $\ln2$ of Theorem 64 is lost because $T=Z(C)$ is determined); with $|T|=2$, $(\frac34)^{2L}$; with $|T|$ about $2\log_2L$ as in Theorem 125 it is free, but for $t=1$ the pool has mean $U2^{-|T|}$, which must stay of order $L$. $|T|=3$ is the best fixed size for $y\not\to z$ and close to it in the other cases.
- **The exact expected number** (`scripts/thm149_expected.py`, the formula for $\pi$ above with the sizes of the proof, 64 positions per unit of $L$). Minimum and maximum of $\ln E[W]$ over $L_0\le L<L_0+1$, and the size from which $\ln E[W]>0$ at every grid position (checked up to $L=1000$):

  | class | $L_0=80$ | $L_0=160$ | $L_0=320$ | $L_0=640$ | $>0$ from |
  |---|---|---|---|---|---|
  | 8251375 | $22.8$ / $49.0$ | $69.5$ / $116.5$ | $164.6$ / $254.0$ | $356.8$ / $530.5$ | $L\approx40$ |
  | 8250863 | $-5.6$ / $22.1$ | $17.2$ / $68.0$ | $65.0$ / $161.5$ | $162.8$ / $350.4$ | $L\approx99$ |
  | 8254971 | $0.2$ / $27.9$ | $23.1$ / $73.8$ | $70.9$ / $167.3$ | $168.6$ / $356.2$ | $L\approx79$ |
  | 4128559 | $-16.4$ / $11.3$ | $-4.3$ / $46.5$ | $22.2$ / $118.6$ | $77.2$ / $264.8$ | $L\approx188$ |
  | 8371837 | $-10.6$ / $17.1$ | $1.6$ / $52.3$ | $28.0$ / $124.5$ | $83.0$ / $270.6$ | $L\approx149$ |

  The ratio $\min\ln E[W]/L_0$ at $L_0=640$ is $0.56,0.25,0.26,0.12,0.13$, approaching the minima $0.606$, $0.312$, $0.312$, $0.179$, $0.179$ of the table above slowly. The theorem is asymptotic; at practical sizes ($L\le40$) the configurations of the proof are rare, and no simulation was attempted.
- **Optimised sizes.** With $k,c,e$ chosen freely at each $n$ (`scripts/thm149_optimised.py`, which also allows $|T|=2$) the expected number is larger; for example for 4128559 with $|T|=3$ the maximum over $k,c,e$ is at least $-2.25$ at every position of $80\le L<81$ and at least $18.6$ at every position of $160\le L<161$ (against $-16.4$ and $-4.3$ with the sizes of the proof).
- **Things a referee should check hardest.** (a) Range I: the conditioning argument for the requirements (d3), (d4) of the points of $D$ (they have probability $\frac78$, not $1-o(1)$, so they cannot be dropped, and $T$ or $T'$ may meet the other configuration); (b) the bound (3), in particular that $i$ never meets a $T$-cell; (c) range III, the requirements dropped for the old points when a new point lies in $T$, and the claim that the remaining requirements avoid $S'\times S'$; (d) that $E_*$ is enough for $Z(P_h)=Z(A)=\emptyset$ although $P_h$ and $A$ are defined from $T$ (the event is uniform over all $3$-sets).
- **Precisions from the check.** $|T|=3$ works in all three cases and is the best fixed size only for $y\not\to z$; for $z\not\to y$ the size $2$, and for $t=0$ a larger $T$, would give more margin. The thresholds of the exact table, evaluated at both sides of every step of the sizes, are $L\approx39.8$, $98.6$, $79.3$, $187.6$, $149.2$ (a grid of $1/64$ in $L$ gives $39.8$, $96.6$, $77.3$, $181.5$, $143.2$; it misses the dips just before a step). The factor $(7/8)^{k+c+3+e[z\to y]}$ of the first moment is a lower bound, whatever the loop at $y$.
- Checked by a second AI session, not reviewed by a person. It found no mathematical error or gap; it built the six frames of the hypotheses itself, checked that $S$ determines the configuration, the disjointness of the requirement families, the conditioning for the requirements of probability $7/8$ (also when $T$ meets the other configuration), the bound on $\Lambda$ (tested by brute force on about 20,000 pairs), all ranges of the second moment (no fourth range is needed, since $S$ alone determines the configuration) and every Lemma 38 equation, and recomputed the expected numbers. No absence rule of the classifier holds for the five classes.

- *Worst sizes rechecked, December 2026:* the numbers in the remarks that depend on the size of $n$ were recomputed exactly on both sides of every step of the integer sizes (between steps the logarithm of the expected number is concave in $L$; for the sums over all sizes, on 128 to 400 positions per period with local refinement), instead of on a grid; the corrected values are above. No proof uses them.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: the first moment (the three exponents are concave, minima $0.606$, $0.312$, $0.179$); $S$ determines the configuration; range I with the requirements (d3), (d4) of probability at most $\frac78$ kept and evaluated given (f) for both configurations, at a cost $(8/7)^{i+a}$ carried into the sum; bound (3) (tested on 60,000 pairs); ranges II and III ($6m$ would do for $15m$); the event $E_*$ is used exactly as stated. Precision: in range I, "the three kinds concern disjoint sets of arrows" is not literally true (an arrow of (d3) for $\omega$ can lie in $F_{\omega'}$); the second and third kinds do, and the second is evaluated given (f), which is what the next sentence does.
- *Lean: partly verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S149`, `S149_8251375` (`Maths/Statements/S149.lean`, `Maths/Random/S149*.lean`): only the case t = 0 with y without a loop, class 8251375, at p = 1/2 (limit only), with |T| = ⌈2 log₂ L⌉ instead of 3 so that the second moment of frame 15831 applies. The four classes with t = 1 are not verified: with |T| = 3 the requirements (d3), (d4) have the constant probability 7/8 and (q1) is a union requirement, and the pair bounds need the conditioning of range I, which the generic Lean second moment does not provide. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: verified in full (24 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S149_t1`, `S149_t1_chi`, `S149_classes` (`Maths/Statements/S149Full.lean`, `Maths/Random/S149T1*.lean`, on the pattern engine with its extension `Maths/Random/PatSMIn.lean` for requirements on configuration points): the case t = 1 under its hypotheses, at p = 1/2, limit only, and the four classes 8250863, 8254971, 4128559, 8371837; with the case t = 0 above, all five classes of the table. |T| = 3 as in the book, with (q1) as a pattern requirement and the constant factors 7/8 of (d3), (d4) kept; c = ⌈L⌉ + 1 (book 3/2 < n2^{−c} ≤ 3); two ranges of pairs, crude constants; the first-moment table and the remarks on the size of T not verified. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
