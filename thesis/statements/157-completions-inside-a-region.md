# Lemma 157: Completions of a core by a subset of its region (second moment over the subsets)

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: p = 1/2. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This is stage 2 of [Theorem 158](158-seed-class-shared-leaf.md) (class 16121695), whose sizes and notation it uses: $L=\log_2n$, $M=L+1$, and the integers $k,c,s,y,a,m$ with $\nu=n2^{-y}=xL$, $x\in(\frac1{\sqrt2},\sqrt2]$, $\mu_2=n2^{-a}=\nu/2$, $\mu_1=n2^{-m}\in(\frac12,1]$, $s=\lceil\frac32L\rceil$. All of $k,c,y,a,m$ lie between $L-\log_2L-2$ and $M$, and $s\le2M$.

**Setting.** Fix disjoint sets $S,C,R$ of points of the random frame with $|S|=k$, $|C|=c$, $|R|=s$, and let $O$ be the set of the other $n_O=n-k-c-s$ points. A **completion** is a triple $\tau=(T,B,V)$ with

$$
T\subseteq R,\ |T|=y;\qquad B\subseteq O,\ |B|=a;\qquad V\subseteq O\setminus B,\ |V|=m .
$$

$H^-_\tau$ is the event that

- (h1) no point of $B$ sends an arrow into $T$, and every point outside $C\cup B$ sends an arrow into $T$;
- (h2) every point outside $C$ sends an arrow into $B$;
- (h3) no point of $B$ sends an arrow into $V$, and every point of $O\setminus(B\cup V)$ receives an arrow from $B$;
- (h4) every point outside $B\cup C$ sends an arrow into $V$.

$Y$ is the number of completions $\tau$ for which $H^-_\tau$ holds. No requirement concerns an arrow that begins in $C$: the arrows of $H^-_\tau$ are arrows from points outside $C$ into $T\cup B\cup V$ and arrows from $B$ into $O$.

**Lemma 157.** With the sizes of Theorem 158, for large $n$ (uniformly in the choice of $S,C,R$):

- (a) $E[Y]\ge e^{0.12L}$;
- (b) $E[Y^{2}]\le(1+o(1))\,E[Y]^{2}$.

### The probability of one completion and the expected number

The forbidden arrows of $\tau$ are those from $B$ to $T\cup V$, $F_2=ay+am$ in number. The requirements of (h1), (h2), (h4) and the forbidden part of (h3) concern arrows that end in $T$, $B$, $V$ respectively, (h4) only arrows that begin outside $B$; the positive part of (h3) concerns the arrows from $B$ to $O\setminus(B\cup V)$, which end outside $T\cup B\cup V$. So all requirements concern disjoint sets of independent arrows, and

$$
\pi_2:=P(H^-_\tau)=2^{-F_2}\,(1-2^{-y})^{\,n-c-a}\,(1-2^{-a})^{\,n-c}\,(1-2^{-a})^{\,n_O-a-m}\,(1-2^{-m})^{\,n-c-a}
$$

exactly. For a point $v$ write $p_v$ for the probability of its own requirements (an arrow from $v$ into each of the sets among $T,B,V$ it must reach, and for $v\in O\setminus(B\cup V)$ an arrow from $B$ to $v$); then $\pi_2=2^{-F_2}\prod_vp_v$, and $p_v\ge e_2:=(1-2^{-y})(1-2^{-a})^{2}(1-2^{-m})$, with $1-e_2\le2^{-y}+2\cdot2^{-a}+2^{-m}\le4L/n$. The number of completions is $N_\tau=\binom sy\binom{n_O}a\binom{n_O-a}m$, and $E[Y]=N_\tau\pi_2$.

*(a).* $\binom{n_O}a\binom{n_O-a}m\ge\frac12n^{a+m}/(a!\,m!)$; $n^{a}2^{-ay}=\nu^{a}$ and $n^{m}2^{-am}=\mu_2^{m}$; and each factor $(1-2^{-j})^{n'}$ of $\pi_2$ is at least $\frac12e^{-n'2^{-j}}$. So

$$
E[Y]\ge C_0\binom sy\frac{\nu^{a}}{a!}\frac{\mu_2^{m}}{m!}e^{-\nu-2\mu_2-\mu_1}.
$$

- $\ln\frac{\nu^a}{a!}\ge a(1+\ln\frac\nu a)-\ln(e\sqrt a)\ge a(1+\ln x)-C\log L\ge L(1+\ln x)-C\log L$, since $a\le L$, $1+\ln x>0$ and $a\ge L-\log_2L-2$.
- $\ln\frac{\mu_2^m}{m!}\ge m(1+\ln\frac{\mu_2}m)-\ln(e\sqrt m)\ge L(1+\ln\frac x2)-C\log L$, since $L\le m\le L+1$ and $s\mapsto s(1+\ln(\mu_2/s))$ is decreasing for $s>\mu_2$.
- $\binom sy\ge\binom s{\lceil L\rceil}\,4^{-(\lceil L\rceil-y)}$, because $\binom s{j-1}/\binom sj=j/(s-j+1)\ge\frac14$ for $\frac L2\le j\le L+1$; and $\lceil L\rceil-y\le\log_2L+3$. By Stirling, $\ln\binom{\lceil 3L/2\rceil}{\lceil L\rceil}\ge L\,H(\tfrac32)-C\log L$ with $H(\sigma)=\sigma\ln\sigma-(\sigma-1)\ln(\sigma-1)$, $H(\frac32)=0.95477$.

So $\ln E[Y]\ge L\,T_2(x)-C_1\log L$ with

$$
T_2(x)=H(\tfrac32)+(1+\ln x-x)+(1+\ln\tfrac x2-x).
$$

$T_2$ is concave, so on $(\frac1{\sqrt2},\sqrt2]$ its minimum is at an end point: $T_2(\frac1{\sqrt2})=0.1544$, $T_2(\sqrt2)=0.1263$. This proves (a).

### The second moment

$E[Y^{2}]=\sum_{\tau,\tau'}P(H^-_\tau\wedge H^-_{\tau'})$. For a pair write $j=|T\cap T'|$ and $d=y-j$, and let $D=\lceil2\log_2L\rceil$.

**$T$ determines the completion.** If $H^-_\tau$ holds, then $B=Z(T)\setminus C$ by (h1) (a point outside $C$ lies in $Z(T)$ exactly when it is in $B$), and $V=\{w\in O\setminus B:\text{ no arrow from }B\text{ to }w\}$ by (h3). So for a fixed $T'$ the events $H^-_{(T',B',V')}$ exclude each other.

**$d<D$ (close pairs).** For fixed $\tau$, by the exclusion just proved,

$$
\sum_{\tau':\,d<D}P(H^-_\tau\wedge H^-_{\tau'})\le P(H^-_\tau)\cdot\#\{T'\subseteq R:\ |T'|=y,\ |T\setminus T'|<D\}\le\pi_2\sum_{d<D}\binom yd\binom{s-y}d\le\pi_2\,D\,(2M^{2})^{D}=\pi_2\,e^{O(\log^{2}L)} .
$$

Summed over $\tau$ this is at most $E[Y]\,e^{O(\log^2L)}=o(E[Y]^{2})$ by (a).

**$d\ge D$ (far pairs).** Fix $\tau$ and $\tau'$ with $d\ge D$, and write $\mathcal U=T\cup B\cup V$, $\mathcal U'=T'\cup B'\cup V'$, and

$$
b=|B\cap B'|,\quad z=|V\cap B'|,\quad u=|B\cap V'|,\quad w=|V\cap V'| .
$$

($T$ and $T'$ lie in $R$, the other four sets in $O$, so these four cells and $j$ are all the overlaps.)

*Coinciding forbidden arrows.* The arrows forbidden for both are those from $B\cap B'$ to $(T\cap T')\cup(V\cap V')$ ($T\cap V'=V\cap T'=\emptyset$), so $\Lambda=b\,(j+w)$.

*One pair.* Keep of $H^-_\tau\wedge H^-_{\tau'}$ the forbidden arrows of both ($2F_2-\Lambda$ arrows, all joining points of $\mathcal U\cup\mathcal U'$) and, for each point $v\notin\mathcal U\cup\mathcal U'\cup C$, its requirements $E_v$ for $\tau$ and $E'_v$ for $\tau'$ (the points of $C$ have none). These concern disjoint sets of arrows (each requirement arrow has exactly one end, $v$, outside $\mathcal U\cup\mathcal U'$). With $P(E_v\wedge E'_v)\le p_vp'_v+P(\neg E_v\wedge\neg E'_v)\le p_vp'_v\,(1+2\delta_v)$, $\delta_v:=P(\neg E_v\wedge\neg E'_v)$, and $\prod_{v\in\mathcal U\cup\mathcal U'\cup C}p_v\ge e_2^{7M}=1-o(1)$:

$$
P(H^-_\tau\wedge H^-_{\tau'})\le(1+o(1))\,\pi_2^{2}\,2^{\Lambda}\exp\Big(2\sum_v\delta_v\Big).
$$

$\neg E_v$ is the union of at most four failures: no arrow from $v$ into $T$, into $B$, into $V$ ($f_T,f_B,f_V$), and no arrow from $B$ to $v$ ($g$). Two failures about arrows from $v$, one for each completion, into sets $X$ and $X'$, have probability $2^{-|X\cup X'|}$; $g\wedge g'$ has probability $2^{-|B\cup B'|}$; a failure about arrows from $v$ and one about arrows into $v$ concern disjoint arrows ($v\notin B\cup B'$) and have probability at most $(4L/n)^{2}$. With $|T\cup T'|=y+d$, $|B\cup B'|=2a-b$, $|B\cup V'|=a+m-u$, $|V\cup B'|=a+m-z$, $|V\cup V'|=2m-w$, and the pairs ($T$ with $B'$ or $V'$, and so on) that have no common points bounded by $2^{-y-a}$ or $2^{-a-m}$,

$$
\sum_v\delta_v\le\nu2^{-d}+2\mu_22^{\,b-a}+\mu_22^{\,u-m}+\mu_22^{\,z-m}+\mu_12^{\,w-m}+C\frac{L^{2}}n. \tag{1}
$$

*Counting.* Fix $\tau$, $T'$ and the four cells. The set $B'$ has $b$ points in $B$, $z$ in $V$ and $a-b-z$ in $O_1:=O\setminus(B\cup V)$, $|O_1|=n_O-a-m=:n_1$; then $V'$ has $u$ points in $B\setminus B'$, $w$ in $V\setminus B'$ and the rest in $O_1\setminus B'$. Using $\binom{n_1}{a-r}/\binom{n_O}a\le\binom{n_1}{a-r}/\binom{n_1}a\le(a/(n_1-a))^{r}$ and the same for $V'$ (with $n_2:=n_1-2M\ge n-8M$),

$$
\frac{\#(B',V')}{\binom{n_O}a\binom{n_O-a}m}\le\frac{(a^{2}/n_2)^{b}}{b!}\,\frac{(am/n_2)^{z}}{z!}\,\frac{(am/n_2)^{u}}{u!}\,\frac{(m^{2}/n_2)^{w}}{w!}.
$$

*Summing.* $2^{\Lambda}=2^{bj}2^{bw}$ and $2^{j}=2^{y-d}=\frac n\nu2^{-d}\le\frac n{\nu L^{2}}$. So the factor of $b$ is $(a^{2}n/(n_2\nu2^{d}))^{b}/b!\le\beta^{b}/b!$ with $\beta:=2/L$ (as $a\le L$ and $\nu>L/\sqrt2$). Together, for fixed $\tau$ and $T'$ with $d\ge D$,

$$
\frac{\sum_{B',V'}P(H^-_\tau\wedge H^-_{\tau'})}{(1+o(1))\,\pi_2^{2}\binom{n_O}a\binom{n_O-a}m}\le e^{2\nu/L^{2}}\sum_{b,z,u,w\ge0}\frac{\beta^{b}}{b!}\,\frac{\lambda_b^{w}}{w!}\,\frac{\lambda^{z}}{z!}\,\frac{\lambda^{u}}{u!}\,e^{4\mu_22^{b-a}+2\mu_22^{u-m}+2\mu_22^{z-m}+2\mu_12^{w-m}}=:\Phi,
$$

with $\lambda_b=m^{2}2^{b}/n_2$ and $\lambda=am/n_2\le2L^2/n$. We show $\Phi\le1+o(1)$.

- *$b\le L/2$.* Then $4\mu_22^{b-a}\le4\mu_2^{2}/\sqrt n\to0$ (as $2^{a}=n/\mu_2$), and $\lambda_b\le2m^{2}/\sqrt n$. The sum over $w$ is at most $e^{2\mu_12^{-m}}+e^{2\mu_1}(e^{\lambda_b}-1)=1+o(1)$ ($\mu_1\le1$). The sum over $z$: the terms with $z\le m/2$ give at most $e^{2\mu_22^{-m/2}}e^{\lambda}=1+o(1)$, those with $z>m/2$ at most $e^{2\mu_2+\lambda}\lambda^{m/2}\le e^{2L}(2L^{2}/n)^{L/2}\to0$ (as $\mu_2\le L/\sqrt2$). The same for $u$. The sum over $b\le L/2$ of $\beta^b/b!$ is at most $e^{\beta}=1+o(1)$.
- *$b>L/2$.* Bound the exponentials by $e^{4\mu_2+2\mu_2+2\mu_2+2\mu_1}\le e^{6L+2}$ and $\lambda_b\le m^{2}2^{a}/n_2\le2m^{2}/\mu_2\le6L$ (as $\mu_2>L/(2\sqrt2)$). The sums over $w,z,u$ are then at most $e^{6L}e^{2\lambda}$, so all factors other than $\beta^b/b!$ together are at most $e^{12L+3}$, and $\sum_{b>L/2}\beta^{b}/b!\le2\beta^{L/2}/\lceil L/2\rceil!\le e^{-\frac12L\ln L(1-o(1))}$. The product tends to $0$.

So $\Phi\le1+o(1)$ uniformly in $\tau$ and in $T'$ with $d\ge D$. Since the number of $T'$ is at most $\binom sy$, the far pairs contribute at most $(1+o(1))\,\pi_2^{2}N_\tau^{2}=(1+o(1))E[Y]^{2}$.

With the close pairs, $E[Y^{2}]\le(1+o(1))E[Y]^{2}+E[Y]e^{O(\log^{2}L)}=(1+o(1))E[Y]^{2}$. **Q.E.D.**

## Remarks

- **Why no cost arrows are needed for the close pairs.** In the close pairs of [Theorem 125](125-frame-15831-second-moment.md) and its successors, the new points of the second seed have to pay for themselves, because the number of seeds near a given one is a power of $n$. Here $T'$ ranges over the subsets of the fixed set $R$ of $s\approx\frac32L$ points, so only $e^{O(\log^2L)}$ sets $T'$ differ from $T$ in fewer than $2\log_2L$ points, while $E[Y]$ grows like $e^{\Theta(L)}$. Since $T'$ determines $B'$ and $V'$, these pairs are bounded by their number.
- **Why $d\ge2\log_2L$ suffices for the far pairs.** Two subsets of $R$ always share at least $2y-s\approx\frac L2$ points, so $T\cap T'$ is never small; but the only effects of a large intersection are the term $\nu2^{-d}$ in (1) (points that miss both $T$ and $T'$) and the factor $2^{bj}$ for the points of $B\cap B'$, and both are harmless once $2^{-d}\le L^{-2}$.
- **Where $p=\frac12$ and the sizes are used.** Only in (a) (through $T_2(x)>0$) and in the inequalities $a\le L$, $\nu>L/\sqrt2$, $\mu_1\le1$, $\mu_2\le L$, $s\le2M$. The numbers of (a) are checked in `scripts/thm158_expected.py` (see Theorem 158).

- **Precisions from the check.** $T_2(\sqrt2)=0.12634$, so the bound is $T_2\ge0.1263$. In the one-pair bound the factor of both configurations is $\prod(p_vp'_v)\ge e_2^{14M}$ (not $e_2^{7M}$), still $1-o(1)$. The sum over $b>L/2$ is in fact about $e^{-L\ln L}$.
- Checked by a second AI session, not reviewed by a person. It found no error: it checked $\pi_2$, that $T$ determines its completion (so the close pairs are bounded by their number), $\Lambda=b(j+w)$, each term of the bound on $\sum\delta_v$, the counting ratios and both cases of $b$, and the independence of the events from the core event.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: $\pi_2$ is exact; $T$ determines $(B,V)$, so the events for a fixed $T'$ are exclusive and the close pairs are bounded by their number, with $E[Y]e^{O(\log^2L)}=o(E[Y]^2)$; $\Lambda=b(j+w)$; each term of (1); both cases of $b$. (In (a), $s/2<y\le\lceil L\rceil$ gives $\binom sy\ge\binom s{\lceil L\rceil}$ directly.)
- *Lean: verified (23 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.s158_stage2` (`Maths/Random/S158Y.lean` with `S158Y{Pair,Sum,Moment,First,Phi}.lean`): the lemma in the form Theorem 158 uses, at p = 1/2, uniformly over the cores, with s = ⌈8L/5⌉ instead of ⌈3L/2⌉; deviations in the file's docstring. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
