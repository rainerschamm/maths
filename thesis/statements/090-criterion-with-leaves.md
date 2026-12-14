# Theorem 90: The first-moment criterion with leaves

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: every p, with a hypothesis that depends on $p$; the classifier uses $p=\tfrac12$. First needed for the six-point frames ([six-point-frames.md](../six-point-frames.md)). [Index and notation](README.md).*

This extends the last part of [Theorem 88](088-first-moment-criterion.md). There, every small cluster outside the cycles of absent arrows had to be a pendant or have two absent arrows to forced clusters. Here a cluster may also hang on a cycle by a single absent arrow (a *leaf*), at a cost that is a power of $n$ and that the other clusters must outweigh. The definitions of Theorem 88 are used: $S$, $G$, excluded, forced points $R_S$, crudely bounded, cycles of absent arrows, the notation of its proof.

## Definition

$S$ is *sharply bounded with leaves* (for the given $p$) if it is not excluded and the following can be chosen.

- A set $R_0\subseteq R_S$, the *core*, that is a disjoint union of *cycles of absent arrows*: a single point without a loop; or two points with no arrow between them in either direction; or $r\ge3$ points $t_1,\dots,t_r$ such that for each $i$ (with $t_{r+1}=t_1$) at least one of the arrows $t_i\to t_{i+1}$, $t_{i+1}\to t_i$ is absent.
- For every point $u\in S\setminus R_0$ a *role*:
  - *leaf* of a core point $\alpha(u)$, with $u\not\to\alpha(u)$ or $\alpha(u)\not\to u$;
  - *pendant* of a forced point $\alpha(u)\notin R_0$, $\alpha(u)\ne u$, with $u\not\to\alpha(u)$ or $\alpha(u)\not\to u$; different pendants have different points $\alpha(u)$, and no pendant returns to itself under $\alpha$;
  - *paid*.

  For a leaf or pendant, one absent ordered pair between $u$ and $\alpha(u)$ is its *own pair*.
- A way of *giving* some of the other ordered pairs $(c,u)\in S\times S$ with $c\not\to u$, not both in $R_0$, each to one of its ends: a pair may be given to an end that is a leaf; or to an end that is paid, if the other end is forced (for a pair $(u,u)$: if $u$ is forced).

Let $d_u$ be the number of pairs given to a leaf $u$ and $e_u$ the number given to a paid point $u$. Every paid point must have $e_u\ge2$.

*Gains.* For a paid point $u$ let $i_u$ be the number of its *pins*: the forced points $t\ne u$ with $t\to u$. Its gain is

$$
\gamma_u=\min_{k\ge1}\Big(k\,(e_u-1)+i_u\log_{1/q}\frac1{1-q^{k}}\Big)\ \ge\ e_u-1 .
$$

*Costs.* For a core point $t$ let $\Theta_t=\sum q^{d_u}$ over the leaves $u$ of $t$ ($\Theta_t=0$ if it has none). A leaf $u$ is *capped* if $u$ is forced and some forced point is a pendant of $u$. A leaf $u$ is *tied* if $u$ is forced and $q^{\,d_u+m_u}\le\tfrac12$ with $d_u+m_u\ge1$, where $m_u$ is the number of pairs between $u$ and paid points that are given to those paid points. The cost of $t$ is

$$
\delta_t=\begin{cases}0&\text{if }t\text{ has no leaf,}\\[2pt] \log_{1/q}\dfrac1{1-\Theta_t}&\text{if }\Theta_t<1,\\[6pt] \log_{1/q}4&\text{if }t\text{ has exactly one leaf and it is capped,}\\[4pt] \log_{1/q}4-d_u&\text{if }t\text{ has exactly one leaf }u\text{ and it is tied,}\end{cases}
$$

the smallest of the lines that apply; if $t$ has a leaf and none applies, the choice is not allowed.

*Merged leaves.* A core point $t$ with $m\ge2$ leaves $\ell_1,\dots,\ell_m$ may instead be treated as follows, if

- all the $\ell_i$ are forced, and none of them is $\alpha(w)$ for a pendant $w$;
- their own pairs have the same direction: $\ell_i\not\to t$ for all $i$, or $t\not\to\ell_i$ for all $i$;
- no other pair with an end among the $\ell_i$ is given, except in *families*: for a paid point $u$ with $\ell_i\not\to u$ for all $i$, the $m$ pairs $(\ell_i,u)$ may be given to $u$ together; likewise the $m$ pairs $(u,\ell_i)$ if $u\not\to\ell_i$ for all $i$;
- at least $j\ge1$ families are given, and $q^{\,j}\le\tfrac12$.

Then $\delta_t=\log_{1/q}\dfrac{(1+m)^{1+m}}{m^{m}}$, and the points $\ell_i$ are not counted among the pins of any paid point. All leaves of $t$ are merged together; they do not enter $\Theta_t$, and the numbers $d_u$ and $m_u$ are not used for them. The requirement is

$$
\sum_{t\in R_0}\delta_t\ <\ \sum_{u\text{ paid}}\gamma_u. \tag{S}
$$

If there are no leaves, the left side is $0$, the condition says that some point is paid, and $S$ is sharply bounded in the sense of Theorem 88.

## Statement

**Theorem 90.** Let $0<p<1$ and let $\mathcal F$ be a frame with a central point. Suppose that every $S\subsetneq V$ is excluded, crudely bounded, or sharply bounded with leaves for this $p$. Then there are constants $\varepsilon>0$ and $C$, depending on $\mathcal F$ and $p$, with

$$
P(\mathcal G\text{ has an }\mathcal F\text{-partition})\le n^{-\varepsilon}(\log n)^{C}
$$

for all large $n$. In particular $\mathcal F$ is absent for this $p$.

`CentralFrames.criterion(e, true)` checks the hypothesis for $p=\tfrac12$ (classifier status LEAVES for the frames that Theorem 88 does not settle).

## Proof

Sections 1 to 5 of the proof of Theorem 88 are used unchanged: the gap in the sizes, the necessary conditions (N1) to (N3), the excluded sets, the good configurations with $k_t\ge K_1$ and $nx_t\le\tau$ for forced $t$, the bound (3), and the crudely bounded sets. One more necessary condition is needed:

- (N4) For $t,u\in S$ with $t\to u$, every point of $P_t$ has an arrow into $P_u$. This has probability $(1-x_u)^{k_t}$; for different ordered pairs $(t,u)$ the arrows concerned are different, and they are different from those of (N1), which belong to pairs that are not arrows of $\mathcal F$, and from those of (N2), which have an outside point at one end.

It remains to bound the sum over the good configurations for a set $S$ that is sharply bounded with leaves.


Let the core $R_0=\Gamma_1\cup\dots\cup\Gamma_l$, the roles, the own pairs and the given pairs be as in the definition. We use (N1) for: the pairs of the cycles (for a point without a loop the pair $(t,t)$; for two points both pairs; for $r\ge3$ points one absent pair for each $i$); the own pairs; and the given pairs. These are different ordered pairs: the pairs of the cycles lie inside $R_0$, the others do not; an own pair is not given; and two pendants or leaves cannot have the same own pair: a leaf's own pair has one end in $R_0$ and the other end is the leaf itself; a pendant's has no end in $R_0$; and two pendants $u,v$ with the same pair would have $\alpha(u)=v$, $\alpha(v)=u$.

*Bounds for single configurations.* Take a good configuration, so $k_t\ge K_1$ for every forced $t$. Then:

- a pair given to a paid point $u$ has a forced other end $t$ (or is $(u,u)$ with $u$ forced), so its factor $q^{k_uk_t}$ is at most $q^{K_1k_u}$; the $e_u$ pairs of $u$ give at most $q^{e_uK_1k_u}$ (for the pairs whose other end is a tied leaf, and for the pairs of a family of merged leaves, this bound is applied later, in the paragraphs on tied and on merged leaves, where it comes out of the sum over the sizes; the factors of merged leaves in the product below are likewise replaced there);
- by (N4), each pin $t$ of a paid point $u$ gives $(1-x_u)^{k_t}\le(1-q^{k_u})^{K_1}$; the $i_u$ pins give at most $(1-q^{k_u})^{i_uK_1}$;
- a pair given to a leaf $u$ has an other end with at least one point (or is $(u,u)$), so its factor is at most $q^{k_u}$; the $d_u$ pairs of $u$ give at most $q^{d_uk_u}$;
- the own pair of a leaf or pendant $u$ gives $x_{\alpha(u)}^{k_u}$;
- of the factors $e^{-nx_t}$ of (3) of Theorem 88 we keep those of the core points and of the points $\alpha(w)$, $w$ a pendant.

So for a good configuration $P(\mathcal E)$ is at most twice the product of

$$
\prod_{u\text{ paid}}q^{e_uK_1k_u}(1-q^{k_u})^{i_uK_1}\ \prod_{u\text{ leaf}}\big(q^{d_u}x_{\alpha(u)}\big)^{k_u}\ \prod_{w\text{ pendant}}x_{\alpha(w)}^{k_w}e^{-nx_{\alpha(w)}}\ \prod_{i=1}^{l}\Big(\prod_{t\in\Gamma_i}e^{-nx_t}\cdot q^{\sum k_tk_{t'}}\Big),
$$

where the last exponent is the sum over the pairs of the cycle $\Gamma_i$. We multiply by the number $\prod_u\binom n{k_u}$ of configurations with these sizes and sum over the sizes. The bounds above that need a good configuration ($k_t\ge K_1$ for the forced ends of the pairs given to paid points and for the pins, and the factor $2$ of (3) of Theorem 88) have been applied to each term; after that the product no longer contains those sizes in these places. All terms are non-negative, so from here on the sizes of the points outside the core may run over all $k\ge1$ (for a capped leaf and its pendant, and for a tied leaf, we keep $k\ge K_1$).

*The pendants.* As in section 5 of Theorem 88: a pendant $w$ that is not $\alpha(u)$ for another pendant $u$ has its size only in $\binom n{k_w}x_{\alpha(w)}^{k_w}$, and $\sum_{k_w\ge1}\binom n{k_w}x_{\alpha(w)}^{k_w}\le e^{nx_{\alpha(w)}}$ cancels $e^{-nx_{\alpha(w)}}$. Remove $w$ and repeat. (The point $\alpha(w)$ may be paid, a leaf or a pendant; its own factors are not touched.) One exception: for a core point $t$ whose cost is taken from the third line of the definition (capped), with capped leaf $\ell$, we choose one forced pendant $w$ of $\ell$ and do not remove it here; pendants of $w$ are removed as described.

*A tied leaf comes first.* Let $t$ be a core point whose cost is taken from the fourth line of the definition, with the tied leaf $\ell$. For the pairs between $\ell$ and paid points that are given to those paid points we do **not** use the bound $q^{K_1k_u}$ of the list above, but keep the factors $q^{k_\ell k_u}$ themselves; let $m_{\ell u}$ be the number of these pairs between $\ell$ and the paid point $u$, so $\sum_um_{\ell u}=m_\ell$. Fix the sizes of all paid points. The factors that contain $k_\ell$ are then $\binom n{k_\ell}x_t^{k_\ell}$, the pairs given to $\ell$ (at most $q^{d_\ell k_\ell}$), and $\prod_uq^{m_{\ell u}k_uk_\ell}$; with

$$
\theta=q^{\,d_\ell+\sum_um_{\ell u}k_u}\ \le\ q^{\,d_\ell+m_\ell}\le\tfrac12
$$

and $y=nx_t$, the sum over $k_\ell\ge K_1$ is at most $\sum_{k\ge K_1}(\theta y)^{k}/k!=h_{\theta,1}(y)$, the function of [Lemma 89](089-capped-clusters-on-cycles.md). So $t$ is a tied index of that lemma, with a number $\theta$ that depends on the sizes of the paid points; the lemma is uniform in $\theta$, and the cycle of $t$ gets the factor $4^{K}\theta^{K_1}$ for $t$. Now

$$
\theta^{K_1}=q^{d_\ell K_1}\prod_uq^{m_{\ell u}K_1k_u}\le\tau^{d_\ell}n^{-d_\ell}\prod_uq^{m_{\ell u}K_1k_u},
$$

and the factors $q^{m_{\ell u}K_1k_u}$ are exactly the bounds that the list above gives for these pairs. So after the sum over $k_\ell$ and over the sizes of the cycle of $t$, the paid points have the same factors as if the bounds of the list had been used throughout, the cycle of $t$ has contributed at most $L^{C}$ times $4^{K}n^{-d_\ell}\le n^{\delta_t}$ for $t$ (and the factors of its other points), and nothing depends on $k_\ell$ any more. (A pendant of $\ell$ is removed before, as described; pins at $\ell$ use $k_\ell\ge K_1$, which is kept in the sum.) The sums over the paid points follow.

*Merged leaves come first as well.* Let $t$ be a core point whose $m\ge2$ leaves $\ell_1,\dots,\ell_m$ are merged. Here the sum over the configurations is organised differently: instead of the $m$ clusters $P_{\ell_i}$ we sum over their union $Z^{*}$. That is, for given other small clusters and a given set $Z^{*}$ we bound the probability that there is a partition (with all forced clusters of at least $K_1$ points) in which $P_{\ell_1}\cup\dots\cup P_{\ell_m}=Z^{*}$. This event implies:

- $|Z^{*}|\ge mK_1$;
- by the own pairs, which have the same direction: no point of $Z^{*}$ has an arrow into $P_t$ (or none receives one from $P_t$). Probability $x_t^{|Z^{*}|}$;
- for every family given to a paid point $u$: no point of $Z^{*}$ has an arrow into $P_u$ (respectively none receives one from $P_u$), because this holds for the points of every $P_{\ell_i}$. Probability $q^{k_u|Z^{*}|}$ for each family.

These concern different arrows, and no other condition used below mentions the individual sets $P_{\ell_i}$: the leaves $\ell_i$ have no pendants, no further given pairs, and are not used as pins; their factors $e^{-nx_{\ell_i}}$ of (3) are dropped. With the sizes of the paid points fixed, put $\theta=q^{\sum_uj_uk_u}\le q^{\,j}\le\frac12$, where $j_u$ is the number of families given to $u$. The number of sets $Z^{*}$ with $z$ points is at most $n^{z}/z!$, so with $y=nx_t$ the sum over $Z^{*}$ is at most

$$
\sum_{z\ge mK_1}\frac{(\theta y)^{z}}{z!}=h_{\theta,m}(y),
$$

the function of [Lemma 89](089-capped-clusters-on-cycles.md): $t$ is a tied index of multiplicity $m$, and its cycle gets the factor $\kappa_m^{K}\theta^{mK_1}$ for $t$, where $\kappa_m=(1+m)^{1+m}/m^{m}$. As for a tied leaf, $\theta^{mK_1}=\prod_uq^{\,mj_uK_1k_u}$ are exactly the bounds $q^{K_1k_u}$ for the $mj_u$ pairs of the families given to $u$. So the paid points have their factors as in the list, and $t$ has contributed at most $L^{C}\kappa_m^{K}\le L^{C}n^{\delta_t}$.

(Summing over $Z^{*}$ instead of over the clusters $P_{\ell_i}$ is legitimate: the union bound (1) of Theorem 88 may be taken over any family of events that covers the event "an $\mathcal F$-partition with this $j$ and $S$ exists and all forced clusters have at least $K_1$ points"; the bad configurations are treated before, with the clusters themselves.)

*The paid points.* Let $u$ be paid, $e=e_u\ge2$, $i=i_u$, and $\lambda_k=\log_{1/q}\frac1{1-q^{k}}$, so that $(1-q^{k})^{iK_1}=n^{-i\lambda_kK_1/L}\le n^{-i\lambda_k}\tau^{i\lambda_1}$ (as $L-K_1\le\log_{1/q}\tau$ and $\lambda_k\le\lambda_1$). With $nq^{eK_1}\le\tau^{e}/n^{e-1}$,

$$
\sum_{k\ge1}\binom nkq^{eK_1k}(1-q^{k})^{iK_1}\le\tau^{i\lambda_1}\sum_{k\ge1}\tau^{ek}\,n^{-(k(e-1)+i\lambda_k)} .
$$

Every exponent $k(e-1)+i\lambda_k$ is at least $\gamma_u$, and at least $k$. So the terms with $k\le\gamma_u+1$ are at most $\tau^{C}n^{-\gamma_u}$ each, and the later terms decrease geometrically from a term below $n^{-\gamma_u}$. The sum is at most $L^{C}n^{-\gamma_u}$.

*The leaves that are not capped, tied or merged.* For a leaf $u$ of the core point $t$,

$$
\sum_{k\ge1}\binom nk\big(q^{d_u}x_t\big)^{k}\le(1+q^{d_u}x_t)^{n}\le\exp(q^{d_u}nx_t).
$$

The product over the leaves of $t$ is at most $\exp(\Theta_tnx_t)$. Together with the factor $e^{-nx_t}$ of $t$ this leaves $e^{-\rho_tnx_t}$ with $\rho_t=1-\Theta_t\in(0,1]$.

*A capped leaf.* Let $t$ be a core point with the single leaf $\ell$, capped, and $w$ the chosen forced pendant of $\ell$. The factors that contain $k_w$ or $k_\ell$ are $\binom n{k_w}x_\ell^{k_w}$, $e^{-nx_\ell}$, and $\binom n{k_\ell}(q^{d_\ell}x_t)^{k_\ell}\le\binom n{k_\ell}x_t^{k_\ell}$, with $k_w,k_\ell\ge K_1$. Write $v=nx_\ell$ and $y=nx_t\le\tau$ (the bounds for $h$ below are for $y\le\tau$, which is all that Lemma 89 needs, since $k_t\ge K_1$).

First the sum over $k_w$: $e^{-v}\sum_{k\ge K_1}\binom nkx_\ell^{k}\le e^{-v}\sum_{k\ge K_1}v^{k}/k!=:g(k_\ell)$. Always $g\le1$. If $v\le K_1/e^{2}$, the terms decrease by a factor $v/K_1\le\tfrac12$ at least, so $g\le2v^{K_1}/K_1!\le2(ev/K_1)^{K_1}$. Let $k^{*}$ be the least integer $k$ with $nq^{k}\le K_1/e^{2}$. For $k_\ell=k^{*}+j$, $j\ge0$, we get $v\le q^{j}K_1/e^{2}$ and

$$
g(k_\ell)\le2\,e^{-K_1}q^{jK_1}.
$$

Then the sum over $k_\ell$:

$$
h(y):=\sum_{k_\ell\ge K_1}\frac{y^{k_\ell}}{k_\ell!}\,g(k_\ell)\ \le\ \sum_{k\le k^{*}}\frac{y^{k}}{k!}+\frac{y^{k^{*}}}{k^{*}!}\sum_{j\ge1}2e^{-K_1}(yq^{K_1})^{j}\ \le\ 2\sum_{k\le k^{*}}\frac{y^{k}}{k!},
$$

because $yq^{K_1}\le\tau^{2}/n$. So $h(y)\le2e^{y}$; and for $y\ge k^{*}$ the terms $y^{k}/k!$ increase up to $k=k^{*}$, so $h(y)\le2(k^{*}+1)y^{k^{*}}/k^{*}!\le2(k^{*}+1)(ey/k^{*})^{k^{*}}$. This is condition (1) of [Lemma 89](089-capped-clusters-on-cycles.md). Finally $K<k^{*}\le K+c_2$ for a constant $c_2$: $nq^{K}\ge L>K_1/e^{2}$ gives $k^{*}>K$, and $nq^{K+c}<Lq^{c-1}\le K_1/e^{2}$ as soon as $q^{c-1}\le1/(2e^{2})$, because $K_1\ge L/2$. For the point $t$ the factor $e^{-nx_t}$ is thus replaced by $e^{-y}h(y)$: $t$ is a capped index of Lemma 89.

*The cycles.* What remains for the cycle $\Gamma_i$ is

$$
\sum_{(k_t)_{t\in\Gamma_i},\ k_t\ge K_1}\ \prod_{t\in\Gamma_i}\frac{n^{k_t}}{k_t!}\,\phi_t(nx_t)\cdot q^{\sum k_tk_{t'}},
$$

with $\phi_t(u)=e^{-\rho_tu}$ or, for a point with a capped leaf, $\phi_t(u)=e^{-u}h(u)$, or, for a point with a tied leaf or with merged leaves, $\phi_t(u)=e^{-u}h_{\theta,m}(u)$ ($m=1$ for a tied leaf). This is at most the sum of [Lemma 89](089-capped-clusters-on-cycles.md) (which has no upper limit on the sizes; without capped points it is [Lemma 87](087-cycles-of-absent-arrows.md)) with $r=|\Gamma_i|$ and $A=K-K_1$, where $K=\lfloor L-\log_{1/q}L\rfloor$. Here $0\le A\le\log_{1/q}\tau+1\le c_0\log_{1/q}L$ for a constant $c_0$, because $\tau$ is at most a power of $L$ and $\tau\ge L/q$. So the cycle contributes at most a fixed power of $L$ times the product over its points of $\rho_t^{-K}\le n^{\log_{1/q}(1/\rho_t)}$, or $4^{K}\le n^{\log_{1/q}4}$, or $4^{K}\theta^{K_1}$, or $\kappa_m^{K}\theta^{mK_1}$ (both treated above), that is, of $n^{\delta_t}$ and factors that go to the paid points.

*Together.* The sum over the good configurations is at most

$$
L^{C}\cdot n^{\,\sum_{t\in R_0}\delta_t\ -\ \sum_{u\text{ paid}}\gamma_u}
$$

for a constant $C$, and the exponent of $n$ is negative by (S).

The conclusion is as in section 7 of Theorem 88, with $L^{C}n^{-\varepsilon_S}$ in place of $L^{C}/n$ for these sets, where $-\varepsilon_S$ is the exponent just found. **Q.E.D.**

## Remarks

- **What the roles mean.** The gain comes from the *paid* clusters: with $e$ absent arrows to forced clusters, each point of such a cluster costs $n\cdot q^{eK_1}\approx n^{-(e-1)}$. A *leaf* is a cluster with a single absent arrow to a core cluster $t$. Summing over its sizes would cancel the forcing of $t$ completely, as for a pendant, and then nothing would hold the size of $t$. But if the leaf has $d$ further absent arrows, each of its points costs at least $q^{d}$ more, and only the fraction $q^{d}$ of the forcing is cancelled. A core cluster forced with weight $\rho=1-\Theta$ is counted $\rho^{-K}\approx n^{\log_{1/q}(1/\rho)}$ times more often ([Lemma 87](087-cycles-of-absent-arrows.md)); that is the cost $\delta_t$. If the leaf is forced, its own size (at least about $L$) gives another limit, as soon as its points are tied to something by a further absent arrow: its at least $K_1$ points must be found among the points that the core cluster misses, each at a price, and the cost is at most $4^{K}$ (a *tied* leaf; the absent arrows to paid clusters count for the paid clusters as well). If instead a second forced cluster hangs on the leaf (a *chain*), there is a similar limit: the second cluster needs about $L$ points among those that the leaf misses, so the leaf cannot be large, and the cost is at most $4^{K}$ whatever $d$ is ([Lemma 89](089-capped-clusters-on-cycles.md)). A *pin* is a forced cluster $P_t$ with an arrow to a paid cluster $P_u$: all of its about $L$ points must send an arrow into $P_u$. If $P_u$ is a single point this has probability $p^{|P_t|}$, a further factor $1/n$ for $p=\tfrac12$; if $P_u$ has $k$ points, it is $(1-q^{k})^{|P_t|}$. The gain $\gamma_u$ is the best that the two effects give together over all $k$.
- **What it settles.** For frames with at most five points the criterion (for $p=\tfrac12$) holds for 3 (three points), 72 (four points) and 2771 (five points) classes; all of them were already known to be absent. For six points it holds for 286,817 of the 291,251 absent classes; 318 of these are settled by no other theorem, 101 of them already by Theorem 88 and **217 only by this theorem** (status LEAVES). Of the 217, twelve need merged leaves, twenty need tied leaves; without both, 185 would be settled; of those, 74 without pins and 134 without capped leaves. Eighteen of the 217 were known before to be absent at almost all sizes ([Theorem 71](071-almost-absent.md)). *(These counts are for Theorem 90 as first written. With Theorems 108, 109, 110 and 144 the criterion holds for 286,882 six-point classes, and 236 have the status LEAVES; December 2026.)*
- **Example with a leaf: class 1416431** (absent arrows 15 24 25 34 35 43 45 52 53 54 55), $p=\tfrac12$, $S=\{y_2,y_3,y_4,y_5\}$. The forced points are $y_2,y_3,y_4$. The core is the pair $y_3,y_4$ (no arrows between them). $y_2$ has the single absent arrow 24 to the core: it is a leaf of $y_4$. Give it the pair 25, so $\Theta_{y_4}=\tfrac12$ and $\delta_{y_4}=1$. $y_5$ is paid with the five pairs 52, 35, 53, 45, 54 and has no pins; $\gamma_{y_5}=4$. The bound is $n^{-3}$ up to powers of $\log n$; the numerical evaluation of the sum falls like $n^{-3.1}$.
- **Example with a chain and pins: class 3600239** (absent arrows 15 23 33 42 45 53 54 55), $p=\tfrac12$, $S=\{y_2,y_3,y_4,y_5\}$. The forced points are $y_2,y_3,y_4$. The core is $y_3$ (no loop). $y_2$ is a leaf of $y_3$ (absent arrow 23) and $y_4$ is a pendant of $y_2$ (absent arrow 42), so $y_2$ is capped and $\delta_{y_3}=2$. $y_5$ is paid with the three pairs 45, 54, 53, and has the two pins $y_2$ and $y_3$ (arrows 25 and 35): $\gamma_{y_5}=\min_k(2k+2\log_2\frac1{1-2^{-k}})=4$, at $k=1$. The bound is $n^{-2}$ up to powers of $\log n$. The chain alone is frame 221, which is present; the hosted point, which must receive an arrow from every point of two of its clusters and has no arrows to or from the others, makes the frame absent.
- **Example with merged leaves: class 3382511** (absent arrows 15 24 25 34 35 44 45 53 54 55), $p=\tfrac12$, $S=\{y_2,y_3,y_4,y_5\}$. The core is $y_4$ (no loop); $y_2$ and $y_3$ are forced and both have no arrow to $y_4$: two leaves of $y_4$. Treated singly they cannot be paid for. Merged: both have no arrow to the paid point $y_5$, which gives one family (the pairs 25, 35); $\delta_{y_4}=\log_2\frac{27}4=2.755$. The point $y_5$ has the pairs 45, 54 and the family, $e=4$, no pins, $\gamma=3$. The bound is $n^{-0.245}$ up to powers of $\log n$. The pair 53 is not used, because $y_5$ has an arrow to $y_2$. This frame is frame 215 with an anchor in the sense that $y_2\cup y_3$ is the divided class of an independent cluster. The expected number of partitions of this kind grows like $n^{0.8}$ to $n^{1.0}$, because a single independent set can have very many divisions; but the expected number of pairs (single point, independent set) that admit a division at all falls (as a power of $n$ it is $-0.36$ to $-0.53$ at $n=2^{40}$, with local slope about $-0.25$), and that is what the merged count bounds (`scripts/frame215_anchor_expected.py`, `scripts/frame215_anchor_seeds.py`).
- **Example with a tied leaf: class 7731055** (absent arrows 15 23 32 43 45 54 55), $p=\tfrac12$, $S=\{y_2,y_3,y_4,y_5\}$. The forced points are $y_2,y_3,y_4$; the core is the pair $y_2,y_3$ (no arrows between them); $y_4$ is a leaf of $y_3$ (absent arrow 43). The pairs 45 and 54 are given to the paid point $y_5$, which also has the pins $y_2,y_3$ (arrows 25, 35): $\gamma_{y_5}=\min_k(k+2\log_2\frac1{1-2^{-k}})=2.83$, at $k=2$. The leaf $y_4$ has $d=0$ and $m=2$: it is tied, and $\delta_{y_3}=2$. The bound is $n^{-0.83}$ up to powers of $\log n$; the numerical evaluation of the sum falls like $n^{-1.3}$ between $n=2^{12}$ and $2^{24}$ and like $n^{-0.8}$ between $2^{24}$ and $2^{32}$. Without the tied leaf the pairs 45, 54 would have to be divided between $y_4$ and $y_5$, and neither division works.
- **What it does not settle.** For 43 of the six-point classes that remain unsettled, a numerical evaluation of the first-moment sum falls with $n$ ([six-point-frames.md](../six-point-frames.md)), in most cases slowly. In about half of them gain and cost are *equal*: a chain with cost $\log_24=2$ and a paid point with $\gamma=2$. The true cost of a chain is $e^{K\Phi_1(x)}$ at the position $x$ that $n$ allows, between about $n^{1.83}$ and $n^{2}$ for $p=\tfrac12$, so these frames would need the exact sum, and some of them may oscillate. In most of the others two clusters are not forced singly but jointly (their sizes must add up to about $L$); a rule for that in the crude part settled three classes and was left out. (*Added 11 December 2026:* this is the state when it was written. No six-point class is open now: the ties are absent by [Theorems 91](091-chain-with-hosted-point.md), [106](106-two-leaves-tie.md), [111](111-seed-on-forced-cycles.md) and [145](145-mutual-pair-two-leaves-tie.md) or oscillating by [Theorems 92](092-ties-almost-absent.md) to [94](094-no-limit-below-one.md), and jointly forced clusters are treated by [Theorems 108](108-jointly-forced-clusters.md) and [109](109-joint-pairs.md).)
- **Dependence on $p$.** Only (S) involves $p$, and only when there are leaves (pins increase the gains, which are positive without them).
- **A simpler way to treat a tied leaf** was pointed out in checking: since $k_u\ge1$ and $k_\ell\ge K_1$, $q^{mk_uk_\ell}\le q^{mk_uK_1}q^{m(k_\ell-K_1)}$, so Lemma 89 is needed only for the fixed number $\theta=q^{d+m}$ and not uniformly in $\theta$. The proof above keeps the uniform version.
- *Checked by a second AI session, not reviewed by a person.* See the last remark of Theorem 88: leaves and pendants were checked in the second round, the set $G^{*}$, pins and capped leaves in the third, tied leaves in the fourth; each time with an independent implementation in exact arithmetic for (S) that agreed with the classifier on every set $S$ tested, and with no frame found that satisfies both this criterion and a presence rule. The classifier compares the two sides of (S) in floating point with a tolerance; at these sizes an exact tie cannot be misjudged.

- *Independent reimplementation, December 2026:* an AI session wrote the criterion again from the texts of Lemma 87, Theorems 88 and 90 and Theorems 108, 109, 110 and 144 (without reading the classifier's code) and compared it with `CentralFrames.criterion` and `criterionRule` on every class with 4, 5 and 6 points and every set $S$ (18,393,984 sets at six points), layer by layer (Theorem 88 alone; then without 144, 110, 109 and 108 in turn). There was no disagreement on any set; so every class the classifier marks absent by the criterion is supported by the texts as read independently. In 176 six-point classes one set has gain exactly equal to cost (both sides treat this as failure; all 176 are settled by other rules); the smallest positive margin among accepted sets is $0.245$, so floating point never decides. Not reviewed by a person.

- Checked a second time in December 2026, by an AI session on a different model from the one that wrote and first checked it; not reviewed by a person. Correct: no mathematical error. The sum over the sizes of a paid point is geometric from $k>\gamma+1$ on (this needs $e\ge2$); there is no lattice effect on the side of the gain, and every cost is a supremum over the positions of $n$, so the bound holds at every $n$; (S) is strict and no tie is used as strict. Each role was checked: pins (the back condition, arrows disjoint from the others), ordinary, capped and tied leaves (the factor $q^{k_\ell k_u}$ is used once, inside $\theta$), and merged leaves (the bound uses only conditions true of every point of $Z^*$, so it is valid when the leaves have different arrows to other points). The examples were recomputed by hand (1416431: cost 1, gain 4; 3600239: 2, 4; 3382511: 2.755, 3; 7731055: 2, 2.83), and a first-moment model for 3382511, the class with the smallest margin ($0.245$), falls at all positions tested. Precisions: the cost of line 4 can be negative ($\log4-d_u<0$ for $d_u\ge3$), so (S) can hold with no paid point, which the proof covers; a family adds $m$ to $e_u$; "the requirement is (S)" belongs to the whole definition, not to merged leaves; the counts in "What it settles" (291,251; 217; 43 unsettled) are those of the time of writing: now 291,290 absent, 236 by the criterion with leaves, none unsettled.
- *Lean: verified, with a rate n^{-ε} (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.Random.S090`, `S090_absent`, `S090_chi`, `s090_of_s088` (`Maths/Statements/S090.lean`, `Maths/Random/S090*.lean`), for every 0 < p < 1, without Lemma 89 (a Chernoff bound makes each capped, tied or merged core point a weighted index of Lemma 87). Corresponds to `criterion(e, true)` with pins, capped, tied and merged leaves on and the refinements of Theorems 92, 108–110, 144 off (by reading). No error found. Only the standard axioms; the Lean statement was read by the author.
