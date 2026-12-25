# Lemma 201: An explicit bound for near-kernels; Theorems 199 and 200 hold for $k\ge2^{38}$

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: the lemma is about $p=\frac12$ arrows of the construction, the consequences for every p. Makes the threshold "for large $k$" of [Theorem 199](199-the-share-of-the-simple-frames.md)(c) and [Theorem 200](200-more-axiom-frames-that-are-not-simple.md) explicit. [Index and notation](README.md).*

Logarithms are to base 2; $\ln$ is the natural logarithm. For an integer $\kappa\ge1$ let

$$E^*(\kappa)=\sum_{b=1}^{\kappa}\binom\kappa b2^{-b^2}\big(1-2^{-b}+4^{-b}\big)^{\kappa-b},$$

the expected number of sets $B'$ as in condition (E4) of Theorem 199 among $\kappa$ points with independent fair arrows (a set without arrows inside it such that every other point that receives an arrow from it has an arrow into it). In Theorem 199 the bound $E^*(\kappa)\le\frac18$ was obtained from Theorem 1 for large $\kappa$ only.

**Lemma 201.** (a) $E^*(\kappa)\le\frac1{10}$ for every $\kappa\ge2^{30}$.

(b) Theorem 199(c) holds for every $k\ge2^{38}$: $S_k\ge2^{k^2-k\log3-k/(4\log k)}$, so the share of the simple frames, and of the axiom frames, among the labelled frames is at least $3^{-k}2^{-k/(4\log k)}$ for every $k\ge2^{38}$ and every $p$. Theorem 200 holds for every $k\ge2^{38}$.

## Proof of (a)

Let $L=\log\kappa\ge30$ and let $T_b$ be the term of $b$. For $b=1$, $T_1=\frac\kappa2(\frac34)^{\kappa-1}<2^{-10^8}$. For $2\le b\le\kappa$ put $x=\kappa2^{-b}$ and $\varepsilon_b=2^{-b}+b/\kappa$. From $\binom\kappa b\le\kappa^b/b!$, $\kappa^b2^{-b^2}=x^b$ and $1-a\le e^{-a}$ with $a=2^{-b}-4^{-b}$, where $(\kappa-b)a=x(1-2^{-b})(1-b/\kappa)\ge x(1-\varepsilon_b)$:

$$T_b\ \le\ \frac{x^b}{b!}e^{-x(1-\varepsilon_b)} .$$

*Large $b$: $b\ge L+1$.* Then $x\le\frac12$, and $T_b\le x^b/b!\le2^{-b}$; these terms sum to at most $2^{-L}\le2^{-30}$.

*Small $b$: $2\le b\le L-2\log L$.* Then $\varepsilon_b\le\frac12$ and $x=2^{L-b}\ge L^2\ge2L\ge2b$. The function $x\mapsto x^be^{-x/2}$ decreases for $x\ge2b$, so $T_b\le L^{2b}e^{-L^2/2}\le e^{2L\ln L-L^2/2}$, and these at most $L$ terms sum to at most $Le^{2L\ln L-L^2/2}\le e^{-240}$ (at $L=30$, and the bound decreases in $L$).

*Middle $b$: $L-2\log L<b<L+1$.* Here $x\varepsilon_b=\kappa4^{-b}+b2^{-b}\le L^4/\kappa+1.1\cdot10^{-5}$, because $2^{L-2b}<2^{-L+4\log L}$ and $b2^{-b}\le21\cdot2^{-21}<1.1\cdot10^{-5}$ for $b\ge21$. By Stirling's bound $b!\ge\sqrt{2\pi b}\,(b/e)^b$, with $u_b=x/b$ and $h(u)=u-1-\ln u\ge0$:

$$T_b\ \le\ e^{L^4/\kappa+1.1\cdot10^{-5}}\,\frac{e^{-b\,h(u_b)}}{\sqrt{2\pi b}}\ \le\ e^{L^4/\kappa+1.1\cdot10^{-5}}\,\frac{e^{-\beta\,h(u_b)}}{\sqrt{2\pi\beta}},$$

where $\beta=\lfloor L-2\log L\rfloor+1$ is the least middle $b$ ($\beta\ge21$). Now $u_{b+1}/u_b=b/(2(b+1))\in[\frac{21}{44},\frac12]$. Let $b^*$ be the least $b$ with $u_b\le1$; it is a middle $b$ (at $b=L-2\log L$, $u_b=L^2/b>1$; at $b\ge L+1$, $u_b<1$), and $v:=u_{b^*}\in(0.47,1]$. For $j\ge0$, $u_{b^*+j}\le v2^{-j}\le1$, and $h$ decreases on $(0,1]$; for $i\ge0$, $u_{b^*-1-i}\ge2^iu_{b^*-1}\ge2^i\max(1,2v)$, and $h$ increases on $[1,\infty)$. So the middle terms sum to at most

$$e^{L^4/\kappa+1.1\cdot10^{-5}}\frac{S(\beta)}{\sqrt{2\pi\beta}},\qquad S(\beta)=\sup_{0.47<v\le1}\Big(\sum_{j\ge0}e^{-\beta h(v2^{-j})}+\sum_{i\ge0}e^{-\beta h(2^i\max(1,2v))}\Big).$$

$S(\beta)$ decreases in $\beta$, and $S(21)\le1.0196$ (computed on a grid of 20,000 cells of $v$; on each cell the first sum increases in $v$ and the second decreases, so the value at the right end of the first plus the value at the left end of the second bounds the supremum on the cell). As $\beta\ge21$ and $L^4/\kappa\le30^4/2^{30}<7.6\cdot10^{-4}$ (it decreases in $L$), the middle terms sum to at most $1.0008\cdot1.0196/\sqrt{42\pi}<0.0889$.

All in all $E^*(\kappa)\le0.0889+2^{-30}+e^{-240}+2^{-10^8}<\frac1{10}$. **Q.E.D. (a)**

(The bound decreases further with $L$: $0.073$ at $L=40$, $0.043$ at $L=100$. The exact values of $E^*$ are smaller: $0.040$ at $\kappa=2^{30}$, at most about $0.078$ for $\kappa\ge2^{30}$ (at $\kappa\approx2^{30.7}$; a scan by the referee). Below $2^{30}$ the bound $\frac1{10}$ fails, for instance $E^*(2^{20})=0.102$; the largest value for $\kappa\ge2^{14}$ is about $0.129$, at $\kappa\approx2^{14.5}$, by the referee of Theorem 199. These are numerics, not proofs.)

## Proof of (b)

In the proof of Theorem 199(c) the words "for large $k$" stand for the following conditions; let $k\ge2^{38}$ and $L'=\log k\ge38$, and recall $K_0=\lceil L'\rceil+14\le L'+15$, $h=\lceil\log(K_0L')\rceil+2$ (so $4^h<64K_0^2L'^2$), $s=h+K_0$, $n_0=k-s$.

- *The means.* Every set of patterns used in the definition of a good configuration has $\mu$-probability at least $4^{-h}$, so its mean is at least $n_04^{-h}>n_0/(64K_0^2L'^2)$; this is at least $16L'$ when $n_0\ge1024K_0^2L'^3$, which holds for $k\ge2^{38}$ ($2^{38}=2.7\cdot10^{11}$ against $1024\cdot53^2\cdot39^3<1.8\cdot10^{11}$, and the left side grows faster). The Chernoff step then gives at most $se^{-2L'}+e^{-n_0/64}\le\frac1k$.
- *(E3).* At most $sk\cdot k^{-8}\le\frac1k$.
- *(E4).* $\kappa=|C_2|\ge n_0/16\ge2^{30}$, so by (a) (E4) fails with probability at most $\frac1{10}\le\frac18$.
- *Regime 1* of Theorem 189(b) needs $k\ge2^{10}$.
- *The simple frames among $\Omega_c$.* $1-\frac1k-\frac18-2^{-k/8}\ge\frac12$ needs only $k\ge8$.
- *The count.* With $y=3/(32L')$, $-\log(1-y)\le y/((1-y)\ln2)$, so $(1-y)^k\ge2^{-0.136k/L'}$; and $s+3\le0.1k/L'$. So the losses are at most $k/(4L')$.

For Theorem 200 the same conditions are needed with $n_0-1$ in place of $n_0$ and $\kappa-1$ in place of $\kappa$, and (E4) fails with probability at most $E^*(\kappa-1)+2^{-(\kappa-1)}\le\frac1{10}+2^{-2^{29}}$; they hold for $k\ge2^{38}$ as well. The script checks the means condition, the condition for (E4) and the count for $38\le\log k<1000$, in the conservative forms above; beyond, each left side is a power of $k$ against a polynomial in $\log k$. The other conditions are immediate ($se^{-2L'}=sk^{-2.885}$, $sk^{-7}\le\frac1k$). **Q.E.D.**

## Remarks

- **Why $2^{38}$.** The binding condition is the mean of the rarest set of patterns, about $n_0/(64K_0^2\log^2k)$, which must reach $16\log k$. This is binding only in the conservative form with $4^h<64K_0^2\log^2k$; with the actual ceilings for $K_0$ and $h$ it holds for every $\log k\ge35.14$, and the other conditions hold from about $\log k\ge34$ (the referee), so the proof gives a little more than $2^{38}$. Other choices of $h$ or of the constants in "good" would lower the threshold further, at the cost of a larger loss in the exponent; this was not pursued. The lemma itself needs only $\kappa\ge2^{30}$, and numerically $E^*(\kappa)\le\frac18$ already for $\kappa\ge2^{14.63}$.
- **Part (d) of Theorem 199** ($\log N_k\ge k^2-k\log k-0.143k-o(k)$) also holds with an explicit error from $k\ge2^{38}$ on, since $\log k!\le k\log k-k\log e+\frac12\log k+1.33$ (Robbins: the constant is $\frac12\log(2\pi)+1/(12k\ln2)$); the $o(k)$ is then at most $k/(4\log k)+\frac12\log k+1.33$.

## Check

- [`scripts/thm201_check.py`](../scripts/thm201_check.py) (standard library): $S(\beta)$ for $\beta=21,25,30,40$ by the rigorous grid; the bound of (a) at $L=30,\dots,100$ and the monotonicity of its parts; exact values of $E^*(\kappa)$ for $\kappa=2^{10},\dots,2^{30}$; the conditions of (b) for $38\le\log k<1000$ (the means, (E4), the count).
- Checked by a second AI session, not reviewed by a person. Verdict: correct, with corrections (made). The referee went through (a) range by range for every real $L\ge30$ (the coverage of all $b$, the bound on $T_b$, the small and middle ranges, $b^*$ and $v$, the monotonicity of $h$, the rigour of the grid), and found every use of "for large $k$" in the proofs of Theorems 199(c) and 200 covered by the list in (b). Its corrections: $b2^{-b}\le2^{-20}$ was false for $b=21$ and the factor $e^{L^4/\kappa}$ was $1.0008$, not $1.0001$ (the bound becomes $0.0889$, still below $\frac1{10}$); the constant in Robbins' bound was $1$ instead of $1.33$; the condition $k\ge8$ for the last step was missing from the list; the script did not check every listed condition (now said). Its own numbers: $S(21)=1.019498$ (pointwise supremum; $1.019499$ with 200,000 cells); $E^*(\kappa)$ for $\log\kappa$ from 30 to 120 in steps of $0.005$, largest $0.0782$, the bound of (a) above it by at least $0.0021$ from $L=30$ to $80$.
- *Lean: (a) verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S201Sum.lean`, `S201`, `S201E4`; theorems `S201a`, `S201a_E4`): E*(κ) ≤ 1/10 for κ ≥ 2^30, with an analytic bound in place of the grid of 20,000 cells (E* ≤ 0.0930 instead of 0.0889), and its link to (E4). Not verified: (b), which needs the lower bound of Theorem 199(c). No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: (b) verified (25 December 2026)*, completing the line above: Theorem 199(c) for every k ≥ 2^38 (`S199c`) and the share of the axiom frames at least 3^{−k}2^{−k/(4 log k)} (`S199d_share`). Theorem 200 for k ≥ 2^38 is not yet verified. No error found. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
