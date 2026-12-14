# Proposition 96: There is more than one almost sure logic

*New in November 2026 (after the renumbering; it had no earlier name). Range of $p$: (a), (b) every p; (c), (d) p = 1/2. First needed for [logic.md](../logic.md). [Index and notation](README.md).*

Notation as in [Proposition 95](095-finite-frames-of-mlas.md). For an infinite set $A$ of sizes let

$$
ML^{as}_A=\{\varphi:\ P_n(\varphi)\to1\text{ as }n\to\infty\text{ in }A\},
$$

and let $ML^{d}$ be the set of formulae $\varphi$ such that for every $\varepsilon>0$ the set $\{n:P_n(\varphi)<1-\varepsilon\}$ has density $0$ (validity at almost all sizes). So $ML^{as}=ML^{as}_{\mathbb N}$.

**Proposition 96.**

- (a) Each $ML^{as}_A$, and $ML^{d}$, is a normal modal logic. $ML^{as}\subseteq ML^{d}$, and $ML^{as}\subseteq ML^{as}_A$ for every $A$; if $A\subseteq B$ then $ML^{as}_B\subseteq ML^{as}_A$.
- (b) For a finite frame $\mathcal F$ with a central point: $\mathcal F\models ML^{as}_A$ iff the probability of an $\mathcal F$-partition does not tend to $0$ along $A$; and $\mathcal F\models ML^{d}$ iff there is no set of sizes of density $1$ along which it tends to $0$ (equivalently: for some $\varepsilon>0$ the set of sizes at which it is at least $\varepsilon$ has positive upper density).
- (c) Let $p=\tfrac12$ and let $\mathcal F$ be one of the frames 13111, 14139, 15159, 30077. There are infinite sets $A$, $B$ of sizes, $B$ of density $1$, with
  $$
  \chi_{\mathcal F}\in ML^{as}_B\setminus ML^{as}_A,\qquad\mathcal F\models ML^{as}_A,\qquad\mathcal F\not\models ML^{as}_B .
  $$
  Moreover $P_n(\chi_{\mathcal F})\to0$ along $A$.
- (d) For $p=\tfrac12$: $ML^{as}\subsetneq ML^{d}$. The formulae $\chi_{\mathcal F}$ of the frames in (c), and of the six frames of [Corollary 94](094-no-limit-below-one.md), are in $ML^{d}$ and not in $ML^{as}$; these frames validate $ML^{as}$ and not $ML^{d}$.

*Proof.* (a) Formulae valid in all frames have $P_n=1$. If $\mathcal G\models\varphi$ and $\mathcal G\models\varphi\to\psi$ then $\mathcal G\models\psi$, so $P_n(\psi)\ge P_n(\varphi)+P_n(\varphi\to\psi)-1$; this gives modus ponens for $ML^{as}_A$, and for $ML^{d}$ because a union of two sets of density $0$ has density $0$. If $\mathcal G\models\varphi$ then $\mathcal G\models\Box\varphi$ and $\mathcal G\models\varphi^{\sigma}$ for every substitution $\sigma$, so $P_n$ does not decrease under necessitation and substitution. The inclusions are clear.

(b) As in the proof of Proposition 95, with "along $A$" throughout. For $ML^{d}$ we use a standard fact about sequences $\pi_n\in[0,1]$: $\pi_n\to0$ along a set of density $1$ iff for every $\varepsilon>0$ the set $\{n:\pi_n\ge\varepsilon\}$ has density $0$ (for "if", take $N_k$ increasing so fast that $\{n\ge N_k:\pi_n\ge1/k\}$ has relative density below $1/k$ in every initial segment beyond $N_k$, and remove these sets). So if the probability of a partition does not tend to $0$ along any set of density $1$, there are $\varepsilon>0$ and a set $D$ of positive upper density on which it is at least $\varepsilon$; for $\varphi\in ML^{d}$, the set where $P_n(\varphi)<1-\varepsilon/2$ has density $0$, so some $n\in D$ has $P_n(\varphi)\ge1-\varepsilon/2$, and a frame with $n$ points validates $\varphi$ and maps onto $\mathcal F$; conversely, if it tends to $0$ along a set of density $1$ then $\chi_{\mathcal F}\in ML^{d}$ and $\mathcal F\not\models\chi_{\mathcal F}$.

(c) By [Corollary 72](072-almost-absent-density.md) there is a set $B$ of density $1$ along which the probability of an $\mathcal F$-partition tends to $0$; by the proof of [Corollary 74](074-oscillating-at-half.md) there is a sequence $A=\{n_k\}$ along which it tends to $1$. Apply (b) and fact (i) of Proposition 95.

(d) From (b), (c), and for the six frames from [Theorem 92](092-ties-almost-absent.md) and [Theorem 93](093-mutual-pair-with-anchor.md). **Q.E.D.**

**Remarks.**

- **What this means.** "Almost surely valid" was defined with a limit over all sizes. Where the probabilities have limits, any other reasonable definition gives the same logic. They do not all have limits (Le Bars 2002, as reported by Goranko 2020; here, for formulae $\chi_{\mathcal F}$ in the uniform case), and then the definitions separate: $ML^{as}$ (valid with probability tending to $1$) is strictly smaller than $ML^{d}$ (the same at almost all sizes), and along particular sequences of sizes one gets further logics.
- **The frames of $ML^{d}$ at $p=\tfrac12$.** Among the frames with a central point and four non-central points: the 74 present frames, and not the four oscillating ones (nor, of course, the absent ones). So $\chi_{\mathcal F}$ for an oscillating frame is an axiom candidate for $ML^{d}$, not for $ML^{as}$.
- **$ML^{d}$ in terms of the others.** By the fact used in (b), $\varphi\in ML^{d}$ iff $\varphi\in ML^{as}_A$ for some set $A$ of density $1$. So $ML^{d}$ is the union of the logics $ML^{as}_A$ over the sets $A$ of density $1$ (a directed union, since two such sets meet in a set of density $1$), while $ML^{as}$ is the intersection of all $ML^{as}_A$ (if $\varphi\notin ML^{as}$, take $A=\{n:P_n(\varphi)\le1-\varepsilon\}$ for a suitable $\varepsilon$).
- **For other $p$** the frames 215 and 221 oscillate on sets of sizes of positive lower density ([Corollary 54](054-type-e-oscillating.md), [Corollary 56](056-frame-221-ranges.md)); then even $ML^{d}$ does not contain their formulae, and the logics $ML^{as}_A$ for the sets $A$ of sizes whose position (the fractional part of $\log_{1/q}(n/L)$) lies in a given interval differ.
- *Elementary; checked by a second AI session, not reviewed by a person. Part (c) and (d) rest on Theorems 71, 73, 92 and 93.*
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths` for parts (a) and (b), `Maths/Statements/S096.lean` (`MLasA_normal`, `MLd_normal`, `MLas_subset_MLd`, `MLasA_anti`, `S096b_MLasA`, `S096b_MLd`, `s096_standard_fact`); density 0 as |S ∩ [0,n)|/n → 0. **Not verified:** (c), (d). Only the standard axioms; the Lean statement was read by the author. No error found; the standard fact needs only π_n ≥ 0.
