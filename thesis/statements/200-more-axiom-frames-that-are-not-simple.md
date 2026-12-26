# Theorem 200: At least $2^{k^2-(\log3+1)k-o(k)}$ axiom frames that are not simple

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. Improves the count of [Theorem 197](197-axiom-frames-that-are-not-simple.md)(c), $2^{k^2-9.82k}$, by using its part (a) inside the family of [Theorem 199](199-the-share-of-the-simple-frames.md). [Index and notation](README.md).*

Notation, the family $\mathcal B$ with its special points $u_1,\dots,u_s$, coordinates $u_1,\dots,u_h$, sets $W_0$, $C_j$, $X_j$ and conditions (F0), (E2), (E3), (E4), the parameters $K_0,h,s$, the weight $\tau$ and Lemma A are those of Theorem 199; *simple* and *rigid* are as in Theorem 197 (a rigid frame has no sink, and all its proper quotients are complete; it is an axiom frame for every $p$). Logarithms are to base 2.

**Theorem 200.** For large $k$ (for every $k\ge2^{38}$, [Lemma 201](201-an-explicit-bound-for-near-kernels.md)) there are at least

$$2^{\,k^2-(\log3+1)k-k/(4\log k)}$$

labelled frames with $k$ non-central points that are rigid and not simple. So the share of the axiom frames that are not simple, among the $2^{k^2}$ labelled frames, is at least $2^{-(\log3+1)k-o(k)}$, $\log3+1=2.585$, for every $p$.

The frames: fix a point $t\in W_0$. Take a simple frame of $\mathcal B$ in which $t$ has no arrow to $z=u_1$ and has arrows to every other non-central point except, possibly, itself, and add the arrow $z\to t$.

## Proof

**The frames.** Fix $t\in W_0$ and let $a_t=(0,1,\dots,1)\in\{0,1\}^h$. Choose the vectors $c_j$ of the second layer different from $a_t$; this is possible, as there are $2^{h-2}\ge K_0$ vectors that begin with $(0,1)$ and $K_0-1$ are needed. Let $\mathcal B_t$ be the set of the frames of $\mathcal B$ in which

- (T) $t$ has no arrow to $u_1$ and has an arrow to every non-central point other than $u_1$ and $t$.

In such a frame $t$ has the pattern $a_t$, so $t$ lies in $C_2$ and in no other $C_j$. Let $\mathcal F\in\mathcal B_t$ be simple. Its point without arrows to non-central points is $z=u_1$ (F0), and $t$ satisfies hypothesis (N) of Theorem 197(a). As $k\ge3$, the frame $\mathcal G(\mathcal F)$ obtained by adding the arrow $u_1\to t$ is rigid and not simple. Different $\mathcal F$ give different $\mathcal G(\mathcal F)$, since $\mathcal F$ is $\mathcal G(\mathcal F)$ without the arrow $u_1\to t$, and $u_1$, $t$ are fixed. So it suffices to show that $\mathcal B_t$ contains at least $2^{k^2-(\log3+1)k-k/(4\log k)}$ simple frames. We follow the proof of Theorem 199(c) and say what changes.

**Configurations.** A configuration $c$ is now a choice of a pattern for every point of $W_0\setminus\{t\}$; $t$ has the pattern $a_t$. $\Omega^t_c$ is the set of the frames with the configuration $c$ that satisfy (F0), (E2) and (T). The fixed arrows are: the $k$ arrows of $u_1$; the $s-1$ arrows from the other special points to $u_1$; the $(n_0-1)h$ arrows of $c$; the $k-1$ arrows of $t$ to the non-central points other than itself (these include its arrows to the coordinates); and the arrows from $u_j$ to $C_j$, $j\ge2$. They are different arrows (they leave different points, or are of one kind). The loop at $t$ and all arrows into $t$ other than the one from $u_2$ (which is absent, as $t\in C_2$) are free. So

$$|\Omega^t_c|=2^{\,k^2-k-(s-1)-(n_0-1)h-(k-1)-\sum_j|C_j|},\qquad \sum_c|\Omega^t_c|=2^{\,k^2-2k-s+2-(n_0-1)h}\cdot\tfrac12\,(2^h\tau)^{n_0-1}=2^{\,k^2-2k-s+1}\tau^{\,n_0-1},$$

where the factor $\frac12$ is the weight $2^{-\gamma(a_t)}$ of $t$ ($\gamma(a_t)=1$).

**Good configurations.** As in Theorem 199, with $\mu$ on the patterns of the $n_0-1$ points of $W_0\setminus\{t\}$; the sizes in the definition of a good configuration are counted among the points of $W_0\setminus\{t\}$ (so $|C_j\setminus\{t\}|\ge8\log k$ and $|C_2\setminus\{t\}|\ge(n_0-1)/16$); the means are at least $(n_0-1)4^{-h}\ge16\log k$ for large $k$. A configuration is not good with $\mu$-probability at most $1/k$.

**A good configuration; $\mathcal G$ uniform in $\Omega^t_c$.**

*(E3).* For $w\ne t$ nothing changes: the arrows used there go from $w$ to points of $W_0$ and are free ($w=u_1$ and $w=u_2$ do not occur, as they lie in every $X_j$; for every other $w$ the arrow to $t$ is free). For $w=t$: $t\notin X_j$, and $t$ has an arrow to every point of $C_j\setminus\{t\}$, which is not empty. So (E3) fails with probability at most $1/k$.

*(E4).* Let $\kappa=|C_2|$; $t\in C_2$. Let $B'\subseteq C_2$ be a set as in (E4). If $t\in B'$, then $B'=\{t\}$, because $t$ has an arrow to every other point of $C_2$ and no point of $B'$ has an arrow into $B'$; and then every other point of $C_2$ receives an arrow from $t$ and must have an arrow to $t$, which has probability $2^{-(\kappa-1)}$. If $t\notin B'$, then $B'$ is a set as in (E4) for the points of $C_2\setminus\{t\}$, among which all arrows are free. So (E4) fails with probability at most $E^*(\kappa-1)+2^{-(\kappa-1)}\le\frac18$ for large $k$.

*Congruences in which the special points are blocks.* Let $\theta\in\Theta$, with $Q,Q',D,d,d_P,b,\sigma$ as before; $D\subseteq W_0$. Suppose $\theta$ is a congruence. The point $t$ is not in $A$: $\{u_1\}$ is a block and $t$ has no arrow to $u_1$. For a non-central block $P$ with at least two points let $r_P=t$ if $t\in P$, and the least point of $P$ otherwise. Then every point of $A\setminus\{x\}$ has an arrow to every point of $Q'$, and every point of $P$ other than $r_P$ has the same arrows to $Q'$ as $r_P$: conditions on the $\sigma$ arrows from $w$ to $Q'$ for $d-b$ points $w\in W_0\setminus\{t\}$, which are free. So $P(\theta\text{ is a congruence})\le2^{-\sigma(d-b)}$ as before, the count of the $\theta$ is the same, and $P(\text{some }\theta\in\Theta\text{ is a congruence})\le2^{-k/8}$.

*Simple frames.* A frame of $\Omega^t_c$ with (E3) and (E4) lies in $\mathcal B_t\subseteq\mathcal B$, and it is simple if no $\theta\in\Theta$ is a congruence of it (Lemma A). So at least $\frac12|\Omega^t_c|$ frames of $\Omega^t_c$ are simple, for large $k$.

**The count.** The number of simple frames in $\mathcal B_t$ is at least

$$\tfrac12\Big(1-\frac1k\Big)2^{\,k^2-2k-s+1}\tau^{\,n_0-1}\ \ge\ 2^{\,k^2-2k-s-1}\Big(\frac23\Big)^{k}\Big(1-\frac3{32\log k}\Big)^{k}\ \ge\ 2^{\,k^2-(\log3+1)k-k/(4\log k)}$$

for large $k$, as in Theorem 199(c). **Q.E.D.**

## Remarks

- **Against Theorem 197(c).** There the simple frames came from Theorem 195 ($7.82k$) and a new point was added whose arrows in both directions were fixed ($2k$). Here the simple frames are those of Theorem 199 ($k\log3$), and the point $t$ is one of their points: only its outgoing arrows are fixed ($k$). The arrows into $t$ stay free, because part (a) of Theorem 197 needs nothing about them.
- **The question which kind is the larger.** The simple frames have the share $3^{-k+o(k)}=2^{-1.585k+o(k)}$ (Theorem 199); the axiom frames that are not simple have a share of at least $2^{-2.585k-o(k)}$. A factor $2^{k}$ is missing for a decision. It is the cost of hypothesis (N): the point $t$ sees every point. With an arbitrary $t$ the frame with the arrow $z\to t$ has further congruences ([Proposition 198](198-an-upper-bound-for-the-simple-frames.md)(c)): for a point $c$ that $t$ misses, the points that miss $c$, the points that see $c$ and $\{c\}$ typically form one, with a present quotient when $c$ sees a point that misses it; but several blocks of points that $t$ misses can give absent quotients, and a proof would have to exclude those for most $t$. In samples about half of the $t$ give an axiom frame (50% to 64% for $k=4,\dots,8$, by the classifier at $p=\frac12$; an observation, Proposition 198, remarks).

## Check

- [`scripts/thm200_check.py`](../scripts/thm200_check.py) (standard library): random frames with (F0), (E2), (E3), (E4) and (T), $k=7,8$, $h=2$, $s=3$ (no second layer): the special points are blocks on their own in every proper congruence; the simple ones satisfy (N) and become rigid and not simple with the arrow $z\to t$, and stay different; the exponent of the count at $k=2^{40},\dots,2^{1000}$. Not a test of the count itself.
- Checked by a second AI session, not reviewed by a person. Verdict: correct, with corrections of wording only (made); no step breaks when $t$ gets a fixed row. The referee checked the consistency of (T) with (F0), (E2) and the patterns, the hypotheses of Theorem 197(a), the fixed arrows and the sum over the configurations, (E3) and (E4) with $t$, the regime-1 step with $r_P=t$, and the count; Theorems 197 and 199 were taken as given. Its finding on the script (a first version used $h=2$, $s=4$, where the only second-layer vector equals the pattern of $t$) is met: the script now uses $s=3$. Its own program (no shared code), frames of the exact family: 60, 25 and 8 frames with $k=7,8,9$ ($h=2$, $s=3$), 20 with $k=8$ ($h=3$, $s=4$), 8 with $k=9$ ($h=3$, $s=5$, $c_5=(0,1,0)$); 47, 23, 8, 20 and 8 of them simple, each giving a frame without a sink whose proper congruences all have two blocks and a complete quotient, all different.
- *Lean: verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S200*.lean`, theorem `S200`): for every k ≥ 2^38, at least 2^{k² − (log 3 + 1)k − k/(4 log k)} labelled frames are rigid, not simple, and axiom frames for every p. The proof reuses that of Theorem 199(c), with a ratio lemma for the condition on t and a copy lemma for the witnesses. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
- *Lean: classes (26 December 2026)* (`Maths/Statements/S200Cls.lean`; theorems `S200_classes_log`, `S200_Nk`, `S200_iso`): for k ≥ 2^38, log N′_k ≥ k² − k log k − k log 3 − k/(4 log k), the class form of the count. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
