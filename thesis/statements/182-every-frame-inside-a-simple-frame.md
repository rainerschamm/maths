# Theorem 182: Every frame is an induced subframe of a simple frame, of every size from $k+O(\log k)$ on

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p. From the question whether the axiom frames without an axiom one-point extension ([Proposition 177](177-frame-29951-has-no-axiom-extension.md)) lie inside larger axiom frames ([axiom-patterns.md](../axiom-patterns.md)). [Index and notation](README.md).*

Notation as in [Theorem 175](175-one-point-extensions.md): a frame has a central point $x$ and non-central points; congruences are as in [Proposition 167](167-congruences-and-images.md), and a congruence is *proper* if it has at least two blocks and fewer blocks than the frame has points; a frame is *simple* if it has no sink and no proper congruence, and a simple frame is an axiom frame for every $p$ (Theorem 175(a)). For a point $v$ of a frame on the non-central points $V$, $N(v)$ is the set of points of $V$ to which $v$ has no arrow. An *induced subframe* of $\mathcal G$ is $\mathcal G$ restricted to $x$ and some of its non-central points.

**The construction.** Let $\mathcal F$ be any frame with non-central points $Y$, $|Y|=k$. Let $\mathcal H$ be a simple frame with non-central points $V$, $|V|=r$, such that $|N(v)|\ge t$ for every $v\in V$, where $t\ge2$. Choose distinct sets $R_y\subseteq V$, $y\in Y$, with $1\le|R_y|\le t-1$ (possible iff $\sum_{j=1}^{t-1}\binom rj\ge k$). Let $\mathcal G$ be the frame on the non-central points $V\cup Y$ with:

- the arrows of $\mathcal H$ among the points of $V$, and those of $\mathcal F$ among the points of $Y$;
- no arrow from a point of $V$ to a point of $Y$;
- an arrow from $y\in Y$ to $v\in V$ iff $v\notin R_y$;
- arrows both ways between $x$ and every point, and a loop at $x$.

**Theorem 182.** (a) $\mathcal G$ is simple, hence an axiom frame for every $0<p<1$, and $\mathcal F$ is an induced subframe of it.

(b) Consequently every frame $\mathcal F$ with $k$ non-central points is an induced subframe of a simple frame with $N$ non-central points for every $N\ge k+r(k)$, where $r(k)=\max(5,\lceil4+3\log_3k\rceil)$. In particular every axiom frame lies, as an induced subframe, inside axiom frames of every size from $k+O(\log k)$ on, for every $p$.

(c) *Sharper form* (added 25 December 2026, found in the Lean verification). In the construction the condition $|N(v)|\ge t>|R_y|$ may be replaced by: $\mathcal H$ has a non-central point $u_0$ that no non-central point of $\mathcal H$ sees, and the sets $R_y\subseteq V\setminus\{u_0\}$ are distinct and non-empty; then $\mathcal G$ is simple. Hence every frame with $k$ non-central points is an induced subframe of a simple frame with $k+r$ non-central points for every $r\ge\max(3,1+\lceil\log_2(k+1)\rceil)$, that is, for every $r\ge3$ with $k+1\le2^{r-1}$.

*Proof of (a).* *No sink.* A point of $Y$ receives no arrow from the points of $V$ ($r\ge1$). A point $v\in V$ is not a sink of $\mathcal H$, so some point of $V$ has no arrow to it.

*Congruences.* Let $\theta$ be a congruence of $\mathcal G$ and $\theta'$ its restriction to $V\cup\{x\}$. Since no point of $V$ has an arrow into $Y$, $\theta'$ is a congruence of $\mathcal H$ (as in the proofs of Theorems 175 and 181). $\mathcal H$ is simple, so $\theta'$ has one block or $r+1$ blocks.

- *One block.* The central block $A$ of $\theta$ contains $V$. A non-central block lies in $Y$, and the points of $V\subseteq A$ would need an arrow into it (Proposition 167(b)(i)). So $\theta$ has one block.
- *$r+1$ blocks.* Every block contains at most one point of $V$, and $A\cap V=\emptyset$. Write $M_v$ for the block of $v\in V$.
  - *No point of $Y$ shares a block with a point of $V$.* Suppose $y\in M_v$. Then $y$ and $v$ have arrows into the same blocks. Pick $u\in N(v)\setminus R_y$, which exists since $|N(v)|\ge t>|R_y|$ ($u=v$ is allowed when $v$ has no loop). The point $v$ has no arrow into $M_u$: its only point in $V$ is $u$, and $v$ has no arrows into $Y$. But $y\to u$ since $u\notin R_y$. A contradiction. So $M_v=\{v\}$ for every $v$.
  - *No point of $Y$ is in the central block.* A point $y\in A$ has an arrow into every non-central block, in particular to every $v\in V$, since $\{v\}$ is a block. But $y$ has no arrow to the points of $R_y\ne\emptyset$.
  - *No two points of $Y$ share a block.* If $y\ne y'$ share a block, they have arrows to the same blocks $\{v\}$, $v\in V$, so $V\setminus R_y=V\setminus R_{y'}$, against $R_y\ne R_{y'}$.

  So every block is a single point, and $\theta$ has as many blocks as $\mathcal G$ has points.

In both cases $\theta$ is not proper. So $\mathcal G$ is simple. It is an axiom frame for every $p$ by Theorem 175(a), and its restriction to $x$ and $Y$ is $\mathcal F$.

*Proof of (b).* Take $\mathcal H=\mathcal F_r$ from [Theorem 181(a)](181-a-gadget-and-a-random-block.md): it is simple and $|N(v)|\ge\lceil(r-1)/3\rceil=:t$ for every $v$. For $r\ge5$, $t\ge2$. Since $t-1<r/3$ and $t-1\ge(r-4)/3$,

$$
\binom r{t-1}\ \ge\ \Big(\frac r{t-1}\Big)^{t-1}\ \ge\ 3^{(r-4)/3}\ \ge\ k\qquad\text{for }r\ge4+3\log_3k .
$$

So the sets $R_y$ can be taken among the $(t-1)$-subsets of $V$, and (a) gives a simple frame with $k+r(k)$ non-central points containing $\mathcal F$. Each larger size follows by Theorem 175(b): a one-point extension $\mathcal G^{O,\ell}$ of a simple frame, with $O\ne\emptyset$ and $(O,\ell)$ not a twin, is simple; it contains $\mathcal G$, hence $\mathcal F$, as an induced subframe; and such a pair $(O,\ell)$ exists, since a frame with $j$ non-central points has at least $2^{j+1}-3j-2>0$ of them for $j\ge3$ (the count in the proof of Theorem 175(d), which holds for every frame); here $j\ge k+5\ge6$.

(c) In the proof of (a) the bound $|N(v)|\ge t>|R_y|$ is used only to pick $u\in N(v)\setminus R_y$; the point $u_0$ lies in every $N(v)$ and in no $R_y$, so $u=u_0$ will do, and the rest is unchanged. For the gadget take $\mathcal D_r$ with non-central points $0,\dots,r-1$ and the arrows $1\to1$, $2\to0$, and $j\to i$ for $j\ge3$ and $1\le i\le j-1$, and no others among the non-central points. $\mathcal D_1$ is $K_2$, which is simple, and $\mathcal D_{j+1}$ arises from $\mathcal D_j$ by adding the point $j$, which no earlier point sees, which misses the point $0$ or $1$, and which is not a twin of an earlier point; so every $\mathcal D_r$ is simple by Theorem 175(b). For $r\ge3$ no point sees $u_0=r-1$. There are $2^{r-1}-1$ non-empty subsets of $V\setminus\{u_0\}$, so distinct $R_y$ exist when $k\le2^{r-1}-1$ (for instance from the binary digits of the index of $y$ plus one). This gives every size directly, without Theorem 181 and the extension step of (b). **Q.E.D.**

## Remarks

- **What it says about axiom extensions.** At $p=\tfrac12$, frames 29951, 16241663 and 18841591 have no axiom one-point extension (Proposition 177, Theorems 178 and 179). By Theorem 182 they lie inside axiom frames, even simple ones, of every size from $k+5$ on ($k=4,5$): part (a) with $\mathcal H=\mathcal F_5$, which has $|N(v)|\ge2$, and the five sets $R_y$ of size $1$ covers every $k\le5$ (the formula for $r(k)$ in (b) is only a convenient bound). So the failure is a failure of one-point extensions only; the question "is every axiom frame inside larger axiom frames?" has the answer yes, for every $p$, and for every frame, absent or not. [Proposition 183](183-two-point-extensions-of-the-exceptions.md) shows by computation that two points suffice for all three exceptions at $p=\tfrac12$.
- **The mechanism** is that of Theorem 181 made deterministic: the gadget $\mathcal H$ sees nothing of $\mathcal F$, so a congruence keeps the points of $\mathcal H$ apart; a point of $\mathcal F$ that misses fewer points of $\mathcal H$ than any point of $\mathcal H$ does can neither copy one of them nor join the central block, and distinct miss sets tell the points of $\mathcal F$ apart. The arrows inside $\mathcal F$ play no role.
- **The order $\log k$ is right:** [Proposition 188](188-twins-need-logarithmically-many-points.md) shows that a frame with $t$ out-twin points needs at least $\log_2t$ extra points.
- *Checks.* `scripts/thm182_check.py` builds $\mathcal G$ with $\mathcal H=\mathcal F_5$ ($t=2$) and tests it by brute force over all divisions into blocks: all 2 and 16 frames $\mathcal F$ with $k=1,2$, and 30 random ones with $k=3$, give simple frames. It also checks the inequality of (b) for several $k$.
- Checked by a second AI session, not reviewed by a person. Correct: every step of (a) and (b) was checked, including the one-block case with points of $Y$ in the central block, the role of $t\ge2$ and $|R_y|\ge1$, the inequality of (b) and the step to larger sizes. An independent brute-force checker (in C) confirmed the construction for gadgets $\mathcal F_5,\dots,\mathcal F_8$ and 18 random simple gadgets with $|N(v)|\ge2$, over all frames with $k\le2$ and random ones up to $k=5$, with no failure; breaking a hypothesis ($R_y=N(v)$, $R_y=\emptyset$, equal sets) produced non-simple frames. Its two wording fixes are made.
- *Lean: verified (25 December 2026)*, in the Lean project [`lean/`](../../lean) (`Maths/Statements/S182.lean`, theorems `S182a`, `S182a_axiom`, `S182b`, `S182b_axiom`, `S182b_sharp`): (a) and (b) for frames of any size, with an explicit gadget for every r ≥ 3 in place of Theorem 181(a) and the count of twins. The Lean proof gives more: r ≥ max(3, 1 + ⌈log₂(k+1)⌉) suffices (`S182b_sharp`), so with Proposition 188 the least size is known up to one point. No error found. By an AI session, not reviewed by a person; the Lean statement was read by the author.
