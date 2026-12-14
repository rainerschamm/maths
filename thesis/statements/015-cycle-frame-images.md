# Theorem 15: The p-morphic images of a cycle frame

*Formerly Theorem 2 of cycle-frames-proof.md. Range of $p$: not about p. First needed for the four-point frames ([four-point-frames.md](../four-point-frames.md)). [Index and notation](README.md).*

**Theorem 15.** Let $m\ge1$ and let $h:C_m\to\mathcal F$ be an onto p-morphism. Then $\mathcal F$ is isomorphic to one of:

- (a) the single reflexive point;
- (b) $C_d$ for a divisor $d$ of $m$ (this includes $C_1$, the complete 2-point frame, and $C_m$ itself);
- (c) the frame $K_2=\langle\{x,y\},\{\langle x,x\rangle,\langle x,y\rangle,\langle y,x\rangle\}\rangle$, and this can happen only if $m$ is even.

Conversely each of these is an image of $C_m$.

*Proof.* Write $\mathcal F=\langle W,R'\rangle$, $c=h(x)$, and take indices of the $y_i$ modulo $m$. The successors of $y_i$ in $C_m$ are $x$ and $y_{i+1}$. The point $c$ is central in $\mathcal F$: $x$ has arrows to and from every point, so by the forth condition and surjectivity $c$ has arrows to and from every point of $W$.

**Case 1: $h(y_i)=c$ for some $i$.** Since $c$ has an arrow to every $w\in W$, the back condition at $y_i$ says that every $w\in W$ is the image of a successor of $y_i$. So $W\subseteq\{c,h(y_{i+1})\}$.

If $|W|=1$ we have (a). Otherwise $W=\{c,d\}$ with $d\ne c$. If $d$ has a loop, then all four arrows are present and $\mathcal F=C_1$, which is in (b). Suppose $d$ has no loop; then $\mathcal F=K_2$, and we show $m$ is even. Let $j$ be arbitrary.

- If $h(y_j)=d$, then $h(y_{j+1})\ne d$ by the forth condition, since $d$ has no loop. So $h(y_{j+1})=c$.
- If $h(y_j)=c$, then by the back condition some successor of $y_j$ is sent to $d$. It is not $x$, so $h(y_{j+1})=d$.

So the values $c$ and $d$ alternate around the cycle, which is only possible if $m$ is even. That is (c).

**Case 2: no $y_i$ is sent to $c$.** Put $W'=W\setminus\{c\}$, so $h$ maps $\{y_1,\dots,y_m\}$ onto $W'$. Let $w=h(y_i)$. By the forth condition $w$ has an arrow to $h(y_{i+1})\in W'$. By the back condition every successor of $w$ is the image of a successor of $y_i$, so it is $c$ or $h(y_{i+1})$. Hence $w$ has **exactly one** successor in $W'$. Call it $\sigma(w)$; it depends only on $w$, and $h(y_{i+1})=\sigma(h(y_i))$ for all $i$.

So $h(y_{1+t})=\sigma^{t}(w_1)$ with $w_1=h(y_1)$, and $\sigma^{m}(w_1)=w_1$. The sequence $w_1,\sigma(w_1),\sigma^{2}(w_1),\dots$ is therefore periodic from the start. Let $d$ be its period. Then $d$ divides $m$, the points $w_1,\dots,\sigma^{d-1}(w_1)$ are distinct, and they are all of $W'$ because $h$ is onto. The arrows inside $W'$ are exactly $w\to\sigma(w)$, a directed cycle of length $d$. Together with the central point $c$ this is $C_d$, which is (b).

**Converse.** Sending everything to one point gives (a). For $d\mid m$, the map $x\mapsto x$, $y_i\mapsto y_{i\bmod d}$ is an onto p-morphism $C_m\to C_d$. For even $m$, sending $x$ and the $y_i$ with odd $i$ to $x$ and the $y_i$ with even $i$ to $y$ is an onto p-morphism onto $K_2$: the even $y_i$ form a kernel (see the remarks to [Theorem 3](003-frames-with-kernel.md)). **Q.E.D.**

## Remarks and checks

**Check.** The list agrees with a brute-force enumeration of all kernel partitions of $C_m$ for $m=3,4,5,6,7,9$ (`scripts/pmorphic_images.py`): for example the images of $C_9$ are the reflexive point, $C_1$, $C_3$ and $C_9$, and those of $C_6$ are the reflexive point, $K_2$, $C_1$, $C_2$, $C_3$ and $C_6$.

- Checked by a second AI session in December 2026 (the last statements without a recorded check), not reviewed by a person. Correct. A brute-force enumeration of all set partitions of $C_m$ for $m=1,\dots,10$ gives exactly the images stated: the reflexive point, $C_d$ for $d\mid m$, and $K_2$ iff $m$ is even.
- *Lean: verified (14 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S015` (`Maths/Statements/S014.lean`): the images of the cycle frames, for any target frame. Only the standard axioms; the Lean statement was read by the author. No error found.
