# Corollary 56: Frame 221 is present for q > 0.0687 and oscillates below

*Formerly Corollary 3 of second-moment-theorem.md. Range of $p$: all p. First needed for the five-point frames ([five-point-frames.md](../five-point-frames.md)). [Index and notation](README.md).*

**Corollary 56.** Frame 221 is present for $q>1/(e\gamma_+)\approx0.0687$. For $q<1/(e\gamma_+)\approx0.068677$ the probability (*corrected 12 December 2026, from the referee of chapter 6 of the monograph: the proof gives every such $q$; it said $q<0.0686$*) of a 221-partition has $\liminf0$ and $\limsup1$.

*Proof.* By [Theorem 55](055-frame-221-every-p.md), with its exponent $\psi$ and the number $\gamma_+\approx5.357$ defined there. For $q>1/(e\gamma_+)$ every $\Lambda_n$ has a point in a closed subinterval of $(\frac1e,\gamma_+)$ that depends only on $q$, so $\psi\ge\delta$ throughout. For smaller $q$ there are positions where $\Lambda_n$ has no point in $[\frac1e,\gamma_+]$, so $\psi<0$; and positions where it contains $2$, so $\psi=2\ln2$. **Q.E.D.**

Unlike type E, frame 221 is never absent: the best position always has exponent $2\ln2$.

- Checked by a second AI session in December 2026 (a referee pass on the older statements), not reviewed by a person. Correct: present for $q>1/(e\gamma_+)=0.068677$ ($\gamma_+=5.35669$).

- Checked by a second AI session in December 2026 (the last statements without a recorded check, and Lemma 33 in full), not reviewed by a person. Correct: $\gamma_+=5.35669$ and $1/(e\gamma_+)=0.068677$ were recomputed. Precision: for $q<1/(e\gamma_+)$ one needs $\psi\le-\delta$ on an interval of positions, which holds by the continuity of $\psi$ in the position; "$\psi<0$" alone is not enough for Theorem 55 (b). Nothing is said about $q$ between $0.0686$ and $0.0687$.

- *Lean: verified (22 December 2026)*, in the Lean project [`lean/`](../../lean), `Modal.Random.S056`, `S056_present`, `S056_oscillating`, `S056_limsup_eq`, `S056_liminf_eq` (`Maths/Statements/S056.lean`, `Maths/Random/S056*.lean`), for every $p$, in full: present for $q>1/(e\gamma_+)$, $\liminf0$ and $\limsup1$ for $q<1/(e\gamma_+)$, and $\limsup1$ for every $p$. $\gamma_+$ is the largest solution of $2+2\ln\gamma=\gamma$, with $5.35<\gamma_+<5.36$ and $0.0686<1/(e\gamma_+)<0.0688$ proved (not more digits). The half $\liminf0$ uses fixed margins $a<\frac1e<\gamma_+<b$ and a shorter first moment than Theorem 55(b)'s. By an AI session, not reviewed by a person; the Lean statement is still to be read by the author.
