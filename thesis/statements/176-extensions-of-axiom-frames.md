# Theorem 176: An axiom frame whose images with a lone central point are complete has an axiom one-point extension

*New in December 2026 (after the renumbering; it had no earlier name). Range of $p$: every p (for which $\mathcal F$ is an axiom frame). From the question whether every axiom frame has an axiom one-point extension ([axiom-patterns.md](../axiom-patterns.md)). [Index and notation](README.md).*

Notation as in [Theorem 175](175-one-point-extensions.md): $\mathcal F$ has central point $x$ and non-central points $V=\{y_1,\dots,y_k\}$; $N(z)$ is the set of non-central points to which $z$ has no arrow. $\mathcal F^{O,\ell}$ is $\mathcal F$ with a new non-central point $w$ such that:

- no old non-central point has an arrow to $w$;
- $x$ and $w$ have arrows to each other;
- $w$ has an arrow to $y\in V$ iff $y\notin O$, and a loop iff $\ell=1$.

$(O,\ell)$ is a *twin* of $z\in V$ if $O\setminus\{z\}=N(z)\setminus\{z\}$ and [$z$ has a loop] $\iff$ [$z\notin O$ or $\ell=1$]. A congruence is *proper* if it has at least two blocks and fewer blocks than the frame has points.

**Theorem 176.** Fix $0<p<1$. Let $\mathcal F$ be an axiom frame for $p$ with $k\ge1$ non-central points. Suppose that every proper congruence of $\mathcal F$ in which $\{x\}$ is a block has a complete quotient. Let $\Sigma$ be the set of sinks of $\mathcal F$, and let $(O,\ell)$ satisfy:

- $\Sigma\subseteq O$, $O\ne\emptyset$ and $O\ne V$;
- $(O,\ell)$ is not a twin of any $z\in V$.

Then $\mathcal F^{O,\ell}$ is an axiom frame for $p$. Every proper quotient of it is one of the following:

- a proper quotient of $\mathcal F$;
- a complete frame;
- a complete frame with one extra point that no other non-central point sees, as in Theorem 175(c), which is present by Lemma 10.

*Proof.* *Absent.* An old point $y$ is a sink of $\mathcal F^{O,\ell}$ only if it is a sink of $\mathcal F$ and $w$ has an arrow to it, that is, $y\in\Sigma\setminus O=\emptyset$. The point $w$ is not a sink, because the old non-central points have no arrow to it. So $\mathcal F^{O,\ell}$ has no sink and is absent by [Theorem 99](099-frames-without-a-sink.md).

*Quotients.* Let $\theta$ be a proper congruence of $\mathcal F^{O,\ell}$, and let $\theta'$ be its restriction to the points of $\mathcal F$. As in the proof of Theorem 175, $\theta'$ is a congruence of $\mathcal F$: no old point has an arrow to $w$, so a point of $\mathcal F$ has an arrow into a block $C$ iff it has one into $C\setminus\{w\}$. The three cases there show that $\theta'$ is proper; they use only $O\ne\emptyset$ and the absence of twins.

- *Case 2 ($w$ in the block of $x$) and Case 3 ($w$ in a non-central block with old points).* The blocks of $\theta$ and of $\theta'$ correspond, and the old points have arrows into corresponding blocks. The point $w$ has arrows into exactly the blocks that the old points of its own block have arrows into. So $\mathcal F^{O,\ell}/\theta\cong\mathcal F/\theta'$, a proper quotient of the axiom frame $\mathcal F$, and it is not absent.
- *Case 1 ($\{w\}$ is a block).* Every old non-central point lacks an arrow to $w$. So the block of $x$ is $\{x\}$, both in $\theta$ and in $\theta'$ (Proposition 167(c)). By hypothesis $\mathcal F/\theta'$ is complete. The quotient is then $\mathcal F/\theta'$ with the point $\{w\}$ added, exactly as in Theorem 175(c). Since $O\ne V$, Lemma 10 applies with $S=\{\{w\}\}$, so the quotient is present.

No proper quotient is absent, so $\mathcal F^{O,\ell}$ is an axiom frame (Proposition 167(d)). **Q.E.D.**

## Remarks

- **What it covers** (classifier, $p=\tfrac12$). The hypothesis holds for the following axiom classes:

  | $k$ | 1 | 2 | 3 | 4 | 5 |
  |---|---|---|---|---|---|
  | axiom classes satisfying the hypothesis | 1 of 1 | 2 of 2 | 9 of 22 | 194 of 408 | 18,824 of 31,403 |
  | of these, with a sink | | | 1 | 19 | 707 |

  An admissible $(O,\ell)$ exists for every one of them with $3\le k\le5$. None exists for $K_2$ and $K_9$ ($k=1,2$), but $K_2$ is simple and extends by Theorem 175(b) with $O=V$, and $K_9$ has axiom one-point extensions in which some old point sees $w$ (found by the classifier).

  The theorem was tested on every admissible extension of these classes with $k=2,\dots,5$: all 2, 59, 3,838 and 932,890 of them are axiom frames by the classifier. For $k=5$ the extensions have seven points; the classifier settles every one of them as absent, and none has an absent proper image.
- Without the hypothesis the Case 1 quotient is a proper quotient of $\mathcal F$, which is only known to be not absent, with an extra point that no non-central point sees. Its presence is not known in general, and [Proposition 177](177-frame-29951-has-no-axiom-extension.md) shows that some axiom frames have no axiom one-point extension at all.
- $\Sigma\ne V$ always holds for an absent frame (a frame in which every point is a sink has all arrows and is present, Lemma 10 with $S=\emptyset$), so admissible pairs can exist.
- Rigid frames (Theorem 175) satisfy the hypothesis. Theorem 176 drops the condition on the quotients in which the central block is larger, and allows sinks, provided $O$ contains them.
- Checked by a second AI session, not reviewed by a person. Correct; no missed case. The referee's own code reproduced the coverage table (1, 2, 9, 194, 18,824 classes, with a sink 0, 0, 1, 19, 707) and the 2, 59, 3,838 and 932,890 admissible extensions, all without an absent proper image. A redundant step in the proof was moved to the remarks.
- *Lean: verified (15 December 2026)*, in the Lean project `/Users/rschamm/wip/maths`, `Modal.S176` (`Maths/Statements/S176.lean`), for 0 < p < 1, by the three cases here; the quotients are shown to be smaller images of F (the full isomorphism with F/θ′ is not formalised); k ≥ 1 follows from O ≠ ∅. No error found. Only the standard axioms; the Lean statement was read by the author.
