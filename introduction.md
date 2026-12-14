# An introduction: modal logic, frames and characteristic formulae

*Written in December 2026 by an AI session from a conversation with the author; not reviewed by a person. It explains the background of the monograph (`thesis/monograph/`) and of the 2002 thesis (`thesis/original/`); numbers such as "Lemma 2.2" refer to the compiled monograph, and "S205" to the repository statement `thesis/statements/205-*.md`.*

Contents:

1. Modal logic and finite structures
2. A worked example: a model on three points
3. How the characteristic formula of a frame is built
4. Lemma 2.2, with a detailed proof

---

## 1. Modal logic and finite structures

Modal logic is a logic of relational structures seen from the inside: a formula is evaluated *at a point*, and it can only talk about the points reached by following arrows.

### The language

Start with propositional logic (variables $p, q, \dots$ and $\neg, \wedge, \vee, \to$) and add two operators:

- $\Box\varphi$ ("box $\varphi$"): $\varphi$ holds at every point reachable in one step;
- $\Diamond\varphi$ ("diamond $\varphi$"): $\varphi$ holds at some point reachable in one step, so $\Diamond\varphi = \neg\Box\neg\varphi$.

The original reading was "necessarily" and "possibly", hence the name. The same mathematics also reads as "after every step of a program", "the agent knows", "always in the future" or "it is provable that".

### Frames, valuations, models

A **frame** is a directed graph $\mathcal F = \langle S, R\rangle$: a set $S$ of points (worlds) and a relation $R \subseteq S\times S$. We write $s \to t$ for $sRt$ and call $t$ a successor of $s$.

A **valuation** is a map $V : \Phi \to 2^S$. To each propositional variable $p$ it assigns the *set* $V(p)$ of worlds where $p$ is true. The 2002 thesis uses exactly this notation (Definition 3.17). A frame with a valuation is a **model** (the thesis says *Kripke structure*) $\langle S, R, V\rangle$. Truth at a world is defined inductively (thesis, Definition 3.18):

- $s \models p$ iff $s \in V(p)$;
- $\neg$, $\wedge$, $\to$ as in propositional logic;
- $s \models \Box\varphi$ iff $t \models \varphi$ for every $t$ with $s \to t$;
- $s \models \Diamond\varphi$ iff $t \models \varphi$ for some $t$ with $s \to t$.

There are three levels of truth:

1. **at a world**: $\mathcal M \models_s \varphi$;
2. **in a model**: $\mathcal M \models \varphi$, if $\varphi$ holds at every world, for this one valuation $V$;
3. **on a frame**: $\mathcal F \models \varphi$, if $\varphi$ is true in *every* model based on $\mathcal F$, that is, for **every** valuation $V$.

With $n$ worlds and $m$ variables there are $(2^n)^m = 2^{nm}$ valuations, and frame validity asks the formula to survive all of them.

### Why "every valuation" matters

Take $\Box p \to p$ at a world $s$. For one valuation it says: if all successors of $s$ are in $V(p)$, then $s \in V(p)$. For frame validity it must hold for every $V$. Choose the most demanding one, $V(p) = R(s)$, exactly the successors of $s$. Then $\Box p$ holds at $s$ by construction, so $p$ must hold at $s$, that is $s \in R(s)$: **$s$ sees itself**. Conversely, if every point sees itself the formula holds under any $V$. So $\Box p \to p$ is valid on a frame exactly when the frame is **reflexive**. Quantifying over $V$ turned a statement about sets of worlds into a property of the graph.

Many formulae correspond to properties of $R$ in this way:

| formula | valid on a frame iff $R$ is |
|---|---|
| $\Box p \to p$ | reflexive |
| $\Box p \to \Box\Box p$ | transitive |
| $p \to \Box\Diamond p$ | symmetric |
| $\Diamond\top$ | serial (every point has a successor) |
| $\Box(\Box p \to p) \to \Box p$ (Löb) | transitive, with no infinite forward chains |

The first four are first-order properties. Löb's formula is not: no first-order sentence expresses well-foundedness.

In logical terms, translate each variable $p_i$ into a unary predicate $P_i$ (van Benthem's standard translation, thesis §3.3.3). Then:

- **validity in a model** is first-order: $\mathcal M \models \alpha$ iff $\mathcal M^{fo} \models \forall x\,\alpha^{fo}(x)$, with the $P_i$ given by $V$;
- **validity on a frame** is *monadic second-order*: $\mathcal F \models \alpha$ iff $\mathcal F \models \forall P_1\cdots\forall P_m\,\forall x\,\alpha^{fo}(x)$.

### Logics

A **normal modal logic** is a set of formulae that contains all propositional tautologies and the axiom $\mathbf K$: $\Box(p\to q) \to (\Box p \to \Box q)$. It is closed under modus ponens, substitution and **necessitation** (from $\varphi$ infer $\Box\varphi$). The smallest is $\mathbf K$, the set of formulae valid on all frames. The logic of any class of frames is a normal modal logic, and the central question runs the other way: *can it be axiomatised*, as $\mathbf K$ plus a list of axioms, and with finitely many? For example, the logic of reflexive transitive frames is $\mathbf{S4} = \mathbf K + (\Box p\to p) + (\Box p \to \Box\Box p)$.

Two tools compare frames:

- a **p-morphism** $f : \mathcal G \to \mathcal F$ is a map with
  - (forth) if $u \to v$ in $\mathcal G$, then $f(u) \to f(v)$ in $\mathcal F$;
  - (back) if $f(u) \to t$ in $\mathcal F$, then there is $v$ with $u \to v$ in $\mathcal G$ and $f(v) = t$.

  If $f$ is onto (written $\mathcal G \twoheadrightarrow \mathcal F$), everything valid on $\mathcal G$ is valid on $\mathcal F$;
- the **characteristic formula** $\chi_{\mathcal F}$ of a finite frame $\mathcal F$ fails on a frame exactly when that frame maps onto $\mathcal F$ (under a mild condition; Sections 3 and 4).

### Finite structures and zero-one laws

Finite frames matter in two ways.

1. **The finite model property.** Many logics ($\mathbf K$, $\mathbf{S4}$, …) are complete for their finite frames: a formula outside the logic is refuted on some *finite* frame. This often gives decidability.
2. **Zero-one laws.** For first-order logic, Glebskii, Kogan, Liogon'kii and Talanov, and Fagin, showed that on random graphs with $n$ points every sentence has probability tending to $0$ or $1$. The sentences with limit $1$ are those true in the countable random graph.

The modal analogue: take a random frame on $n$ points, each arrow present independently with probability $p$, and ask for the probability that a formula is *valid on the frame*. The formulae whose probability tends to $1$ form a normal logic, $\mathrm{ML}^{\mathrm{as}}$ (almost surely valid). The thesis distinguishes two cases:

- **validity in a random model**, with the valuation random too, is first-order after the translation, so the first-order zero-one law applies directly (thesis §3.3.3);
- **validity on a random frame**, with only $R$ random and $V$ ranging over all valuations, is second-order, and there is no general zero-one law. Some formulae have no limiting probability at all; the first known at depth 3 with one variable is in S213 (Theorem 12.22).

$\mathrm{ML}^{\mathrm{as}}$ is closely tied to the finite frames that random frames almost surely do **not** map onto, the *absent* frames: for such a frame $\mathcal F$ the formula $\chi_{\mathcal F}$ is almost surely valid. Goranko (2020) conjectured that these formulae axiomatise $\mathrm{ML}^{\mathrm{as}}$ over the logic $\mathrm{ML}^{\mathrm r}$ of the countable random frame (Conjecture 4.5), and that no finite set does (Conjecture 4.8). The monograph refutes the first (Theorems 13.2 and 13.24) and proves the second (Theorem 11.3). The open question is the **finite frame property**: is $\mathrm{ML}^{\mathrm{as}}$ the logic of the finite frames that are not absent?

Reading: Blackburn, de Rijke and Venema, *Modal Logic* (Cambridge 2001), chapters 1 to 4; Chagrov and Zakharyaschev, *Modal Logic* (Oxford 1997), for characteristic formulae and axiomatisation. The folder `research/` has notes on the literature.

---

## 2. A worked example: a model on three points

### The model

**Frame.** Worlds $S = \{x, y, z\}$, arrows $R = \{(x,y), (x,z), (y,z), (z,z)\}$:

```
   x ──→ y
   │     │
   └──→  z ←┐
         └──┘   (z sees itself)
```

so $R(x) = \{y, z\}$, $R(y) = \{z\}$, $R(z) = \{z\}$.

**Valuation** with two variables: $V(p) = \{x, z\}$, $V(q) = \{y\}$.

| world | $p$ | $q$ |
|---|---|---|
| $x$ | T | F |
| $y$ | F | T |
| $z$ | T | F |

### Formulae at each world

$\Box\alpha$: $\alpha$ at all successors; $\Diamond\alpha$: $\alpha$ at some successor.

| formula | $x$ (sees $y, z$) | $y$ (sees $z$) | $z$ (sees $z$) |
|---|---|---|---|
| $p$ | T | F | T |
| $q$ | F | T | F |
| $\Diamond p$ | **T** ($z$ has $p$) | **T** ($z$ has $p$) | **T** ($z$ has $p$) |
| $\Diamond q$ | **T** ($y$ has $q$) | **F** ($z$ lacks $q$) | **F** ($z$ lacks $q$) |
| $\Box p$ | **F** ($y$ lacks $p$) | **T** ($z$ has $p$) | **T** ($z$ has $p$) |
| $\Box(p \vee q)$ | **T** ($y$: $q$, $z$: $p$) | **T** | **T** |
| $p \to \Diamond q$ | **T** ($p$ and $\Diamond q$) | **T** ($p$ false) | **F** ($p$ true, $\Diamond q$ false) |
| $\Diamond\Box p$ | **T** ($y$ has $\Box p$) | **T** ($z$ has $\Box p$) | **T** ($z$ has $\Box p$) |
| $\Box\Diamond p$ | **T** ($y, z$ have $\Diamond p$) | **T** ($z$ has $\Diamond p$) | **T** ($z$ has $\Diamond p$) |

Note that $\Diamond p$ is true at $y$ although $p$ is false there: $\Diamond$ looks only at the successors, and $y$'s one successor $z$ has $p$.

### The three levels on this example

- **At a world:** $p \to \Diamond q$ is true at $x$ and $y$ and false at $z$.
- **In the model:** $p \to \Diamond q$ is not valid in this model (it fails at $z$). $\Box(p\vee q)$, $\Diamond\Box p$ and $\Box\Diamond p$ are valid in it.
- **On the frame:** being valid in this model is not enough.
  - $\Box\Diamond p$ is **not** valid on the frame. Under $V(p) = \emptyset$, $\Diamond p$ is false everywhere, so $\Box\Diamond p$ fails at $x$.
  - $\Box p \to \Box\Box p$ **is** valid on the frame. The frame is transitive ($x\to y\to z$ with $x \to z$; $y \to z \to z$ with $y \to z$; $x \to z \to z$ with $x\to z$), and transitivity is the property this formula defines, so it holds under all $2^{3\cdot2} = 64$ valuations.

This is the thesis's distinction between validity in a structure and validity on a frame.

---

## 3. How the characteristic formula of a frame is built

### The aim

For a finite frame $\mathcal F$ we want one formula $\chi_{\mathcal F}$ that **fails on a frame $\mathcal G$ exactly when $\mathcal G$ maps onto $\mathcal F$**. Then "$\chi_{\mathcal F}$ is almost surely valid" means "random frames almost surely do not map onto $\mathcal F$", that is, $\mathcal F$ is absent, and absent frames give candidate axioms of $\mathrm{ML}^{\mathrm{as}}$.

The idea is to write a formula $\delta_{\mathcal F}$ that says at one point: *"I carry exactly one label, a point of $\mathcal F$, and my neighbourhood looks like that point's neighbourhood in $\mathcal F$"*. Then require $\delta_{\mathcal F}$ everywhere, and negate.

### Step 1: one variable per point

Let $\mathcal F$ have points $s_1, \dots, s_k$. Take distinct variables $p_1, \dots, p_k$, and read "$p_i$ is true at $u$" as "$u$ is sent to $s_i$". A valuation is then a candidate map $\mathcal G \to \mathcal F$.

### Step 2: the description $\delta_{\mathcal F}$, five groups of conjuncts

Write $\mathbf E\psi := \Diamond\Diamond\psi$ ("$\psi$ somewhere", on the frames below).

$$
\delta_{\mathcal F} \;=\; \underbrace{\bigwedge_i \mathbf E p_i}_{(1)} \;\wedge\; \underbrace{\bigvee_i p_i}_{(2)} \;\wedge\; \underbrace{\bigwedge_{i\ne j}(p_i \to \neg p_j)}_{(3)} \;\wedge\; \underbrace{\bigwedge_{s_i \to s_j}(p_i \to \Diamond p_j)}_{(4)} \;\wedge\; \underbrace{\bigwedge_{s_i \not\to s_j}(p_i \to \neg\Diamond p_j)}_{(5)}
$$

1. **$\mathbf E p_i$ for every $i$:** every label is used somewhere, so the map is **onto**.
2. **$\bigvee_i p_i$:** the point carries at least one label.
3. **$p_i \to \neg p_j$ for $i \ne j$:** and at most one. With (2), every point carries **exactly one** label, so the sets $V(p_1), \dots, V(p_k)$ form a **partition** of $\mathcal G$.
4. **$p_i \to \Diamond p_j$ for each arrow $s_i \to s_j$ of $\mathcal F$:** a point labelled $s_i$ has a successor labelled $s_j$. This is **back**.
5. **$p_i \to \neg\Diamond p_j$ for each missing arrow $s_i \not\to s_j$ of $\mathcal F$:** a point labelled $s_i$ has *no* successor labelled $s_j$. This is **forth**, in contrapositive form.

The whole arrow relation of $\mathcal F$ is written into $\delta_{\mathcal F}$: the arrows present in group (4), the arrows absent in group (5). Loops count too: $s_i \to s_i$ gives $p_i \to \Diamond p_i$, and a missing loop gives $p_i \to \neg\Diamond p_i$.

### Step 3: "everywhere", and the negation

Write $\mathbf A\psi := \Box\Box\psi$. Then

$$\chi_{\mathcal F} \;=\; \neg\,\mathbf A\,\delta_{\mathcal F} \;=\; \neg\Box\Box\,\delta_{\mathcal F}.$$

This is Goranko's Definition 2.2 and the thesis's Definition 3.24; the monograph has it in §2.2.

**Why $\Box\Box$?** A modal formula can only look along arrows; there is no direct way to say "at every point". $\Box\Box\psi$ at $w$ says: $\psi$ holds at every point reachable from $w$ in **exactly two** steps. Call a frame **2-step complete** if every point reaches every point (itself included) in exactly two steps. On such a frame, $\Box\Box\psi$ at one point means $\psi$ at every point, and $\Diamond\Diamond\psi$ means $\psi$ somewhere. The frames that matter have this property:

- a frame with a **central point** $x$ (a loop, and arrows to and from every point): $u \to x \to v$ for all $u, v$, using the loop when $v = x$;
- random frames, almost surely;
- the countable random frame $\mathcal F^r$.

$\delta_{\mathcal F}$ has depth 2 (the $\Diamond\Diamond$ in group 1), so $\chi_{\mathcal F}$ has **modal depth 4** and **$k$ variables**. Over $\mathrm{ML}^{\mathrm r}$ it is interderivable with a formula of depth 3 in $\lceil\log_2 k\rceil$ variables, by coding the labels in binary (S205, Theorem 3.10).

### Example: the two-point frame $K_2$

$K_2$ has a central point $x$ (with a loop) and one point $y$ **without** a loop, with $x \to y$ and $y \to x$. Variables: $p_1$ for $x$, $p_2$ for $y$.

| group | conjuncts |
|---|---|
| (1) onto | $\Diamond\Diamond p_1 \wedge \Diamond\Diamond p_2$ |
| (2), (3) partition | $(p_1 \vee p_2) \wedge (p_1 \to \neg p_2) \wedge (p_2 \to \neg p_1)$ |
| (4) arrows $x\to x$, $x \to y$, $y \to x$ | $(p_1 \to \Diamond p_1) \wedge (p_1 \to \Diamond p_2) \wedge (p_2 \to \Diamond p_1)$ |
| (5) missing arrow $y \not\to y$ | $p_2 \to \neg\Diamond p_2$ |

$\chi_{K_2} = \neg\Box\Box(\text{all of the above})$.

**What refuting it means.** Suppose a 2-step complete frame $\mathcal G$ refutes $\chi_{K_2}$. Then under some valuation $\delta$ holds at every point (Section 4, step 1). Let $C = V(p_2)$ and read each conjunct at an arbitrary point $u$:

| conjunct, true at every $u$ | what it says about $C$ |
|---|---|
| $(p_1 \vee p_2)$, $\neg(p_1\wedge p_2)$ | every point is in exactly one of $V(p_1)$ and $C$; $V(p_1)$ is the complement of $C$ |
| $p_2 \to \neg\Diamond p_2$ | if $u \in C$, $u$ has no successor in $C$: **no arrows inside $C$, not even loops** |
| $p_1 \to \Diamond p_2$ | if $u \notin C$, $u$ has a successor in $C$: **every point outside $C$ sees $C$** |
| $\Diamond\Diamond p_2$ | **$C$ is non-empty** |
| $p_2 \to \Diamond p_1$, $p_1 \to \Diamond p_1$, $\Diamond\Diamond p_1$ | automatic in a frame with a central point: $x$ has a loop, so $x\notin C$, and everything sees $x$ |

So $C$ is a **kernel**: a non-empty set with no arrows inside it that every point outside it sees. **$\mathcal G$ refutes $\chi_{K_2}$ iff $\mathcal G$ has a kernel**, and the refuting valuation *is* the kernel. A random frame almost surely has none, since a kernel would need about $\log_2 n$ independent points that every other point sees. So $K_2$ is absent and $\chi_{K_2}$ is almost surely valid. This is the kernel formula $\kappa$. By S225 (Theorem 12.10) it is the only characteristic formula that matters at depth 3 with one variable.

### Why this is the right tool

- **Transfer** (S9, Lemma 2.5): if $\mathcal F \twoheadrightarrow \mathcal F'$, then $\chi_{\mathcal F'} \vdash_K \chi_{\mathcal F}$. Substituting $p'_k := \bigvee_{h(s_i) = s'_k} p_i$ turns $\delta_{\mathcal F}$ into $\delta_{\mathcal F'}$. So a frame that maps onto a smaller absent frame gives no new axiom; only the minimal absent frames, the *axiom frames*, matter.
- **Independence** (S11, Theorem 2.6): $\mathcal F$ refutes $\chi_{\mathcal F}$ (take the identity map) and validates $\chi_{\mathcal F_1}$ for every $\mathcal F_1$ that is not an image of $\mathcal F$. So the characteristic formulae of the axiom frames are independent of one another.

---

## 4. Lemma 2.2, with a detailed proof

> **Lemma 2.2.** Let $\mathcal G$ be 2-step complete and $\mathcal F$ finite. Then $\mathcal G \not\models \chi_{\mathcal F}$ if and only if $\mathcal G \twoheadrightarrow \mathcal F$.

Here $\mathcal F$ has points $s_1, \dots, s_k$, $\chi_{\mathcal F} = \neg\Box\Box\,\delta_{\mathcal F}$ with $\delta_{\mathcal F}$ as in Section 3, and $\mathcal G \twoheadrightarrow \mathcal F$ means that there is a surjective p-morphism from $\mathcal G$ onto $\mathcal F$.

### A preliminary: refuting $\chi_{\mathcal F}$ means $\delta_{\mathcal F}$ holds everywhere

**Claim.** For a 2-step complete $\mathcal G$: $\mathcal G \not\models \chi_{\mathcal F}$ iff there is a valuation $V$ under which $\delta_{\mathcal F}$ is true at **every** point of $\mathcal G$.

*Proof.*

1. **Refutation is an existential statement.** $\chi_{\mathcal F}$ is valid on $\mathcal G$ when it is true at every point under every valuation. So $\mathcal G \not\models \chi_{\mathcal F}$ means: there are a valuation $V$ and a point $w$ at which $\chi_{\mathcal F}$ is **false**.
2. **Negation.** $\chi_{\mathcal F} = \neg\Box\Box\delta_{\mathcal F}$ is false at $w$ iff $\Box\Box\delta_{\mathcal F}$ is true at $w$.
3. **Two boxes.** $\Box\Box\delta$ at $w$ means: for every successor $v$ of $w$, $\Box\delta$ holds at $v$, that is, for every successor $u$ of $v$, $\delta$ holds at $u$. So **$\delta$ holds at every point reachable from $w$ in exactly two steps**.
4. **2-step completeness.** Every point of $\mathcal G$ is reachable from $w$ in exactly two steps. So $\delta$ holds at every point.

Conversely, if $\delta$ holds at every point under $V$, then $\Box\Box\delta$ holds at every point (each point two steps away is in particular a point), so $\chi_{\mathcal F}$ is false at every point, and $\mathcal G \not\models \chi_{\mathcal F}$. $\square$

Without 2-step completeness step 4 fails. In the frame $z \rightleftarrows y$ (no loops), the only point exactly two steps from $z$ is $z$ itself, so $\Box\Box\delta$ at $z$ says nothing about $y$. The 2002 thesis stated the lemma for frames of "diameter 2" (every point reachable in *at most* two steps, Definition 3.22). That is too weak for exactly this reason; the repair is 2-step completeness (`thesis/logic.md`, §0). Frames with a central point and random frames have it, so no conclusion of the thesis changes.

### Direction 1: if $\mathcal G \not\models \chi_{\mathcal F}$, then $\mathcal G \twoheadrightarrow \mathcal F$

By the Claim, fix a valuation $V$ under which $\delta_{\mathcal F}$ is true at every point $y$ of $\mathcal G$.

**Exactly one label at each point.** At $y$, conjunct (2) gives at least one $p_i$ true and conjunct (3) gives at most one. So exactly one is true; call its index $i(y)$. This holds at every $y$, because $\delta$ holds everywhere. So

$$ f : \mathcal G \to \mathcal F,\qquad f(y) = s_{i(y)} $$

is a well-defined function. Equivalently, the sets $V(p_1), \dots, V(p_k)$ partition the points of $\mathcal G$, and $f$ sends the block $V(p_i)$ to $s_i$. This is the sentence of the thesis's proof of Lemma 3.26: "every world $y \in \mathcal G$ satisfies exactly one propositional variable $p_{i(y)}$".

**Onto.** Conjunct (1), $\Diamond\Diamond p_i$, holds at any point, so some point $w$ has $p_i$, and $f(w) = s_i$. Every $s_i$ has a preimage.

**Forth.** Let $u \to v$ in $\mathcal G$, and suppose for contradiction that $f(u) \not\to f(v)$ in $\mathcal F$, that is, $s_{i(u)} \not\to s_{i(v)}$. Then conjunct (5) contains $p_{i(u)} \to \neg\Diamond p_{i(v)}$, which holds at $u$. Since $p_{i(u)}$ is true at $u$, so is $\neg\Diamond p_{i(v)}$, i.e. $\Box\neg p_{i(v)}$: no successor of $u$ has $p_{i(v)}$. But $v$ is a successor of $u$ and has $p_{i(v)}$. Contradiction. So $f(u) \to f(v)$.

**Back.** Let $f(u) = s_i$ and $s_i \to s_j$ in $\mathcal F$. Conjunct (4) contains $p_i \to \Diamond p_j$, which holds at $u$. Since $p_i$ holds at $u$, so does $\Diamond p_j$: there is $v$ with $u \to v$ and $p_j$ true at $v$, i.e. $f(v) = s_j$.

So $f$ is a surjective p-morphism, and $\mathcal G \twoheadrightarrow \mathcal F$. The partition $V(p_1), \dots, V(p_k)$ is what the monograph calls an **$\mathcal F$-partition** of $\mathcal G$, with **clusters** $P_{s_i} = V(p_i)$.

### Direction 2: if $\mathcal G \twoheadrightarrow \mathcal F$, then $\mathcal G \not\models \chi_{\mathcal F}$

Let $f : \mathcal G \to \mathcal F$ be a surjective p-morphism, and define the valuation from its fibres:

$$ V(p_i) = f^{-1}(s_i) = \{\, y \in \mathcal G : f(y) = s_i \,\}. $$

By the Claim it suffices to show that $\delta_{\mathcal F}$ is true at every point. Fix $y$ and let $f(y) = s_k$. Since $f$ is a function, $y$ lies in exactly one fibre: $p_k$ is true at $y$, and $p_j$ is false at $y$ for every $j \ne k$.

- **(2) $\bigvee_i p_i$:** true, since $p_k$ is.
- **(3) $p_i \to \neg p_j$ ($i\ne j$):** only $p_k$ is true at $y$, so every such implication holds.
- **(4) $p_i \to \Diamond p_j$ for $s_i \to s_j$:** if $i \ne k$, $p_i$ is false at $y$ and the implication holds trivially. If $i = k$: $f(y) = s_k \to s_j$, so by **back** there is $t$ with $y \to t$ and $f(t) = s_j$. Then $t \in V(p_j)$, so $\Diamond p_j$ holds at $y$.
- **(5) $p_i \to \neg\Diamond p_j$ for $s_i \not\to s_j$:** trivial if $i\ne k$. If $i = k$, suppose $\Diamond p_j$ held at $y$. Then $y \to t$ for some $t$ with $f(t) = s_j$, and **forth** gives $s_k = f(y) \to f(t) = s_j$, contradicting $s_k \not\to s_j$. So $\neg\Diamond p_j$ holds at $y$.
- **(1) $\Diamond\Diamond p_i$:** by **surjectivity** some $w$ has $f(w) = s_i$, so $w \in V(p_i)$, and by **2-step completeness** there is a path $y \to v \to w$. So $\Diamond\Diamond p_i$ holds at $y$.

So $\delta_{\mathcal F}$ holds at every point under $V$, and by the Claim $\mathcal G \not\models \chi_{\mathcal F}$. $\blacksquare$

### What each property is used for

| part of $\delta_{\mathcal F}$ | property of $f$ |
|---|---|
| (2) at least one $p_i$, (3) at most one | $f$ is a function |
| (1) every $p_i$ somewhere | $f$ is onto (with 2-step completeness of $\mathcal G$ for $\Diamond\Diamond$) |
| (4) $p_i \to \Diamond p_j$ for arrows of $\mathcal F$ | back |
| (5) $p_i \to \neg\Diamond p_j$ for missing arrows of $\mathcal F$ | forth |

Direction 1 reads the table from left to right: a valuation that makes $\delta_{\mathcal F}$ true everywhere gives a function, onto, with back and forth. Direction 2 reads it from right to left.

### A remark: when $\mathcal F$ is itself 2-step complete

If $\mathcal F$ is 2-step complete (for instance, if it has a central point), Direction 2 holds for **every** frame $\mathcal G$, 2-step complete or not (monograph, remark after Lemma 2.2):

1. $\mathcal F$ refutes $\chi_{\mathcal F}$: apply Direction 2 to the identity map $\mathcal F \to \mathcal F$, which is a surjective p-morphism, using that $\mathcal F$ is 2-step complete.
2. Validity is preserved by onto p-morphisms. If $\mathcal G \twoheadrightarrow \mathcal F$ and $\mathcal G$ validated $\chi_{\mathcal F}$, then so would $\mathcal F$, contradicting step 1.

The 2-step completeness of $\mathcal G$ is needed only in Direction 1, where it turns $\Box\Box$ into "everywhere".
