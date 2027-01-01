# An introduction: modal logic, frames and characteristic formulae

*Written in December 2026 by an AI session from a conversation with the author; not reviewed by a person. It explains the background of the monograph (`thesis/monograph/`) and of the 2002 thesis (`thesis/original/`); numbers such as "Lemma 2.2" refer to the compiled monograph, and "S205" to the repository statement `thesis/statements/205-*.md`.*

Contents:

1. Modal logic and finite structures
2. A worked example: a model on three points
3. How the characteristic formula of a frame is built
4. Lemma 2.2, with a detailed proof
5. Formulae with one variable, part 1: colours and 1-types
6. Formulae with one variable, part 2: 2-types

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

---

## 5. Formulae with one variable, part 1: colours and 1-types

*Added 1 January 2027 by an AI session from a conversation with the author; not reviewed by a person.*

Chapter 14 of the monograph classifies "the 65,761 normal forms of depth 3 with one variable". This section and the next ones build that object from the ground up. This part stops at the **1-types**; the 2-types and 3-types come later. The repository statements behind it are S206 (formulae as sets of types), S218 (why only frames with a central point matter) and S219 (the enumeration).

### The setting: one variable, so each point has a colour

From now on there is **one** propositional variable $p$. A valuation is then just a set $V(p)$ of points. It is convenient to think of it as a **colouring**:

- a point has **colour 1** if $p$ is true there,
- and **colour 0** if $p$ is false there.

We draw colour 1 as a filled dot `●` and colour 0 as an open dot `○`. Frame validity asks a formula to hold under **every** colouring. With $n$ points there are $2^n$ colourings.

The **modal depth** of a formula is the largest number of nested $\Box$/$\Diamond$: $p$ has depth 0, $\Diamond p\to p$ has depth 1, $\Box\Diamond p$ has depth 2, and $\Diamond\Box\Diamond p$ has depth 3.

### Depth 0: the colour

A formula of depth 0 is a Boolean combination of $p$. At a point it can see only the point's own colour. Up to equivalence there are four of them: $\bot$, $p$, $\neg p$ and $\top$. Each is the disjunction of the colours at which it holds; $p$ is "colour 1", and $\top$ is "colour 0 or colour 1".

So the **0-type** of a point is its colour $c\in\{0,1\}$. It is everything that depth-0 formulae can say about the point.

### Depth 1: the 1-type

A formula of depth 1 can additionally look **one step** ahead, through $\Diamond p$ ("some successor has colour 1") and $\Diamond\neg p$ ("some successor has colour 0"). These are the only new facts: $\Box p=\neg\Diamond\neg p$ and $\Box\neg p=\neg\Diamond p$, and $\Diamond$ distributes over $\vee$. What a point knows at depth 1 is therefore

> its own colour $c$, and the set $K\subseteq\{0,1\}$ of the colours among its successors.

The pair $(c,K)$ is the point's **1-type**.

**Example.** A point of colour 1 whose successors are all of colour 0 has 1-type $(1,\{0\})$:

```
        ● u            u has colour 1
       ╱ ╲
      ↓   ↓
      ○   ○            its successors have colour 0
                       1-type of u:  (1, {0})
```

**How many 1-types are there?** There are 2 choices of $c$ and 4 of $K$, so 8. The case $K=\emptyset$ is a point **without successors**, a dead end. In the frames that matter here (random frames, and frames with a central point) every point has a successor, so $K\neq\emptyset$. That leaves **six** 1-types:

| 1-type $(c,K)$ | in words | formula |
|---|---|---|
| $(0,\{0\})$ | colour 0, sees only colour 0 | $\neg p\wedge\Box\neg p$ |
| $(0,\{1\})$ | colour 0, sees only colour 1 | $\neg p\wedge\Box p$ |
| $(0,\{0,1\})$ | colour 0, sees both colours | $\neg p\wedge\Diamond p\wedge\Diamond\neg p$ |
| $(1,\{0\})$ | colour 1, sees only colour 0 | $p\wedge\Box\neg p$ |
| $(1,\{1\})$ | colour 1, sees only colour 1 | $p\wedge\Box p$ |
| $(1,\{0,1\})$ | colour 1, sees both colours | $p\wedge\Diamond p\wedge\Diamond\neg p$ |

(On frames where every point has a successor, $\Box\neg p$ already implies $\Diamond\neg p$, so the formulae can be written this short.)

The formula in the last column is the 1-type's **characteristic formula**. It holds at a point exactly when the point has that 1-type. In general the characteristic formula of $(c,K)$ is

$$
\widehat{(c,K)} \;=\; \ell_c\;\wedge\;\bigwedge_{k\in K}\Diamond\ell_k\;\wedge\;\Box\bigvee_{k\in K}\ell_k,
\qquad \ell_1=p,\ \ell_0=\neg p .
$$

It says three things: the point's own colour, that each colour in $K$ occurs among the successors, and that no other colour does. This "own part, $\Diamond$ for each member, $\Box$ of the disjunction" pattern is exactly how the 2-types and 3-types will be described, one level up each time.

### A worked example: the three-point model again

Take the frame of Section 2 ($x\to y$, $x\to z$, $y\to z$, $z\to z$) with only the variable $p$, and $V(p)=\{x,z\}$:

```
   ● x ─────→ ○ y
   │            │
   │            ↓
   └─────────→ ● z ←┐
                └───┘
```

| point | colour | successors | their colours $K$ | 1-type |
|---|---|---|---|---|
| $x$ | 1 | $y, z$ | $\{0,1\}$ | $(1,\{0,1\})$ |
| $y$ | 0 | $z$ | $\{1\}$ | $(0,\{1\})$ |
| $z$ | 1 | $z$ | $\{1\}$ | $(1,\{1\})$ |

Now **recolour**: $V(p)=\{y\}$ (only $y$ filled).

```
   ○ x ─────→ ● y
   │            │
   │            ↓
   └─────────→ ○ z ←┐
                └───┘
```

| point | colour | $K$ | 1-type |
|---|---|---|---|
| $x$ | 0 | $\{0,1\}$ ($y$ has colour 1, $z$ colour 0) | $(0,\{0,1\})$ |
| $y$ | 1 | $\{0\}$ | $(1,\{0\})$ |
| $z$ | 0 | $\{0\}$ | $(0,\{0\})$ |

The frame is the same; only the colouring changed, and with it every 1-type. Frame validity must survive all $2^3=8$ colourings, so what matters is **which 1-types can appear under some colouring**. That set depends on the arrows alone.

### Every depth-1 formula is a set of 1-types

Since a depth-1 formula sees only the colour and $K$, its truth at a point depends only on the point's 1-type. So each depth-1 formula $\varphi$ is determined by the set of 1-types at which it is true. It is equivalent to the disjunction of their characteristic formulae. This is the **normal form** at depth 1.

**Example: $\Diamond p\to p$** ("if a successor has colour 1, so do I").

| 1-type | $\Diamond p$ | $p$ | $\Diamond p\to p$ |
|---|---|---|---|
| $(0,\{0\})$ | F | F | **T** |
| $(0,\{1\})$ | T | F | **F** |
| $(0,\{0,1\})$ | T | F | **F** |
| $(1,\{0\})$ | F | T | **T** |
| $(1,\{1\})$ | T | T | **T** |
| $(1,\{0,1\})$ | T | T | **T** |

So $\Diamond p\to p$ is equivalent to "the 1-type is not $(0,\{1\})$ and not $(0,\{0,1\})$". In the first colouring of the example, $y$ has 1-type $(0,\{1\})$, and indeed $\Diamond p\to p$ fails at $y$: $y$ sees $z$, which has $p$, while $y$ itself does not.

Consequently:

- **Counting.** There are $2^6=64$ depth-1 formulae in $p$ up to equivalence, one for each set of 1-types.
- **Validity becomes a question about types.** $\varphi$ is valid on a frame iff no colouring gives any point a 1-type outside $\varphi$'s set. Equivalently, for every 1-type $t$ where $\varphi$ fails, the formula "not $\hat t$" is valid on the frame. The logics are thus determined by which types can occur. At depth 3 with one variable this is the whole method of Chapter 14: for each type $\tau$, decide whether "not $\hat\tau$" belongs to the logic.

### Frames with a central point: from six 1-types to four

S218 shows that for the question of Chapter 14 (is $\mathrm{ML}^{\mathrm{as}}$ the logic of the finite frames that are not absent?) only finite frames with a **central point** matter. A central point is a point $c$ that sees every point, itself included, and is seen by every point. This removes two of the six 1-types.

**Every point sees $c$.** So the colour of $c$ belongs to every $K$. Say $c$ has colour 0; if it has colour 1, exchange $p$ and $\neg p$ everywhere, which changes nothing essential. Then no point has $K=\{1\}$, and the types $(0,\{1\})$ and $(1,\{1\})$ cannot occur. Four remain. They have names that are used throughout the repository:

| name | 1-type | in words |
|---|---|---|
| $g_0$ | $(0,\{0,1\})$ | colour 0, sees both colours |
| $g_1$ | $(1,\{0,1\})$ | colour 1, sees both colours |
| $d_1$ | $(1,\{0\})$ | colour 1, sees **no** colour 1 |
| $e_0$ | $(0,\{0\})$ | colour 0, sees **no** colour 1 |

$c$ sees every point. So if both colours occur, $c$ has type $g_0$. The only colour that a point can fail to see is colour 1.

**Random frames behave the same way** (S219(a)). In a random frame any two points $u,v$ almost surely have a common successor $w$: the probability that they do not is at most $n^2(3/4)^n$. Now suppose $u$ saw only colour 1 and $v$ only colour 0. Then $w$ would have to be both colours, which is impossible. So under any colouring, at most one colour is "missable". Calling it colour 1, the 1-types are again among $g_0,g_1,d_1,e_0$.

**A worked example with a central point.** Five points. $c$ is central (it sees everyone including itself, and everyone sees it). In addition, $b\to a$ and $f\to a$.

```
              ┌───┐
              ↓   │
   ┌────────→ ○ c ┘ ←────────┐        every point ↔ c
   │          ↑   ↑          │        (both directions, drawn once)
   │          │   │          │
 ● a ←───── ● b   ○ e        ○ f
   ↑                         │
   └─────────────────────────┘        f → a
```

Written as lists of successors:

- $c$: $c, a, b, e, f$ (all points)
- $a$: $c$
- $b$: $c, a$
- $e$: $c$
- $f$: $c, a$

Colours: $a,b$ filled (colour 1); $c,e,f$ open (colour 0).

| point | colour | successors' colours $K$ | 1-type | name |
|---|---|---|---|---|
| $c$ | 0 | $\{0,1\}$ | $(0,\{0,1\})$ | $g_0$ |
| $a$ | 1 | $\{0\}$ (only $c$) | $(1,\{0\})$ | $d_1$ |
| $b$ | 1 | $\{0,1\}$ ($c$ and $a$) | $(1,\{0,1\})$ | $g_1$ |
| $e$ | 0 | $\{0\}$ (only $c$) | $(0,\{0\})$ | $e_0$ |
| $f$ | 0 | $\{0,1\}$ ($c$ and $a$) | $(0,\{0,1\})$ | $g_0$ |

All four names occur. Try to give some point the 1-type $(1,\{1\})$: it would have to see only colour 1, but it sees $c$, which has colour 0. That is the argument above in miniature.

### The picture behind $g_0,g_1,d_1,e_0$

Fix a colouring. Let $W$ be the set of points of colour 1, and $M$ the set of points that see **no** point of colour 1. Then every point falls into exactly one box:

```
                    sees colour 1        sees no colour 1 (in M)
                 ┌──────────────────┬──────────────────────┐
   colour 1 (W)  │   g₁ = W \ M     │    d₁ = W ∩ M        │
                 ├──────────────────┼──────────────────────┤
   colour 0      │   g₀             │    e₀ = M \ W        │
                 └──────────────────┴──────────────────────┘
```

One consequence drives much of Chapter 14. The $d_1$ points have colour 1 and see no colour 1. So there is **no arrow between two $d_1$ points**, and no $d_1$ point has a loop. The set $D$ of the $d_1$ points is an **independent set**.

In a random frame a given set of $s$ points is independent with probability $2^{-s^2}$ (none of its $s^2$ possible arrows, loops included, is present). The largest independent sets have about $\log_2 n$ points, since $\binom ns2^{-s^2}$ drops below 1 there. That is the scale of the independent sets in Chapter 14, whose sizes $n\approx\theta\,k\,2^k$ tie the size $k$ of the set to $\log_2 n$.

In the five-point example, $D=\{a\}$: $a$ has no loop and sees no colour-1 point. The $e_0$ point $e$ and the $d_1$ point $a$ make up $M$, and $b$ and $f$ are the points that "see into" $D$.

### Table: the 1-types, their formulae, and $\mathrm{ML}^{\mathrm{as}}$

What does "this type is part of $\mathrm{ML}^{\mathrm{as}}$" mean? The characteristic formula $\hat t$ itself is never almost surely valid: it fixes the colour of the point, and the opposite colouring falsifies it. The formula that matters is its negation,

$$
\neg\hat t \;=\;\text{"no point has 1-type } t\text{"},
$$

which is in $\mathrm{ML}^{\mathrm{as}}$ exactly when, with probability tending to 1, **no colouring** of a random frame gives any point the 1-type $t$. So the last column asks: *is $t$ almost surely impossible?* The answers rest on two facts about a random frame with $n$ points, each with probability tending to 1: every point has a successor (it fails with probability at most $n2^{-n}$), and some point has no loop.

| 1-type $t$ | $\hat t$ | $\neg\hat t\in\mathrm{ML}^{\mathrm{as}}$? | why |
|---|---|---|---|
| $(0,\emptyset)$ | $\neg p\wedge\Box\bot$ | **yes** | $t$ is a dead end, and random frames have none (this is $\Diamond\top$, already in $\mathrm{ML}^{\mathrm r}$) |
| $(1,\emptyset)$ | $p\wedge\Box\bot$ | **yes** | the same |
| $(0,\{0\})=e_0$ | $\neg p\wedge\Box\neg p$ | no | colour every point 0 |
| $(1,\{1\})$ | $p\wedge\Box p$ | no | colour every point 1 |
| $(0,\{1\})$ | $\neg p\wedge\Box p$ | no | take a point $v$ without a loop; colour $v$ 0 and all other points 1 |
| $(1,\{0\})=d_1$ | $p\wedge\Box\neg p$ | no | take $v$ without a loop; colour $v$ 1 and all other points 0 |
| $(0,\{0,1\})=g_0$ | $\neg p\wedge\Diamond p\wedge\Diamond\neg p$ | no | colour $v$ 0, one successor of $v$ 1 and everything else 0 ($v$ has many successors) |
| $(1,\{0,1\})=g_1$ | $p\wedge\Diamond p\wedge\Diamond\neg p$ | no | colour $v$ 1, one successor 1 and the others 0 |

So at depth 1 the only types that $\mathrm{ML}^{\mathrm{as}}$ rules out are the dead ends. That is already true in the countable random frame, so at depth 1 $\mathrm{ML}^{\mathrm{as}}=\mathrm{ML}^{\mathrm r}$. A depth-1 formula is in $\mathrm{ML}^{\mathrm{as}}$ iff it holds at all six serial 1-types. For example, $\Diamond p\to p$ fails at two of them, so it is not in $\mathrm{ML}^{\mathrm{as}}$, while $\Diamond p\vee\Diamond\neg p$ (i.e. $\Diamond\top$) holds at all six and is in it.

### What depth 1 does and does not decide

At depth 1 nothing surprising happens. In a large random frame every 1-type allowed above occurs under a suitable colouring, so random frames validate the same depth-1 formulae as all frames with a central point. S205 extends this to depth 2: there all four logics ($\mathrm{ML}^{\mathrm r}$, $L$, $\mathrm{ML}^{\mathrm{as}}$ and $\Lambda$) agree.

The differences start at depth 3. There a point's type records the 1-types of its successors' successors, and whether random frames can realise a given pattern becomes a delicate counting question about independent sets like $D$. The next part will do for **2-types** what this part did for 1-types. A 2-type is a colour together with the set of 1-types among the successors. Since every point sees the central point of type $g_0$, there are exactly 16 of them.

---

## 6. Formulae with one variable, part 2: 2-types

*Added 1 January 2027 by an AI session from a conversation with the author; not reviewed by a person.*

This part goes one level up. A 1-type told us what a point sees one step ahead. A 2-type tells us which **1-types** it sees one step ahead, and so what it knows two steps ahead.

### Definition

The **2-type** of a point is the pair

$$
(c,S),\qquad c=\text{its colour},\qquad S=\text{the set of 1-types of its successors}.
$$

Its characteristic formula follows the same pattern as before, one level up:

$$
\widehat{(c,S)} \;=\; \ell_c\;\wedge\;\bigwedge_{t\in S}\Diamond\hat t\;\wedge\;\Box\bigvee_{t\in S}\hat t .
$$

Here $\hat t$ is the characteristic formula of the 1-type $t$, of depth 1, so $\widehat{(c,S)}$ has depth 2. As at depth 1, every formula of depth at most 2 in $p$ is equivalent to the disjunction of the 2-types at which it holds (S206).

**A 2-type determines the 1-type.** The colours of a point's successors are the colours of the 1-types in $S$. So a point of 2-type $(c,S)$ has 1-type $(c,\mathrm{col}(S))$, where $\mathrm{col}(S)$ is the set of colours occurring in $S$.

For example, a point of 2-type $(1,\{g_0,e_0\})$ has colour 1 and successors of colours $\{0\}$ only (both $g_0$ and $e_0$ have colour 0), so its 1-type is $(1,\{0\})=d_1$.

### How many 2-types?

On frames where every point has a successor, $S$ is a non-empty set of the six 1-types, so there are $2\cdot(2^6-1)=126$ 2-types.

On frames with a **central point** $c$ of colour 0, two facts cut this down:

1. Only $g_0,g_1,d_1,e_0$ occur as 1-types (Section 5), so $S\subseteq\{g_0,g_1,d_1,e_0\}$.
2. Every point sees $c$, and $c$ has type $g_0$ (when both colours occur). So $g_0\in S$ **always**.

So a 2-type is a colour together with any subset of $\{g_1,d_1,e_0\}$ added to $g_0$. That gives $2\cdot2^3=$ **16 2-types**.

### The sixteen, as three bits

Recall the picture of Section 5. Fix a colouring, let $W$ be the points of colour 1 and $M$ the points that see no colour 1. Three sets of points carry the types other than $g_0$:

```
   G = g₁ points = W \ M       (colour 1, see colour 1)
   D = d₁ points = W ∩ M       (colour 1, see no colour 1)      an independent set
   E = e₀ points = M \ W       (colour 0, see no colour 1)
```

Every point sees the central point, so it sees $g_0$. Its 2-type is its colour plus **three bits**: does it have a successor in $G$, in $D$, in $E$?

```
                          sees G?   sees D?   sees E?
   point v  ─────────→     g₁ ∈ S    d₁ ∈ S    e₀ ∈ S        plus its colour c
```

Here are all sixteen, with the point's own 1-type and the names used in parts of the repository. The names are not uniform across all files, and the explicit form $(c,S)$ is always unambiguous.

| colour | $S$ | bits (G, D, E) | own 1-type | name(s) used |
|---|---|---|---|---|
| 0 | $\{g_0\}$ | 0 0 0 | $e_0$ | $C'$ |
| 0 | $\{g_0,e_0\}$ | 0 0 1 | $e_0$ | |
| 0 | $\{g_0,d_1\}$ | 0 1 0 | $g_0$ | $A'$ |
| 0 | $\{g_0,d_1,e_0\}$ | 0 1 1 | $g_0$ | |
| 0 | $\{g_0,g_1\}$ | 1 0 0 | $g_0$ | $A^\circ$ |
| 0 | $\{g_0,g_1,e_0\}$ | 1 0 1 | $g_0$ | $Y^e$ |
| 0 | $\{g_0,g_1,d_1\}$ | 1 1 0 | $g_0$ | $A$, $X$ |
| 0 | $\{g_0,g_1,d_1,e_0\}$ | 1 1 1 | $g_0$ | $A^e$, $X^e$ |
| 1 | $\{g_0\}$ | 0 0 0 | $d_1$ | $C$ |
| 1 | $\{g_0,e_0\}$ | 0 0 1 | $d_1$ | |
| 1 | $\{g_0,d_1\}$ | 0 1 0 | $g_1$ | $B'$ |
| 1 | $\{g_0,d_1,e_0\}$ | 0 1 1 | $g_1$ | |
| 1 | $\{g_0,g_1\}$ | 1 0 0 | $g_1$ | $B$ |
| 1 | $\{g_0,g_1,e_0\}$ | 1 0 1 | $g_1$ | $B^e$ |
| 1 | $\{g_0,g_1,d_1\}$ | 1 1 0 | $g_1$ | $B^d$ |
| 1 | $\{g_0,g_1,d_1,e_0\}$ | 1 1 1 | $g_1$ | |

Two things to notice:

- **The own 1-type is read off the first two bits.** A point that sees neither $G$ nor $D$ sees no colour 1. It is therefore in $M$: of type $e_0$ if it has colour 0 and $d_1$ if it has colour 1. Every other point is $g_0$ or $g_1$.
- **Consistency comes for free.** A point of type $d_1$ must have 2-type $(1,\{g_0\})$ or $(1,\{g_0,e_0\})$. It cannot see $D$, since $D$ is independent, and it cannot see $G$, since it sees no colour 1. The table respects this automatically.

### Worked example 1: the five-point frame of Section 5

Recall: central $c$ (colour 0); $a,b$ of colour 1; $e,f$ of colour 0; extra arrows $b\to a$ and $f\to a$. Here $G=\{b\}$, $D=\{a\}$, $E=\{e\}$.

```
              ┌───┐
              ↓   │
   ┌────────→ ○ c ┘ ←────────┐        every point ↔ c
   │          ↑   ↑          │
   │          │   │          │
 ● a ←───── ● b   ○ e        ○ f
  d₁          g₁    e₀       g₀
   ↑                         │
   └─────────────────────────┘        f → a
```

| point | successors (1-types) | $S$ | 2-type | name |
|---|---|---|---|---|
| $c$ | $c\,(g_0), a\,(d_1), b\,(g_1), e\,(e_0), f\,(g_0)$ | $\{g_0,g_1,d_1,e_0\}$ | $(0,\{g_0,g_1,d_1,e_0\})$ | $A^e$ |
| $a$ | $c\,(g_0)$ | $\{g_0\}$ | $(1,\{g_0\})$ | $C$ |
| $b$ | $c\,(g_0), a\,(d_1)$ | $\{g_0,d_1\}$ | $(1,\{g_0,d_1\})$ | $B'$ |
| $e$ | $c\,(g_0)$ | $\{g_0\}$ | $(0,\{g_0\})$ | $C'$ |
| $f$ | $c\,(g_0), a\,(d_1)$ | $\{g_0,d_1\}$ | $(0,\{g_0,d_1\})$ | $A'$ |

Check the rule "own 1-type from the bits": $a$ sees neither $G$ nor $D$ and has colour 1, so it is $d_1$. $e$ sees neither and has colour 0, so it is $e_0$. $b$ and $f$ see $D$, so they are $g_1$ and $g_0$. The central point always has 2-type $(0,\Pi)$, where $\Pi$ is the set of all 1-types present. Here that is all four.

### Worked example 2: adding a point

Add a point $h$ of colour 0 with arrows $h\to c$, $c\to h$ (it must be in contact with the central point), $h\to b$ and $h\to e$.

```
 ● a ←───── ● b ←──────── ○ h ──────→ ○ e
             g₁            │            e₀
                           ↓
                           c   (and c → h)
```

- $h$ sees $c\,(g_0)$, $b\,(g_1)$ and $e\,(e_0)$. So $S=\{g_0,g_1,e_0\}$, its 2-type is $(0,\{g_0,g_1,e_0\})$, and its 1-type is $g_0$ (it sees both colours).
- Nothing else changes: only $c$ sees $h$, and $h$ has type $g_0$, which $c$ already saw.

In the bit picture: $h$ sees $G$ and $E$ but **not** $D$. That last bit is where all the difficulty of Chapter 14 lives, as the next subsection explains.

### Depth-2 formulae as sets of 2-types

**Example: $\Box\Diamond p$** ("every successor has a successor of colour 1"). It holds at a point iff every 1-type in $S$ has colour 1 among its successors' colours. Among our four 1-types that is true of $g_0$ and $g_1$, and false of $d_1$ and $e_0$, which see only colour 0. So

$$
\Box\Diamond p \quad\text{holds at } (c,S)\iff S\subseteq\{g_0,g_1\}\iff\text{the point sees neither } D \text{ nor } E .
$$

That is 4 of the 16 2-types: $(0,\{g_0\})$, $(0,\{g_0,g_1\})$, $(1,\{g_0\})$, $(1,\{g_0,g_1\})$.

In worked example 1, $\Box\Diamond p$ fails at $c$, $b$ and $f$, because each sees $a\in D$, and $a$ sees only $c$, of colour 0. It holds at $a$ and $e$, which see only $c$, and $c$ sees a colour-1 point.

**Example: $\Diamond\Box\neg p$** ("some successor sees no colour 1"). This holds iff $S$ contains $d_1$ or $e_0$: 12 of the 16.

### Why some 2-types are cheap and others expensive in random frames

Take a random frame with $n$ points and a colouring whose set $D$ has $s$ points. Look at a point $v$ outside $D$.

- The chance that $v$ has **no** arrow into $D$ is $2^{-s}$, one factor $\frac12$ per point of $D$.
- So the expected number of points that miss $D$ is about $n\,2^{-s}$.

In the theorems of Chapter 14, $D$ (the set $S$ there) has $k\approx\log_2 n$ points, and the sizes are $n\approx\theta\,k\,2^k$. Then

$$
n\,2^{-k}\approx\theta k\approx\theta\log_2 n :
$$

**only about $\theta\log_2 n$ points miss $D$**, out of $n$. For example, with $k=10$ and $\theta=2$ we get $n=2\cdot10\cdot2^{10}=20{,}480$ points, of which only about 20 miss $D$.

This splits the sixteen 2-types into two kinds:

| kind | 2-types | how many points can have it |
|---|---|---|
| **bulk** | those with $d_1\in S$ (the second bit is 1) | almost all points: nearly every point sees $D$ |
| **rare** | those with $d_1\notin S$, such as $A^\circ=(0,\{g_0,g_1\})$, $B=(1,\{g_0,g_1\})$, $Y^e$, $B^e$, and the 2-types of $D$ and $E$ themselves | only about $\theta\log_2 n$ points |

So a 3-type that asks its point $r$ to see successors of rare 2-types is a statement about a few special points that must miss $D$. Each special point costs a factor $2^{-k}=\theta k/n$ for every extra set it must avoid: cheap to choose (there are $n$ candidates), expensive to constrain. Whether the total count of configurations grows or shrinks with $n$ is the first-moment calculation behind "never realised" (the count shrinks) and "critical" (it sits exactly at the edge, like $T_2$). The other bits play the same game one level further: seeing $E$ needs $E$ to be large enough to be seen, and $E$ consists of colour-0 points that miss all of $W$.

### Table: the sixteen 2-types, their formulae, and $\mathrm{ML}^{\mathrm{as}}$

For the 2-types we write the characteristic formulae with the four 1-type formulae of the previous table as building blocks:

$$
\hat g_0=\neg p\wedge\Diamond p\wedge\Diamond\neg p,\quad
\hat g_1=p\wedge\Diamond p\wedge\Diamond\neg p,\quad
\hat d_1=p\wedge\Box\neg p,\quad
\hat e_0=\neg p\wedge\Box\neg p .
$$

For example, written out in full:

$$
\widehat{(0,\{g_0,d_1\})}=\neg p\wedge\Diamond(\neg p\wedge\Diamond p\wedge\Diamond\neg p)\wedge\Diamond(p\wedge\Box\neg p)\wedge\Box\big((\neg p\wedge\Diamond p\wedge\Diamond\neg p)\vee(p\wedge\Box\neg p)\big).
$$

As before, the question is whether $\neg\hat t$ ("no point has 2-type $t$") is in $\mathrm{ML}^{\mathrm{as}}$. For all sixteen the answer is **no**: each is realised in a random frame, with probability tending to 1, by one recipe.

> **Recipe.** Take a point $v$ without a loop, give it the colour $c$, and let $U$ be its set of successors (about $n/2$ points). Colour $U$ with colour 0, except for the designated points below. Then choose, inside $U$, the points that the type asks for:
>
> - for $g_1\in S$: a point $u_g$ of colour 1;
> - for $d_1\in S$: a point $u_d$ of colour 1 without a loop;
> - for $e_0\in S$: a point $u_e$ of colour 0.
>
> Choose them so that $u_d$ and $u_e$ see none of $u_g$, $u_d$, and $v$ if $c=1$. Finally colour with colour 1 a set $H$ of points outside $U\cup\{v\}$ that $u_d$ and $u_e$ do not see (about $n/8$ points). All other points get colour 0.
>
> Then $u_g$ has type $g_1$, $u_d$ has type $d_1$, $u_e$ has type $e_0$, and every other point of $U$ sees $H$ and so has type $g_0$.

Each of the few required non-arrows holds for some choice of points with probability tending to 1, since there are many candidates and the arrows are independent.

| $t$ | name | $\hat t$ | $\neg\hat t\in\mathrm{ML}^{\mathrm{as}}$? | why |
|---|---|---|---|---|
| $(0,\{g_0\})$ | $C'$ | $\neg p\wedge\Diamond\hat g_0\wedge\Box\hat g_0$ | no | recipe, nothing designated |
| $(0,\{g_0,e_0\})$ | | $\neg p\wedge\Diamond\hat g_0\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat e_0)$ | no | recipe with $u_e$ |
| $(0,\{g_0,d_1\})$ | $A'$ | $\neg p\wedge\Diamond\hat g_0\wedge\Diamond\hat d_1\wedge\Box(\hat g_0\vee\hat d_1)$ | no | recipe with $u_d$ |
| $(0,\{g_0,d_1,e_0\})$ | | $\neg p\wedge\Diamond\hat g_0\wedge\Diamond\hat d_1\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat d_1\vee\hat e_0)$ | no | recipe with $u_d,u_e$ |
| $(0,\{g_0,g_1\})$ | $A^\circ$ | $\neg p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Box(\hat g_0\vee\hat g_1)$ | no | recipe with $u_g$ |
| $(0,\{g_0,g_1,e_0\})$ | $Y^e$ | $\neg p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat g_1\vee\hat e_0)$ | no | recipe with $u_g,u_e$ |
| $(0,\{g_0,g_1,d_1\})$ | $A$, $X$ | $\neg p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Diamond\hat d_1\wedge\Box(\hat g_0\vee\hat g_1\vee\hat d_1)$ | no | recipe with $u_g,u_d$ |
| $(0,\{g_0,g_1,d_1,e_0\})$ | $A^e$, $X^e$ | $\neg p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Diamond\hat d_1\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat g_1\vee\hat d_1\vee\hat e_0)$ | no | recipe with all three |
| $(1,\{g_0\})$ | $C$ | $p\wedge\Diamond\hat g_0\wedge\Box\hat g_0$ | no | recipe with $c=1$, nothing designated |
| $(1,\{g_0,e_0\})$ | | $p\wedge\Diamond\hat g_0\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat e_0)$ | no | recipe with $c=1$, $u_e$ |
| $(1,\{g_0,d_1\})$ | $B'$ | $p\wedge\Diamond\hat g_0\wedge\Diamond\hat d_1\wedge\Box(\hat g_0\vee\hat d_1)$ | no | recipe with $c=1$, $u_d$ |
| $(1,\{g_0,d_1,e_0\})$ | | $p\wedge\Diamond\hat g_0\wedge\Diamond\hat d_1\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat d_1\vee\hat e_0)$ | no | recipe with $c=1$, $u_d,u_e$ |
| $(1,\{g_0,g_1\})$ | $B$ | $p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Box(\hat g_0\vee\hat g_1)$ | no | recipe with $c=1$, $u_g$ |
| $(1,\{g_0,g_1,e_0\})$ | $B^e$ | $p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat g_1\vee\hat e_0)$ | no | recipe with $c=1$, $u_g,u_e$ |
| $(1,\{g_0,g_1,d_1\})$ | $B^d$ | $p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Diamond\hat d_1\wedge\Box(\hat g_0\vee\hat g_1\vee\hat d_1)$ | no | recipe with $c=1$, $u_g,u_d$ |
| $(1,\{g_0,g_1,d_1,e_0\})$ | | $p\wedge\Diamond\hat g_0\wedge\Diamond\hat g_1\wedge\Diamond\hat d_1\wedge\Diamond\hat e_0\wedge\Box(\hat g_0\vee\hat g_1\vee\hat d_1\vee\hat e_0)$ | no | recipe with $c=1$ and all three |

**Which 2-types *are* ruled out?** Among all 126 2-types of frames where every point has a successor, many are impossible in random frames, so their negations are in $\mathrm{ML}^{\mathrm{as}}$. They are already in $\mathrm{ML}^{\mathrm r}$ (S205). The two simplest reasons:

| example $t$ | $\neg\hat t\in\mathrm{ML}^{\mathrm{as}}$? | why |
|---|---|---|
| $(0,\{(0,\{1\}),(0,\{0\})\})$: one successor sees only colour 1, another only colour 0 | **yes** | any two points of a random frame have a common successor, which would need both colours (Section 5) |
| $(1,\{(1,\{0\})\})$: every successor has colour 1 and sees only colour 0 | **yes** | in a random frame every point, including $v$ itself, is a successor of a successor of $v$ (the frame is 2-step complete). So the colours of all points, among them 1 (the colour of $v$), must occur among the successors' successors. But these all have colour 0 |
| $(0,\{(0,\emptyset)\})$: a successor that is a dead end | **yes** | random frames have no dead ends |

In general, a 2-type $(c,S)$ survives these tests only if no two types in $S$ miss different colours, and the colours $\{c\}\cup\mathrm{col}(S)$ all occur among the sets $K$ of the 1-types in $S$. The sixteen above are what is left in normal form on frames with a central point, and the recipe shows that all of them occur. So at depth 2, as at depth 1, $\mathrm{ML}^{\mathrm{as}}$ rules out only what the countable random frame already rules out. This is S205.

### Depth 2 decides nothing yet

At depth 2 every one of the 16 2-types occurs in a large random frame under a suitable colouring. The rare ones need only a few points, and a random frame has plenty of candidates. This is why all four logics agree at depth 2 (S205).

The tension appears only at depth 3, when one point $r$ must see **several** 2-types at once, some of them rare, while its other successors are forbidden certain 2-types. That is a 3-type $(c,T)$, $T$ a set of these sixteen. S219 shows exactly which of the $2\cdot2^{16}$ candidates can occur in frames with a central point: 131,520 of them, which is **65,761 normal forms** up to exchanging the colours. That will be the next part.
