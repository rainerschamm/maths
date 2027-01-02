# An introduction: modal logic, frames and characteristic formulae

*Written in December 2026 by an AI session from a conversation with the author; not reviewed by a person. It explains the background of the monograph (`thesis/monograph/`) and of the 2002 thesis (`thesis/original/`); numbers such as "Lemma 2.2" refer to the compiled monograph, and "S205" to the repository statement `thesis/statements/205-*.md`.*

Contents:

1. Modal logic and finite structures
2. A worked example: a model on three points
3. How the characteristic formula of a frame is built
4. Lemma 2.2, with a detailed proof
5. Formulae with one variable, part 1: colours and 1-types
6. Formulae with one variable, part 2: 2-types
7. Formulae with one variable, part 3: 3-types and the 65,761 normal forms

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

**Why each part is there.** The formula must hold at a point exactly when the point has the 1-type $(c,K)$, so it needs one piece for each thing that could go wrong.

| part | formula | what it says | what would pass without it |
|---|---|---|---|
| own part | $\ell_c$ | the point has colour $c$ | points of the other colour: $(0,K)$ and $(1,K)$ could not be told apart |
| $\Diamond$ for each member | $\Diamond\ell_k$ for each $k\in K$ | every colour in $K$ occurs among the successors (at least $K$) | points that see fewer colours than $K$ |
| $\Box$ of the disjunction | $\Box\bigvee_{k\in K}\ell_k$ | every successor has a colour in $K$ (at most $K$) | points that see more colours than $K$ |

The two modal parts together pin the set of successor colours to exactly $K$: the $\Diamond$ conjuncts give "at least $K$", the $\Box$ conjunct gives "at most $K$".

**Example: $(1,\{0\})$.** Own part: $p$. $\Diamond$ for each member: $\Diamond\neg p$. $\Box$ of the disjunction: $\Box\neg p$. So the formula is $p\wedge\Diamond\neg p\wedge\Box\neg p$. The table above shortens it to $p\wedge\Box\neg p$, because where every point has a successor, $\Box\neg p$ already implies $\Diamond\neg p$. Here the $\Diamond$ part is redundant.

**Example: $(0,\{0,1\})$.** Own part: $\neg p$. $\Diamond$ for each member: $\Diamond p\wedge\Diamond\neg p$. $\Box$ of the disjunction: $\Box(p\vee\neg p)$, which is always true and can be dropped. That gives $\neg p\wedge\Diamond p\wedge\Diamond\neg p$. Here the $\Box$ part is redundant, because $K$ already contains every colour.

So with only two colours one of the two modal parts can always be dropped (on frames where every point has a successor). In general both are needed, and that shows one level up: a 2-type is $(c,S)$ with $S$ a set of 1-types, and with four 1-types available $S$ is usually neither a single type nor all of them.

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

Written out, the normal form is the disjunction of the characteristic formulae of the four 1-types with **T** in the last column, $(0,\{0\})$, $(1,\{0\})$, $(1,\{1\})$ and $(1,\{0,1\})$, in this order:

$$
\Diamond p\to p\;\equiv\;(\neg p\wedge\Box\neg p)\;\vee\;(p\wedge\Box\neg p)\;\vee\;(p\wedge\Box p)\;\vee\;(p\wedge\Diamond p\wedge\Diamond\neg p).
$$

(The disjuncts are in the short form of the table of 1-types, so the equivalence is on frames where every point has a successor; with the full formulae $\ell_c\wedge\bigwedge\Diamond\ell_k\wedge\Box\bigvee\ell_k$ and the two dead-end types $(0,\emptyset)$ and $(1,\emptyset)$, at which $\Diamond p\to p$ also holds, it is an equivalence on all frames.)

One can check that nothing is lost. The last three disjuncts have $p$, and their modal parts $\Box\neg p$, $\Box p$, $\Diamond p\wedge\Diamond\neg p$ cover every possibility for a point with a successor, so together they are just $p$. The first is $\neg p\wedge\Box\neg p$. So the normal form simplifies to $p\vee(\neg p\wedge\Box\neg p)$, that is $p\vee\Box\neg p$, that is $p\vee\neg\Diamond p$, which is $\Diamond p\to p$. The normal form is longer than the formula, but it is canonical: two depth-1 formulae are equivalent exactly when they have the same set of disjuncts.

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

read as a statement about a whole frame, that is, when it is **valid** on the frame. There are two levels here, and the wording differs between them:

| formula | true **at a point** $w$ (one colouring) | **valid on the frame** (every point, every colouring) |
|---|---|---|
| $\hat t$ | "$w$ has 1-type $t$" | "every point has 1-type $t$ under every colouring": never the case |
| $\neg\hat t$ | "$w$ does not have 1-type $t$" | "no point has 1-type $t$ under any colouring" |

So the counterpart of "no point has 1-type $t$" is not the validity of $\hat t$. It is the statement that $\neg\hat t$ is **not valid**: "under some colouring, at least one point has 1-type $t$". One also says that $\hat t$ is *satisfiable* on the frame, or that the frame *realises* $t$. A frame either realises $t$ or validates $\neg\hat t$, never both.

The formula $\neg\hat t$ is in $\mathrm{ML}^{\mathrm{as}}$ exactly when, with probability tending to 1, **no colouring** of a random frame gives any point the 1-type $t$. So the last column asks: *is $t$ almost surely impossible?* The answers rest on two facts about a random frame with $n$ points, each with probability tending to 1: every point has a successor (it fails with probability at most $n2^{-n}$), and some point has no loop.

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

---

## 7. Formulae with one variable, part 3: 3-types and the 65,761 normal forms

*Added 1 January 2027 by an AI session from a conversation with the author; not reviewed by a person.*

This is the level at which everything happens. This part defines 3-types, shows how the 65,761 normal forms are enumerated, works through three famous examples on small frames, and explains what "never realised", "realised" and "critical" mean for the logic.

### Definition

The **3-type** of a point is

$$
(c,T),\qquad c=\text{its colour},\qquad T=\text{the set of 2-types of its successors}.
$$

Its characteristic formula is the same pattern once more, now of depth 3:

$$
\hat\tau \;=\; \ell_c\;\wedge\;\bigwedge_{\sigma\in T}\Diamond\hat\sigma\;\wedge\;\Box\bigvee_{\sigma\in T}\hat\sigma .
$$

Every formula of depth at most 3 in $p$ is equivalent to the disjunction of the 3-types at which it holds (S206). So a depth-3 formula $\varphi$ is in $\mathrm{ML}^{\mathrm{as}}$ iff for every 3-type $\tau$ at which $\varphi$ fails, $\neg\hat\tau$ is in $\mathrm{ML}^{\mathrm{as}}$. The whole fragment is known once we know, **type by type**, whether $\neg\hat\tau\in\mathrm{ML}^{\mathrm{as}}$. That is the classification of Chapter 14.

Throughout, $r$ denotes the point whose 3-type we look at.

### How many 3-types, and which can occur?

Without restrictions there are $2\cdot(2^{126}-1)$ 3-types, far too many. As before, frames with a central point are what matter (S218), and there every successor of $r$ has one of the sixteen 2-types of Section 6. So, in normal form (the central point has colour 0), a candidate is

> a colour $c\in\{0,1\}$ for $r$, and a non-empty subset $T$ of the sixteen 2-types,

which gives $2\cdot(2^{16}-1)=131{,}070$ candidates. Not all of them can occur, because the **central point is itself a successor of $r$** and its 2-type must therefore be in $T$. That single observation is the heart of S219(b). In normal form it reads:

> **Criterion.** Let $U(T)$ be the set of all 1-types that the type mentions: the 1-types inside the sets $S$ of the members of $T$, the own 1-types of the members of $T$, and the 1-type $(c,\mathrm{col}(T))$ of $r$ itself. Then $(c,T)$ occurs on some finite frame with a central point iff
> 1. $(0,U(T))\in T$, which is the 2-type of the central point, since it sees every point and so sees exactly the 1-types present; and
> 2. $U(T)$ contains $g_1$ or $d_1$, so that colour 1 occurs at all.

If the criterion holds, S219 builds a frame of at most $|T|+|U(T)|+1$ points that realises the type.

**Example that passes: $T_2=(1,\{A,B\})$**, with $A=(0,\{g_0,g_1,d_1\})$ and $B=(1,\{g_0,g_1\})$. The 1-types mentioned are $g_0,g_1,d_1$ (inside $A$ and $B$), $g_0$ (own type of $A$), $g_1$ (own type of $B$) and $(1,\{0,1\})=g_1$ (the type of $r$). So $U=\{g_0,g_1,d_1\}$, and $(0,U)=A\in T$. It passes: the central point plays $A$.

**Example that fails: $(0,\{C'\})$**, with $C'=(0,\{g_0\})$. "$r$ has colour 0, and every successor of $r$ has colour 0 and sees only points of type $g_0$." Here $U=\{g_0\}\cup\{e_0\}\cup\{e_0\}=\{g_0,e_0\}$ ($C'$ itself has 1-type $e_0$, and so does $r$). Condition 1 asks for $(0,\{g_0,e_0\})\in T$, which fails. In words: the central point is a successor of $r$, it sees everything, and in particular it sees $r$, which has type $e_0$. So the central point cannot have 2-type $C'$.

**The count.**

| step | number |
|---|---|
| candidates $(c,T)$ with $T\subseteq$ the sixteen, in normal form | 131,070 |
| passing the criterion | 65,760 |
| plus the one-colour type $(0,\{(0,\{e_0\})\})$ (everything colour 0; no $g_0$ at all) | 1 |
| **normal forms** | **65,761** |
| all 3-types realised on finite frames with a central point, both orientations (S219(c)) | 131,520 |

Why is 131,520 not simply $2\cdot65{,}761$? Exchanging $p$ and $\neg p$ maps realisable types to realisable types, and each orbit has two members. So there are $131{,}520/2=65{,}760$ orbits. The two complete types $(0,T_0)$ and $(1,T_0)$, with $T_0=\{(0,\{g_0,g_1\}),(1,\{g_0,g_1\})\}$, form one orbit in which **both** members are already in normal form. That orbit contributes two normal forms, hence $65{,}761$. (The counts were recomputed for this section from `prop219_check.py`, and the criterion above was checked to give exactly the 65,760 two-colour normal forms.)

The sizes of $T$ range from 1 to 16. Most types mention all four 1-types: $U(T)=\{g_0,g_1,d_1,e_0\}$ for 65,536 of the 65,760, with the central 2-type $A^e=(0,\{g_0,g_1,d_1,e_0\})$.

### Reading a 3-type in a random frame

Recall the three special sets for a colouring (Sections 5 and 6):

```
   G = g₁ points   (colour 1, see colour 1)
   D = d₁ points   (colour 1, see no colour 1)      independent: no arrows inside, no loops
   E = e₀ points   (colour 0, see no colour 1)
```

Every successor of $r$ has a 2-type, which is a colour and three bits (sees $G$? sees $D$? sees $E$?). The 3-type of $r$ fixes **exactly which of these patterns occur among its successors, and forbids all others**. Realising $\tau$ in a random frame means finding a colouring, that is, sets $G,D,E$, and a point $r$ such that:

- every required 2-type occurs among the successors of $r$, and
- no successor of $r$ has a forbidden 2-type.

Section 6 explained the price. If $|D|=s$, a point misses $D$ with probability $2^{-s}$. When $D$ is large, about $\log_2 n$ points, the 2-types without $d_1$ are **rare**: only about $n2^{-s}$ points have them. A 3-type that requires rare 2-types needs special points; one that forbids the bulk 2-type needs $r$ to avoid many points. Whether the expected number of configurations grows or shrinks decides the type.

### Three types on small frames

**1. $T_2=(1,\{A,B\})$ on the frame $K_5$.** $K_5$ has a central point $x$, a point $y_1$ with a loop, and a point $y_2$ with no arrows except to and from $x$. Colour $y_1$ and $y_2$ with 1, and $x$ with 0.

```
           ┌──┐
           ↓  │
        ● y₁ ─┘
          ↕
          ○ x ←┐        x ↔ everything, x has a loop
          ↕  ──┘
        ● y₂
```

| point | colour | 1-type | successors (their 1-types) | 2-type |
|---|---|---|---|---|
| $x$ | 0 | $g_0$ | $x\,(g_0)$, $y_1\,(g_1)$, $y_2\,(d_1)$ | $(0,\{g_0,g_1,d_1\})=A$ |
| $y_1$ | 1 | $g_1$ | $x\,(g_0)$, $y_1\,(g_1)$ | $(1,\{g_0,g_1\})=B$ |
| $y_2$ | 1 | $d_1$ | $x\,(g_0)$ | $(1,\{g_0\})=C$ |

The successors of $y_1$ are $x$ (2-type $A$) and $y_1$ (2-type $B$), so $y_1$ has the 3-type $(1,\{A,B\})=T_2$. Here $D=\{y_2\}$ and $G=\{y_1\}$.

*In random frames.* $r$ has colour 1, so no point of $D$ sees it. Its successors must be of type $A$ (they see $D$ and $G$) or $B$ (colour 1, seeing $G$ but **not** $D$). Moreover no successor of $r$ may lie in $D$, have colour 0 while missing $D$, and so on. A $B$-successor must miss $D$: a rare 2-type. $r$ itself must miss $D$ in both directions. The first moment of such configurations is of order 1 up to powers of $\log n$, exactly at the edge (S209). This is the prototype of a **critical** type. The answer turned out to be subtle:

- random frames do **not** realise $T_2$ outside a set of sizes of density 0 (S209), so $\neg\hat T_2\in\mathrm{ML}^d$;
- along the sizes $\lceil(2+\sqrt{2\ln s/s})\,s2^s\rceil$ they **do** realise it (S213), so $\neg\hat T_2\notin\mathrm{ML}^{\mathrm{as}}$, and the formula has no limiting probability;
- a 16-point frame read off from that configuration is not absent and realises $T_2$ (S214), so $\neg\hat T_2\notin\Lambda$ either.

So $T_2$ is *classified*: realised by a frame that is not absent.

**2. $\tau^\dagger=(1,\{A^e,B,C'\})$ on the frames $\mathcal R_k$.** Take $\mathcal R_0$: the central point $x$, a point $q$ with a loop, and points $z$, $d$, $r$, with $d\to z$, $r\to q$ and $r\to z$. Colour every non-central point 1 except $z$.

```
      ┌──┐
      ↓  │
    ● q ─┘ ←──── ● r ────→ ○ z ←──── ● d
                                              x (colour 0) ↔ every point, with a loop
```

| point | colour | 1-type | successors | 2-type |
|---|---|---|---|---|
| $x$ | 0 | $g_0$ | all: $g_0,g_1,e_0,d_1$ present | $(0,\{g_0,g_1,d_1,e_0\})=A^e$ |
| $q$ | 1 | $g_1$ | $x\,(g_0)$, $q\,(g_1)$ | $(1,\{g_0,g_1\})=B$ |
| $z$ | 0 | $e_0$ | $x\,(g_0)$ | $(0,\{g_0\})=C'$ |
| $d$ | 1 | $d_1$ | $x\,(g_0)$, $z\,(e_0)$ | $(1,\{g_0,e_0\})$ |
| $r$ | 1 | $g_1$ | $x\,(A^e)$, $q\,(B)$, $z\,(C')$ | 3-type $(1,\{A^e,B,C'\})=\tau^\dagger$ |

*In random frames* (S217). Let $D$ be the set of $d_1$ points, with $s$ points. The structure lemma shows that $r$ and its $B$-successor $q$ both have **no arrows to or from $D$**, in both directions. That is two special points cut off from $D$ twice each, about $2^{-4s}$, against only about $n^2$ choices of $(r,q)$. S217 sums this exactly and gets a total probability at most $n^{-0.58+o(1)}\to0$. So random frames almost surely do **not** realise $\tau^\dagger$, and

$$
\neg\hat\tau^\dagger\in\mathrm{ML}^{\mathrm{as}} .
$$

But $\mathcal R_k$ has no kernel and only trivial congruences, so $\neg\hat\tau^\dagger$ does **not** follow from $\mathrm{ML}^{\mathrm r}$ and the characteristic formulae of absent frames. That is the refutation of Goranko's Conjecture 4.5 (Chapter 13). A **never realised** type can be a genuinely new axiom.

**3. $t_0=(0,\{(0,\{g_0,d_1,e_0\})\})$.** "$r$ has colour 0, and every successor of $r$ has colour 0 and sees $D$ and $E$ but not $G$." Its criterion: $U=\{g_0,d_1,e_0\}$, and $(0,U)$ is the single member of $T$, so the central point plays it. In a random frame: take $D$ to be a large independent set $S$, about $\log_2 n$ points; take $r$ of colour 0 outside it; colour so that every successor of $r$ has colour 0, sees $D$ and some $e_0$ point, and sees no $g_1$ point. S222 shows that a second-moment argument finds such a configuration with probability tending to 1, and a frame with 16 non-central points read off from it is not absent. So $\neg\hat t_0\notin\mathrm{ML}^{\mathrm{as}}$ and $\notin\Lambda$. This is the typical **realised** type.

### The three outcomes, and what they mean for the logic

| outcome for $\tau$ | method | consequence |
|---|---|---|
| **never realised**: $\Pr(\text{some colouring realises }\tau)\to0$ | a first moment over the set $D$ and the special points that tends to 0 (S220, S221, S236, S239, S246, …) | $\neg\hat\tau\in\mathrm{ML}^{\mathrm{as}}$, often a new axiom outside $L$ (S216, S217, S225) |
| **realised by a frame that is not absent** | a second moment showing random frames realise $\tau$ (at all sizes, along a sequence, or in windows), and a finite frame read off from the configuration that is not absent (S222 to S250) | $\neg\hat\tau\notin\mathrm{ML}^{\mathrm{as}}$ and $\notin\Lambda$ |
| **critical** (unclassified) | the first moment sits exactly at the edge, like $T_2$: neither method closes yet | open |

**The finite frame property on this fragment** (S218) holds iff no type ends up with "realised by some finite frame with a central point, but only by absent ones, and still not almost surely unrealised". Classifying every one of the 65,761 types into the first two rows would prove $\mathrm{ML}^{\mathrm{as}}=\Lambda$ on depth 3 with one variable.

### How the classification decides whether $\mathrm{ML}^{\mathrm{as}}=\Lambda$

So far everything was about $\mathrm{ML}^{\mathrm{as}}$: $\neg\hat\tau\in\mathrm{ML}^{\mathrm{as}}$ iff random frames almost surely do not realise $\tau$. The question of Chapter 14 is about a second logic, $\Lambda$, and whether the two coincide. This subsection explains what $\Lambda$ is, why it contains $\mathrm{ML}^{\mathrm{as}}$, and why the type-by-type classification is exactly what decides whether they are equal (S203, S218).

#### Absent frames and the logic $\Lambda$

Call a finite frame $\mathcal F$ **absent** if random frames almost surely do **not** map onto it by an onto p-morphism:

$$
\Pr(\mathcal G_n\twoheadrightarrow\mathcal F)\to0 .
$$

Otherwise $\mathcal F$ is **not absent**: along infinitely many sizes $n$, a random frame maps onto $\mathcal F$ with probability bounded away from 0. Let

$$
\Lambda=\text{the formulae valid on every finite frame with a central point that is not absent.}
$$

(Frames with a central point suffice, S203 and S218.) $\Lambda$ is the natural candidate for "$\mathrm{ML}^{\mathrm{as}}$ described by finite frames". The **finite frame property** of $\mathrm{ML}^{\mathrm{as}}$ is the statement $\mathrm{ML}^{\mathrm{as}}=\Lambda$.

#### The easy inclusion: $\mathrm{ML}^{\mathrm{as}}\subseteq\Lambda$

Let $\varphi\in\mathrm{ML}^{\mathrm{as}}$ and let $\mathcal F$ be not absent. For infinitely many $n$, the random frame $\mathcal G_n$ maps onto $\mathcal F$ with probability at least some $\delta>0$, and it validates $\varphi$ with probability tending to 1. So for large such $n$ some frame does both. Validity is preserved by onto p-morphisms (Section 1), so $\mathcal F\models\varphi$. Hence every formula of $\mathrm{ML}^{\mathrm{as}}$ is valid on every frame that is not absent, which is the inclusion.

Together with the results of Chapter 13 the picture is

$$
\mathrm{ML}^{\mathrm r}\;\subseteq\;L\;\subsetneq\;\mathrm{ML}^{\mathrm{as}}\;\subseteq\;\Lambda ,
$$

where $L=\mathrm{ML}^{\mathrm r}\oplus\{\chi_{\mathcal F}:\mathcal F\text{ absent}\}$ is Goranko's conjectured axiomatisation. The first $\subsetneq$ is the refutation of Conjecture 4.5 (S216, S217). **The open question is the last $\subseteq$.**

#### Three kinds of types (S218)

Fix a depth $d$ and the number of variables; here $d=3$ and one variable. Sort the 3-types by the finite frames with a central point that realise them:

| kind | definition | $\neg\hat\tau\in\Lambda$? | $\neg\hat\tau\in\mathrm{ML}^{\mathrm{as}}$? |
|---|---|---|---|
| $\mathcal Z$ | realised by **no** finite frame with a central point | yes (it is even in $\mathrm{ML}^{\mathrm r}$) | yes |
| $\mathcal N$ | realised by **some** finite frame with a central point that is **not absent** | **no**: that frame refutes it | **no**: see below |
| $\mathcal A$ | realised by finite frames with a central point, but **all of them are absent** | **yes**: no frame that is not absent realises $\tau$ | **?** yes iff $p_n(\tau)\to0$ |

Here $p_n(\tau)$ is the probability that a random frame with $n$ points realises $\tau$ under some colouring.

**Why the $\mathcal N$ row is "no" for $\mathrm{ML}^{\mathrm{as}}$ too.** Suppose $\mathcal F$ is not absent and realises $\tau$ at a point $r$ under a colouring $V$. Whenever $\mathcal G_n\twoheadrightarrow\mathcal F$ by a map $h$, colour each point $u$ of $\mathcal G_n$ by the colour of $h(u)$. Onto p-morphisms preserve types, so every point that $h$ sends to $r$ has type $\tau$. Hence $p_n(\tau)\ge\Pr(\mathcal G_n\twoheadrightarrow\mathcal F)$, which does not tend to 0. So $\neg\hat\tau\notin\mathrm{ML}^{\mathrm{as}}$.

**The consequence.** The two logics can differ only on types of kind $\mathcal A$:

- For $\tau\in\mathcal A$ with $p_n(\tau)\to0$: $\neg\hat\tau$ is in both logics. It is a genuine axiom of $\mathrm{ML}^{\mathrm{as}}$, and not in $\mathrm{ML}^{\mathrm r}$, since a finite frame with a central point refutes it.
- For $\tau\in\mathcal A$ with $p_n(\tau)\not\to0$: $\neg\hat\tau\in\Lambda$ but $\notin\mathrm{ML}^{\mathrm{as}}$. **This would be a counterexample to the finite frame property.** Random frames keep realising $\tau$, yet every finite frame with a central point that realises it is absent.

So (S218(c)):

> $\mathrm{ML}^{\mathrm{as}}$ and $\Lambda$ agree on depth 3 with one variable **iff every type of kind $\mathcal A$ has $p_n(\tau)\to0$.**

#### Why $\neg\hat\tau\in\Lambda$ for a type of kind $\mathcal A$, from the definitions

1. **$\Lambda$.** A formula is in $\Lambda$ iff it is valid on every finite frame with a central point that is not absent. *Valid on $\mathcal F$* means true at every point of $\mathcal F$ under every valuation.
2. **When a frame validates $\neg\hat\tau$.** $\hat\tau$ is true at a point exactly when the point has the type $\tau$ under the valuation. So $\neg\hat\tau$ is true at a point iff the point does not have type $\tau$ there. Taking every point and every valuation: $\mathcal F$ validates $\neg\hat\tau$ iff no point of $\mathcal F$ has type $\tau$ under any valuation, that is, iff **$\mathcal F$ does not realise $\tau$**.
3. **Kind $\mathcal A$.** Every finite frame with a central point that realises $\tau$ is absent. Contrapositively, a finite frame with a central point that is not absent does not realise $\tau$.

Now take any $\mathcal F$ in the class that defines $\Lambda$. By 3 it does not realise $\tau$, so by 2 it validates $\neg\hat\tau$. This holds for every such $\mathcal F$, so $\neg\hat\tau\in\Lambda$ by 1. The frames that do realise $\tau$ are absent, so $\Lambda$ never looks at them.

For kind $\mathcal N$ the same reading gives the opposite: the frame that is not absent and realises $\tau$ refutes $\neg\hat\tau$, so $\neg\hat\tau\notin\Lambda$. For kind $\mathcal Z$ the argument works even for *all* finite frames with a central point, whose logic is $\mathrm{ML}^{\mathrm r}$.

#### The harder inclusion, $\Lambda\subseteq\mathrm{ML}^{\mathrm{as}}$, step by step

Unlike $\mathrm{ML}^{\mathrm{as}}\subseteq\Lambda$, this is **not** a theorem. The argument below reduces it to one condition per type, and that condition is the open question (S218(c)).

Take $\varphi\in\Lambda$, of modal depth $d$ in $m$ variables ($d=3$, $m=1$ here). We want $\Pr(\mathcal G_n\text{ refutes }\varphi)\to0$.

**Step 1 (finitely many types).** The truth of $\varphi$ at a point depends only on the point's $d$-type. Let $T_\varphi$ be the finite set of $d$-types at which $\varphi$ is false. A frame refutes $\varphi$ iff some point, under some valuation, has a type in $T_\varphi$.

**Step 2 (union bound).** With $p_n(\tau)=\Pr(\mathcal G_n\text{ realises }\tau)$,
$$
\Pr(\mathcal G_n\text{ refutes }\varphi)\;\le\;\sum_{\tau\in T_\varphi}p_n(\tau).
$$
The sum is finite, so it suffices that $p_n(\tau)\to0$ for each $\tau\in T_\varphi$.

**Step 3 (use $\varphi\in\Lambda$).** Every finite frame with a central point that is not absent validates $\varphi$. So none of them realises a type in $T_\varphi$, since at such a point it would refute $\varphi$. Hence **$T_\varphi$ contains no type of kind $\mathcal N$**: each $\tau\in T_\varphi$ is of kind $\mathcal Z$ or $\mathcal A$. This is the only place where $\varphi\in\Lambda$ is used, and it speaks only about *finite* frames, not about random ones.

**Step 4 (kind $\mathcal Z$ costs nothing).** If $\tau$ is of kind $\mathcal Z$, every finite frame with a central point validates $\neg\hat\tau$. $\mathrm{ML}^{\mathrm r}$ is the logic of those frames (the finite frame property of $\mathrm{ML}^{\mathrm r}$, cited in S218(b)), so $\neg\hat\tau\in\mathrm{ML}^{\mathrm r}\subseteq\mathrm{ML}^{\mathrm{as}}$. That is, $p_n(\tau)\to0$.

**Step 5 (kind $\mathcal A$ is the gap).** If $\tau$ is of kind $\mathcal A$, nothing in the definitions forces $p_n(\tau)\to0$.
- Each realising finite frame $\mathcal F$ is absent, but absence says $\Pr(\mathcal G_n\twoheadrightarrow\mathcal F)\to0$ for **one frame at a time**.
- Random frames could still realise $\tau$ through configurations that do not factor through any single finite frame: a different, growing structure at each size.

**Step 6 (the gap is real).** If some $\tau$ of kind $\mathcal A$ has $\limsup_n p_n(\tau)>0$, then $\neg\hat\tau\in\Lambda$ (previous subsection) but $\neg\hat\tau\notin\mathrm{ML}^{\mathrm{as}}$, since $T_{\neg\hat\tau}=\{\tau\}$. So $\Lambda\not\subseteq\mathrm{ML}^{\mathrm{as}}$. With Steps 1 to 5 this gives S218(c): **on formulae of depth $d$ in $m$ variables, $\Lambda\subseteq\mathrm{ML}^{\mathrm{as}}$ iff every type of kind $\mathcal A$ has $p_n(\tau)\to0$.**

#### Closing the argument when every type of kind $\mathcal A$ has $p_n\to0$

Now *assume* that every type of kind $\mathcal A$ has $p_n(\tau)\to0$, and let $\varphi\in\Lambda$ with $T_\varphi=\{\tau_1,\dots,\tau_k\}$. Four steps take us from $\varphi\in\Lambda$ back to $\varphi\in\mathrm{ML}^{\mathrm{as}}$, through the formulae $\neg\hat\tau_i$.

**Step A (each $\neg\hat\tau_i\in\mathrm{ML}^{\mathrm{as}}$).** By Step 3, $\tau_i$ is of kind $\mathcal Z$ or $\mathcal A$.
- *Kind $\mathcal Z$:* $\neg\hat\tau_i\in\mathrm{ML}^{\mathrm r}\subseteq\mathrm{ML}^{\mathrm{as}}$ (Step 4). This includes the $d$-types that no frame with a central point realises, even if some other frame does.
- *Kind $\mathcal A$:* a frame refutes $\neg\hat\tau_i$ iff it realises $\tau_i$, so $\Pr(\mathcal G_n\text{ refutes }\neg\hat\tau_i)=p_n(\tau_i)\to0$ by the assumption.

**Step B ($\varphi$ is equivalent to $\neg\hat\tau_1\wedge\dots\wedge\neg\hat\tau_k$).** Take any point $w$ in any model on any frame. It has exactly one $d$-type $\sigma$, and $\hat\tau$ is true at $w$ iff $\sigma=\tau$. So:
$$
\varphi\text{ true at }w\iff\sigma\notin T_\varphi\iff\sigma\ne\tau_i\text{ for all }i\iff\text{every }\neg\hat\tau_i\text{ is true at }w .
$$
So $\varphi\leftrightarrow\bigwedge_i\neg\hat\tau_i$ is valid on all frames: it is a theorem of $K$. (If $T_\varphi=\emptyset$, $\varphi$ is valid and the conjunction is $\top$.) This step is pure syntax and does not use the assumption.

**Step C ($\mathrm{ML}^{\mathrm{as}}$ is closed under finite conjunctions).** A frame refutes a conjunction iff it refutes some conjunct, so
$$
\Pr\Big(\mathcal G_n\text{ refutes }\bigwedge_i\neg\hat\tau_i\Big)\;\le\;\sum_{i=1}^k p_n(\tau_i)\;\to\;0,
$$
with $k$ fixed, independent of $n$.

**Step D (closed under equivalence).** By Step B, a frame validates $\varphi$ iff it validates $\bigwedge_i\neg\hat\tau_i$. So "$\mathcal G_n$ refutes $\varphi$" and "$\mathcal G_n$ refutes the conjunction" are the same event, and its probability tends to 0. **Hence $\varphi\in\mathrm{ML}^{\mathrm{as}}$.**

Steps B to D are S218(a): $\varphi\in\mathrm{ML}^{\mathrm{as}}$ iff $p_n(\tau)\to0$ for every $\tau\in T_\varphi$. The membership $\varphi\in\Lambda$ enters only in Step A, where it keeps types of kind $\mathcal N$ out of $T_\varphi$; for those $p_n\not\to0$, and the argument would fail.

**A by-product.** On the fragment, every formula of $\mathrm{ML}^{\mathrm{as}}$ is, over $K$, a conjunction of formulae $\neg\hat\tau$ with $p_n(\tau)\to0$. So once the classification is complete, the list of never-realised types, together with $K$, is an explicit axiomatisation of $\mathrm{ML}^{\mathrm{as}}$ on depth 3 with one variable.

#### What "classifying a type" therefore means

We do not know in advance which types are of kind $\mathcal N$ and which of kind $\mathcal A$. Deciding absence is itself hard: whole chapters of the monograph do it for small frames. So the classification proves, for each of the 65,761 normal forms, **one of two things**, each of which settles the type whatever its kind:

| what is proved | what it shows | effect on the question |
|---|---|---|
| **never realised**: $p_n(\tau)\to0$ | $\tau\in\mathcal Z$, or $\tau\in\mathcal A$ with $p_n\to0$ | $\neg\hat\tau$ in both logics: they agree on it |
| **realised by a frame that is not absent**: exhibit a finite frame with a central point that is not absent and realises $\tau$ | $\tau\in\mathcal N$ | $\neg\hat\tau$ in neither logic: they agree on it |

A type for which neither has been proved is **unclassified**. It might still turn out either way. Or it might be the counterexample: a type that random frames keep realising while every finite frame that realises it is absent.

**Why the theorems always have a part (b) with frames.** Proving only that random frames realise $\tau$ (a second moment) shows $\neg\hat\tau\notin\mathrm{ML}^{\mathrm{as}}$. It says nothing about $\Lambda$: if every frame realising $\tau$ were absent, $\tau$ would be exactly a counterexample. To put $\tau$ into the second row one needs an actual finite frame that is not absent. So each realisation theorem (S222 to S250) reads a finite frame off the random configuration. Its points are the special points together with classes of points sorted by their arrows to the independent set and the pool. It then shows that random frames map onto this frame with probability bounded away from 0, along the same sizes.

#### The three examples again

- **$\tau^\dagger$** is realised by the finite frames $\mathcal R_k$ with a central point, so it is not in $\mathcal Z$. S217 proves $p_n(\tau^\dagger)\to0$. So it is settled by the first row: $\neg\hat\tau^\dagger$ is in $\mathrm{ML}^{\mathrm{as}}$ and in $\Lambda$, and every $\mathcal R_k$ is absent. It is not in $L$: a derivation uses only finitely many $\chi_{\mathcal F}$, and for $k$ large $\mathcal R_k$ maps onto none of those frames (its only images are itself and the one-point frame with a loop), so it validates them and $\mathrm{ML}^{\mathrm r}$ while refuting $\neg\hat\tau^\dagger$ (S217(e)). It is an axiom of $\mathrm{ML}^{\mathrm{as}}$ that Goranko's list misses, but it is no obstacle to $\mathrm{ML}^{\mathrm{as}}=\Lambda$.
- **$T_2$** was for a while the worrying case. Its probability does not tend to 0: it oscillates, because random frames realise it along special sizes (S213). If every finite frame realising it had been absent, it would have refuted the finite frame property. S214 found a 16-point frame, read off from the configuration of S213, that is not absent (it oscillates too). So $T_2\in\mathcal N$, and $\neg\hat T_2$ is in neither logic. Note that $\neg\hat T_2\in\mathrm{ML}^d$, the density logic: being "in neither" is about $\mathrm{ML}^{\mathrm{as}}$ and $\Lambda$ only.
- **$t_0$**: random frames realise it at all sizes, and a 16-point frame that is not absent realises it (S222). So $t_0\in\mathcal N$.

#### Summary in one line

For every depth-3 type with one variable, either prove it is almost surely not realised, or find a finite frame with a central point that is not absent and realises it. If this succeeds for all 65,761 normal forms, then $\mathrm{ML}^{\mathrm{as}}=\Lambda$ on this fragment. If some type is realised by random frames infinitely often with probability bounded below, yet only by absent finite frames, then $\mathrm{ML}^{\mathrm{as}}\ne\Lambda$, and the finite frame property fails.

### Where the classification stands

The table of `thesis/logic.md`, section 7, is the current record. After Theorem 249 it read 22,498 never realised, 42,462 realised by frames that are not absent, 801 unclassified. Theorem 250 brought the unclassified to 645, Theorem 251 to 605, Theorem 252 to 481, Theorem 253 to 417, Theorem 254 to 353, and Theorem 255 to 344: it now reads **22,498 never realised, 42,919 realised by frames that are not absent, 344 unclassified**.

The unclassified types all contain $g_1$, and all are open: no critical type of the kind of $T_2$ is left since Theorem 255 (each is realised by a frame that is not absent, and by random frames, as far as is shown, only along sizes of density 0). They are sorted by the 2-type that the bulk of $r$'s successors is forced to take:

- pattern (A): the bulk is $X=(0,\{g_0,g_1,d_1\})$, which is $A$ above;
- pattern (B): the realisation needs a nearly dominating set of $e_0$ points together with a nearly dominating set $D$ of $d_1$ points;
- pattern (C): proved never realised by S236.

What is left is 316 open types of pattern (B) and 28 of pattern (A).
