# Zero-One Laws and Almost Sure Validities on Finite Structures

**Rainer Franz Schamm**

Short dissertation submitted in fulfilment of the requirements for the degree Magister Scientiae in Mathematics in the Faculty of Science at the Rand Afrikaans University.

Supervisor: Prof. V. Goranko. January 2002.

*Markdown conversion of `zeroone.TEX` (revised version, March 2002). Theorem and section numbers follow the original typeset document.*

## Contents

- [1 Introduction](#1-introduction)
- [2 First-order logic](#2-first-order-logic)
  - [2.1 Introduction](#21-introduction)
    - [2.1.1 Syntax and semantics](#211-syntax-and-semantics)
    - [2.1.2 Asymptotic probabilities of first-order properties](#212-asymptotic-probabilities-of-first-order-properties)
  - [2.2 Extension axioms](#22-extension-axioms)
  - [2.3 First-order 0-1 Laws](#23-first-order-0-1-laws)
    - [2.3.1 Labeled 0-1 Law](#231-labeled-0-1-law)
    - [2.3.2 Unlabeled 0-1 Law](#232-unlabeled-0-1-law)
    - [2.3.3 Relativised 0-1 Law](#233-relativised-0-1-law)
    - [2.3.4 Grandjean vs. Trachtenbrot](#234-grandjean-vs-trachtenbrot)
    - [2.3.5 Asymptotic probabilities of non-relational first-order sentences](#235-asymptotic-probabilities-of-non-relational-first-order-sentences)
- [3 Beyond first-order logic](#3-beyond-first-order-logic)
  - [3.1 0-1 Law for infinitary logics](#31-0-1-law-for-infinitary-logics)
    - [3.1.1 Introduction](#311-introduction)
    - [3.1.2 $0$-$1$ law for $L_{\infty \omega }^{\omega }$](#312-0-1-law-for-l_infty-omega-omega-)
  - [3.2 0-1 Laws for fragments of second-order logic](#32-0-1-laws-for-fragments-of-second-order-logic)
    - [3.2.1 Introduction](#321-introduction)
    - [3.2.2 $0$-$1$ Law for $\Sigma _{1}^{1}$(Bernays-Schoenfinkel)](#322-0-1-law-for-sigma-_11bernays-schoenfinkel)
    - [3.2.3 $0$-$1$ Law for $\Sigma _{1}^{1}$(Ackermann)](#323-0-1-law-for-sigma-_11ackermann)
    - [3.2.4 Counter example for $\Sigma _{1}^{1}$(FO$^{2}$)](#324-counter-example-for-sigma-_11fo2)
  - [3.3 Modal logics](#33-modal-logics)
    - [3.3.1 Introduction](#331-introduction)
    - [3.3.2 Syntax and semantics](#332-syntax-and-semantics)
    - [3.3.3 0-1 Law for structure validity](#333-0-1-law-for-structure-validity)
    - [3.3.4 The modal logic of the countable random frame](#334-the-modal-logic-of-the-countable-random-frame)
    - [3.3.5 Kernel partitions](#335-kernel-partitions)
    - [3.3.6 Investigations into an axiomatization of $ML^{as}$](#336-investigations-into-an-axiomatization-of-mlas)
- [4 Conclusion](#4-conclusion)
- [5 Appendix](#5-appendix)
  - [5.1 Example of analytic proof](#51-example-of-analytic-proof)
  - [5.2 Java Frame class](#52-java-frame-class)
    - [5.2.1 Short description](#521-short-description)
    - [5.2.2 The code](#522-the-code)
  - [5.3 Java class for evaluating the expected number of f-partitions](#53-java-class-for-evaluating-the-expected-number-of-f-partitions)
    - [5.3.1 Short description](#531-short-description)
    - [5.3.2 The code](#532-the-code)
  - [5.4 References](#54-references)

## 1 Introduction

Consider the class $\mathcal{G}_{n}$ of all $n$-vertex graphs and pick any graph $G$ from $\mathcal{G}_{n}$. Let $P$ be a *graph* property. What is the probability that $G$ is $P$, for example what is the probability that $G$ is connected, rigid or Hamiltonian ? Clearly, such a problem will in general require some combinatorial calculations, since it is an exercise in counting the number of graphs with the property $P$. We shall take this concept one step further and investigate the sequence of *fractions* of $n$-vertex graphs with the property $P$ as $n$ tends to infinity. It turns out that for many natural properties this sequence of fractions converges to either $0$ or $1$. In general, the limit value of this sequence is called the *asymptotic probability* of the property $P$ with respect to the class of all finite graphs. If we fix a class of graph properties $\mathcal{P}$, then $\mathcal{P}$ is said to have a *0-1 law* if the asymptotic probability of every property $P\in \mathcal{P}$ is either $0$ or $1$. To the best of my knowledge it is still an open problem to describe the largest set of graph properties that has a $0$-$1$ law, but we shall see in this text that the set of all graph properties definable by a first-order sentence, appropriate to the language of graphs, has a $0$-$1$ law.

This remarkable result, known as the $0$-$1$ law for the first-order logic of graphs, was discovered independently by Glebskii *et al.* (1969) and Fagin (1976) in a slightly more general setting. Moving away from the language of graphs, if $\sigma$ is a given relational similarity type and $\mathcal{P}$ is the set of all properties definable by a first-order $\sigma$-sentence; then $\mathcal{P}$ has a *0-1 law* with respect to the class of all finite $\sigma$-structures. Glebskii uses almost sure quantifier elimination, essentially a proof by induction on the complexity of the formula; while Fagin re-introduces the set of extension axioms, previously introduced by Gaifman, and shows that every extension axiom is almost surely true.

A property $P$ is said to be *almost surely true* if its asymptotic probability is $1$ and *almost surely false* if it is $0$. In the remainder of the text we shall identify a property with its first-order sentence, and vice-versa. Intuitively, if a first-order sentence $\alpha$ is almost surely true, then $\alpha$ holds for all sufficiently large $\sigma$-structures $\mathcal{A}$ with probability $1$. Trachtenbrot proved that the problem whether a given first-order $\sigma$-sentence is true in every finite $\sigma$-structure is undecidable, while Grandjean showed that the problem of deciding whether a given $\sigma$-sentence is almost surely true is PSPACE-complete, thus making this concept essentially more tractable.

Due to the very limited expressive power of first-order logic for finite structures, researchers have studied several extensions of first-order logic, but have had only limited success in discovering further $0$-$1$ laws. Notably, the $0$-$1$ law fails for second-order logic for the simple reason that parity can be expressed in this language. On a positive note Kolaitis and Vardi (1990) discovered some powerful fragments of second-order logic for which the $0$-$1$ law does hold.

Talanov (1981) produced the first positive result, by extending first-order logic with a *transitive closure operator*; this logic can for instance express graph connectivity in a natural way. Blass, Gurevich and Kozen (1985) further extended this result by augmenting first-order logic with a *positive-fixed-point operator* gaining a limited recursive expressive mechanism which can for example express $2$-colorability. All these results were superceded by Kolaitis and Vardi (1992) when they discovered a $0$-$1$ law for infinitary logics $L_{\infty \omega }^{\omega }$ in which sentences may have arbitrary disjunctions and conjunctions, but may only involve a finite number of distinct variables.

Halpern and Kapron (1994) established two $0$-$1$ laws for modal logic, the first one is called the $0$-$1$ *law for structure validity* which readily follows from the $0$-$1$ law for first order logic by a standard translation from a modal formula to a first-order formula. The second one is called the $0$-$1$ *law for frame validity* and is essentially a $0$-$1$ law for a fragment of second-order logic by a similar translation; and contains some highly nontrivial combinatorial calculations. But recently some questions about the correctness of the latter proof have been raised, we refer to the section on modal logic for more information on this problem.

## 2 First-order logic

### 2.1 Introduction

#### 2.1.1 Syntax and semantics

First-order logic is expressive enough to be useful in every day mathematics. In this chapter we introduce concepts related to first-order logic and fix some notation.

**Definition 2.1.** **(Similarity type)** An ordered triple $\sigma =\left\langle F,R,\mu :F\cup R\rightarrow \mathbf{N}\right\rangle$ where $F$ and $R$ are disjoint sets is called a *similarity type*.

The sets $F$ and $R$ respectively are called the sets of *functional* and *predicate* symbols. If $f\in F$ and $\mu (f)=n$, then $f$ is called an *n-ary* functional symbol; i.e. if $F^{n}$ denotes the set of all n-ary functional symbols, we can write: $F=\cup _{i=0}^{\infty }F^{i}$. In particular, the set $F^{0}$ is called the set of *constant symbols*. Similarly $\mu$ determines the arity of all predicate symbols. The cardinality of $\sigma$ is defined to be the cardinality of the set $R\cup F.$

**Definition 2.2.** **(Alphabet of a similarity type)** Let $\sigma =\left\langle F,R,\mu \right\rangle$ be a similarity type. Then the *alphabet* $\alpha _{\sigma }$ *of* $\sigma$ consists of:

(i) The set $F$ of functional (and constant) symbols.

(ii) The set $R$ of predicate symbols.

(iii) Countably many variable symbols: $x_{1},x_{2},x_{3},...$

(iv) Logical symbols: $\lnot ,\rightarrow ,\forall ,=$

(v) Punctuation symbols: $(,),,$

Given an alphabet $\alpha _{\sigma }$ of a similarity type $\sigma$ we proceed to define three syntactic categories:

**Definition 2.3.** **(Term)** Let $\alpha _{\sigma }$ be an alphabet with similarity type $\sigma$. Then the set $TERM_{\sigma }$ is the smallest set with the properties:

(i) $x_{i}\in TERM_{\sigma }$ for all $i\in N$.

(ii) $c\in TERM_{\sigma }$ for all $c\in F^{0}$.

(iii) If $t_{1},...,t_{n}\in TERM_{\sigma }$ and $f\in F^{n}$, then $f(t_{1},...,t_{n})\in TERM_{\sigma }.$

The members of $TERM_{\sigma }$ are called *terms*.

**Definition 2.4.** **(Atomic formula)** Let $\alpha _{\sigma }$ be an alphabet with similarity type $\sigma$. Then the set $ATOM_{\sigma }$ is the smallest set with the properties:

(i) If $t_{1},...,t_{n}\in TERM_{\sigma }$ and $r\in R^{n}$, then $r(t_{1},...,t_{n})\in ATOM_{\sigma }$.

The members of $ATOM_{\sigma }$ are called *atomic formulas*.

**Definition 2.5.** **(Formula)** Let $\alpha _{\sigma }$ be an alphabet with similarity type $\sigma$. Then the set $FORM_{\sigma }$ is the smallest set with the properties:

(i) $ATOM_{\sigma }\subseteq FORM_{\sigma }$

(ii) If $\alpha ,\beta \in FORM_{\sigma }$, then $(\lnot \alpha )$, $(\alpha \rightarrow \beta )$ and $((\forall x_{i})\alpha )$ belong to $FORM_{\sigma }$ for all values of $i$.

The members of $FORM_{\sigma }$ are called *formulas*.

If $\sigma$ is a similarity type, we denote by $\mathcal{L}_{\sigma }$ the *first-order* language with alphabet $\alpha _{\sigma }$ and syntactic categories: $TERM_{\sigma },ATOM_{\sigma }$ and $FORM_{\sigma }$; the latter constituting the set of well-formed formulae of the language $\mathcal{L}_{\sigma }$. In the formula $((\forall x_{i})\alpha )$ we say that $\alpha$ is in the *scope* of the universal quantifier $(\forall x_{i})$, and all occurrences of the variable $x_{i}$ are said to be *bound*, if they occur in the scope of $(\forall x_{i})$ or are the $x_{i}$ in $(\forall x_{i})$. Every occurrence of a variable that is not bound by any quantifier is said to be *free*. We shall be especially interested in those formulae that have no occurrences of free variables. Such formulae are said to be *closed* and are often called *sentences*. We refer to any set of sentences in $\mathcal{L}_{\sigma }$ as a *theory* in $\mathcal{L}_{\sigma }$; and denote the set of all sentences in $\mathcal{L}_{\sigma }$ by $SEN_{\sigma }$.

**Definition 2.6.** **(Structure)** Let $\sigma =\left\langle F,R,\mu \right\rangle$ be a similarity type. Then a $\sigma$-structure is an ordered triple $\mathcal{A}=\left\langle A,\sigma ,\nu \right\rangle$, where $A$ is a non-empty set called the *universe* of $\mathcal{A}$ and $\nu$ is a mapping from $R\cup F$ into the set of all functions and relations in $A$, such that:

(i) If $f\in F^{n}$, then $\nu (f)$ is an n-ary function in $A$.

(ii) If $r\in R^{n}$, then $\nu (r)$ is an n-ary relation in $A$.

The universe of $\mathcal{A}$ is also denoted by $\left| \mathcal{A}\right|$, the function $\nu (f)$ by $f^{\mathcal{A}}$ and the relation $\nu (r)$ by $r^{\mathcal{A}}$ in the remainder of the text. The cardinality of $\mathcal{A}$ is defined to be the cardinality of $\left| \mathcal{A}\right|$; and the class of all $\sigma$-structures is denoted by $STR_{\sigma }$.

**Definition 2.7.** **(Valuation)** Let $\mathcal{A}$ be a $\sigma -structure$ for some fixed similarity type $\sigma$. A *valuation* of $TERM_{\sigma }$ in $\mathcal{A}$ is a mapping $v:TERM_{\sigma }\rightarrow \left| \mathcal{A}\right|$ with the property: if $t_{1},...,t_{n}\in TERM_{\sigma }$ and $f\in F^{n}$, then $v(f(t_{1},...,t_{n}))=f^{\mathcal{A}}(v(t_{1}),...,v(t_{n}))$. Two valuations are said to be *i-equivalent* if $v(x_{j})=v(x_{j})$ for all $j\neq i$.

Thus a valuation in $\mathcal{A}$ assigns an element of $\left| \mathcal{A}\right|$ to every term in $\mathcal{L}_{\sigma }$; and therefore also to every variable $x_{i}$ in the alphabet. In fact, a simple argument shows that every valuation is completely determined by this assignment.

**Definition 2.8.** **(Satisfiability)** Let $\mathcal{A}$ be a $\sigma -structure$ for some fixed similarity type $\sigma$, $\alpha \in FORM_{\sigma }$ and $v$ be a valuation in $\mathcal{A}$. Then $\mathcal{A}$ is said to *satisfy* $\alpha$ under the valuation $v$ denoted by $\mathcal{A}\models _{v}\alpha$, if it can be shown to do so inductively by the following four conditions:

(i) If $\alpha =r(t_{1},...,r_{n})\in ATOM_{\sigma }$, then

$$
\mathcal{A}\models _{v}\alpha \text{ }\Longleftrightarrow \text{ }r^{A}(v(t_{1}),...,v(t_{n}))
$$

.

(ii) If $\alpha =(\lnot \beta )$, then

$$
\mathcal{A}\models _{v}\alpha \Longleftrightarrow \mathcal{A}\nvDash _{v}\beta
$$

.

(iii) If $\alpha =(\beta \rightarrow \gamma )$, then

$$
\mathcal{A}\models _{v}\alpha \Longleftrightarrow \mathcal{A}\models _{v}\lnot \beta \text{ or }\mathcal{A}\models _{v}\gamma
$$

.

(iv) If $\alpha =$ $((\forall x_{i})\beta )$, then

$$
\mathcal{A}\models _{v}\alpha \Longleftrightarrow \mathcal{A}\models _{v^{,}}\beta \text{ for every valuation }v^{,}\text{ which is }i\text{-equivalent to }v
$$

Additionally $\mathcal{A}$ is said to be a *model* for $\alpha$ denoted by $\mathcal{A}\models \alpha$, if $\mathcal{A}\models _{v}\alpha$ for every valuation $v$ in $\mathcal{A}$.

In the light of the remarks in the previous paragraph this notion degenerates in the case where $\alpha \in SEN_{\sigma }$, since if $\alpha$ has no occurrences of free variables all valuations in $\mathcal{A}$ will either satisfy $\alpha$ or alternatively satisfy $\lnot \alpha$. We generalize the notion of a model of a formula to that of a model of theory $\Gamma$ in $\mathcal{L}_{\sigma }$ in the natural way: Let $\mathcal{A}$ be $\sigma$-structure, then $\mathcal{A}$ is said to be a model of $\Gamma$, denoted by $\mathcal{A}\vDash \Gamma$, if $\mathcal{A}\vDash \alpha$ for every $\alpha \in \Gamma$. A theory $\Gamma$ is said to be *satisfiable* if it has a model, otherwise $\Gamma$ is unsatisfiable.

**Definition 2.9.** **(Logical consequence)** Let $\Gamma$ be a theory in $\mathcal{L}_{\sigma }$ and $\alpha \in SEN_{\sigma }$. Then $\alpha$ is said to *follow logically* from $\Gamma$ denoted by $\Gamma \vDash \alpha$, if every model of $\Gamma$ is also a model of $\alpha$.

Observe that $\alpha \in \Gamma$, trivially implies that $\Gamma \vDash \alpha$; if the converse hold we say that $\Gamma$ is a *closed* theory. Further we say that a theory $\Gamma$ is *consistent* if there is no $\alpha \in SEN_{\sigma }$ such that both $\Gamma \vDash \alpha$ and $\Gamma \vDash \lnot \alpha$. In the remainder of the text we shall be interested in two 'large' consistent types of theories:

**Definition 2.10.** **(Complete)** Let $\Gamma$ be a consistent theory in $\mathcal{L}_{\sigma }$. Then $\Gamma$ is said to be *complete* if for every $\alpha \in SEN_{\sigma }$ either $\Gamma \vDash \alpha$ or $\Gamma \vDash \lnot \alpha$.

**Definition 2.11.** **(Maximal)** Let $\Gamma$ be a consistent theory in $\mathcal{L}_{\sigma }$. Then $\Gamma$ is said to be *maximal* if $\Gamma$ is not contained in any other consistent theory.

In fact, these two notion almost coincide:

**Theorem 2.12.** Let $\Gamma$ be a theory in $\mathcal{L}_{\sigma }$. Then $\Gamma$ is maximal iff $\Gamma$ is closed and complete.

Recall that we denote the set of all $\sigma$-sentences by $SEN_{\sigma }$ and the class of all $\sigma$-structures by $STR_{\sigma }$. We introduce two useful operators $TH:2^{STR_{\sigma }}\rightarrow 2^{SEN_{\sigma }}$ and $MOD:2^{SEN_{\sigma }}\rightarrow 2^{STR_{\sigma }}$, where $2^{STR_{\sigma }}$ and $2^{SEN_{\sigma }}$ denote the power sets of $STR_{\sigma }$ and $SEN_{\sigma }$ respectively:

$$
\begin{aligned}
TH(K) &= \{\alpha \in SEN_{\sigma }:\mathcal{A}\vDash \alpha \text{ for all }\mathcal{A}\in K\} \\
MOD(\Gamma ) &= \{\mathcal{A}\in STR_{\sigma }:\mathcal{A}\vDash \Gamma \}
\end{aligned}
$$

It can be shown that these two operators establish a Galois correspondence between $SEN_{\sigma }$ and $STR_{\sigma }$, i.e. $TH(K)=TH(MOD(TH(K)))$ and $MOD(\Gamma )=MOD(TH(MOD(\Gamma )))$ for every $K\subseteq STR_{\sigma }$ and every $\Gamma \subseteq SEN_{\sigma }.$ We conclude this section with a well known theorem from model theory that gets used time-and-time again.

**Theorem 2.13.** **(Compactness)** Let $\Gamma$ be a theory in $\mathcal{L}_{\sigma }$ and $\alpha \in SEN_{\sigma }$. Then if $\Gamma \vDash \alpha$ then $\Gamma _{0}\vDash \alpha$ for some finite subset $\Gamma _{0}$ of $\Gamma$.

#### 2.1.2 Asymptotic probabilities of first-order properties

Let $\sigma$ be a given relational similarity type, let $\mathcal{A}_{n}(\sigma )$ be the set of all $\sigma$-structures with universe $\left\{ 1,..,n\right\}$, and let $\mu _{n}^{\sigma }$ be the probability measure which weights each structure equally. Thus for example if $\sigma$ is the language of graphs (albeit directed and allowing loops), then for each $\mathcal{A}\in \mathcal{A}_{n}(\sigma )$ we have $\mu _{n}^{\sigma }(\{\mathcal{A}\})=\frac{1}{2^{n^{2}}}$. Further for every $\alpha \in SEN_{\sigma }$ we abbreviate

$$
\mu _{n}^{\sigma }(\left\{ \mathcal{A}\in \mathcal{A}_{n}(\sigma ):\mathcal{A}\models \alpha \right\} ),
$$

the fraction of $\sigma$-structures which are models of $\alpha$, by $\mu _{n}^{\sigma }(\alpha )$.

**Definition 2.14.** **(Labeled Asymptotic Probability)** Let $\sigma$ be a given relational similarity type and $\mu _{n}^{\sigma }(\alpha )$ be defined as above. Then the limit as $n$ tends to infinity of $\mu _{n}^{\sigma }(\alpha )$, if it exists, is called the *labeled asymptotic probability* of the $\sigma$-sentence $\alpha$ with respect to the class of all finite $\sigma$-structures, and is denoted by $\mu ^{\sigma }(\alpha )$.

Glebskii *et al.*(1969) and Fagin (1976) proved independently that not only does $\mu ^{\sigma }(\alpha )$ exist for every first-order $\sigma$-sentence $\alpha$, but that the limit value is either $0$ or $1$. Evaluating $\mu _{n}^{\sigma }(\alpha )$ is usually an exercise in counting the number of $\sigma$-structures of size $n$ that satisfy $\alpha$; and hence is combinatorial in nature. We enumerate all $\sigma$-structures allowing $\alpha$ in some orderly fashion and keep track of the count. This is the reason we introduce the concept of asymptotic probabilities primarily for *labeled* structures where we treat two different enumerations as *distinct* even if they are isomorphic; i.e. structurally equivalent and thus clearly both satisfy $\alpha$ or $\lnot \alpha$ simultaneously.

### 2.2 Extension axioms

Fagin introduced for his proof of the $0$-$1$ law of first-order logic a theory $\mathcal{T}$ that is equivalent to a theory previously introduced by Gaifman for a somewhat different purpose. Let $V=\{x_{1},...,x_{m}\}$ be a set of distinct variables for some fixed relational alphabet $\alpha _{\sigma }$. Then a *complete open description* $M(x_{1},...,x_{m})$ is a conjunction of formulae $\bigwedge \Phi$ where $\Phi$ contains for each $k$-ary predicate symbol $P$ and each $k$-tuple $\overline{z}$ of elements from $V$ either $P(\overline{z})$ or $\lnot P(\overline{z})$. If $y\notin V$ is a new variable, then the complete open description $N(\overline{x},y)$ is said to extend $M(\overline{x})$ if every conjunct of $M(\overline{x})$ is also a conjunct of $N(\overline{x},y)$.

**Definition 2.15.** **(Extension Axioms)** Let $\alpha _{\sigma }$ be an alphabet of some relational similarity type $\sigma$. Then the set of *extension axioms* $\mathcal{T}$ is given by

$$
\forall \overline{x}(((\bigwedge_{i\neq j}x_{i}\neq x_{j})\wedge M(\overline{x}))\rightarrow \exists y((\bigwedge_{i}y\neq x_{i})\wedge N(\overline{x},y)))
$$

where $M(\overline{x})$ is *any* complete open description and $N(\overline{x},y)$ is *any* complete open description extending $M(\overline{x})$.

Further we denote by $\epsilon _{m}$ the *conjunction* of all such extension axioms for the set of distinct variables $\{x_{1},...,x_{m}\}$. Then $\epsilon _{m}$ claims that any $m$ element substructure can be extended by one more element $y$ in every possible *consistent* way. For example let $\mathcal{A}$ be any $m$ element $\sigma$-structure and $\mathcal{B}$ be a fixed $\sigma$-structure satisfying $\bigwedge_{i=1}^{m-1}\epsilon _{i}$, then $\mathcal{B}$ contains a substructure isomorphic to $\mathcal{A}$. The following theorem is a rather surprising consequence of this observation:

**Definition 2.16.** **(**$\omega$**-categorical)** Let $\sigma$ be a similarity type and $\Gamma \subseteq SEN_{\sigma }$. If $\Gamma$ has exactly one countable model up to isomorphism, then $\Gamma$ is called an $\omega$*-categorical* theory.

**Theorem 2.17.** The theory $\mathcal{T}$ described above is $\omega$*-categorical*.

*Proof.* Let $\mathcal{A}$ and $\mathcal{B}$ be two countable $\sigma$-structures for some relational similarity type $\sigma$, such that $\mathcal{A}\models \mathcal{T}$ and $\mathcal{B}\models \mathcal{T}$ . We construct an isomorphism $\varphi$ between $\mathcal{A}$ and $\mathcal{B}$ by using the well known *back-and-forth* argument, in which we successively extend finite partial isomorphisms between $\mathcal{A}$ and $\mathcal{B}$ by using a suitable extension axiom at every given step.

Let $a_{0},a_{1},a_{2},...$ and $b_{0},b_{1},b_{2},...$ be two enumerations of $\mathcal{A}$ and $\mathcal{B}$ respectively. We define finite partial isomorphisms $\varphi _{n}:\mathcal{A\rightarrow B}$ inductively in following manner: The base case is given by the empty isomorphism $\varphi _{0}=\emptyset$. If $n$ is even we are at the beginning of the "forth" step, otherwise the beginning of the "back" step.

**(Forth)** If $n$ is even; let $a_{k}$ be the first element in the enumeration of $\mathcal{A}$ that is not already in the domain of $\varphi _{n}$. We simply extend $\varphi _{n}$ by mapping $a_{k}$ into a suitable element $b\in \mathcal{B}$ which is known to exist according to some extension axiom. To see this, consider the domain $dom(\varphi _{n})$ of $\varphi _{n}$. This $n$ element substructure of $\mathcal{A}$ will satisfy $((\bigwedge_{i\neq j}x_{i}\neq x_{j})\wedge M(\overline{x}))$ for some complete open description $M(x_{1},...,x_{n})$ given precisely by the relations in $\mathcal{A}$ and the domain of $\varphi _{n}$. Now let $N(\overline{x},y)$ be the complete open description extending $M(\overline{x})$ which is satisfied by $dom(\varphi _{n})\cup \{a_{k}\}$; i.e. that captures the precise relationship of $a_{k}$ with the elements in $dom(\varphi _{n})$. Then since $\mathcal{B}\models (((\bigwedge_{i\neq j}x_{i}\neq x_{j})\wedge M(\overline{x}))$ (by the virtue of the partial isomorphism $\varphi _{n}$) and the extension axiom $\forall \overline{x}(((\bigwedge_{i\neq j}x_{i}\neq x_{j})\wedge M(\overline{x}))\rightarrow \exists y((\bigwedge_{i}y\neq x_{i})\wedge N(\overline{x},y)))$ we readily find a suitable partner for $a_{k}$ in $\mathcal{B}$.

**(Back)** If $n$ is odd, then the argument above is simply reversed for $\varphi _{n}^{-1}$.

Now let $\varphi =\bigcup_{n=0}^{\infty }\varphi _{n}$. It can be shown that $\varphi$ is an isomorphism from $\mathcal{A}$ onto $\mathcal{B}$. **Q.E.D.**

**Corollary 2.18.** The theory $\mathcal{T}$ is complete.

*Proof.* Suppose by contradiction that for some $\sigma$-sentence $\alpha$, $\mathcal{T}\nvDash \alpha$ and $\mathcal{T}\nvDash \lnot \alpha$. Then $\mathcal{T}\cup \{\alpha \}$ and $\mathcal{T}\cup \{\lnot \alpha \}$ are satisfiable; say by $\mathcal{A}$ and $\mathcal{B}$ respectively. But clearly $\mathcal{T}$ has no finite models, so $\mathcal{A}$ and $\mathcal{B}$ are both infinite $\sigma$-structures. Hence by the Loewenheim-Skolem theorems there exist countable models $\mathcal{A}^{^{\prime }}$ and $\mathcal{B}^{^{\prime }}$ of $\mathcal{T}\cup \{\alpha \}$ and $\mathcal{T}\cup \{\lnot \alpha \}$ respectively, contradicting the fact that by the previous theorem $\mathcal{A}^{^{\prime }}\cong \mathcal{B}^{^{\prime }}$.**Q.E.D.**

These facts were all known before Fagin; but he observed that every extension axiom is almost surely true; i.e. its asymptotic probability is $1$. Using this fact, compactness and the previous corollary, Fagin gave a very insightful proof of the $0$-$1$ law for first order logic.

**Theorem 2.19.** Every extension axiom $\alpha \in \mathcal{T}$ is almost surely true.

*Proof.* We need to show that $\mu _{n}^{\sigma }(\alpha )\rightarrow _{n}1$. Consider

$$
\mu _{n}^{\sigma }(\lnot \alpha )=\mu _{n}^{\sigma }(\exists \overline{x}((\bigwedge_{i\neq j}x_{i}\neq x_{j})\wedge M(\overline{x})\wedge \forall y((\bigwedge_{i}y\neq x_{i})\rightarrow \lnot N(\overline{x},y))))\text{,}
$$

where $\overline{x}=(x_{1},...,x_{m})$ for distinct variables $\{x_{1},...,x_{m}\}$. Here $\lnot \alpha$ claims there exists (in a given $\sigma$-structure $\mathcal{A}\in \mathcal{A}_{n}(\sigma )$; we may assume $n>m$) distinct elements $a_{1},...,a_{m}$ in some fixed relation $M(a_{1},...,a_{m})$ with each other, such that for every other element $a^{^{\prime }}$ from $\mathcal{A}$ it is not true that $N(a_{1},...,a_{m},a^{^{\prime }})$. But clearly since $N(a_{1},...,a_{m},a^{^{\prime }})$ extends $M(a_{1},...,a_{m})$ any conjunct responsible for the failure of $N(\overline{a},a^{^{\prime }})$ cannot be a conjunct of $M(\overline{a})$, and thus must involve the new element $a^{^{\prime }}$. For the sake of brevity, assume the signature $\sigma =\{P\}$ contains one binary relational symbol. Now consider the expression $\psi (a^{^{\prime }})=\lnot (A_{1}\wedge ...\wedge A_{2m+1})$ given by:

$$
\begin{aligned}
A_{2m+1} &= \begin{cases}
P(a^{\prime},a^{\prime}) & \text{if } P(y,y) \text{ is a conjunct of } N(\overline{x},y) \\
\lnot P(a^{\prime},a^{\prime}) & \text{otherwise}
\end{cases} \\
A_{2i-1} &= \begin{cases}
P(a_{i},a^{\prime}) & \text{if } P(x_{i},y) \text{ is a conjunct of } N(\overline{x},y) \\
\lnot P(a_{i},a^{\prime}) & \text{otherwise}
\end{cases} \\
A_{2i} &= \begin{cases}
P(a^{\prime},a_{i}) & \text{if } P(y,x_{i}) \text{ is a conjunct of } N(\overline{x},y) \\
\lnot P(a^{\prime},a_{i}) & \text{otherwise}
\end{cases}
\end{aligned}
$$

Note that by a simple calculation $\mu _{n}^{\sigma }(\psi (a^{^{\prime }}))$ $=(1-(\frac{1}{2})^{2m+1})$ and by independence $\mu _{n}^{\sigma }(\bigwedge_{a^{^{\prime }}\neq a_{i}}\psi (a^{^{\prime }}))$ $=(1-(\frac{1}{2})^{2m+1})^{n-m}$ . Keeping all this in mind we deduce:

$$
\begin{aligned}
& \mu _{n}^{\sigma }(\lnot \alpha ) \\
&\leq \sum_{a_{i}\neq a_{j}}\mu _{n}^{\sigma }(M(a_{1},...,a_{m})\wedge
\forall y((\bigwedge_{i}y\neq a_{i})\rightarrow \lnot N(a_{1},...,a_{m},y))) \\
&\leq \sum_{a_{i}\neq a_{j}}\mu _{n}^{\sigma }(\forall
y((\bigwedge_{i}y\neq a_{i})\rightarrow \psi (y))) \\
&= \sum_{a_{i}\neq a_{j}}\mu _{n}^{\sigma }(\bigwedge_{a^{^{\prime }}\neq
a_{i}}\psi (a^{^{\prime }})) \\
&= n(n-1)...(n-m+1)\mu _{n}^{\sigma }(\bigwedge_{a^{^{\prime }}\neq
a_{i}}\psi (a^{^{\prime }}))\text{.}
\end{aligned}
$$

by symmetry for some fixed $a_{1},...,a_{m}$. Further

$$
\begin{aligned}
& n(n-1)...(n-m+1)\mu _{n}^{\sigma }(\bigwedge_{a^{^{\prime }}\neq
a_{i}}\psi (a^{^{\prime }})) \\
&\leq n^{m}(1-(\frac{1}{2})^{2m+1})^{n-m} \\
&= n^{m}k^{n-m}
\end{aligned}
$$

for $k<1.$But $n^{m}k^{n-m}\rightarrow _{n}0$ by l'Hospital's rule. Therefore since $\mu _{n}^{\sigma }(\alpha )+\mu _{n}^{\sigma }(\lnot \alpha )=1$, we conclude $\mu _{n}^{\sigma }(\alpha )\rightarrow _{n}1$. **Q.E.D.**

**Corollary 2.20.** Let $\sigma$ be a given relational similarity type and $\alpha \in SEN_{\sigma }$, then $\mathcal{T}\models \alpha$ iff $\mu ^{\sigma }(\alpha )=1$.

*Proof.* First assume $\mathcal{T}\models \alpha$. Then by compactness $\{\beta _{1},...,\beta _{k}\}\models \alpha$ and thus $\{\lnot \alpha \}\models (\lnot \beta _{1})\vee ...\vee (\lnot \beta _{k})$ for some finite subset $\{\beta _{1},...,\beta _{k}\}\subseteq \mathcal{T}$. Hence

$$
\begin{aligned}
& \mu _{n}^{\sigma }(\lnot \alpha ) \\
&\leq \mu _{n}^{\sigma }((\lnot \beta _{1})\vee ...\vee (\lnot \beta _{k})) \\
&\leq \mu _{n}^{\sigma }(\lnot \beta _{1})+...+\mu _{n}^{\sigma }(\lnot
\beta _{k})
\end{aligned}
$$

The last expression clearly tends to $0$ as $n$ grows, and we are done. Conversely assume $\mu ^{\sigma }(\alpha )=1$ and $\mathcal{T}\nvDash \alpha$. Since $\mathcal{T}$ is complete we have $\mathcal{T}\models \lnot \alpha$ and by the first part that $\mu ^{\sigma }(\lnot \alpha )=1$; contradicting our assumptions. **Q.E.D.**

### 2.3 First-order 0-1 Laws

#### 2.3.1 Labeled 0-1 Law

In the previous chapter we showed that the almost sure theory of finite structures is precisely $\{\alpha :\mathcal{T}\models \alpha \}$; often denoted by $Th(\mathcal{T})$ in literature. These results all but prove the desired theorem:

**Theorem 2.21.** **(Labeled** $0$*-*$1$ **law for first-order logic)** Let $\sigma$ be a given relational similarity type and $\alpha \in SEN_{\sigma }$, then either $\mu ^{\sigma }(\alpha )=1$ or $\mu ^{\sigma }(\alpha )=0$.

*Proof.* By completeness of the theory of extension axioms $\mathcal{T}$ , either $\mathcal{T}\models \alpha$ or $\mathcal{T}\models \lnot \alpha$. If $\mathcal{T}\models \alpha$, then $\mu ^{\sigma }(\alpha )=1$ by the corollary 2.19. Else if $\mathcal{T}\models \lnot \alpha$, then $\mu ^{\sigma }(\lnot \alpha )=1$ or $\mu ^{\sigma }(\alpha )=0$. **Q.E.D.**

#### 2.3.2 Unlabeled 0-1 Law

In this section we show that the unlabeled first-order $0$-$1$ law follows directly from the labeled law proved above. Let $\nu ^{\sigma }(\alpha )$ denote the *unlabeled asymptotic probability* of the $\sigma$-sentence $\alpha$ defined analogously; i.e. if $\mathcal{B}_{n}(\sigma )$ is the set $\mathcal{A}_{n}(\sigma )$ factored over the equivalence relation $\equiv$ that identifies isomorphic $\sigma$-structures in $\mathcal{A}_{n}(\sigma )$, then $\nu ^{\sigma }(\alpha )=\lim_{n\rightarrow \infty }\nu _{n}^{\sigma }(\left\{ [\mathcal{B}]_{\equiv }\in \mathcal{B}_{n}(\sigma ):\mathcal{B}\models \alpha \right\} )$ where $\nu _{n}^{\sigma }$ weights each cluster in $\mathcal{B}_{n}(\sigma )$ equally. Surprisingly, we can disregard, at least while evaluating asymptotic probabilities, the unlabeled case entirely. The reason for this lies at the heart of the following lemma:

**Lemma 2.22.** Let $\sigma$ be a non-monadic relational similarity type. If we denote $\left| \mathcal{A}_{n}(\sigma )\right|$ by $a_{n}(\sigma )$ and $\left| \mathcal{B}_{n}(\sigma )\right|$ by $b_{n}(\sigma )$, then $b_{n}(\sigma )\asymp \frac{a_{n}(\sigma )}{n!}$.

We need to show that $\frac{n!b_{n}(\sigma )}{a_{n}(\sigma )}$ $\rightarrow 1$ as $n\rightarrow \infty$. Intuitively the reason for this is that if $\sigma$ is non-monadic, then almost every finite $\sigma$-structure is *rigid*, i.e. the identity map is the only automorphism. Hence, since every rigid $\sigma$-structure $\mathcal{B}\in \mathcal{B}_{n}(\sigma )$ has $n!$ distinct labelings, the result follows readily. Almost sure $\sigma$-structure rigidity follows from a clever argument using almost sure graph rigidity which in turn can be proven using a formula due to P\'{o}lya which relates the number of labeled and unlabeled graphs of a given size.

**Theorem 2.23.** Let $\sigma$ be a given relational similarity type and $\alpha \in SEN_{\sigma }$. Then $\nu ^{\sigma }(\alpha )$ exists and $\mu ^{\sigma }(\alpha )=\nu ^{\sigma }(\alpha )$.

*Proof.* **(Case 1.** $\sigma$ **is non-monadic)** Let $x_{n}$ be the number of members of $\mathcal{A}_{n}(\sigma )$ that are models of $\alpha$. No more than $n!$ of these at a time can collapse into a single member of $\mathcal{B}_{n}(\sigma )$ since there are only $n!$ bijections of $\{1,...,n\}$ onto itself; and therefore no more than $n!$ automorphisms. Hence if $y_{n}$ denotes the number of members of $\mathcal{B}_{n}(\sigma )$ that are models of $\alpha$ then $y_{n}\geq \frac{x_{n}}{n!}$. Further $x_{n}=$ $\mu _{n}^{\sigma }(\alpha )a_{n}(\sigma )$ and $y_{n}=$ $\nu _{n}^{\sigma }(\alpha )b_{n}(\sigma )$ by definition; so

$$
\begin{aligned}
\nu _{n}^{\sigma }(\alpha )b_{n}(\sigma ) &\geq \frac{\mu _{n}^{\sigma
}(\alpha )a_{n}(\sigma )}{n!} \\
\nu _{n}^{\sigma }(\alpha ) &\geq \frac{\mu _{n}^{\sigma }(\alpha )}{\frac{n!b_{n}(\sigma )}{a_{n}(\sigma )}}.
\end{aligned}
$$

By the previous lemma the denominator tends to $1$ as $n\rightarrow \infty$; we treat the numerator in two cases. If $\mu _{n}^{\sigma }(\alpha )\rightarrow 1$ with $n$, then $\nu _{n}^{\sigma }(\alpha )$ is sandwiched and thus converges to $1$ as required.

Else if $\mu _{n}^{\sigma }(\alpha )\rightarrow 0$ with $n$, then $\lnot \alpha$ is almost surely true and in turn $\nu _{n}^{\sigma }(\lnot \alpha )\rightarrow 1$ with $n$, and thus $\nu _{n}^{\sigma }(\alpha )\rightarrow _{n}0$.

**(Case 2.** $\sigma$ **is monadic)** In this case $\alpha$ is equivalent to a sentence with syntactic structure simple enough that its asymptotic behavior can be analyzed directly. A detailed proof can be found in Fagins original paper. **Q.E.D.**

#### 2.3.3 Relativised 0-1 Law

Consider the class $\mathcal{G}_{n}$ of all $n$-vertex graphs, and let $\alpha$ be a first-order sentence appropriate to the language of graphs, i.e. for a signature $\sigma =\{E\}$ with one binary relational symbol. We know by the $0$-$1$ law for first-order logic that $\alpha$ is either almost surely true or almost surely false with respect to the class of all finite $\sigma$-structures. Clearly $\mathcal{G}_{n}\subseteq \mathcal{A}_{n}(\sigma )$; but does this allow us to deduce a first-order $0$-$1$ law *relativised* to the class of all finite graphs? In other words, does the $0$-$1$ law for first-order graph properties follow directly from the $0$-$1$ law for first-order logic? The answer is no; for the simple reason that *symmetry* and *irreflexivity* are almost surely false, and thus the fraction of graphs in $\mathcal{A}_{n}(\sigma )$ tends to $0$ as $n$ grows. Surprisingly, the $0$-$1$ law does survive the restriction to graphs. Oberschelp generalized this observation:

**Definition 2.24.** **(Parametric Condition)** Let $\sigma$ be a given relational similarity type. Then a *parametric condition* is any finite set of sentences of the form

$$
\forall \overline{x}(\bigwedge_{i\neq j}(x_{i}\neq x_{j})\rightarrow \psi )
$$

where $\overline{x}=(x_{1},...,x_{n})$ and $\psi$ is a boolean combination of atoms $P(z_{1},...,z_{k})$ such that $\{z_{1},...,z_{k}\}=\{x_{1},...,x_{n}\}$.

**Theorem 2.25.** Let $\sigma$ be a given relational similarity type and let $\mathcal{C}$ be a class of structures given by a parametric condition. Then the set of all first-order $\sigma$-sentences has a $0$-$1$ law with respect to $\mathcal{C}$.

As noted in Compton (1989), Oberschelp does not supply a proof for this, but its is worth regarding the case for graphs in more detail to get the gist of the idea. Note that

$$
\begin{aligned}
& \forall x_{1}\lnot E(x_{1},x_{1}) \\
\forall x_{1}\forall x_{2}((x_{1} &\neq x_{2})\rightarrow
(E(x_{1},x_{2})\rightarrow E(x_{2},x_{1})))
\end{aligned}
$$

serves as a parametric condition for the class $\mathcal{G}$ of all graphs. The $0$-$1$ law relativised to $\mathcal{G}$ can be proven by modifying Fagins proof in the appropriate way. We commence by "fixing" the extension axioms for the class of graphs by removing from the complete open descriptions $M(\overline{x})$ and $N(\overline{x},y)$ all conjuncts inconsistent with the parametric condition. Then $\epsilon _{m}$ claims that any $m$ element sub-graph can be extended by one more vertex $y$ in every possible *consistent* way. Exactly the same back-and-forth argument shows that $\mathcal{T}$ has one countable model up to isomorphism (often called the countable random graph) and similar combinatorial calculations show that every $\alpha \in \mathcal{T}$ is almost surely true.

#### 2.3.4 Grandjean vs. Trachtenbrot

Trachtenbrot proved that the problem whether a given first-order $\sigma$-sentence is true in every finite $\sigma$-structure is undecidable. Therefore the question arises how the complexity of the problem whether a given first-order $\sigma$-sentence is true in *almost* every finite $\sigma$-structure compares to the above case. Note, that since $\mathcal{T}$ is recursive this problem is decidable and hence essentially easier to deal with.

**Theorem 2.26.** **(Grandjean 1983)** Let $\sigma$ be a given relational similarity type and $\alpha \in SEN_{\sigma }$. The problem of whether $\mu ^{\sigma }(\alpha )=1$ is PSPACE-complete.

**(Sketch)** Let $\mathcal{M}$ denote the one countable model up to isomorphism of the theory $\mathcal{T}$. Assume $\alpha =\alpha (m_{1},...,m_{k})$ for distinct elements $m_{1},...,m_{k}$ in $\mathcal{M}$ (i.e. $\alpha$ is a sentence with constants interpreted by $m_{1},...,m_{k}$) and $M(\overline{x})$ is a complete open description such that $\mathcal{M}\models M(m_{1},...,m_{k})$. In other words $M(m_{1},...,m_{k})$ is the conjunction of all atomic and negated atomic sentences true of the elements $m_{1},...,m_{k}$ in $\mathcal{M}$. Now

$$
\mu ^{\sigma }(\alpha (m_{1},...,m_{k}))=1\text{ iff }\mathcal{M}\models M(m_{1},...,m_{k})\rightarrow \alpha (m_{1},...,m_{k})\text{.}
$$

The following list of equivalences allow us to inductively determine whether the right hand side holds:

(i) If $\alpha$ is atomic: $\mathcal{M}\models M(m_{1},...,m_{k})\rightarrow \alpha (m_{1},...,m_{k})$ iff $\alpha (m_{1},...,m_{k})$ is a conjunct of $M(m_{1},...,m_{k}).$

(ii) If $\alpha$ is a boolean combination: straightforward.

(iii) If $\alpha =\exists y\beta (m_{1},...,m_{k},y)$: $\mathcal{M}\models M(m_{1},...,m_{k})\rightarrow \alpha (m_{1},...,m_{k})$ iff either $\mathcal{M}\models M(m_{1},...,m_{k})\rightarrow \beta (m_{1},...,m_{k},m_{i})$ for some $1\leq i\leq k$ or $\mathcal{M}\models N(m_{1},...,m_{k},m_{k+1})\rightarrow \beta (m_{1},...,m_{k},m_{k+1})$ for some complete open description $N(\overline{x},y)$ extending $M(\overline{x})$ such that $m_{k+1}\in$ $\mathcal{M}$ and $\mathcal{M}\models N(m_{1},...,m_{k},m_{k+1})$.

Using these three rules Grandjean constructs a polynomial time program for an alternating Turing machine which takes as input $M(m_{1},...,m_{k})$ and $\alpha (m_{1},...,m_{k})$ and returns either true or false. Chandra, Kozen and Stockmeyer showed that a problem which can be solved in polynomial time by an alternating Turing machine, can also be solved by an ordinary Turing machine in PSPACE. Utilizing a result due to Stockmeyer, a lower bound for the problem of computing labeled asymptotic probabilities of first-order sentences can be established that entails that this problem is PSPACE-complete.

#### 2.3.5 Asymptotic probabilities of non-relational first-order sentences

So far we have seen that if $\sigma$ is a purely relational similarity type, then the limit as $n$ tends to infinity of $\mu _{n}^{\sigma }(\alpha )$ always exists and takes on the value $0$ or $1$. It is natural to ask whether we can lift the restriction of banning function and constant symbols? Clearly *definition 2.14* would survive this change, since the fraction $\mu _{n}^{\sigma }(\left\{ \mathcal{A}\in \mathcal{A}_{n}(\sigma ):\mathcal{A}\models \alpha \right\} )$ is well defined for all $\sigma$-sentences. Indeed, as before we enumerate all $\sigma$-structures and count all those satisfying $\alpha$. But an easy counter-example shows that the $0$-$1$ law fails: let $c\in F^{0}$ be any constant symbol and $P$ be a unary predicate symbol, then $\mu _{n}^{\sigma }(P(c))=\frac{1}{2}$ for all values of $n$. Here is a more interesting counter-example, consider $\alpha =\forall x(\lnot (f(x)=x))$ where $\sigma =\{f\}$. Then the size of the universe $\left| \mathcal{A}_{n}(\sigma )\right|$ equals $n^{n}$, the number of unary functions on an $n$ element domain. Therefore $\mu _{n}^{\sigma }(\forall x(\lnot (f(x)=x)))$, the fraction of all $n$ element $\sigma$-structures with no fixed-point, equals $\frac{(n-1)^{n}}{n^{n}}$ which converges to $\frac{1}{e}$ as $n$ tends to infinity.

In both cases, although the $0$-$1$ law fails, we have at least managed to rescue convergence. For the general problem we can not say whether we have any convergence at all, or if so what the limit values are. Lynch (1985) however has one positive result for a more restricted signature:

**Theorem 2.27.** **(Lynch)** Let $\sigma$ be the similarity type of $n$ unary functional symbols and $\alpha \in SEN_{\sigma }$, then $\mu ^{\sigma }(\alpha )$ exists.

In his proof, which is highly technical, Lynch also constructs a set of real numbers $\mathcal{Q}$ and shows that the problem of calculating $\mu ^{\sigma }(\alpha )$ is recursive and that $\mu ^{\sigma }(\alpha )\in \mathcal{Q}$.

## 3 Beyond first-order logic

### 3.1 0-1 Law for infinitary logics

#### 3.1.1 Introduction

The rediscovery of the $0$-$1$ law for first-order logic by Fagin led many researchers to further investigate the connection between logical definability and asymptotic probabilities. Talanov (1981) produced the first positive result, by extending first-order logic with a *transitive closure operator*; this logic can, for instance, express graph connectivity in a natural way. Blass, Gurevich and Kozen (1985) further extended this result by augmenting first-order logic with a *positive-fixed-point operator* gaining a limited recursive expressive mechanism which can for example express $2$-colorability. All these results were superceded by Kolaitis and Vardi (1992) when they discovered a $0$-$1$ law for infinitary logics $L_{\infty \omega }^{\omega }$ in which sentences may have arbitrary disjunctions and conjunctions, but may only involve a finite number of distinct variables.

**Definition 3.1.** Let $\sigma$ be a similarity type and let $FORM_{\sigma }$ be the set of well-formed first-order formulae of the language $\mathcal{L}_{\sigma }$. Then the class $L_{\infty \omega }$ of all infinitary formulae over $\sigma$ is the smallest class such that:

(i) all $\alpha \in FORM_{\sigma }$ are in $L_{\infty \omega }$

(ii) if $\varphi$ belongs to $L_{\infty \omega }$, then so does $\lnot \varphi$

(iii) if $\varphi$ belongs to $L_{\infty \omega }$, then so does $(\forall x_{i})\varphi$ for all values of $i$

(iv) if $\Psi$ is a subset of $L_{\infty \omega }$, then $\bigwedge \Psi$ and $\bigvee \Psi$ belong to $L_{\infty \omega }$

All syntactic concepts relating to first-order formula like *free variables* and *sentences* are defined the same, similarly the semantics are modified easily to allow for infinite disjunctions and conjunctions. Unfortunately the above language does not survive the $0$-$1$ law since it can express parity in the following way. Let $\lambda _{n}$ be the first-order sentence that states there are at most $n$ elements, then $\mu _{n}=\lambda _{n}\wedge \lnot \lambda _{n-1}$ defines all $n$-element structures and hence the $L_{\infty \omega }$ formula $\bigvee_{n=1}^{\infty }\mu _{2n}$ states there are an even number of elements. Therefore Kolaitis and Vardi turned their attention to a fragment of $L_{\infty \omega }$ where the total number of distinct variables is required to be finite. For any positive integer $k$, we denote by $L_{\infty \omega }^{k}$ the *infinitary logic with* $k$ *variables* consisting of all those $L_{\infty \omega }$ formulae with at most $k$ distinct variables. The point is that although the total number of distinct variable symbols used may not exceed $k$, any given variable is allowed to have an infinite number of occurrences in such a formula. Note that $\bigvee_{i=1}^{\infty }\mu _{2n}$ does not meet this requirement for any value of $k$. Finally we define $L_{\infty \omega }^{\omega }=\bigcup_{k=1}^{\infty }L_{\infty \omega }^{k}$; i.e. the fragment consisting of all $L_{\infty \omega }$ formulae with a finite number of distinct variables.

Consider the graph property "connectivity" as an example of the expressive power of $L_{\infty \omega }^{\omega }$. Carefully reusing variables it can be shown that the property "there is a path of length $n$ from vertex $x$ to $y$" is definable by a first-order formula $p_{n}(x,y)$ involving only $3$ variables. Therefore the $L_{\infty \omega }^{3}$ formula $(\forall x)(\forall y)(\bigvee_{n=1}^{\infty }p_{n}(x,y))$ defines graph connectivity.

#### 3.1.2 $0$-$1$ law for $L_{\infty \omega }^{\omega }$

Kolaitis and Vardi provide three different proofs of the $0$-$1$ law for $L_{\infty \omega }^{\omega }$. The first one is via a transfer theorem and uses Fagins $0$-$1$ law for first-order logic, the second proof is via quantifier elimination (similar to the methods used by Grandjean) and the last proof is via pebble games, hence game theoretic in nature. Here I will outline their first proof, which is essentially an application of the following well known result from model theory.

**Lemma 3.2.** Let $\sigma$ be a similarity type and $\Gamma \subseteq SEN_{\sigma }$. Then $\Gamma$ is an $\omega$-categorical theory iff for every $n$ there are only finitely many inequivalent first-order formulae with $n$ free variables in the models of $\Gamma$.

Let $\mathcal{M}$ denote the one countable model up to isomorphism of the theory $\mathcal{T}$, then by the above lemma it is clear that $L_{\infty \omega }^{k}$ collapses to $L_{\omega \omega }^{k}$ over $\mathcal{M}$ since every infinite disjunction (or conjunction) of $L_{\omega \omega }^{k}$ formulae has only a finite number of inequivalent disjuncts (or conjuncts). Moreover there exists a first-order formula true in $\mathcal{M}$ which witnesses this collapse.

**Lemma 3.3.** Let $\sigma$ be a given relational similarity type and $\mathcal{M}$ denote the one countable model up to isomorphism of the theory $\mathcal{T}$ . Then for every positive integer $k$ there exists a first-order formula $\psi _{k}$ such that $\mathcal{M}\vDash \psi _{k}$ and for every $L_{\infty \omega }^{k}$ formula $\varphi$ there exists a $L_{\omega \omega }^{k}$ formula $\varphi ^{*}$ such that $\psi _{k}\vDash \varphi \longleftrightarrow \varphi ^{*}$.

*Proof.* By the previous lemma there are only finitely many inequivalent $L_{\omega \omega }^{k}$ formulae over $\mathcal{M}$. Let $x_{1},...,x_{k}$ be the only variables used in $L_{\omega \omega }^{k}$ formulae and $\alpha _{1},...,\alpha _{m}$ be representatives for the equivalence classes identifying equivalent $L_{\omega \omega }^{k}$ formulae over $\mathcal{M}$. It is clear that the set $\{\alpha _{1},...,\alpha _{m}\}$ expresses all atomic formulae and must be closed under negation, disjunction and existential quantification with regard to $\mathcal{M}$. In other words, for every atomic formula $P(x_{1},...,x_{k})$ there is some $\alpha _{i}$ such that $\mathcal{M}\vDash (\forall x_{1})...(\forall x_{k})(P(x_{1},...,x_{k})\longleftrightarrow \alpha _{i})$, and for every $\alpha _{i}$ there is some $\alpha _{j}$ such that $\mathcal{M}\vDash (\forall x_{1})...(\forall x_{k})(\lnot \alpha _{i}\longleftrightarrow \alpha _{j})$, etc.. Kolaitis and Vardi refer to these sentences as *closure axioms* and let $\psi _{k}$ be the conjunction of all closure axioms. Note that $\psi _{k}$ is also a $L_{\omega \omega }^{k}$ sentence. Now let $\varphi$ be a $L_{\infty \omega }^{k}$ formula. A proof by induction on the structure of $\varphi$ readily shows that for some $\alpha _{i}$: $\psi _{k}\vDash \varphi \longleftrightarrow \alpha _{i}$. **Q.E.D.**

The $0$-$1$ law via transfer theorem is an easy consequence now:

**Theorem 3.4.** Let $\sigma$ be a given relational similarity type and $\mathcal{M}$ denote the one countable model up to isomorphism of the theory $\mathcal{T}$ . If $\varphi$ is a $L_{\infty \omega }^{\omega }$ sentence, then $\mathcal{M}\vDash \varphi$ iff $\mu ^{\sigma }(\varphi )=1$.

*Proof.* Assume $\varphi$ is a $L_{\infty \omega }^{k}$ sentence and let $\psi _{k}$ be the first-order formula known to exist by the pervious lemma. Now let $\varphi ^{*}$ be the $L_{\omega \omega }^{k}$ formula such that $\psi _{k}\vDash \varphi \longleftrightarrow \varphi ^{*}$. If $\mathcal{M}\vDash \varphi$, then $\mathcal{M}\vDash \varphi ^{*}$ and therefore by the $0$-$1$ law for first-order logic $\mu ^{\sigma }(\varphi ^{*})=1$. Moreover $\mu ^{\sigma }(\psi _{k})=1$ since $\mathcal{M}\vDash \psi _{k}$, and we may conclude $\mu ^{\sigma }(\varphi )=1$. Conversely assume $\mathcal{M}\nvDash \varphi$, then $\mathcal{M}\vDash \lnot \varphi$ and $\mu ^{\sigma }(\varphi )=0$. **Q.E.D.**

### 3.2 0-1 Laws for fragments of second-order logic

#### 3.2.1 Introduction

Due to the limited expressive power of first-order logic to finite structures, it is natural to ask whether the $0$-$1$ law for first-order logic extends to higher-order logics. In this chapter we turn our attention to second-order logic in particular. It is easy to see that in general the $0$-$1$ law fails since parity can be expressed by an existential second-order sentence. Additionally Kaufmann (1987) showed that the $0$-$1$ law fails badly for existential monadic second-order logic, where all second-order quantifications are over unary predicates. Kolaitis and Vardi (1990) pose the question: are there any fragments of second-order logic for which the $0$-$1$ law holds?

Indeed the first natural restriction is to impose some syntactic conditions on the pattern of second-order quantifiers appearing in the formula. As we have noted already the $0$-$1$ law fails for the fragment $\Sigma _{1}^{1}$ of second-order sentences with only existential second-order quantifiers and thus also for the fragment $\Pi _{1}^{1}$ of second-order sentences with only universal second-order quantifiers. Apparently we need to find a sharper restriction and, in addition, impose syntactic conditions on the pattern of the first-order quantifiers occurring in $\Sigma _{1}^{1}$-sentences. If $\Gamma$ is a class of first-order sentences, then we denote by $\Sigma _{1}^{1}(\Gamma )$ the fragment of $\Sigma _{1}^{1}$ sentences where the first-order part is in $\Gamma$. We denote by $\exists ^{*}$ an arbitrary finite string of existential quantifiers and similarly by $\forall ^{*}$ a string of universal quantifiers. In this sense let $\Gamma$ be the class of all $\exists ^{*}\forall ^{*}\exists ^{*}$ first-order sentences (i.e. all first-order sentences with quantifier prefix: a string of existential quantifiers, followed by a string of universal quantifiers, followed again by a string existential quantifiers), then it is well known that $\Sigma _{1}^{1}(\exists ^{*}\forall ^{*}\exists ^{*})$ has the same expressive power as the unrestricted fragment $\Sigma _{1}^{1}$ and therefore the $0$-$1$ law fails for $\Sigma _{1}^{1}(\exists ^{*}\forall ^{*}\exists ^{*})$ as well.

Kolaitis and Vardi (1987) further note that if $\sigma =\{S_{0},S_{1},...,S_{n}\}$ is some relational similarity type and $\alpha$ is some first-order $\sigma$-sentence, then $\mu ^{\sigma }(\exists \mathbf{S}\alpha (\mathbf{S}))=1$ iff $\alpha$ is finitely satisfiable. Thus they were lead to pursue fragments $\Sigma _{1}^{1}(\Gamma )$ where the finite satisfiability problem for the class $\Gamma$ of first-order sentences is decidable. The Bernays-Schoenfinkel class $\exists ^{*}\forall ^{*}$ and the Ackermann class $\exists ^{*}\forall \exists ^{*}$ are two such fragments.

#### 3.2.2 $0$-$1$ Law for $\Sigma _{1}^{1}$(Bernays-Schoenfinkel)

Here we present the first positive instance of a $0$-$1$ law for a fragment of second-order logic. The $\Sigma _{1}^{1}$(Bernays-Schoenfinkel) class consists of all second-order sentences with only existential second-order quantifiers and first-order part of the form $\exists ^{*}\forall ^{*}\varphi$ where $\varphi$ is a quantifier free formula. Kolaitis and Vardi (1987) proved the following *transfer theorem*: Let $\mathcal{M}$ denote the one countable model up to isomorphism of the theory $\mathcal{T}$ and let $\alpha \in \Sigma _{1}^{1}(\exists ^{*}\forall ^{*})$ then, $\mathcal{M}\vDash \alpha$ iff $\mu ^{\sigma }(\alpha )=1$. The proof relies on the ideas of Fagin, and uses the infinite structure $\mathcal{M}$ in an essential way (an alternative proof by Thierry Lacoste (1995) exists which does not involve any infinitistic methods). We commence by proving the following theorem that implies that one direction of the transfer theorem can be strengthened to include all $\Sigma _{1}^{1}$-sentences.

**Theorem 3.5.** Let $\sigma$ be a given relational similarity type and $\mathcal{M}$ denote the one countable model up to isomorphism of the theory $\mathcal{T}$ .

If $(\forall \mathbf{S})\varphi (\mathbf{S,}\sigma )$ is an arbitrary $\Pi _{1}^{1}$-sentence and $\mathcal{M}\vDash (\forall \mathbf{S})\varphi (\mathbf{S,}\sigma )$, then there exists a first-order $\sigma$-sentence $\psi$ such that $\mu ^{\sigma }(\psi )=1$ and $\{\psi \}\vDash (\forall \mathbf{S})\varphi (\mathbf{S,}\sigma )$.

*Proof.* Assume $\mathcal{M}\vDash (\forall \mathbf{S})\varphi (\mathbf{S,}\sigma )$. We will show that $(\forall \mathbf{S})\varphi (\mathbf{S,}\sigma )$ follows from some finite subset $T\subseteq \mathcal{T}$. Suppose to the contrary that $T\cup \{\lnot \varphi (\mathbf{S,}\sigma )\}$ is satisfiable for any finite subset $T\subseteq \mathcal{T}$ over the expanded similarity type $\sigma ^{^{\prime }}=\sigma \cup \{\mathbf{S}\}$. Then by compactness and the downward Loewenheim-Skolem theorem $\mathcal{T}\cup \{\lnot \varphi (\mathbf{S,}\sigma )\}$ has a countable model $\mathcal{A}\in STR_{\sigma ^{^{\prime }}}$. Hence $\mathcal{A}\mid _{\sigma }\cong$ $\mathcal{M}$ and therefore $\mathcal{M}\vDash (\exists \mathbf{S})\lnot \varphi (\mathbf{S,}\sigma )$ where the second-order predicates $\mathbf{S}$ are interpreted as in the richer structure $\mathcal{A}$. Thus $\{\bigwedge T\}\vDash (\forall \mathbf{S})\varphi (\mathbf{S,}\sigma )$ for some finite subset $T\subseteq \mathcal{T}$. **Q.E.D.**

**Corollary 3.6.** If $(\exists \mathbf{S})\varphi (\mathbf{S,}\sigma )$ is an arbitrary $\Sigma _{1}^{1}$-sentence and $\mathcal{M}\nvDash (\exists \mathbf{S})\varphi (\mathbf{S,}\sigma )$, then $\mu ^{\sigma }((\exists \mathbf{S})\varphi (\mathbf{S,}\sigma ))=0$.

*Proof.* Note simply that $\mu _{n}^{\sigma }((\exists \mathbf{S})\varphi (\mathbf{S,}\sigma ))+\mu _{n}^{\sigma }(\lnot (\exists \mathbf{S})\varphi (\mathbf{S,}\sigma ))=1$ for all values of $n$.

We conclude this section with the proof of the remaining direction of the transfer theorem:

**Theorem 3.7.** Let $\sigma$ be a given relational similarity type and $\mathcal{M}$ denote the one countable model up to isomorphism of the theory $\mathcal{T}$ .

If $\varphi ^{*}=(\exists \mathbf{S})(\exists \overline{x})(\forall \overline{y})\varphi (\mathbf{S,}\sigma ,\overline{x},\overline{y})$ is an arbitrary $\Sigma _{1}^{1}$(Bernays-Schoenfinkel) sentence and $\mathcal{M}\vDash \varphi ^{*}$, then there exists a first-order $\sigma$-sentence $\psi$ such that $\mu ^{\sigma }(\psi )=1$ and $\{\psi \}\vDash \varphi ^{*}$ for all finite structures.

*Proof.* Assume $\mathcal{M}\vDash (\exists \mathbf{S})(\exists \overline{x})(\forall \overline{y})\varphi (\mathbf{S,}\sigma ,\overline{x},\overline{y})$. Let $\overline{a}=\left\langle a_{1},...,a_{n}\right\rangle$ be a sequence of elements in $\mathcal{M}$ that witness the first-order existential quantifiers $\overline{x}$ in $\mathcal{M}$ and let $\mathbf{R}$ be relations on $\mathcal{M}$ that witness the existential second-order quantifiers i.e. $\mathcal{M}\vDash (\forall \overline{y})\varphi (\mathbf{R,}\sigma ,\overline{a},\overline{y})$. Further let $\mathcal{M}^{^{\prime }}$ be the finite substructure of $\mathcal{M}$ generated by $\overline{a}$ and let $\psi$ be a conjunction of finitely many extension axioms with the property that every model of $\psi$ contains an isomorphic copy of $\mathcal{M}^{^{\prime }}$. Now let $\mathcal{A}\in STR_{\sigma }$ be a finite model of $\psi$. Again using the extension axioms we can find a substructure $\mathcal{A}^{\prime }$ of $\mathcal{M}$ isomorphic to $\mathcal{A}$ which contains $\mathcal{M}^{^{\prime }}$. Then $\mathcal{A}^{\prime }\vDash (\forall \overline{y})\varphi (\mathbf{R\cap }\left| \mathbf{\mathcal{A}^{\prime }}\right| ^{2}\mathbf{,}\sigma ,\overline{a},\overline{y})$ since universal sentences are preserved under substructures and we may conclude $\mathcal{A}\vDash (\exists \mathbf{S})(\exists \overline{x})(\forall \overline{y})\varphi (\mathbf{S,}\sigma ,\overline{x},\overline{y})$. **Q.E.D.**

#### 3.2.3 $0$-$1$ Law for $\Sigma _{1}^{1}$(Ackermann)

The $\Sigma _{1}^{1}$(Ackermann) class consists of all second-order sentences with only existential second-order quantifiers and the first-order part of the form $\exists ^{*}\forall \exists ^{*}\varphi$ where $\varphi$ is a quantifier free formula. Kolaitis and Vardi (1990) discovered and proved the $0$-$1$ law for this fragment of second-order logic, but since their proof is rather involved I will outline a somewhat simpler proof given by Thierry Lacoste (1996).

**Definition 3.8.** **(Flower)** Let $\sigma$ be a given relational similarity type, $\mathcal{A},\mathcal{B}\in STR_{\sigma }$ and $f_{0}$ be a partial isomorphism from $\mathcal{A}$ to $\mathcal{B}$. Then an $\mathcal{A}$*-flower with core* $f_{0}$ *in* $\mathcal{B}$ is a family $F$ of embeddings of $\mathcal{A}$ into $\mathcal{B}$ such that every $f\in F$ extends $f_{0}$ and for all distinct $f,g\in F$ we have that $ran(f)\cap ran(g)=ran(f_{0})$.

Next follows a richness property which can be viewed as a stronger and non first-order version of the extension axioms.

**Definition 3.9.** **(Richness)** Let $\sigma$ be a given relational similarity type and $\mathcal{A},\mathcal{B}\in STR_{\sigma }$ such that $\left| \mathcal{A}\right| =m$ and $\left| \mathcal{B}\right| =n$. If $\mathcal{K}$ is a proper substructure of $\mathcal{A}$, then $\mathcal{B}$ is said to be $\mathcal{K}$-$\mathcal{A}$*-rich* if every embedding of $\mathcal{K}$ into $\mathcal{B}$ is the core of some $\mathcal{A}$-flower with more than $\sqrt{n}$ members in $\mathcal{B}$. In addition $\mathcal{B}$ is said to be $\mathcal{A}$*-rich* if $\mathcal{B}$ is $\mathcal{K}$-$\mathcal{A}$-rich for every proper substructure $\mathcal{K}$ of $\mathcal{A}$.

We know from Fagin that every extension axiom is almost surely true, similarly Lacoste shows that almost every $\sigma$-structure is rich in the above sense.

**Lemma 3.10.** Let $\sigma$ be a given relational similarity type and $\mathcal{A},\mathcal{B}\in STR_{\sigma }$, then the probability that $\mathcal{B}$ is $\mathcal{A}$*-rich* is $1$.

The proof is probabilistic in nature and requires a result by Chernoff (1952) that gives a bound on the tail of the binomial distribution.. With this result in hand Lacoste proceeds to state and prove the required $0$-$1$ law.

**Theorem 3.11.** Let $\sigma$ be a given relational similarity type.

If $\varphi ^{*}=(\exists \mathbf{S})(\exists x_{1})...(\exists x_{k})(\forall y)(\exists \overline{z})\varphi (\mathbf{S,}\sigma ,\overline{x},y,\overline{z})$ is an arbitrary $\Sigma _{1}^{1}$(Ackermann) sentence and $\varphi ^{*}$ has a finite model that satisfies $\epsilon _{k+1}$, then $\mu ^{\sigma }(\varphi ^{*})=1$.

*Proof.* Let $\mathcal{A},\mathcal{B}\in STR_{\sigma }$ such that $\left| \mathcal{A}\right| =m$ and $\left| \mathcal{B}\right| =n$ and $\mathcal{A}\vDash \varphi ^{*}\wedge \epsilon _{k+1}$. According to lemma 3.10 we may assume that $\mathcal{B}$ is $\mathcal{A}$-rich, and need to prove that $\mathcal{B}\vDash \varphi ^{*}$ for sufficiently large values of $n$. Let $\overline{a}=\left\langle a_{1},...,a_{k}\right\rangle$ be a sequence of elements in $\mathcal{A}$ that witness the first-order existential quantifies $\overline{x}$ in $\mathcal{A}$ and let $\mathbf{R}$ be relations on $\mathcal{A}$ that witness the existential second-order quantifiers i.e. $\mathcal{A}\vDash (\forall y)(\exists \overline{z})\varphi (\mathbf{R,}\sigma ,\overline{a},y,\overline{z})$. Consider the expanded similarity type $\sigma ^{^{\prime }}=\sigma \cup \{\mathbf{S}\}$ and let $\mathcal{A}^{*}$ be the $\sigma ^{^{\prime }}$-structure where $\mathcal{A}^{*}\mid _{\sigma }=\mathcal{A}$ and the relations $\mathbf{R}$ interpret the new symbols $\mathbf{S}$. In this sense we have $\mathcal{A}^{*}\vDash (\forall y)(\exists \overline{z})\varphi (\sigma ^{^{\prime }},\overline{a},y,\overline{z})$ or equivalently $\mathcal{A}^{*}\vDash (\exists \overline{z})\varphi (\sigma ^{^{\prime }},\overline{a},a_{0},\overline{z})$ for all $a_{0}\in \mathcal{A}^{*}$. Further, it is not difficult to see that since $\mathcal{B}$ is $\mathcal{A}$-rich, there is an isomorphic copy of $\mathcal{A}$ in $\mathcal{B}$ and there exist elements $b_{1},...,b_{k}$ in $\mathcal{B}$ such that the map $f_{0}$ defined by $f_{0}(a_{i})=b_{i}$ is a partial isomorphism from $\mathcal{A}$ to $\mathcal{B}$.

Lacoste shows that there exists, with probability $1$, a $\sigma ^{^{\prime }}$-structure $\mathcal{B}^{*}$ based on $\mathcal{B}$ such that $\mathcal{B}^{*}\vDash (\exists \overline{z})\varphi (\sigma ^{^{\prime }},\overline{b},b_{0},\overline{z})$ for every $b_{0}\in \mathcal{B}$. This is done by exhibiting for every $b_{0}\in \mathcal{B}$ a sub-structure $\mathcal{B}_{b_{0}}$ of $\mathcal{B}^{*}$ that contains $\{b_{1},...,b_{k},b_{0}\}$ and is isomorphic to $\mathcal{A}^{*}$. Roughly speaking the richness condition (and $\mathcal{A}\vDash \epsilon _{k+1}$) guarantees the existence of an isomorphism (and a partner $a_{0}$ for $b_{0}$) from $\mathcal{A}^{*}$ to $\mathcal{B}_{b_{0}}$ that maps $a_{i}$ onto $b_{i}$ for $i=0,...,k$.

Hence $\mathcal{B}_{b_{0}}\vDash (\exists \overline{z})\varphi (\sigma ^{^{\prime }},\overline{b},b_{0},\overline{z})$; which implies $\mathcal{B}^{*}\vDash (\exists \overline{z})\varphi (\sigma ^{^{\prime }},\overline{b},b_{0},\overline{z})$ since existential sentences are preserved under extensions. **Q.E.D.**

Note that if the condition does not hold, then every finite model of $\epsilon _{k+1}$ fails to satisfy $\varphi ^{*}$ and thus by Fagin $\mu ^{\sigma }(\varphi ^{*})=0$.

#### 3.2.4 Counter example for $\Sigma _{1}^{1}$(FO$^{2}$)

Here we give an interesting counter-example for a fragment of second-order logic due to Jean-Marie le Bars (2000). The ideas used in his proof originate in random graph theory. Consider a random directed graph $G$, then a subset $U$ of $G$ is called *stable* if there are no arcs between vertices in $U$; and *dominating* if for every vertex in $G\backslash U$ there is an arc going to a vertex in $U$. If $U$ is both stable and dominating, then $U$ is called a *kernel* in $G$. W. Fernandez de la Vega (1990) proved that the existence of a kernel in a random directed graph is almost surely true. What makes this problem so interesting is that the two properties, stability and domination, work against each other and impose a very strong restriction on the likely kernel size. Le Bars uses this to his advantage by defining a variant of the $kernel$ property, which he calls $kernel_{1}$, that breaks this existing balance between stability and domination and ultimately allows him to show there is no asymptotic probability for the $kernel_{1}$ property. The $kernel_{1}$ property is easily expressible by a monadic $\Sigma _{1}^{1}$(FO$^{2}$) sentence, where FO$^{2}$ is the set of first-order sentences with at most two variables.

Let $\sigma =\left\{ R_{1},...,R_{16},S_{1}^{1},...,S_{16}^{1},...,S_{1}^{2^{15}},...,S_{16}^{2^{15}}\right\}$ be a similarity type where all symbols are binary relational symbols, $\mathcal{A}\in \mathcal{A}_{n}(\sigma )$ and $U\subseteq \mathcal{A}$.

**Definition 3.12.** $U$ is called a *stable* set of $\mathcal{A}$, if for all distinct elements $a,b\in U$, $\left\langle a,b\right\rangle \notin \bigcup_{i=1}^{16}R_{i}$.

**Definition 3.13.** $U$ is called a *dominating* set of $\mathcal{A}$, if for any $j\in \left\{ 1,...,2^{15}\right\}$ and any $v\in \mathcal{A}\backslash U$ there exists $v^{*}\in U$ such that $\left\langle v,v^{*}\right\rangle \in \bigcup_{i=1}^{16}S_{i}^{j}$.

**Definition 3.14.** $U$ is called a $kernel_{1}$ of $\mathcal{A}$, if $U$ is both stable and dominating and $\mathcal{A}$ has the $KERNEL_{1}$ property if it has at least one $kernel_{1}$.

Hence $KERNEL_{1}$ is expressible by the following monadic $\Sigma _{1}^{1}$(FO$^{2}$) sentence:

$$
\begin{aligned}
\exists U((\forall x\forall y(x &\neq y\wedge U(x)\wedge U(y))\rightarrow
\lnot (\bigvee_{i=1}^{16}R_{i}(x,y))) \\
\wedge (\bigwedge_{j=1}^{2^{15}}\forall x\exists y(\lnot U(x) &\rightarrow (U(y)\wedge \bigvee_{i=1}^{16}S_{i}^{j}(x,y)))))
\end{aligned}
$$

Here is an outline of the proof that the $KERNEL_{1}$ property has no asymptotic probability: Le Bars defines a sequence of positive integers $d(n)$, similar to Fernandez de la Vega, with the property that the existence of a $kernel_{1}$ of size different from $d(n)$ is almost surely false. Now he constructs two sets of positive integers $A$ and $B$ with the properties: for all $n\in A$ the existence of a $kernel_{1}$ of size $d(n)$ is almost surely true and for all $n\in B$ the existence of a $kernel_{1}$ of size $d(n)$ is almost surely false. The former is an application of the second moment method while the latter is an application of the first moment method.

### 3.3 Modal logics

#### 3.3.1 Introduction

Here we turn our attention to propositional modal logic. Modal logics come in a variety of flavors, many of which find great acceptance in fields like computer science and linguistics. Industry standard software tools for verifying the correctness of procedures involving concurrent processes are often based on temporal logics. Additionally the fairly straightforward syntax and semantics of propositional modal logic is a reason for its on-going popularity. Halpern and Kapron (1994) established two $0$-$1$ laws for modal logic, the first one is called the $0$-$1$ *law for structure validity* which readily follows from the $0$-$1$ law for first order logic by a standard translation from a modal formula to a first-order formula. The second one is called the $0$-$1$ *law for frame validity* and is essentially a $0$-$1$ law for a fragment of second-order logic by a similar translation; and contains some highly non-trivial combinatorial calculations. It should be pointed out that recently some doubts about the correctness of the latter result have been raised. In fact Le Bars submitted a counter-example very similar to the one described in Section 3.2.4.. Recently, Halpern conceded that it helped him find a gap in their proof. Nevertheless, no results appearing in the remainder of this text depend on the truth or not truth of the $0$-$1$ law for frame validity.

#### 3.3.2 Syntax and semantics

The syntax of propositional modal logic is a simple extension of classical propositional logic.

**Definition 3.15.** **(Modal formula)** Let $\Phi =\{p_{1},...,.p_{n}\}$ be some finite set of propositional variables and $PROP_{\Phi }$ the set of all propositional formulae over $\Phi$. Then the set $MODAL_{\Phi }$ is the smallest set with the properties:

(i) $PROP_{\Phi }\subseteq MODAL_{\Phi }$

(ii) If $\alpha ,\beta \in MODAL_{\Phi }$, then $(\lnot \alpha )$, $(\alpha \rightarrow \beta )$ and $(\square \alpha )$ belong to $MODAL_{\Phi }$.

The members of $MODAL_{\Phi }$ are called *modal formulae*.

The modal operator $\square$ is read as "box" unless it has as specific interpretation intended for the logic in question; e.g. in temporal logic $\square \alpha$ is read as "always in the future $\alpha$". We abbreviate the remaining boolean connectives appropriately and in addition write $\diamond \alpha$ ("diamond alpha") for $\lnot \square \lnot \alpha$.

**Definition 3.16.** **(Frame)** An ordered pair $\mathcal{F}=\left\langle S,R\subseteq S\times S\right\rangle$ where $S$ is a set of possible worlds and $R$ is a binary relation on $S$ is called a *frame*.

The relation $R$ is also called the accessibility relation and if $\left\langle s,t\right\rangle \in R$, then $t$ is sometimes called a conceivable alternative to $s$. Alternatively, a frame can be seen as a directed graph with loops.

**Definition 3.17.** **(Kripke Structure)** An ordered triple $\mathcal{M}=\left\langle S,R,V\right\rangle$ where $S$ is a set of possible worlds, $R$ is a binary relation on $S$ and $V:\Phi \rightarrow 2^{S}$ is map that assigns a truth value to every primitive proposition $p\in \Phi$ for every world $s\in S$ is called a *Kripke structure*. We say that the Kripke structure $\left\langle S,R,V\right\rangle$ is *based* on the frame $\left\langle S,R\right\rangle$.

**Definition 3.18.** Let $\mathcal{M}=\left\langle S,R,V\right\rangle$ be a Kripke structure, $s\in S$ and $\alpha \in MODAL_{\Phi }$. Then $\alpha$ is said to be true in the world $s$ of $\mathcal{M}$, denoted by $\mathcal{M}\models _{s}\alpha$, if it can be inductively shown to be so by the following four conditions:

(i) $\mathcal{M}\models _{s}p$ iff $s\in V(p)$

(ii) $\mathcal{M}\models _{s}\lnot \alpha$ iff $\mathcal{M}\nvDash _{s}\alpha$

(iii) $\mathcal{M}\models _{s}\alpha \rightarrow \beta$ iff $\mathcal{M}\models _{s}\alpha$ implies $\mathcal{M}\models _{s}\beta$

(iv) $\mathcal{M}\models _{s}\square \alpha$ iff $\mathcal{M}\models _{t}\alpha$ for all $t$ such that $\left\langle s,t\right\rangle \in R$

Additionally, we say a formula $\alpha$ is *valid in the structure* $\mathcal{M}=\left\langle S,R,V\right\rangle$ if $\mathcal{M}\models _{s}\alpha$ for all $s\in S$ and write $\mathcal{M}\models \alpha$. Finally, a formula $\alpha$ is *valid in the frame* $\mathcal{F}=\left\langle S,R\right\rangle$, written $\mathcal{F}\models \alpha$, if it is valid in all structures based on $\mathcal{F}$.

#### 3.3.3 0-1 Law for structure validity

We commence by defining the concept of labeled asymptotic probability for the case of Kripke structures. Let $\Phi =\{p_{1},...,p_{m}\}$ be some finite set of propositional variables, $\mathcal{A}_{n}(\Phi )$ the set of all Kripke structures with universe $\left\{ 1,...,n\right\}$ over the primitive propositions $\Phi$ and $\mu _{n}^{\Phi }$ the probability measure which weights each Kripke structure equally.

For any modal formula $\alpha$ we abbreviate $\mu _{n}^{\Phi }(\left\{ \mathcal{M}\in \mathcal{A}_{n}(\Phi ):\mathcal{M}\models \alpha \right\} )$, the fraction of Kripke structures which are models of $\alpha$, by $\mu _{n}^{\Phi }(\alpha )$.

**Definition 3.19.** **(Labeled Asymptotic Probability)** Let $\mu _{n}^{\Phi }(\alpha )$ be defined as above. Then the limit as $n$ tends to infinity of $\mu _{n}^{\Phi }(\alpha )$, if it exists, is called the *labeled asymptotic probability* of the modal formula $\alpha$ with respect to the class of all finite Kripke structures, and is denoted by $\mu ^{\Phi }(\alpha )$.

As noted in the introduction, the $0$-$1$ law for structure validity is a direct consequence of the $0$-$1$ law for first-order logic by a standard translation, from a modal formula to a first-order formula, due to van Benthem (1985): Let $\mathcal{M}=\left\langle S,R,V\right\rangle$ be a Kripke structure over the primitive propositions $\Phi =\left\{ p_{1},p_{2},...\right\}$ and $\alpha$ a modal formula. Consider the similarity type $\sigma =\left\{ R^{*},P_{1},P_{2},...\right\}$ where $R^{*}$ is a binary predicate symbol and all $P_{1},P_{2},...$ are unary predicate symbols. Now let $\mathcal{M}^{fo}$ be the $\sigma$-structure with universe $S,$ where the interpretation of $P_{i}$ is $V(p_{i})$ for all values of $i$ and the accessibility relation $R$ interprets $R^{*}$. Observe that this mapping establishes a one-to-one correspondence between the set of all Kripke structures $\mathcal{A}_{n}(\Phi )$ and the set of all $\sigma$-structures $\mathcal{A}_{n}(\sigma )$. We translate the modal formula $\alpha$ to a first-order $\sigma$-formula $\alpha ^{fo}$ with one free variable $x$ by induction on the structure of $\alpha$:

(i) $(p_{i})^{fo}=$ $P_{i}(x)$ for all primitive propositions $p_{i}$

(ii)$(\alpha \rightarrow \beta )^{fo}=\alpha ^{fo}\rightarrow \beta ^{fo}$

(iii)$(\lnot \alpha )^{fo}=\lnot \alpha ^{fo}$

(iv)$(\square \alpha )^{fo}=(\forall y)(R^{*}(x,y)\rightarrow \alpha ^{fo}(y))$

Denote by $MDL$ the set of all first-order formula that are of the form $\alpha ^{fo}$ for some modal formula $\alpha$. It is easy to see that the class $MDL$ is syntactically distinct from both the Ackermann class and the Bernays-Schoenfinkel class. Moreover, van Benthem showed that $MDL$ is in fact inequivalent in expressive power to either these classes. The following theorem all but proves the $0$-$1$ law for structure validity:

**Theorem 3.20.** If $\mathcal{M}=\left\langle S,R,V\right\rangle$ is a Kripke structure and $\alpha$ is a modal formula, then $\alpha$ is valid in $\mathcal{M}$ iff $(\forall x)\alpha ^{fo}$ is true in $\mathcal{M}^{fo}$.

Given a frame $\mathcal{F}=\left\langle S,R\right\rangle$, consider the similarity type $\sigma =\left\{ R^{*}\right\}$ and let $\mathcal{F}^{fo}$ be the $\sigma$-structure with universe $S$, where the interpretation of $R^{*}$ is $R$. The existence of the $0$-$1$ law for frame validity as noted in the introduction is currently under debate, but the following theorem shows that if it holds, then it corresponds to a $0$-$1$ law of a fragment of second-order logic:

**Theorem 3.21.** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a frame and $\alpha$ is a modal formula, then $\alpha$ is valid in $\mathcal{F}$ iff $\forall \mathbf{P}(\forall x)\alpha ^{fo}$ is true in $\mathcal{F}^{fo}$, where $\mathbf{P}$ includes the unary predicates appearing in $\alpha ^{fo}$.

#### 3.3.4 The modal logic of the countable random frame

Let $\mathcal{F}^{r}$ be the unique countable random frame (up to isomorphism) and $\alpha$ a modal formula, then $\mathcal{F}^{r}\models \alpha$ implies $(\mathcal{F}^{r})^{fo}\models \forall \mathbf{P}(\forall x)\alpha ^{fo}$ by the theorem 3.21 and thus $\mu ^{\sigma }(\alpha )=1$ by theorem 3.5. This observation suggests that we could prove the $0$-$1$ law for frame validity via a transfer theorem in a similar way Kolaitis and Vardi have demonstrated it for both $\Sigma _{1}^{1}$(Ackermann) and $\Sigma _{1}^{1}$(Bernays-Schoenfinkel). But Goranko and Kapron (2001) showed that there is no transfer theorem with respect to the countable random frame by exhibiting a modal formula which is almost surely valid in the finite but not true in the countable random frame. If we denote by $ML^{r}$ the modal logic of all formulae valid in $\mathcal{F}^{r}$ and by $ML^{as}$ the modal logic of all formulae which are almost surely valid in the finite, then this amounts to showing $ML^{r}\subset ML^{as}$. In order to prove this proper inclusion some lemmas and definitions are needed. We denote by $\mathbf{A}$ the *universal modality*, interpreted by the Cartesian square of the domain of the frame; and by $\mathbf{E}$ its dual the existential modality.

**Definition 3.22.** If every point in a frame $\mathcal{F}=\left\langle S,R\right\rangle$ can be reached from any other point in at most $2$ $R$-steps, then $\mathcal{F}$ is said to have diameter $2$.

**Lemma 3.23.** Let $\mathcal{F}$ be a frame with diameter $2$, then $\mathcal{F}\models \mathbf{A}p\longleftrightarrow \square \square p$ and $\mathcal{F}\models \mathbf{E}p\longleftrightarrow \diamond \diamond p$.

Observe that the property of a frame having diameter $2$ follows from the extension axioms and therefore the above equivalence holds in $\mathcal{F}^{r}$ and in almost every finite frame.

**Definition 3.24.** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a frame and $S=\left\{ s_{1},...,s_{n}\right\}$, then let $\chi _{\mathcal{F}}$ be the modal formula

$$
\lnot \mathbf{A}(\bigwedge_{i=1}^{n}Ep_{i}\wedge \bigvee_{i=1}^{n}p_{i}\wedge \bigwedge_{i\neq j}(p_{i}\rightarrow \lnot p_{j})\wedge \bigwedge_{1\leq i,j\leq n}\{p_{i}\rightarrow \diamond p_{j}:s_{i}Rs_{j}\}\wedge \bigwedge_{1\leq i,j\leq n}\{p_{i}\rightarrow \lnot \diamond p_{j}:\lnot s_{i}Rs_{j}\})
$$

for distinct primitive propositions $\left\{ p_{1},...,p_{n}\right\}$.

**Definition 3.25.** **(p-morphism)** Let $\mathcal{F}_{1}=\left\langle R_{1},S_{1}\right\rangle$ and $\mathcal{F}_{2}=\left\langle R_{2},S_{2}\right\rangle$ be two frames. Then a mapping $f:\mathcal{F}_{1}\rightarrow \mathcal{F}_{2}$ is called a *p-morphism* if the following two conditions hold:

(forth) for all $s,t\in S_{1}$: if $sR_{1}t$, then $f(s)R_{2}f(t)$

(back) for all $s\in S_{1}$ and $u\in S_{2}$: if $f(s)R_{2}u$, then there exists $t\in S_{1}$ such that $sR_{1}t$ and $f(t)=u$

The following lemma allows us to argue in terms of frames and p-morphic images rather than frame (non) validity:

**Lemma 3.26.** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a finite frame and $\mathcal{G}$ is a frame with diameter $2$, then $\mathcal{F}$ is a p-morphic image of $\mathcal{G}$ iff $\mathcal{G}\nvDash \chi _{\mathcal{F}}$.

*Proof.* Suppose $\mathcal{G}\nvDash \chi _{\mathcal{F}}$. Hence there is a Kripke structure $\left\langle \mathcal{G},V\right\rangle$ based on $\mathcal{G}$, for some valuation $V$, such that $\mathcal{G},V\nvDash \chi _{\mathcal{F}}$. Thus $\mathcal{G},V\models _{z}\lnot \chi _{\mathcal{F}}$ holds for some $z\in \mathcal{G}$. Therefore every world $y\in \mathcal{G}$ satisfies exactly one propositional variable $p_{i(y)}$. Moreover the mapping $f:\mathcal{G}\rightarrow \mathcal{F}$ defined by $f(y)=s_{i(y)}$ is a surjective p-morphism. In order to prove the forth direction let $x,y\in \mathcal{G}$ and $y$ be an alternative to $x$ in $\mathcal{G}$. Assume to the contrary that $\lnot s_{i(x)}Rs_{i(y)}$. Then $\mathcal{G},V\models _{x}p_{i(x)}\rightarrow \lnot \diamond p_{i(y)}$ which implies $\mathcal{G},V\models _{x}\square \lnot p_{i(y)}$ contradicting the fact that $\mathcal{G},V\models _{y}p_{i(y)}$. Similarly for the back direction. Conversely suppose $f:\mathcal{G}\rightarrow \mathcal{F}$ is a surjective p-morphism. Define a valuation $V$ for $\mathcal{G}$ by $V(p_{i})=f^{-1}(s_{i})$. It follows easily that $\mathcal{G},V\nvDash \chi _{\mathcal{F}}$.**Q.E.D.**

#### 3.3.5 Kernel partitions

Goranko and Kapron realized that every p-morphic image $\mathcal{F}$ of a frame $\mathcal{G}$ determines a natural (kernel) partition in $\mathcal{G}$, and vice versa. Therefore they turned their attention to calculating the asymptotic probabilities of the existence of such partitions in random finite frames. Consider the frame:

$$
K_{3}=\left\langle \left\{ x,y_{1},y_{2}\right\} ,\left\{ \left\langle x,x\right\rangle ,\left\langle x,y_{1}\right\rangle ,\left\langle x,y_{2}\right\rangle ,\left\langle y_{1},x\right\rangle ,\left\langle y_{2},x\right\rangle \right\} \right\rangle
$$

On all frames that satisfy $\epsilon _{3}$, hence on all almost all finite frames, we can describe the property that $K_{3}$ is a p-morphic image of $\mathcal{G}$ in graph theoretic terms:

**Definition 3.27.** **(Double kernel)** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a frame and $A$ is a non-empty subset of $S$, then $A$ is called: (i) Independent if $\left\langle x,y\right\rangle \notin R$ for all $x,y\in A$. (ii) Dominating if for every $x\notin A$ there exists $y\in A$ such that $\left\langle x,y\right\rangle \in R$. (iii) Kernel if $A$ is both independent and dominating. (iv) *Double kernel* if $A$ is a kernel and can be split into two non-empty 'sub-kernels' $A_{1}$ and $A_{2}$ such that for every $x\notin A$ there exist both: $y_{1}\in A_{1}$ such that $\left\langle x,y_{1}\right\rangle \in R$ and $y_{2}\in A_{2}$ such that $\left\langle x,y_{2}\right\rangle \in R$.

**Theorem 3.28.** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a frame and $\mathcal{F}\models \epsilon _{3}$, then $\mathcal{F}$ has a double kernel iff $K_{3}$ is a p-morphic image of $\mathcal{F}$.

*Proof.* Suppose $\mathcal{F}$ has a double kernel. Then the map $f:\mathcal{F}\rightarrow K_{3}$ that sends all points in $\overline{A}$ to $x$ and all points in the sub-kernels $A_{1}$ and $A_{2}$ to $y_{1}$ and $y_{2}$ respectively is a p-morphism. The forth direction follows easily by inspection. The back direction requires more attention; consider for example $f(s)=y_{1}$ for some $s\in A_{1}$. Since $f(s)$ sends an arrow to $x$ in $K_{3}$, we need a point $t\in \overline{A}$ such that $\left\langle s,t\right\rangle \in R$. This however follows from the extension axioms in $\epsilon _{3}$ and the fact that every point $t$ satisfying $\left\langle s,t\right\rangle \in R$ has to belong to the complement by the independency of $A$. Conversely, assume $f$ is a p-morphism from $\mathcal{F}$ onto $K_{3}$, then it can easily be checked that $f^{-1}(y_{1})$ and $f^{-1}(y_{2})$ serve as sub-kernels of a double kernel in $\mathcal{F}$.**Q.E.D.**

Our aim is to show that $\chi _{K_{3}}\in$ $ML^{as}$ but that $\chi _{K_{3}}\notin ML^{r}$. It can be shown that $K_{3}$ is a p-morphic image of $\mathcal{F}^{r}$ and thus $\mathcal{F}^{r}\nvDash$ $\chi _{K_{3}}$. Which leaves to show $\chi _{K_{3}}$ is almost surely valid in the finite, or equivalently that the existence of a double kernel is almost surely false in the finite. The proof due to Goranko and Kapron shows that the expected number of double kernels in a random frame of size $n$ tends to $0$ as $n$ tends to infinity. Therefore, by the first-moment method, $P(X\geq 1)\leq E[\left| X\right| ]$ where $X$ is any random variable, the probability that a given frame has a positive number of double kernels tends to $0$ as the frame size grows.

#### 3.3.6 Investigations into an axiomatization of $ML^{as}$

Independently of whether the $0$-$1$ law holds for a given logic or not, it is an interesting problem to find a purely logical characterization of the almost surely frame valid principles. Fagin's results show that the theory $\mathcal{T}$ is the solution to the above problem for first-order logic since the almost surely valid formulae are precisely those that follow logically from $\mathcal{T}$. Moreover, as previously shown the same result holds for the infinitary logic $L_{\infty \omega }^{\omega }$ and for both fragments of prefix defined second-order logics mentioned earlier in this text.

Goranko and Kapron studied the modal logic $ML^{r}$ in some detail and provided a complete axiomatization $AXIOM_{r}$ of this logic. Thus to achieve our goal we need to extend the system $AXIOM_{r}$ with sufficiently many almost surely valid modal formulae $\alpha \notin ML^{r}$. A new definition is in order:

**Definition 3.29.** **(Central Point)** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a frame and $x\in S$, then $x$ is called a *central point* if $\left\langle x,y\right\rangle \in R$ and $\left\langle y,x\right\rangle \in R$ for every $y\in S$.

**Theorem 3.30.** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a finite frame, then $\mathcal{F}$ has central point iff $\mathcal{F}$ is a p-morphic image of $\mathcal{F}^{r}$.

In the light of this result we are led to investigate all finite frames $\mathcal{F}$ with a central point, since for every such frame, by lemma 3.24, $\chi _{\mathcal{F}}\notin ML^{r}$. Among all such frames we need to isolate all those that give rise to modal formula $\chi _{\mathcal{F}}$ which are almost surely valid in the finite (recall that $\chi _{K_{3}}$ meets both these requirements). Again we apply lemma 3.24 and show that $\chi _{\mathcal{F}}$ is almost surely valid in a random finite frame $\mathcal{G}$, by arguing that $\mathcal{F}$ is almost surely *not* a p-morphic image of $\mathcal{G}$ or, equivalently, that the existence of the corresponding kernel-partition in $\mathcal{G}$ is almost surely false. Our strategy will be to evaluate the asymptotic tendency of the expected number of kernel-partitions of type $\mathcal{F}$ in a frame $\mathcal{G}$ of size $n$. Let's make this more precise.

**Definition 3.31.** **(**$\mathcal{F}$**-partition)** If $\mathcal{F}=\left\langle \left\{ s_{1},...,s_{m}\right\} ,R\right\rangle$ is a finite frame, $\mathcal{G}$ is any finite frame and $f:\mathcal{G\rightarrow F}$ is a p-morphism, then $\left\langle f^{-}(s_{1}),...,f^{-}(s_{m})\right\rangle$ is called an $\mathcal{F}$-partition in $\mathcal{G}$.

Now we can re-phrase theorem 3.26 in a more general form.

**Theorem 3.32.** If $\mathcal{F}=\left\langle \left\{ s_{1},...,s_{m}\right\} ,R\right\rangle$ is a finite frame, $\mathcal{G}$ is any finite frame and $\mathcal{G}\models \epsilon _{m}$, then $\mathcal{G}$ has an $\mathcal{F}$-partition iff $\mathcal{F}$ is a p-morphic image of $\mathcal{G}$.

For every such frame $\mathcal{F}$ we define the random variable $X_{\mathcal{F}}^{n}$ to equal the total number of $\mathcal{F}$-partitions in a randomly picked frame of size $n$. The following result is a straightforward consequence of the first moment method: $P(X_{\mathcal{F}}^{n}\geq 1)\leq E[\left| X_{\mathcal{F}}^{n}\right| ]$.

**Theorem 3.33.** If $lim_{n\rightarrow \infty }E[X_{\mathcal{F}}^{n}]=0$, then the existence of an $\mathcal{F}$-partition is almost surely false in the finite.

Consider for example an arbitrary frame $\mathcal{F}=\left\langle \left\{ s_{1},...,s_{m}\right\} ,R\right\rangle$. The following calculations show how we can find an upper bound for $E[X_{\mathcal{F}}^{n}]$. Let $f$ be the characteristic function of the relation $R$, i.e. defined by $f(x,y)=0$ if $\left\langle x,y\right\rangle \notin R$ and $f(x,y)=1$ otherwise. If $\mathcal{G}$ is a frame of size $n$ and $K_{1},...,K_{m}$ are $m$ fixed non-empty disjoint clusters covering $\mathcal{G}$ of sizes $k_{1},...,k_{m}$ respectively, then the probability that $\left\{ K_{1},...,K_{m}\right\}$ constitutes an $\mathcal{F}$-partition is:

$$
\Phi _{\mathcal{F}}=\prod_{i,j=1}^{m}(f(s_{i},s_{j})(1-(1-p)^{k_{j}})^{k_{i}}+(1-f(s_{i},s_{j}))(1-p)^{k_{j}k_{i}})
$$

Hence $\Psi _{\mathcal{F}}=\binom{n}{k_{1}}\binom{n-k_{1}}{k_{2}}\cdots \binom{n-k_{1}-...-k_{m-1}}{k_{m}}\Phi _{\mathcal{F}}$ yields the expected number of $\mathcal{F}$-partition for these fixed cluster sizes and therefore $E[X_{\mathcal{F}}^{n}]\leq \sum_{k_{1}+\cdots +k_{m}=n}\Psi _{\mathcal{F}}$.

I investigated, as a proof of concept, all $3$-vertex frames with a fixed point and determined experimentally all those for which the expression $\sum_{k_{1}+\cdots +k_{m}=n}\Psi _{\mathcal{F}}$ tends to $0$ as $n$ tends to infinity. In addition it turned out be an interesting problem to determine via genetic algorithms the optimum cluster sizes maximizing $\Psi _{\mathcal{F}}$. The reason for this is that the above sum over all integer partitions of the number $n$ explodes rapidly as $n$ grows and it becomes unfeasible to evaluate $\Psi _{\mathcal{F}}$ for every such partition. Interestingly, there are some very sharp results for the ideal kernel size in random directed graphs; used effectively by W. Fernandez de la Vega (1990) to prove that the existence of a kernel in a random directed graph is almost surely true.

In our quest to find all potential axioms for $ML^{as}$, by considering all finite frames $\mathcal{F}$ with a central point for which the existence of an $\mathcal{F}$-partition in a finite frame is almost surely false, we can use the following theorem to determine whether a candidate $\chi _{\mathcal{F}}$ follows logically from some previously determined potential axiom and is therefore redundant.

**Theorem 3.34.** If $\mathcal{F}_{1}$ and $\mathcal{F}_{2}$ are finite frames and $f:\mathcal{F}_{2}\rightarrow \mathcal{F}_{1}$ is a p-morphism, then $\chi _{\mathcal{F}_{1}}\models \chi _{\mathcal{F}_{2}}$.

*Proof.* Let $\mathcal{G}$ be any frame, then we need to show that $\mathcal{G}\models \chi _{\mathcal{F}_{1}}$ implies $\mathcal{G}\models \chi _{\mathcal{F}_{2}}$. Assume to the contrary that $\mathcal{G}\nvDash \chi _{\mathcal{F}_{2}}$, then by lemma 3.24 there exists a p-morphism $g:\mathcal{G\rightarrow F}_{2}$. Hence $f\circ g$ is a p-morphism from $\mathcal{G}$ onto $\mathcal{F}_{1}$; which contradicts $\mathcal{G}\models \chi _{\mathcal{F}_{1}}$.**Q.E.D.**

Finally, here is a result which allows us to find more of those frames $\mathcal{G}$ where the existence of an $\mathcal{G}$-partition is almost surely false in the finite, by examining the arrow configurations in $\mathcal{G}$ relative to a frame $\mathcal{F}$ of which we know that the expression $\sum_{k_{1}+\cdots +k_{m}=n}\Psi _{\mathcal{F}}$ tends to $0$ as $n$ tends to infinity. Here we assume for convenience that all frames are uniformly distributed.

**Theorem 3.35.** If $\mathcal{F}=\left\langle S,R\right\rangle$ is a finite frame and $\mathcal{G}$ is a frame obtained from $\mathcal{F}$ by removing a single arrow, then $\sum_{k_{1}+\cdots +k_{m}=n}\Psi _{\mathcal{G}}\leq \sum_{k_{1}+\cdots +k_{m}=n}\Psi _{\mathcal{F}}$.

*Proof.* Assume that the arrow in question is $\left\langle s_{i},s_{j}\right\rangle \in R$. Note that $\Phi _{\mathcal{F}}$ differs from $\Phi _{\mathcal{G}}$ by only one factor. Indeed the term $(1-(1-p)^{k_{j}})^{k_{i}}$ gets replaced by $(1-p)^{k_{j}k_{i}}$ if we remove the single arrow $\left\langle s_{i},s_{j}\right\rangle$. Now $(1-p)^{k_{j}k_{i}}\leq (1-(1-p)^{k_{j}})^{k_{i}}$

$$
\begin{aligned}
&\Leftrightarrow (1-p)^{k_{j}}\leq 1-(1-p)^{k_{j}} \\
&\Leftrightarrow (1-p)^{k_{j}}\leq \frac{1}{2} \\
&\Leftrightarrow k_{j}\geq \log _{1-p}\frac{1}{2}=1
\end{aligned}
$$

since $1-p=\frac{1}{2}$ if we assume uniform distribution. Thus the inequality holds for all terms in the sum since all $m$ partitions are required to be non-empty in any fixed partition $k_{1}+\cdots +k_{m}=n$ of the positive integer $n$. **Q.E.D.**

## 4 Conclusion

> *[Figure: `brandnewframes.ps` (in this directory) is not reproduced here, because Markdown viewers cannot display PostScript.]*

$0$-$1$ laws are a fascinating area of research since they unveil a surprising relationship between logical definability of properties and their asymptotic tendency in finite relational structures. Indeed we have seen that for several logics, every property expressible in them is either true in almost all finite structures or false in almost all finite structures. Moreover, there is a purely logical description of all those formulae that are almost surely true; vis. those that are a logical consequence of the extension axioms. Further, Grandjean developed a fairly straight forward algorithm which can decide whether or not a given first-order formula holds in almost all finite structures.

For the case of modal logic we have seen that the $0$-$1$ law for structure validity is elementary; while the $0$-$1$ law for frame validity corresponds to a $0$-$1$ law of a fragment of second-order logic but apparently Halpern discovered a gap in their original proof and Le Bars has submitted a counter-example. Independent of the correctness of the $0$-$1$ law for frame validity, it is an open problem whether one can axiomatize the almost surely frame valid modal formulae. In other words, is it possible to find a set of axioms $\Gamma$ with the property: $\Gamma \models \alpha$ iff $\alpha$ is valid in almost all finite frames? In the previously discussed logics the countable random frame characterized the almost surely true formulae completely. For modal logic on the other hand it turns out that $ML^{r}\subset ML^{as}$, i.e. the set of modal formulae which are valid in the countable random frame is properly included in the set of all modal formulae which are valid in almost all finite frames. Hence, more work has to be done.

Goranko and Kapron provided a complete axiomatization $AXIOM_{r}$ of $ML^{r}$. We propose to extend this set by sufficiently many elements from $ML^{as}$, in the following manner: As outlined in the previous chapter we need to generate all finite frames with a central point, determine whether they give rise to almost surely valid formulae $\chi _{\mathcal{F}}$ and add them to our axioms if they do not follow from the previously discovered ones.

As a proof of concept I have done this for all $3$-vertex frames. See figure 4.1 for a graphical visualization of the results. The frame in the top left hand corner is the frame $K_{3}$ introduced by Goranko and Kapron and serves as a good example for the frames $\mathcal{F}$ that should lead to new axioms. The labels refer to the growth-rate of the expected number of partitions of this type in a finite frame as the size of the frame grows. Our strategy is to find those for which the expected number tends to zero (indicated by No-Growth), since then there is good reason to believe that an analytical proof centered around the first-moment method can be achieved (see the Appendix for an example of such a proof for one of the above frames). Ideally a pattern will emerge; but some remarks are in order.

The inherent problem of this strategy is that the effective run-time of the program explodes, firstly as the size $m$ of the frames $\mathcal{F}$ increase and secondly as $n$ grows in the expression $E[X_{\mathcal{F}}^{n}]\leq \sum_{k_{1}+\cdots +k_{m}=n}\Psi$. For a given frame $\mathcal{F}$ only very few partition sizes $k_{1}+\cdots +k_{m}=n$ contribute effectively to the sum over $\Psi$. Thus, I wrote some further programs, based on genetic algorithms, to predict the optimum sizes of the $m$ clusters. These are not included in this text, but the interested reader can contact me via e-mail at: rschamm@yahoo.com for more information. The gist of the idea is to randomly explore the solution space in fashion which reveals a good solution (possibly not the best) in an exceptionally good run-time. Usually, one starts by randomizing a 'farm of animals' each representing a particular solution to the problem, i.e. in our case a fixed partition $k_{1}+\cdots +k_{m}=n$ of the positive integer $n$. In each execution cycle the 'fitness' of each animal in the farm is evaluated; I simply compute $\Psi$ for the given partition of $n$. Now the crux of the idea becomes apparent. Using the fitness information from the previous step we allow any number of animals to 'mate' by selecting two parent animals at a time in such a way that those population members that are most fit are given a higher chance to reproduce. Reproduction or mating can be broken down into two steps: crossover and mutation. Both processes require some kind of ingenuity since they have to be adapted to the problem at hand. Essentially the crossover step should ensure that the offspring inherits the 'genetic material' from both parents, the practical up-shot is that large sections of the population converge to the same hopefully optimal animal. Mutation is necessary to avoid the undesirable effect of 'inbreeding', where the whole population gets 'stuck' around a local maximum.

## 5 Appendix

### 5.1 Example of analytic proof

We demonstrate how an analytic proof around these ideas may look like via the frame

$$
K_{4}=\left\langle \left\{ x,y_{1},y_{2}\right\} ,\left\{ \left\langle x,x\right\rangle ,\left\langle x,y_{1}\right\rangle ,\left\langle x,y_{2}\right\rangle ,\left\langle y_{1},x\right\rangle ,\left\langle y_{2},x\right\rangle ,\left\langle y_{1},y_{2}\right\rangle \right\} \right\rangle
$$

which differs from $K_{3}$ only by one arrow (from vertex $y_{1}$ to $y_{2}$). As above let the random variable $X_{K_{4}}^{n}$ equal the total number of $K_{4}$-partitions in a randomly picked frame of size $n$.

**Theorem 5.1.** The existence of a $K_{4}$-partition is almost surely false in the finite.

*Proof.* We will show that $lim_{n\rightarrow \infty }E[X_{K_{4}}^{n}]=0$. Let $\mathcal{G}=\left\langle S,R\right\rangle$ be a random frame of size $n$ with edge probability $p$ and set $q=1-p$. We proceed to develop a combinatorial estimate for the expected number of $K_{4}$-partitions in $\mathcal{G}$. Initially, we fix in $\mathcal{G}$ three partitions $P_{1},P_{2}$ and $P_{3}$ of sizes $n-m$, $k$ and $m-k$ respectively. Then the probability that a mapping which sends all points in $P_{1}$ to $x$, all points in $P_{2}$ to $y_{1}$ and finally all points in $P_{3}$ to $y_{2}$ is a p-morphism is given by:

$$
\begin{aligned}
\Psi &= (1-q^{n-m})^{n-m}(1-q^{k})^{n-m}(1-q^{m-k})^{n-m} \\
& (1-q^{n-m})^{k}(q^{k})^{k}(1-q^{m-k})^{k} \\
& (1-q^{n-m})^{m-k}(q^{k})^{m-k}(q^{m-k})^{m-k}
\end{aligned}
$$

which simplifies to

$$
(1-q^{n-m})^{n}q^{m^{2}-mk+k^{2}}[(1-q^{k})(1-q^{m-k})]^{n-m}(1-q^{m-k})^{k}\text{.}
$$

Hence we have the following upper bound for the expected number of $K_{4}$-partitions in $\mathcal{G}$:

$$
\begin{aligned}
E[X_{K_{4}}^{n}] &\leq \sum_{m=2}^{n}\binom{n}{m}\sum_{k=0}^{m}\binom{m}{k}\Psi \\
&\leq \sum_{m=2}^{n}\binom{n}{m}(1-q^{n-m})^{n}q^{\frac{3}{4}m^{2}}(1-q^{\frac{m}{2}})^{2(n-m)}\sum_{k=0}^{m}\binom{m}{k}(1-q^{m-k})^{k}
\end{aligned}
$$

Since both expressions $q^{m^{2}-mk+k^{2}}$and $[(1-q^{k})(1-q^{m-k})]^{n-m}$ reach a maximum for $k=\frac{m}{2}.$ Further since $(1-q^{n-m})^{n}\leq 1$ for all values of $m$ in the sum and similarly $(1-q^{m-k})^{k}\leq 1$ we deduce

$$
\begin{aligned}
E[X_{K_{4}}^{n}] &\leq \sum_{m=2}^{n}\binom{n}{m}q^{\frac{3}{4}m^{2}}(1-q^{\frac{m}{2}})^{2(n-m)}\sum_{k=0}^{m}\binom{m}{k} \\
&= \sum_{m=2}^{n}\binom{n}{m}q^{\frac{3}{4}m^{2}}(1-q^{\frac{m}{2}})^{2(n-m)}2^{m}\text{.}
\end{aligned}
$$

Now we firstly use the following asymptotic estimation of the binomial coefficients

$$
\binom{n}{m}=\frac{O(1)}{\sqrt{2\pi m}}\left( \frac{ne}{m}\right) ^{m}
$$

and secondly the fact:

$$
(1-q^{\frac{m}{2}})^{2(n-m)}\sim e^{-q^{\frac{m}{2}}2(n-m)}
$$

Which yields after setting $c=q^{\frac{1}{2}}$

$$
\begin{aligned}
E[X_{K_{4}}^{n}] &\leq \sum_{m=2}^{n}\frac{O(1)}{\sqrt{2\pi m}}\left( \frac{ne}{m}\right) ^{m}c^{\frac{3}{2}m^{2}}e^{-c^{m}2(n-m)}2^{m} \\
&\leq O(1)\sum_{m=2}^{n}(2c^{\frac{m}{4}})^{m}e^{2mc^{m}}(\alpha
e^{1-\alpha })^{m}c^{\frac{m^{2}}{4}}e^{-nc^{m}}
\end{aligned}
$$

where $\alpha =\frac{nc^{m}}{m}$. Now both $(2c^{\frac{m}{4}})^{m}$ and $e^{2mc^{m}}$ are bounded above and are therefore subsumed by $O(1)$, further it is easy to verify that $\alpha e^{1-\alpha }\leq 1$. Hence we find

$$
\begin{aligned}
E[X_{K_{4}}^{n}] &\leq O(1)\sum_{m=2}^{n}c^{\frac{m^{2}}{4}}e^{-nc^{m}} \\
&\leq O(1)\sum_{m=4}^{n}c^{m}e^{-nc^{m}}\text{.}
\end{aligned}
$$

Now the sum $\sum_{m=4}^{n}c^{m}e^{-nc^{m}}\leq \int_{1}^{n}c^{x}e^{-nc^{x}}dx=\left[ \frac{e^{-nc^{x}}}{-n\ln c}\right] _{1}^{n}=\frac{e^{-nc}-e^{-nc^{n}}}{n\ln c}$ which tends to $0$ as $n$ tends to infinity. **Q.E.D.**

### 5.2 Java Frame class

#### 5.2.1 Short description

This is a helper class that provides all basic operations that can be performed on a frame. We store the actual frame as its adjacency matrix in a two dimensional array of booleans. The number of vertices in the frame is passed to the only constructor, which allocates the memory for the array and initializes all members to false. Further, we provide methods to add, delete or check whether there is an edge between two vertices. For a simple example of how to use this class we refer to the *public static void main(String[] args)* function below.

#### 5.2.2 The code

```java
/**
 * Frame.java
 */
package com.corbalab.Thesis;

import java.util.*;

/**
 * Defines a di-graph with possible loops (Frame).
 */
class Frame
{
   private boolean[][] matrix;
   private final int SIZE;
   private Random r = new Random();

   /**
    * Constructor builds an empty frame.
    */
   public Frame(int n)
   {
      SIZE = n;
      matrix = new boolean[SIZE][SIZE];

      for (int i=0; i<SIZE; i++)
         for (int j=0; j<SIZE; j++)
            matrix[i][j] = false;
   } /* End of constructor */

   /**
    * Add an edge between vertex i and j.
    */
   public void
   addEdge(
         int i,
         int j)
   {
      matrix[i][j] = true;
   } /* End of addEdge */

   /**
    * Remove an edge between vertex i and j.
    */
   public void
   removeEdge(
         int i,
         int j)
   {
      matrix[i][j] = false;
   } /* End of removeEdge */

   /**
    * Returns true if there is an edge between vertex i and j.
    */
   public boolean
   isEdge(
         int i,
         int j)
   {
      return matrix[i][j];
   } /* End of isEdge */

   /**
    * Prints the frame in its matrix form.
    */
   public void
   show()
   {
      for (int i=0; i<SIZE; i++)
      {
         for (int j=0; j<SIZE; j++)
         {
            System.out.print((matrix[i][j]) ? " 1":" 0");
         }
         System.out.println("");
      }
   } /* End of show */

   /**
    * Create a random frame.
    */
   public void
   randomize(double p)
   {
      for (int i=0; i<SIZE; i++)
         for (int j=0; j<SIZE; j++)
            matrix[i][j] = (r.nextDouble() <= p) ? true:false;
   } /* End of randomize */

   /**
    * Main function. Execution commences here.
    */
   public static void
   main(
         String[] args)
   {
      // Parameters of random frame
      int n = 3;

      Frame f = new Frame(n);
      f.randomize(0.5);
      f.show();

   } /* End of main */

} /* End of Frame */
```

### 5.3 Java class for evaluating the expected number of f-partitions

#### 5.3.1 Short description

This is the Java class that enables me to compute the expression $\sum_{k_{1}+\cdots +k_{m}=n}\Psi$, i.e. an upper bound for the expected number of $\mathcal{F}$-partitions in a random frame of size $n$, where $\mathcal{F}$ is a fixed frame. As explained above we are only interested in those frames $\mathcal{F}$ with a central point and for the purpose of this text I only investigated those of size $3$; but the code below is written with the general problem in mind and can be used for frames $\mathcal{F}$ with more vertices. Because of this, the section of code that generates all partitions $k_{1}+\cdots +k_{m}=n$ of the positive integer $n$ is written via a recursive function which complicates the program flow slightly. Additionally, for the calculation $\binom{n}{k_{1}}\binom{n-k_{1}}{k_{2}}\cdots \binom{n-k_{1}-...-k_{m-1}}{k_{m}}$, I decided to use the standard Java class *java.math.BigInteger* to implement a function for the '$n$ choose $k$' operation that allows me to use arbitrary large integers. Execution commences in the method *public static void main(String[] args)*, where I generate all labeled $3$-vertex frames with a central point and evaluate the desired expression.

#### 5.3.2 The code

```java
/**
 * GeneralMorphismFrame.java
 */
package com.corbalab.Thesis;

import java.util.*;
import java.math.BigInteger;

/**
 * Experiments for an axiomatization of the almost surely valid
 * modal formulae.
 */
public class GeneralMorphismFrame
{
   /**
    * This is the number of partitions in the random frame.
    */
   final int SIZE = 3;

   /**
    * This is the size of the random frame.
    */
   int n;

   /**
    * These are the edge probabilities of the random frame.
    */
   final double p = 0.5;
   final double q = 1.0 - p;

   /**
    * Hold the values of the integer partitioning of n.
    */
   final double[] k = new double[SIZE];

   /**
    * This is the target frame of the intended p-morphism.
    */
   Frame f = new Frame(SIZE);

   /**
    * Accumulates the expectation ...
    */
   double sum;

   /**
    * Arbitrary large size integer version of the (n choose k) calculation.
    */
   public static BigInteger
   combination(BigInteger n, BigInteger k)
   {
      if (k.longValue() == 0 )
         return BigInteger.ONE;
      else
         return n.subtract(k)
                 .add(BigInteger.ONE)
                 .multiply(combination(n,k.subtract(BigInteger.ONE)))
                 .divide(k);
   } /* End of combination */

   /**
    * Long parameter and double valued wrapper for the above BigInteger
    * version.
    */
   public static double
   combination(long n, long k)
   {
      return combination(BigInteger.valueOf(n),
                         BigInteger.valueOf(k)).doubleValue();
   } /* End of combination */

   /**
    * Recursively partions an integer currentN into (last-first+1)
    * different doubles.
    */
   public void
   partions(int currentN, int first, int last)
   {
      if (first == last)
      {
         k[first] = currentN;
         sum += calculate();
      }
      else
      {
         int length = last - first + 1;
         for (int i=1; i<=currentN-length+1; i++)
         {
            k[first] = i;
            partions(currentN-i,first+1, last);
         }
      }
   } /* End of partions */

   /**
    * Calculates the expected value of the number of f-partitions in the
    * current state.
    */
   public double
   calculate()
   {
      double exp = 1.0;

      for (int i=0; i<SIZE; i++)
      {
         for (int j=0; j<SIZE; j++)
         {
            exp*=((f.isEdge(i,j)) ? Math.pow(1.0-Math.pow(q,k[j]),k[i])
                                  : Math.pow(q,k[i]*k[j]));
         }
      }

      int m = n;
      for (int i=0; i<SIZE-1; i++)
      {
         exp *= combination(m,(long)k[i]);
         m -= (long)k[i];
      }

      return exp;
   } /* End of calculate */

   /**
    * Main function. Execution commences here.
    */
   public static void
   main(String[] args)
   {
      GeneralMorphismFrame g = new GeneralMorphismFrame();

      // Here we insert a central point into the frame f.
      for (int k=0; k<g.SIZE; k++)
      {
         g.f.addEdge(0,k);
         g.f.addEdge(k,0);
      }

      // Here we loop over all 3-vertex frames with a central point.
      for (int k=0; k<16; k++)
      {
         int bit = 1;
         for (int i=1; i<g.SIZE; i++)
         {
            for (int j=1; j<g.SIZE; j++)
            {
               if ((k & bit) == 0)
               {
                  g.f.removeEdge(i,j);
               }
               else
               {
                  g.f.addEdge(i,j);
               }
               bit <<= 1;
            }
         }

         // Show each frame
         g.f.show();

         g.n = 50;
         g.sum = 0.0;
         g.partions(g.n, 0, g.k.length-1);

         System.out.println("(n = " + g.n + ") = " + Math.round(g.sum));
      }
   } /* End of main */

} /* End of GeneralMorphismFrame */
```

### 5.4 References

In alphabetic order:

**[1]** Le Bars, J.-M. (2000), Counterexamples of the 0-1 law for fragments of existential second-order logic: An overview, *The Bulletin of Symbolic Logic* **6**, 67-82.

**[2]** Blass, A. and Gurevich, Y. and Kozen, D. (1985), A zero-one law for logic with a fixed-point operator, *Information and Control* **67**, 70-90.

**[3]** Compton, K. J. (1989), 0-1 laws in logic and combinatorics, *I. Rival (ed.), Algorithms and Order*, 353-383.

**[4]** Fagin, R. (1976), Probabilities on finite models, *J. Symbolic Logic* **41**, 50-58.

**[5]** Fernandez de la Vega, W. (1990), Kernels in random graphs, *Discrete Mathematics* **82**, 213-217.

**[6]** Goranko, V. and Kapron, B. (2001), The Modal Logic of the countable random frame

**[7]** Grandjean, E. (1983), Complexity of the first-order theory of almost all finite structures, *Information and Control* **57**, 180-204.

**[8]** Gurevich, Y. (1992), Zero-One laws:The logic in computer science column, *Bulletin of the European Association for Theoretical Computer Science*, 90-106.

**[9]** Halpern, J. and Kapron, B. (1994), Zero-one laws for modal logic, *Annals of pure and applied logic* **69**, 157-193.

**[10]** Kolaitis, Ph. G., and Vardi, M. Y. (1990), 0-1 laws and decision problems for fragments of second-odrer logic, *Information and Computation* **87**, 302.

**[11]** Kolaitis, Ph. G., and Vardi, M. Y. (1992), Infinitary logics and 0-1 laws, *Information and Computation* **98**, 258.

**[12]** Lacoste, T. (1996), Finitistic proofs of 0-1 laws for fragments of second-order logic, *Information processing letters* **58**, 1-4.

**[13]** Lacoste, T. (1997), A simplified proof of the 0-1 law for existensial second-order Ackermann sentences, *Mathematical Logic Quarterly* **43.**

**[14]** Lynch, J. F. (1985), Probabilities of first-order sentences about unary functions, *Transactions of the American Mathematical Society* **287**, 543-568.

**[15]** Chang, C.C. and Keisler, H. J. (1977), Model Theory, North-Holland, Amsterdam
