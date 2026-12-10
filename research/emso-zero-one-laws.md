# Zero-one laws for existential monadic second-order logic

A sentence $\exists X_1\dots X_m\,\varphi$ with unary predicate variables $X_i$ and first-order $\varphi$ is *existential monadic second-order* (EMSO). Validity of a modal formula $\psi$ on a frame is the universal monadic statement "for all valuations, $\psi$ holds everywhere". So refuting $\psi$ on a frame is an EMSO property, and a point of 3-type $\tau$ under some valuation is an EMSO property with one predicate. The almost sure frame validities are thus the EMSO properties of probability tending to 0, read in the language of one binary relation.

## Sources

- M. Kaufmann, S. Shelah, *On random models of finite power and monadic logic*, Discrete Math. 54 (1985). *Not read*: monadic second-order logic has no zero-one law on random graphs.
- J.-M. Le Bars, *The 0-1 law fails for monadic existential second-order logic on undirected graphs*, Information Processing Letters 77 (2001). *Not read.* EMSO has no zero-one law on $G(n,\frac12)$. Le Bars conjectured that EMSO sentences with two first-order variables do obey it. His *The 0-1 law fails for frame satisfiability of propositional modal logic* (LICS 2002) is cited in the [README](../README.md).
- S. N. Popova, M. E. Zhukovskii, *A disproof of the Le Bars conjecture about the zero-one law for existential monadic second-order sentences*, Doklady Math. (2018); [arXiv 1807.01794](https://ar5iv.labs.arxiv.org/html/1807.01794). *Not read.*
- M. Akhmejanova, M. Zhukovskii, *EMSO(FO²) 0-1 law fails for all dense random graphs*, [arXiv 2106.13968](https://arxiv.org/pdf/2106.13968). *Not read*: for every constant $p\in(0,1)$ an EMSO sentence with two first-order variables has no limiting probability.
- M. E. Zhukovskii, *Logical laws for short existential monadic second order sentences about graphs*, [arXiv 1712.06168](https://arxiv.org/pdf/1712.06168). *Not read*: for short sentences the zero-one law holds iff $p$ avoids $(3-\sqrt5)/2$ and $(\sqrt5-1)/2$.
- A. Egorova, M. Zhukovskii, EMSO convergence fails on sparse random graphs, [arXiv 1808.03970](https://arxiv.org/pdf/1808.03970). *Not read.*

## What transfers (our reading)

- The 3-types of depth 3 with one variable are EMSO sentences with one predicate and few first-order variables, in the language of a digraph. Non-convergence for them ([Theorem 213](../thesis/statements/213-the-critical-type-at-the-critical-sizes.md): "not $T_2$" has no limit) is an instance of the EMSO non-convergence phenomena above. The constructions of Le Bars and of Popova–Zhukovskii should be compared with ours: which configurations, and at which scale (presumably sets of about $\log n$ points, as here).
- Zhukovskii's result for short sentences, with its two special values of $p$, suggests that the "range of $p$" questions left open in our statements (for example "Other $p$: not worked out") may have similar answers for short types.
- To do: read Popova–Zhukovskii and Akhmejanova–Zhukovskii for their configurations and second moments.
