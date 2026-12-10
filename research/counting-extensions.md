# Counting extensions

## Sources

- J. Spencer, *Counting extensions*, J. Combin. Theory Ser. A 55 (1990) 247–255. No free copy found. *Not read.*
- M. Šileikis, L. Warnke, *Counting extensions revisited*, 2019. Free: [arXiv 1911.03012](https://arxiv.org/pdf/1911.03012). *Not read*; from the abstract: Spencer gave sufficient conditions under which, with high probability, the number of extensions of every tuple of root vertices is asymptotically equal to its expectation. Šileikis and Warnke answer his question whether these conditions are necessary in the strictly balanced case, with a second-moment argument.
- Related: J. Spencer, *The Strange Logic of Random Graphs* (Springer 2001), no free copy; safe and rigid extensions in the zero-one laws for $G(n,n^{-\alpha})$ (Shelah–Spencer 1988). Spencer's [lecture slides](https://cs.nyu.edu/spencer/talks/brazil01slides05.pdf) discuss safe extensions at $p=\frac12$.

## Results

*Not read.* In the zero-one law literature an extension $(R,H)$ (roots $R$, extension graph $H$) is *safe* if every sub-extension has a positive exponent, that is, expected number of extensions tending to infinity. Spencer's theorem: for safe extensions, whp every root tuple has $(1+o(1))\mu$ extensions.

## What transfers (our reading)

The special points of our configurations (the point $r$ and the witnesses) are extensions over the base structure (an independent set, a set of colour 1, their pools), and each is tied to the base by cut-offs with polynomial costs. A realisation theorem needs the specials to exist for *some* base whp, and the frames need them for a base that also satisfies the partition conditions. If every sub-collection of specials has a growing expected number of extensions given the base ("safe"), Spencer's theorem would give this for all bases at once, and the second moment would then only be needed for the base. This would also be the natural way to handle several specials, where the second moment of [Theorem 222](../thesis/statements/222-the-smallest-open-type-is-realised.md) had to treat the coincidences of specials case by case. Whether the theorem applies with roots that are sets of about $\log n$ points, not bounded tuples, needs checking: the classical statements are for fixed rooted graphs.
