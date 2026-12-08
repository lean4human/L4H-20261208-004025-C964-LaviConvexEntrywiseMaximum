# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Convex entrywise maxima of doubly stochastic matrices of bounded rank (Lavi, §6.4)

## Original statement

    Let \(n,r\) be integers with \(1\le r\le n\). Write \(\mathcal D_{n,r}\) for the real \(n\times n\) matrices \(A=(a_{ij})\) with nonnegative entries, every row and column summing to \(1\), and ordinary real rank at most \(r\). For a finite real-valued convex function \(f\) on \([0,1]\), put \(F_f(A)=\sum_{i,j=1}^{n}f(a_{ij})\).
    
    Prove the attained maximum formula
    \[
    \max_{A\in\mathcal D_{n,r}} F_f(A)
    = n^{2}f(0)+
    \max_{\substack{1\le k\le r,\; s_1,\ldots,s_k\in\mathbb Z_{>0}\\s_1+\cdots+s_k=n}}
    \sum_{\ell=1}^{k}s_\ell^{2}\bigl(f(1/s_\ell)-f(0)\bigr).
    \]
    In particular, bound every feasible matrix by the largest partition score. For each admissible tuple of block sizes, show that its score, including the baseline \(n^2 f(0)\), is realized by \(J_{s_1}\oplus\cdots\oplus J_{s_k}\), where every entry of \(J_s\) is \(1/s\). A maximizing tuple then gives a feasible matrix attaining the displayed maximum.
    
    In Lean, a size vector has \(r\) coordinates summing to \(n\), with zero sizes for unused labels. A labeling of the \(n\) indices realizes the prescribed sizes as fiber cardinalities and places a uniform block on each nonempty fiber.

## Source or original work

    Yair Lavi. Vector Packing and Sharp Bounds for Matrices of Bounded Rank. arXiv:2612.02539v1 (2026). §6.4, “Limits of balanced-block extremality,” closing paragraph, p. 23. DOI 10.48550/arXiv.2612.02539.
    
    > Optimizing general convex entrywise functions and treating all exponents above two calls for an additional reduction. Those questions, together with general divergences, are reserved for a separate treatment.

## Definitions and assumptions

    \(n,r\in\mathbb{N}\) with \(1\le r\le n\). Feasible matrices are real and doubly stochastic with ordinary real rank at most \(r\). Lean represents \(f\) as \(\mathbb{R}\to\mathbb{R}\) with convexity on \([0,1]\). The objective only uses \(f\) on this interval.
