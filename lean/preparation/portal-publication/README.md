# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Norton’s fixed-bottom polynomial conjecture for 1324-avoiding permutations

## Original statement

    For each $m\ge 1$ and each $132$-avoiding permutation $b$ of $\{1,\ldots,m\}$, let $d(b,k)$ be the number of permutations of $\{1,\ldots,m+k\}$ that avoid $1324$, have lower-value subsequence exactly $b$, and have upper-value subsequence avoiding $213$. Prove that there exist $p_b,q_b\in\mathbb{Q}[X]$, depending only on $b$, such that for every integer $k\ge 0$,
    
    $$d(b,k)=p_b(k)\binom{2k}{k}+q_b(k)4^k.$$
    
    The polynomials must satisfy $\deg p_b\le m-1$ and, when $m\ge 2$, $\deg q_b\le m-2$. When $m=1$, require $q_b=0$.

## Source or original work

    Charles Cornell Norton, The On-Line Encyclopedia of Integer Sequences, A398542, “Number of 1324-avoiding L-griddings with n points” (2026). A398542, revision 18 (30 August 2026), FORMULA, third paragraph beginning “Conjecture: for every m >= 1”. The first FORMULA paragraph and COMMENTS define the count.

## Definitions and assumptions

    The value cut is fixed between $m$ and $m+1$. Read the values at most $m$ in their original position order to obtain the lower subsequence. Read the remaining values in position order and subtract $m$ from each to obtain a permutation of $\{1,\ldots,k\}$. A pattern is avoided if no subsequence in increasing position order has that pattern’s relative order of values. The upper subsequence may be empty, so $d(b,0)=1$. Zero polynomials are allowed in the degree bounds. The OEIS entry leaves the coefficient field unspecified. Rational witnesses suffice.
