# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Baxter–Shattuck Conjecture Twenty-Two, Part Two, on Wilf equivalence of vincular patterns

## Original statement

    Prove or disprove that the vincular patterns $14\text{-}2\text{-}3$ and $2\text{-}14\text{-}3$ are Wilf-equivalent. Equivalently, determine whether the following equality holds.
    
    $$A_n(14\text{-}2\text{-}3)=A_n(2\text{-}14\text{-}3)\qquad\text{for every integer }n\ge 0.$$
    
    Here $A_n(P)$ is the number of permutations of $\{1,\dots,n\}$ avoiding the single pattern $P$. For $n=0$, use the empty permutation.

## Source or original work

    Andrew M. Baxter and Mark Shattuck, Some Wilf-equivalences for vincular patterns, Journal of Combinatorics, 2015. Section Six, Future Work, printed page forty-three, Conjecture Twenty-Two, second item.

## Definitions and assumptions

    Let $\pi$ be a permutation of $\{1,\dots,n\}$. An occurrence of either pattern uses indices $1\le i<j<k<\ell\le n$. For $14\text{-}2\text{-}3$ it must satisfy $j=i+1$ and $\pi_i<\pi_k<\pi_\ell<\pi_j$. For $2\text{-}14\text{-}3$ it must satisfy $k=j+1$ and $\pi_j<\pi_i<\pi_\ell<\pi_k$. Each dash allows any positive gap between the corresponding indices, including a gap of one. A permutation avoids a pattern when it has no occurrence of that pattern.
