# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The OEIS A382357 greedy sequence is a permutation of the positive integers

## Original statement

    Let $a(1)=1$. For each $n\ge 1$, let $a(n+1)$ be the least positive integer $m$ outside $\{a(1),\ldots,a(n)\}$ for which $\lvert \nu_2(m)-\nu_2(a(n))\rvert=1$. This gives the lexicographically earliest sequence of distinct positive integers whose consecutive terms have 2-adic valuations differing by exactly one. Prove that every positive integer occurs exactly once in this sequence.

## Source or original work

    Rémy Sigrist, The On-Line Encyclopedia of Integer Sequences, A382357 (2025). See the permutation conjecture in COMMENTS.

## Definitions and assumptions

    For each positive integer $m$, $\nu_2(m)$ is the largest nonnegative integer $k$ such that $2^k\mid m$. At every step there are infinitely many positive integers of valuation $\nu_2(a(n))+1$, so an unused candidate always exists.
