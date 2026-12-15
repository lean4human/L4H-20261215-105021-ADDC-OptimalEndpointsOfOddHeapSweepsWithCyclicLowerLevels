# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal endpoints of odd Heap-type sweeps with cyclic lower levels

## Original statement

    Prove that for every $n$ under the assumptions, the cycle of $Z_n$ through the final position $n$ is $(n\;n-1\;1)$ if $n\equiv 3\pmod 4$ and $(n\;n-1\;1\;n-2\;2)$ if $n\equiv 1\pmod 4$. The listed points are pairwise distinct and are successive visits from $n$, with the last point mapping back to $n$.
    
    Prove the equivalence
    $$
    \bigl(\exists\,\text{valid top schedule }s\colon[n-1]\to[n-1],\
    (C_n\circ\theta_{n-1})^{-1}=a_n\bigr)
    \ \Longleftrightarrow\ (n=3\lor n=5).
    $$
    In particular, for every odd $n\ge 7$ and every valid top schedule, that final array is unreachable.

## Source or original work

    Luís M. S. Russo, Heap-type permutation generation with a prescribed final arrangement, arXiv:2611.22780v1, 17 November 2026. Section 10, item 2, printed page 20, fixed cyclic lower levels.

## Definitions and assumptions

    Let $n\ge 3$ be any odd integer and set $[n]=\{1,\ldots,n\}$. Start at the array $(1,\ldots,n)$. A state maps items to current positions, composition acts from right to left, and the array is the inverse state.
    
    At level $k$, call level $k-1$ first. For $i=1,\ldots,k-1$, swap positions $s_k(i)$ and $k$ and then call level $k-1$. Level $1$ emits the current full array. Fix levels $2$ through $n-1$ to Definition 3. The partner list is $s_2=(1)$ at level $2$, all partners are $1$ at odd $k\ge 3$, and the partner list at even $k\ge 4$ is $(k-1,2,3,\ldots,k-2,1)$. Let $C_n$ be the net state of this literal complete call at level $n-1$, fixing $n$ in $[n]$.
    
    Allow any top partner function $s\colon[n-1]\to[n-1]$, including repeated partners. Define
    $$
    \theta_0=\mathrm{id},\qquad
    \theta_i=(s(i)\;n)\circ C_n\circ\theta_{i-1}\quad(1\le i\le n-1),\qquad
    e_j=\theta_j^{-1}(n)\quad(0\le j\le n-1).
    $$
    Under Section 6.1, the top schedule is valid exactly when $e_0,\ldots,e_{n-1}$ are pairwise distinct. The fixed lower schedule is valid, so this is equivalent to emitting each permutation exactly once. The final array is $(C_n\circ\theta_{n-1})^{-1}$.
    
    Let $a_n$ be the lexicographically greatest odd array of Proposition 21. For $n\equiv 3\pmod 4$, $a_n=(n,n-1,\ldots,2,1)$. For $n\equiv 1\pmod 4$, $a_n=(n,n-1,\ldots,3,1,2)$. Put $T_n=a_n^{-1}$ and $Z_n=C_n^{-n}\circ T_n$.
