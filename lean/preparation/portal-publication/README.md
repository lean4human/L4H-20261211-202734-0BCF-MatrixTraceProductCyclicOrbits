# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting cyclic orbits of matrix tuples with prescribed product trace

## Original statement

    Let $M=\operatorname{Mat}_m(R)$. For fixed $h\in R$, let
    $$
    X_h=\{(A_1,\ldots,A_n)\in M^n:\operatorname{tr}(A_1\cdots A_n)=h\}.
    $$
    The cyclic group $C_n$ acts on $X_h$ with generator $(A_1,\ldots,A_n)\mapsto(A_n,A_1,\ldots,A_{n-1})$. Indeed, $\operatorname{tr}(AB)=\operatorname{tr}(BA)$ over $R$.
    
    Determine $|X_h/C_n|$. Establish the following exact count, in which $I_m$ is the identity matrix and $\varphi$ is Euler's totient function. Index a matrix $T$ of natural numbers by $M$ in both coordinates and put
    $$
    T_{B,C}=\bigl|\{A\in M:BA=C\}\bigr|.
    $$
    Then the proposed formula is
    $$
    n\,|X_h/C_n|=\sum_{d\mid n}\varphi(d)
      \sum_{\substack{B\in M\\\operatorname{tr}(B^d)=h}}
      (T^{n/d})_{I_m,B}.
    $$
    The outer sum is over positive divisors, the power of $T$ uses ordinary matrix multiplication over the natural numbers, and the factor $n$ expresses exact division.

## Source or original work

    Darij Grinberg and Peter Mao, Necklaces over a Group with Identity Product, fourth arXiv version, dated August 4, 2026. Section Eleven, Further directions, Definition Eleven dot One and the paragraph immediately following it, printed page thirty-two. Definition Two dot Three gives the rotation convention. The authors ask for the orbit count. The transfer matrix formula specifies the count for this formalization.

## Definitions and assumptions

    Let $R$ be any finite commutative ring with identity, $n$ any positive integer, $m$ any nonnegative integer, and $h$ any element of $R$. The matrices range over all square matrices of size $m$ over $R$. In size zero the unique matrix has trace zero.
