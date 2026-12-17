# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asymptotic count of integers where the prime-power sum equals the maximal coprime sum (Erdős problem 878)

## Original statement

    Write $\log$ for the natural logarithm and use the usual floor function. Empty sums are zero. For every positive integer $n$, let $P(n)$ be the set of its distinct prime divisors. Let $\mathcal A_n$ be the collection of sets of pairwise coprime integers in $\{2,\ldots,n\}$ whose prime divisors all belong to $P(n)$. The empty set is allowed. Define
    
    $$
    f(n)=\sum_{p\in P(n)}p^{\lfloor\log_p n\rfloor},
    \qquad F(n)=\max_{A\in\mathcal A_n}\sum_{a\in A}a.
    $$
    
    Thus each term of $f(n)$ is the largest power of its prime base at most $n$. For each positive integer cutoff $x$, define
    
    $$
    E(x)=\#\{n\in\mathbb Z_{>0}: n<x,\ f(n)=F(n)\}.
    $$
    
    Find an asymptotic formula for $E(x)$, the aggregate count over all numbers of distinct prime factors. To state the explicit answer, put
    
    $$
    Y(x)=\exp((\log x)^{2/3}),\qquad
    K(x)=\lfloor(\log x)^{1/20}\rfloor,\qquad
    L(x)=\lfloor\log_2 x\rfloor.
    $$
    
    For a positive integer $m$ write $\omega(m)=|P(m)|$ and $P^+(m)=\max(\{0\}\cup P(m))$, so $P^+(1)=0$. Use the disjoint index set $B_m=P(m)\sqcup\{\ast\}$, where $\ast$ labels the variable base. For a real number $u$ let $b_i=i$ for $i\in P(m)$ and $b_\ast=u$. For an exponent vector $\mathbf a=(a_i)_{i\in B_m}$ with $a_i\in\{0,\ldots,L(x)\}$, define the candidate product and the bounded pure-power exponent by
    
    $$
    V_{m,u}(\mathbf a)=\prod_{i\in B_m}b_i^{a_i},
    \qquad
    \kappa_x(b,N)=\max\bigl(\{0\}\cup\{k\in\{0,\ldots,L(x)\}: b^k\le N\}\bigr).
    $$
    
    For each $m$ in the sum below, let $I_m(x)$ be the set of real $u\in(\max\{Y(x),P^+(m)\},x/m)$ for which every such vector $\mathbf a$ satisfies
    
    $$
    2\le V_{m,u}(\mathbf a)\le mu
    \quad\Longrightarrow\quad
    V_{m,u}(\mathbf a)
    \le \sum_{\substack{i\in B_m\\ a_i>0}} b_i^{\kappa_x(b_i,mu)}.
    $$
    
    Thus only the bases with positive exponent contribute to the sum in the comparison. Prove the asymptotic formula
    
    $$
    E(x)\sim
    \sum_{\substack{1\le m<x\\ \omega(m)\le K(x)\\ Y(x)<x/m}}
    \int_{I_m(x)}\frac{du}{\log u}
    \qquad (x\to\infty).
    $$
    
    Here the integrals use Lebesgue measure, and $\sim$ means that $E(x)$ minus the displayed sum is little-o of that sum as $x$ tends to infinity through the positive integers.

## Source or original work

    Paul Erdős. On two unconventional number theoretic functions and on some related problems. Calcutta Mathematical Society, Diamond-cum-Platinum Jubilee Commemoration Volume, Part I (1984), pp. 113–121. Printed p. 115 (PDF p. 3), the count question in the paragraph ending the proof of Theorem 2, following equation (8) and before equation (10). Definitions on printed p. 113. The fourth question of Erdős Problems 878 specifies the aggregate asymptotic count. The author archive dates the work to 1984. The printed heading gives 1983.

## Definitions and assumptions

    The bound $K(x)$ applies to the cofactors in the formula. The finite test uses real bases, nonnegative integer exponents, and real comparisons.
