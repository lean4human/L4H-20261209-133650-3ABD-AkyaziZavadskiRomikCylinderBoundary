# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nested-arch boundary equality for Romik’s cylinder rationality problem (Conjecture 1.3)

## Original statement

    Consider the completely packed \(O(1)\) loop model on the semi-infinite cylinder \(\mathcal C_N\) of circumference \(2N\). For \(1\le m\le N\), let \(F_m\) be the event that boundary point \(i\) is paired with \(2m+1-i\) for each \(1\le i\le m\).
    
    For each \(m\ge 1\), let \(R_m(X)\in\mathbb Q(X)\) be the rational function of Theorem 1.2, determined by \(R_m(N)=\mathbb P_{\mathcal C_N}(F_m)\) for every integer \(N>m\). Prove that for every integer \(k\ge 2\),
    \[
    R_k(k)=R_{k-1}(k).
    \]

## Source or original work

    Melda Akyazi-Zavadski, Nathanaël Berestycki, Sunil Chhita, On Romik’s rationality conjectures for critical percolation, arXiv:2611.26570v1 (2026). Conjecture 1.3, equation (1.2), printed p. 4.

## Definitions and assumptions

    The two boundary evaluations are defined. Section 5.4 shows that \(R_k\) is regular at \(k\), and \(R_{k-1}\) is evaluated at \(k\) in the range \(k>k-1\) of Theorem 1.2. In the Lean target the probabilities for \(1\le m<N\) are supplied by the published Pfaffian identity (4.4), (5.25), with the entries from Lemma 4.3, (4.12) and Proposition 5.1.
