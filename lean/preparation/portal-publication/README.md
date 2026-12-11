# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Corneth’s question on least-witness digit-sum ratios modulo nine

## Original statement

    Does the ratio $s(a(n))/n$ depend only on the residue of $n$ modulo $9$? For every pair of positive integers $m,n$ with $m\equiv n\pmod{9}$, does the following equality hold?
    
    $$\frac{s(a(m))}{m}=\frac{s(a(n))}{n}.$$
    
    Corneth reported that the property holds among the first 43 terms.

## Source or original work

    David A. Corneth posed the question in the Comments section of OEIS A389000 on September 25, 2025.

## Definitions and assumptions

    For a positive integer $k$, let $s(k)$ be the sum of its base-ten digits. For each positive integer $n$, let $a(n)$ be the least positive integer $k$ such that $n\mid s(k)$ and $n\mid s(k^2)$. The OEIS entry sets $a(n)=-1$ if no such integer exists. For every positive $n$, $k=10^n-1$ is a witness. It consists of $n$ nines, and $k^2=(10^n-2)10^n+1$ consists of $n-1$ nines, an eight, $n-1$ zeros, and a one. Thus $s(k)=s(k^2)=9n$.
