# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The clique gluing bound for strong domination in the first preprint

## Original statement

    Does every clique gluing described below satisfy the following inequality?
    
    $$
    \gamma_{\rm st}(G_{1}\cup_{K_{r}}G_{2})\geq\gamma_{\rm st}(G_{1})+\gamma_{\rm st}(G_{2})+2r^{2}-2r+1-\Psi_{1}^{r}-\Psi_{2}^{r}
    $$

## Source or original work

    Saeid Alikhani, Nima Ghanbari and Michael A. Henning. Strong domination number of graphs from primary subgraphs. arXiv:2306.01608v1, 2 June 2023. Section Two, Question One, Equation Six.

## Definitions and assumptions

    Let $r\geq 2$ be an integer and let $G_1$ and $G_2$ be finite connected simple graphs, each of order at least $r+1$. For each $j\in\{1,2\}$, choose an $r$-clique $U_j$ in $G_j$. Choose a bijection between the two cliques. Form $G_1\cup_{K_r}G_2$ from the disjoint union by identifying the matched vertices and retaining the edges of both graphs as simple edges.
    
    For $j\in\{1,2\}$, let
    $$
    \Psi_j^r=\sum_{u\in U_j}\deg_{G_j}(u).
    $$
    The degrees in this sum are measured in the factor graph $G_j$.
    
    A vertex set $D$ in a graph $H$ is strongly dominating if each $x\in V(H)\setminus D$ has a neighbor $y\in D$ with $\deg_H(x)\leq\deg_H(y)$. Write $\gamma_{\rm st}(H)$ for the minimum cardinality of such a set.
