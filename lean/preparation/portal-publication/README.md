# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Moutsinas et al. Conjecture B.3 on when the forward democracy coefficient equals 2/m

## Original statement

    Let $G$ have $m>3$ arcs. Write $A=(a_{ij})$ for its binary adjacency matrix, $d_j=\sum_i a_{ij}$ for its in-degrees, and $M=(\operatorname{diag}(d)-A)^{\mathsf T}$. Let $g$ be the minimum Euclidean norm vector among the minimizers of $\|Mx-d\|_2$. The forward democracy coefficient is
    
    $$
    \eta_f(G)=1-\frac{1}{m}\sum_{i\to j}(g_j-g_i),
    $$
    
    where the sum runs over the arcs. Does $\eta_f(G)=2/m$ hold if and only if $G$ is weakly connected and has exactly one minimal source subgraph consisting of a source pair, with every other minimal source subgraph consisting of a single source vertex?

## Source or original work

    Giannis Moutsinas, Choudhry Shuaib, Weisi Guo, Stephen Jarvis, Graph Hierarchy: A novel approach to understanding hierarchical structures in complex networks, arXiv:1908.04358v4 (7 October 2020). arXiv:1908.04358v4, Appendix B, p. 22, Conjecture B.3, second sentence beginning “Moreover, if m > 3”.

## Definitions and assumptions

    $G$ is a finite unweighted simple digraph, with no loops and with opposite arcs allowed. Weak connectivity means connectivity after forgetting arc orientations. A minimal source subgraph is represented by an inclusion-minimal nonempty vertex set with no arc entering it from outside. A singleton of this kind is a source vertex, and a source pair is a strongly connected subgraph on two distinct vertices, which here means both opposite arcs are present.
