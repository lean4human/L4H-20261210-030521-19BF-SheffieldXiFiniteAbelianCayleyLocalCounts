# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sheffield–Xi’s question on exact local counts in finite abelian Cayley graphs

## Original statement

    For each nonnegative integer $r$, determine exactly which nonnegative integers $c$ can occur. The witnesses are a finite abelian group $G$ and a symmetric connection set $S\subseteq G$ of size $r$ such that
    
    $$\left|\{(x,y,z)\in S^3 \mid x+y=z\}\right|=2c.$$
    
    The Lean target gives a numerical criterion by enumerating relation tables. Put $I=\{0,\ldots,r-1\}$, with $I$ empty when $r=0$, and let $e_i$ be the $i$-th unit vector of $\mathbb{Z}^r$. For each involution $\nu:I\to I$ and each set of ordered triples $T\subseteq I^3$, form the lattice
    
    $$L=\big\langle e_i+e_{\nu(i)}\ (i\in I),\ e_i+e_j-e_k\ ((i,j,k)\in T)\big\rangle_{\mathbb{Z}}\subseteq\mathbb{Z}^r.$$
    
    Keep the table precisely when all three conditions hold.
    
    - $e_i\notin L$ for every $i\in I$.
    - $e_i-e_j\notin L$ for all distinct $i,j\in I$.
    - $e_i+e_j-e_k\notin L$ for every $(i,j,k)\in I^3\setminus T$.
    
    Prove that $c$ is realizable if and only if some retained table has $|T|=2c$.

## Source or original work

    Nathan S. Sheffield and Zoe Xi, Graphs With the Same Edge Count in Each Neighborhood, arXiv:2507.14473v1 (19 July 2025). arXiv:2507.14473v1, §1.2, p. 3, paragraph beginning “We show in Section 4”, and §§4.1–4.2, pp. 5–7. Printed and PDF page numbers coincide.

## Definitions and assumptions

    The connection set satisfies $0\notin S$ and $S=-S$. There is no bound on the group order, and $S$ need not generate $G$. The triples are ordered and their entries may repeat. In the corresponding simple undirected Cayley graph, vertices $u,v$ are adjacent when $v-u\in S$. The open neighborhood of each vertex contains $r$ vertices and induces $c$ unordered edges.
