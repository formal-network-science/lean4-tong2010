# Kleinberg 1999

J. M. Kleinberg, *Authoritative sources in a hyperlinked environment*, Journal of the ACM 46 (1999), 604–632,
<https://doi.org/10.1145/324133.324140>. The paper's reference [9] is the version of the conference SODA 1998;
the numbers here are the journal's.

HITS gives each page of a linked collection an authority weight `x` and a hub weight `y`. Its procedure Iterate
starts from vectors of ones and repeats `x ← Aᵀ y`, `y ← A x`, with a normalization of both
([`External.Kleinberg1999.iterate`](Iterate.lean#L36)).

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.Kleinberg1999.tendsto_iterate`](Iterate.lean#L90) | Theorems 3.1 and 3.2, for the adjacency matrix of a connected graph that is not bipartite | `x` and `y` converge to the positive unit eigenvector `u` of `A` | the source's: the weights are the unit vectors in the directions of the powers of the matrix applied to `(1, …, 1)` |

- The source states the convergence to the principal eigenvectors of `AᵀA` and `AAᵀ`, under the assumption that
  their first eigenvalue is larger than the second. For a connected undirected graph the assumption holds
  exactly when the graph is not bipartite, and both eigenvectors are `u`. The proof here uses the powers of `A`,
  which is symmetric.
- The paper uses the statement in footnote 7, for the equivalence of HITS with the ranking of the nodes by `u`.
