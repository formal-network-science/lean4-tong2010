# General mathematics

Lemmas that say nothing about epidemics or algorithms, filed by field as Mathlib files them and named as Mathlib
would name them, so that they can be contributed to Mathlib. They import Mathlib, lean4-markov-chains for
the theorem of Perron and Frobenius, and lean4-netsci for the eigenvalues as the numbers with an eigenvector.

| Module | Contents |
| --- | --- |
| [`Tong2010/Basic/LinearAlgebra/PerronRoot.lean`](LinearAlgebra/PerronRoot.lean) | The spectral radius of a symmetric matrix with nonnegative entries: the maximum of its quadratic form ([`Matrix.IsSymm.dotProduct_mulVec_le`](LinearAlgebra/PerronRoot.lean#L66)), attained only at eigenvectors, and its derivative along a symmetric perturbation when the eigenvalue is simple ([`Matrix.IsSymm.hasDerivAt_perronRoot`](LinearAlgebra/PerronRoot.lean#L109)) |
| [`Tong2010/Basic/Combinatorics/SimpleGraph/Perron.lean`](Combinatorics/SimpleGraph/Perron.lean) | The adjacency matrix of a connected graph: the positive eigenvector ([`SimpleGraph.Connected.exists_pos_eigenvector`](Combinatorics/SimpleGraph/Perron.lean#L45)) and its uniqueness, the eigenvalue `-ρ`, which characterizes the bipartite graphs ([`SimpleGraph.Connected.neg_perronRoot_mem_spectrum_iff`](Combinatorics/SimpleGraph/Perron.lean#L158)), and the limit of the powers for the others ([`SimpleGraph.Connected.tendsto_adjMatrix_pow`](Combinatorics/SimpleGraph/Perron.lean#L181)) |

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a second
repository of the collection needs moves up the tree, to the lowest hub above both (lean4-netsci,
docs/CONVENTIONS.md, Section 4).
