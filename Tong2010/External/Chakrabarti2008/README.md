# Chakrabarti, Wang, Wang, Leskovec, Faloutsos 2008

D. Chakrabarti, Y. Wang, C. Wang, J. Leskovec, C. Faloutsos, *Epidemic thresholds in real networks*, ACM
Transactions on Information and System Security 10 (2008), no. 4, article 13,
<https://doi.org/10.1145/1284680.1284681>. The paper's reference [2].

The source models a virus on a graph with adjacency matrix `A`: at each step an infected node infects each
neighbor with probability `b` (its `β`) and is cured with probability `d` (its `δ`). Under an independence
assumption, the probabilities `p(i)` that the nodes are infected follow the system NLDS, its equation (7)
(`nlds`).

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.Chakrabarti2008.exponential_decay`](Sis.lean#L227) | Theorems 3 and 4 | if `b λ < d`, the sum of the probabilities is at most `n (1 - d + b λ)ᵗ` | the source's: NLDS is at most its linearization `S = (1 - d) I + b A` |
| [`External.Chakrabarti2008.lingers`](Sis.lean#L265) | Theorem 2, without the case of equality | if `b λ > d`, there is a positive constant that the sum exceeds from some time on, for every initial state but the healthy one | the formalization's: the sum `⟨u, p⟩ = Σ u(i) p(i)`, for the positive eigenvector `u` of `A`, grows by a constant factor while it is small |
| [`External.Chakrabarti2008.sir_below`](Sir.lean#L87) | Section 6.3, conjectured | in the SIR model, if `b λ < d`, the number of nodes that are ever infected is at most a constant times the initial one | the formalization's: `⟨u, 1 - s⟩ + c ⟨u, x⟩` does not increase, for the probabilities `s` and `x` that a node is susceptible and infective and a constant `c` |
| [`External.Chakrabarti2008.sir_above`](Sir.lean#L149) | Section 6.3, conjectured | in the SIR model, if `b λ > d`, the number of nodes that are ever infected is, from some time on, at least a positive constant | the formalization's: `⟨u, x⟩` grows by a constant factor while few nodes were infected |

- For the theorem above the threshold, the source quotes a criterion on the eigenvalues of the linearization at
  `0`, which gives stability below the threshold but not the converse. The case of equality, `b λ = d`, is false
  in general ([`docs/Tong2010/REPORT.md`](../../../docs/Tong2010/REPORT.md), E4).
- The source writes no equations for the SIR model. Those of [`External.Chakrabarti2008.sir`](Sir.lean#L30) are NLDS, with the
  difference that a node that is cured recovers for good.
- The paper uses the statements only: the threshold in Section 3.2, the immunization in Section 6.2.2, and the
  SIR model in footnote 6.
