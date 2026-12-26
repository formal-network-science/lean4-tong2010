# Audit of the paper and the formalization

Paper: H. Tong, B. A. Prakash, C. Tsourakakis, T. Eliassi-Rad, C. Faloutsos, D. H. Chau, *On the Vulnerability
of Large Graphs*, 2010 IEEE International Conference on Data Mining (ICDM), 1091–1096,
<https://doi.org/10.1109/icdm.2010.54>. The audit was made against the accepted version, a PDF of six pages from
the first author; no TeX source is available. The paper has no numbered theorem and no proof: its claims are in
its text, its footnotes, its two equations and Algorithm 1. They are named here after their place.

Status of the formalization:

- Every mathematical claim of the paper is stated. Each is proved, in its closest correct form where it does not
  hold as worded; the claims that fail are refuted in Lean (Section 3).
- Every result of other works that the claims rest on is proved, in
  [`Tong2010/External/`](../../Tong2010/External) (Section 2). For one of them, the threshold of the SIR model,
  the cited source has a conjecture and no proof.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks that every declaration of the library depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
  and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The paper gives reasons for some claims, in a sentence or two; the proofs follow them. Section 7 lists the
  claims for which it gives none, with the argument that proves each.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Claims that are false as worded | NetShield finds the set with the highest Shield-value (E1); Eigs is equivalent to HITS on every undirected graph (E8) |
| Error of arithmetic | the "3 months" of Com-Eval are more than two and a half years (E6) |
| Experiment that the data do not explain | the gap between Eigs and NetShield on the Karate graph (E9) |
| Claim that depends on the reading | Com-Eigs gives the optimal solution of Problem 3: false for the Shield-value of equation (2), true for the eigen-drop (E5) |
| Ambiguous definition | "the eigenvalue with the largest module" of a bipartite graph (E2) |
| Conventions left out | the norm and the sign of `u` (E3) |
| Use of a cited result | the threshold of the SIR model is a conjecture of the source (E7) |
| Error in a cited work | at the threshold itself, the theorem of [2] fails; the paper does not use this case (E4) |
| Redundant hypotheses | Section 5 |
| Misprints | E10 |

The main line of the paper stands: the threshold `1 / λ`, the Shield-value as an approximation of the
eigen-drop, and NetShield as a greedy algorithm whose cost is linear in the size of the graph.

## 2. Results from prior work and how the paper uses them

Reference [2] of the paper is D. Chakrabarti, Y. Wang, C. Wang, J. Leskovec, C. Faloutsos, *Epidemic thresholds
in real networks*, ACM Transactions on Information and System Security 10 (2008), no. 4, article 13,
<https://doi.org/10.1145/1284680.1284681>. Reference [9] is the conference version (SODA 1998) of J. M.
Kleinberg, *Authoritative sources in a hyperlinked environment*, Journal of the ACM 46 (1999), 604–632,
<https://doi.org/10.1145/324133.324140>, whose numbers are used here.

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Below the threshold, the infection dies out exponentially fast | §3.2, §6.2.2 | [2], Theorems 3 and 4 | [`External.Chakrabarti2008.exponential_decay`](../../Tong2010/External/Chakrabarti2008/Sis.lean#L227) | the source's: the state is at most `Sᵗ` applied to the initial state, with `S = (1 - d) I + b A`; the initial state is bounded by the vector of ones |
| Above the threshold, the infection does not die out | §3.2, §6.2.2 | [2], Theorem 2, without the case of equality (E4) | [`External.Chakrabarti2008.lingers`](../../Tong2010/External/Chakrabarti2008/Sis.lean#L265) | the formalization's own: `⟨u, p⟩ = Σ u(i) p(i)`, for the state `p`, grows by a constant factor while it is small |
| Below the threshold, the SIR infection does not spread | footnote 6 | [2], Section 6.3, conjectured | [`External.Chakrabarti2008.sir_below`](../../Tong2010/External/Chakrabarti2008/Sir.lean#L87) | the formalization's own: `⟨u, 1 - s⟩ + c ⟨u, x⟩` does not increase, for the probabilities `s` and `x` that a node is susceptible and infective and a constant `c` |
| Above the threshold, the SIR infection reaches at least a constant number of nodes | footnote 6 | [2], Section 6.3, conjectured | [`External.Chakrabarti2008.sir_above`](../../Tong2010/External/Chakrabarti2008/Sir.lean#L149) | the formalization's own: `⟨u, x⟩` grows by a constant factor while few nodes were infected |
| The weights of HITS converge to principal eigenvectors | footnote 7 | [9], Theorems 3.1 and 3.2, for a connected undirected graph that is not bipartite | [`External.Kleinberg1999.tendsto_iterate`](../../Tong2010/External/Kleinberg1999/Iterate.lean#L90) | the source's: the weights are the unit vectors in the directions of the powers of the matrix applied to `(1, …, 1)`, here powers of `A`, which is symmetric |

The paper uses only the statements of these results.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Perron–Frobenius: the first eigenvalue of a connected graph is simple, with a positive eigenvector | Table 1, equation (2) | [`first_eigenpair`](../../Tong2010/Vulnerability/FirstEigenvalue.lean#L64), from the package lean4-markov-chains |
| The powers of the adjacency matrix count walks | §3.2 | Mathlib, `SimpleGraph.adjMatrix_pow_apply_eq_card_walk` |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| [2], the threshold of the SIS model | §3.2 | correct: the paper says that a virus "less infective than τ" is extinguished, and does not mention the case of equality, in which the source errs (E4) |
| [2], the SIR model | footnote 6 | stated too strongly: the source conjectures it (E7) |
| [9], HITS | footnote 7 | applied without its hypothesis on the first two eigenvalues, which fails for bipartite graphs (E8) |

The other citations give context: the immunization policies [3] and centralities [6], [11], [13] that the
experiments compare, the data sets, and the related work of Section 7 of the paper.

## 3. Errors and gaps in the paper

### E1. NetShield does not always find the best nodes (abstract, §1, §6.2.2, §8)

The abstract announces "a fast algorithm to choose the best such k nodes", the introduction an algorithm "to
find a set of nodes with highest 'Shield-value' score", and the conclusion says nearly the same. Section 6.2.2
explains the experiments "by collectively finding a set of nodes with the highest 'Shield-value'". Section 5.2
says what the algorithm does: "we greedily select one more node". The greedy choice can miss the best set. On
the path with five nodes, `λ = √3` and `u` is proportional to `(1, √3, 2, √3, 1)`. For `k = 2`, NetShield
selects the center first, and every pair with the center has the Shield-value `5√3/6`, while the two neighbors
of the center have `√3` ([`net_shield_not_optimal`](../../Tong2010/NetShield/Counterexamples.lean#L60)). What
holds is that every node that NetShield selects gives the highest Shield-value together with those selected
before it ([`net_shield`](../../Tong2010/NetShield/Greedy.lean#L196)). The journal version states an
approximation guarantee (Section 10).

### E2. "The eigenvalue with the largest module" (footnote 1)

A bipartite graph has the eigenvalue `-λ` too, so that two eigenvalues have the largest modulus. The NetFlix
graph of Section 6.1 is bipartite. For a connected graph with at least two nodes there is only one such
eigenvalue exactly when the graph is not bipartite
([`unique_eigenvalue_of_largest_modulus`](../../Tong2010/Vulnerability/FirstEigenvalue.lean#L77)). The positive
one is meant: it has the nonnegative eigenvector that equation (2) needs. The formalization defines `λ` as the
largest modulus, which is an eigenvalue
([`first_eigenpair`](../../Tong2010/Vulnerability/FirstEigenvalue.lean#L64)).

### E3. The norm and the sign of `u` (Table 1, equation (2))

Equation (2) is not invariant when `u` is multiplied by a number, and approximates the eigen-drop only for a
unit vector. The scores of Algorithm 1 exclude the selected nodes, by the value `-1`, because those of the other
nodes are at least `0`, which uses that `u` has entries of one sign. The paper states neither. The formalization
takes the unit eigenvector with nonnegative entries
([`IsFirstEigenvector`](../../palomar/Tong2010/Challenge.lean#L48)), which exists and is unique for a connected
graph.

### E4. An error of [2], in the case of equality (§3.2)

Theorem 2 of [2] says that `b / d < 1 / λ` is necessary for the infection to die out. The criterion that its
proof quotes gives only that the condition is sufficient, and the statement fails at `b / d = 1 / λ`. S. Xu, W.
Lu and L. Xu (Section 10) pointed out both, with a graph of two nodes and one edge. In the system of [2] on this
graph, with `b = d < 1`, equal probabilities `q` become `q - d (1 - d) q²` in one step, and tend to `0`.
Equality is the only kind of exception: above the threshold, the infection lingers from every initial state but
the healthy one ([`External.Chakrabarti2008.lingers`](../../Tong2010/External/Chakrabarti2008/Sis.lean#L265)).
The paper's own statements concern the strengths below and above the threshold, and hold
([`epidemic_threshold`](../../Tong2010/Vulnerability/Threshold.lean#L102),
[`quickly_extinguished`](../../Tong2010/Vulnerability/Threshold.lean#L51),
[`epidemic_of_larger_vulnerability`](../../Tong2010/Vulnerability/Threshold.lean#L135)).

### E5. Com-Eigs and Problem 3 (footnote 2, §5.1)

Problem 3 asks for the `k` nodes with the highest Shield-value, and Section 4 defines it by equation (2).
Com-Eigs maximizes the eigen-drop, which the Shield-value approximates. Footnote 2 says: "To our best knowledge,
this is the best known method to get the optimal solution of Problem 3", and Section 5.1 gives its time "to find
the best-5 nodes with the highest 'Shield-value' score". The two maxima can be at different nodes. On the tree
with the edges 03, 13, 14, 24, 25 and 26, for `k = 1`, node 2 has the highest Shield-value and node 4 the
largest eigen-drop ([`com_eigs_not_com_eval`](../../Tong2010/NetShield/Counterexamples.lean#L189)). Com-Eigs
solves the problem for the eigen-drop, and Com-Eval solves Problem 3
([`com_eigs`](../../Tong2010/NetShield/Exhaustive.lean#L73),
[`com_eval`](../../Tong2010/NetShield/Exhaustive.lean#L142)). The words of Problem 2, before equation (2), allow
another reading, in which the Shield-value is the eigen-drop itself. The footnote is right for this reading.
Com-Eval, which Section 5.1 presents as a faster way to the same nodes, is then the method that need not find
them.

### E6. The "3 months" of Com-Eval (§5.1)

"Suppose that it only takes about 0.00001 second to evaluate Sv(S) once. Then we still need about 3 months to
find the best-5 nodes", in a graph with 1000 nodes. There are `C(1000, 5) = 8,250,291,250,200` sets, which take
82,502,912 seconds, that is, 955 days, or more than two and a half years. Three months correspond to 0.000001
second for each set ([`com_eval_time`](../../Tong2010/NetShield/Times.lean#L32)). The other estimate, 2,615
years for Com-Eigs at 0.01 second, is right ([`com_eigs_time`](../../Tong2010/NetShield/Times.lean#L22)). The
conclusion of the paper, that Com-Eval is impractical too, is only reinforced.

### E7. The threshold of the SIR model (footnote 6)

"According to [2], for SIR […] model, its epidemic threshold is also determined by λ." Section 6.3 of [2]
conjectures this, from a "preliminary analysis (not included here)", and writes no equations for the model. It
is true for the system that differs from that of [2] only in that a cured node recovers for good
([`sir_threshold`](../../Tong2010/Vulnerability/Threshold.lean#L171)). Like that of [2], this system treats the
states of the nodes as independent. In the random process itself, the expected number of nodes that are ever
infected is at most `n` times the expected number that are infected at the start, so that a lower bound that
does not depend on the initial state cannot hold. B. A. Prakash and others proved a threshold of this kind for a
large class of models (Section 10).

### E8. Eigs and HITS (footnote 7)

"For the un-directed graph which we focus on in this paper, 'Eigs' is equivalent to 'HITS'." Kleinberg's theorem
on the convergence of HITS supposes that the first eigenvalue of `AᵀA` is larger than the second. For a
bipartite graph both are `λ²`: `u` is one of the principal eigenvectors, and the limit depends on the initial
weights. Kleinberg makes this assumption "for the sake of simplicity". On the tree with the edges 03, 04, 12,
13, 14, 15 and 16, `u(0) < u(3) < u(1)`, but from the second round on HITS gives node 0 a larger authority
weight than node 3, and it always gives the nodes 1 and 3 the same hub weight
([`hits_ne_eigs`](../../Tong2010/Experiments/Hits.lean#L85)). The claim holds for every connected graph that is
not bipartite ([`hits_eq_eigs`](../../Tong2010/Experiments/Hits.lean#L21)). Of the data of the paper, the
NetFlix graph is bipartite; the comparison of Eigs with NetShield is made on the Karate graph, which has
triangles.

### E9. Eigs and NetShield on the Karate graph (§6.2.2, Figure 1)

Figure 1 compares immunization policies on the Karate graph, each deleting five nodes, and the text notes that
"the performance of 'Eigs' is much worse than the proposed NetShield". On the published network of the club,
with 78 edges or in the edition with 77, NetShield, Eigs, the highest degrees and the highest PageRank (for
damping factors from 0.5 to 0.99) all select the same five nodes, 1, 2, 3, 33 and 34 in the usual numbering. The
four policies then have the same effect, and the difference between their curves needs another explanation.
Table 2 gives this graph 152 entries, that is, 76 edges, which is neither edition (E10), so the data of the
experiment may be different. This was computed outside Lean.

### E10. Misprints

- §6.1: the Karate graph has `m = 156` in the text and 152 in Table 2. The published network has 78 edges, each
  counted twice in the adjacency matrix, which gives 156. The origin of 152 is unknown; the journal version
  repeats both numbers.
- Figure 3(b) has `n = 2,667,119`; elsewhere the NetFlix graph has 2,667,199 nodes.
- The caption of Table 3 has `f(S)` for `Sv(S)`.
- §5.1: `λ_S` stands for `λ⁽ˢ⁾` of Table 1.
- Footnote 1: "module" for "modulus".
- §6.3 says "up to 7" orders of magnitude, the abstract "exceeding 7", and Figure 2(a) marks a ratio of
  100,000,000.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| §3.2, the threshold | at least two nodes | a single node: `λ = 0`, and `1 / λ` is not defined | `Nontrivial V` in [`epidemic_threshold`](../../Tong2010/Vulnerability/Threshold.lean#L102) |
| footnote 7 | the graph is not bipartite | the tree of E8 | `¬ G.IsBipartite` in [`hits_eq_eigs`](../../Tong2010/Experiments/Hits.lean#L21) |
| §3.2, the loops of odd length | the graph is not bipartite | every bipartite graph: no loop of odd length | the cases of [`loops`](../../Tong2010/Vulnerability/Paths.lean#L139) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Problem 3 and Algorithm 1 | that the graph is connected, for what NetShield, Com-Eigs and Com-Eval return; any nonnegative unit vector for `λ` will do | left out of the library's [`net_shield`](../../Tong2010/NetShield/Greedy.lean#L196), [`com_eigs`](../../Tong2010/NetShield/Exhaustive.lean#L73) and [`com_eval`](../../Tong2010/NetShield/Exhaustive.lean#L142); kept in [`Tong2010Challenge.net_shield`](../../palomar/Tong2010/Challenge.lean#L446) |
| §4, `0 ≤ Δλ(S) ≤ Sv(S)` | that the graph is connected | left out of [`eigenDrop_nonneg`](../../Tong2010/ShieldValue/Approximation.lean#L91) and [`eigenDrop_le_shieldValue`](../../Tong2010/ShieldValue/Approximation.lean#L108) |
| §3.2, that the infection dies out below the threshold | that the graph is connected | left out of [`External.Chakrabarti2008.exponential_decay`](../../Tong2010/External/Chakrabarti2008/Sis.lean#L227); used for the graph without the immunized nodes ([`immunization`](../../Tong2010/Vulnerability/Threshold.lean#L74)) |
| §3.2, that a graph with a larger `λ` is more vulnerable | that the graph with the smaller `λ` is connected | left out of [`epidemic_of_larger_vulnerability`](../../Tong2010/Vulnerability/Threshold.lean#L135); kept in [`Tong2010Challenge.epidemic_of_larger_vulnerability`](../../palomar/Tong2010/Challenge.lean#L329) |
| footnote 3 | that `k` is small compared with `n` and `m` | left out of [`card_edgeSet_induce_le`](../../Tong2010/NetShield/Exhaustive.lean#L58) |

## 6. How the formalization reads the paper

- *Graphs.* Mathlib's `SimpleGraph` on a finite type, with the adjacency matrix `SimpleGraph.adjMatrix` over the
  reals. The nodes of the algorithms are numbered, so they use `Fin n`.
- *`λ`.* The largest modulus of an eigenvalue ([`firstEigenvalue`](../../palomar/Tong2010/Challenge.lean#L43)),
  `0` for the graph without nodes. So `λ⁽ˢ⁾ = 0` when `S` contains every node.
- *Epidemics.* The model of [2]: a system for the probabilities that each node is infected, with an infection
  rate `b` and a recovery rate `d` in `(0, 1]`. It treats the states of the nodes as independent. In the random
  process itself, on a finite graph and for `b < 1`, the infection dies out with probability 1. "Extinguished"
  means that the expected number of infected nodes tends to `0` from every initial state
  ([`Extinguished`](../../palomar/Tong2010/Challenge.lean#L103)), and "lingering forever" that it is eventually
  at least a positive constant, the same for all initial states but the healthy one
  ([`Lingers`](../../palomar/Tong2010/Challenge.lean#L108)).
- *"An epidemic is more likely for a graph with larger λ."* Every virus that is not extinguished on the graph
  with the smaller `λ` lingers on the other, and some virus is extinguished on the first and lingers on the
  second.
- *Paths and loops.* Walks and closed walks, which can repeat nodes. A closed walk is counted once for each
  starting node and direction. "Closely related" is a pair of bounds, and the rate of growth.
- *"Approximates."* `Sv(S)` is the first-order term of the change of `λ` when the entries of the rows and the
  columns of `S` decrease to `0` in proportion, and an upper bound of the eigen-drop. The correlations of Table
  3 are empirical.
- *The intuition for equation (2).* A comparison of two sets with the same number of nodes, matched by a
  bijection.
- *Algorithms.* Programs that compute with real numbers only through additions, subtractions, multiplications,
  comparisons and integer constants, and through a computation of eigenvalues whose cost is a parameter
  ([`Prog`](../../palomar/Tong2010/Challenge.lean#L129),
  [`EigenSolver`](../../palomar/Tong2010/Challenge.lean#L147)). The cost is the number of these operations.
  Reading matrix entries and handling the sets of nodes are not counted. A tie is resolved in favor of the first
  node or set.
- *Costs.* The paper computes `λ` and `u` in a time linear in the number of edges, by the power method, without
  a bound for its error. The formalization takes the bound as a hypothesis, `c (n + m)`. The number `m` is that
  of the edges; the paper's 156 for the Karate graph counts each edge twice. The `O(C(n,k) k²)` of Com-Eval is
  for the evaluation of the Shield-values, after the computation of `λ` and `u`.
- *HITS.* Kleinberg's procedure Iterate with the adjacency matrix of the undirected graph. "Equivalent" means
  that its weights converge to the eigenvector `u`, by which Eigs ranks the nodes.
- *Times.* A year has 365.25 days.

Corrected forms: the greedy property for E1, the eigen-drop for E5, the graphs that are not bipartite for E8,
and the time of E6.

## 7. Departures from the paper's proofs

The paper gives reasons for these claims, and the proofs follow them:

| Claim | The paper's reason |
| --- | --- |
| §3.2, the threshold | [2] |
| §5.1, Com-Eigs | the smallest first eigenvalue is the largest eigen-drop; the number of edges after the deletion (footnote 3) |
| §5.1, the costs | the number of sets, times the cost of each |
| §5.2, NetShield | `v(j)` is the Shield-value of the node `j`; the next node is selected by its score; the selected nodes are excluded. That the score is the increase of the Shield-value is left to the reader ([`shieldValue_insert`](../../Tong2010/ShieldValue/Basic.lean#L65)) |
| footnote 7 | [9], whose iteration is a power method |

For the others it gives none, and the argument is the formalization's:

| Claim | Argument |
| --- | --- |
| §3.2, paths and loops | the entries of the powers of `A` count walks; `λˡ ≤ 1ᵀAˡ1 ≤ n λˡ`, and the trace |
| §4, the approximation | `uᵀA⁽ˢ⁾u = λ - Sv(S)` and the principle of Rayleigh for the upper bound; for the derivative, the unit vectors that maximize the forms of the perturbed matrices converge to `u` |
| §4, the intuition | the two sums of equation (2), compared term by term |
| §6.2.2, Eigs | `Sv({i}) = 2 λ u(i)²` |
| E1, E5, E8 | explicit eigenvectors of the graphs |

For the cited theorem on the infection above the threshold, whose source has an error in its proof (E4), and for
the SIR model, whose source has none, the arguments are the formalization's (Section 2).

## 8. What each result depends on

| Label | Lean | Results from prior work used |
| --- | --- | --- |
| `fn1` | [`unique_eigenvalue_of_largest_modulus`](../../Tong2010/Vulnerability/FirstEigenvalue.lean#L77) | none |
| `table1:u` | [`first_eigenpair`](../../Tong2010/Vulnerability/FirstEigenvalue.lean#L64) | none |
| `sec3.2:threshold` | [`epidemic_threshold`](../../Tong2010/Vulnerability/Threshold.lean#L102) | [2], extinction, [2], persistence |
| `sec3.2:extinguished` | [`quickly_extinguished`](../../Tong2010/Vulnerability/Threshold.lean#L51) | [2], extinction |
| `sec3.2:larger` | [`epidemic_of_larger_vulnerability`](../../Tong2010/Vulnerability/Threshold.lean#L135) | [2], extinction, [2], persistence |
| `sec3.2:paths` | [`paths`](../../Tong2010/Vulnerability/Paths.lean#L124) | none |
| `sec3.2:loops` | [`loops`](../../Tong2010/Vulnerability/Paths.lean#L139) | none |
| `sec4:approximation` | [`shield_value_approximates`](../../Tong2010/ShieldValue/Approximation.lean#L129) | none |
| `sec4:intuition` | [`shield_value_intuition`](../../Tong2010/ShieldValue/Basic.lean#L110) | none |
| `fn2` | [`com_eigs_not_com_eval`](../../Tong2010/NetShield/Counterexamples.lean#L189) | none |
| `fn3` | [`card_edgeSet_induce_le`](../../Tong2010/NetShield/Exhaustive.lean#L58) | none |
| `sec5.1:com-eigs` | [`com_eigs`](../../Tong2010/NetShield/Exhaustive.lean#L73) | none |
| `sec5.1:years` | [`com_eigs_time`](../../Tong2010/NetShield/Times.lean#L22) | none |
| `sec5.1:com-eval-cost` | [`com_eval`](../../Tong2010/NetShield/Exhaustive.lean#L142) | none |
| `sec5.1:months` | [`com_eval_time`](../../Tong2010/NetShield/Times.lean#L32) | none |
| `sec5.2:individual` | [`shieldValue_singleton`](../../Tong2010/ShieldValue/Basic.lean#L58) | none |
| `sec5.2:greedy` | [`shieldValue_insert`](../../Tong2010/ShieldValue/Basic.lean#L65) | none |
| `sec5.2:exclude` | [`score_nonneg`](../../Tong2010/ShieldValue/Basic.lean#L90) | none |
| `alg:1` | [`net_shield`](../../Tong2010/NetShield/Greedy.lean#L196) | none |
| `sec6.1:bipartite` | [`bipartite_matrix`](../../Tong2010/Experiments/Bipartite.lean#L20) | none |
| `sec6.2.2:immunization` | [`immunization`](../../Tong2010/Vulnerability/Threshold.lean#L74) | [2], extinction |
| `sec6.2.2:strength` | [`normalized_strength`](../../Tong2010/Vulnerability/Threshold.lean#L157) | [2], extinction, [2], persistence |
| `sec6.2.2:individual` | [`shieldValue_singleton_le_iff`](../../Tong2010/ShieldValue/Basic.lean#L100) | none |
| `fn6` | [`sir_threshold`](../../Tong2010/Vulnerability/Threshold.lean#L171) | [2], SIR below, [2], SIR above |
| `fn7` | [`hits_eq_eigs`](../../Tong2010/Experiments/Hits.lean#L21) | [9], convergence |
| `fn7:bipartite` | [`hits_ne_eigs`](../../Tong2010/Experiments/Hits.lean#L85) | none |
| `sec8:linear` | [`net_shield_cost`](../../Tong2010/NetShield/Greedy.lean#L221) | none |
| `sec8:optimal` | [`net_shield_not_optimal`](../../Tong2010/NetShield/Counterexamples.lean#L60) | none |
| `chakrabarti2008:thm3` | [`External.Chakrabarti2008.exponential_decay`](../../Tong2010/External/Chakrabarti2008/Sis.lean#L227) | none |
| `chakrabarti2008:thm2` | [`External.Chakrabarti2008.lingers`](../../Tong2010/External/Chakrabarti2008/Sis.lean#L265) | none |
| `chakrabarti2008:sir-below` | [`External.Chakrabarti2008.sir_below`](../../Tong2010/External/Chakrabarti2008/Sir.lean#L87) | none |
| `chakrabarti2008:sir-above` | [`External.Chakrabarti2008.sir_above`](../../Tong2010/External/Chakrabarti2008/Sir.lean#L149) | none |
| `kleinberg1999:thm3.2` | [`External.Kleinberg1999.tendsto_iterate`](../../Tong2010/External/Kleinberg1999/Iterate.lean#L90) | none |

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each formal proof uses with
those that the paper cites for the claim ([`paper_routes.tsv`](paper_routes.tsv)). They agree.

## 9. Not formalized

These are not mathematical claims:

- the experiments: the correlations of Table 3, the infections of Figure 1, the times of Figures 2 and 3, the
  comparison with other immunization policies, and the "speed savings exceeding 7 orders of magnitude";
- that the time of NetShield is spent mostly in computing `λ` and `u` (§6.3);
- the related work (§7) and the directions of the conclusion (§8);
- that the choices "agree with intuition as well as recent results in immunology" (abstract).

## 10. The paper in the literature

From the paper's own account and a search of 2026-12-26: the web, arXiv, Crossref and GitHub. Works read only in
part are marked with it. GitHub's code search answered only some of the queries.

### Before the paper

- Y. Wang, D. Chakrabarti, C. Wang and C. Faloutsos, "Epidemic spreading in real networks: an eigenvalue
  viewpoint", SRDS 2003, 25–34, <https://doi.org/10.1109/RELDIS.2003.1238052>, proposed the threshold `1 / λ`
  for an arbitrary graph; [2] is the journal version.
- A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of epidemics", INFOCOM
  2005, 1455–1466, <https://doi.org/10.1109/INFCOM.2005.1498374>, studied the random process in continuous time,
  and showed that it dies out quickly when the ratio of the rates is below `1 / λ` (read in the abstract). The
  paper cites it.
- J. G. Restrepo, E. Ott and B. R. Hunt, "Characterizing the dynamical importance of network nodes and links",
  Physical Review Letters 97 (2006), 094102, <https://arxiv.org/abs/cond-mat/0606122>, measured the importance
  of a node by the relative decrease of `λ` when the node is removed, and approximated it from the eigenvectors,
  for a single node, by a perturbation. For an undirected graph and a unit eigenvector their approximation is
  `λ u(i)²` for the eigen-drop, half the Shield-value of the node; they take the change of the eigenvector into
  account. The paper does not mention this work.
- A. Farahat, T. LoFaro, J. C. Miller, G. Rae and L. A. Ward, "Authority rankings from HITS, PageRank, and
  SALSA: existence, uniqueness, and effect of initialization", SIAM Journal on Scientific Computing 27 (2006),
  1181–1201, <https://doi.org/10.1137/S1064827502412875>, showed that the rankings of HITS need not be unique
  (read in the abstract), the phenomenon behind E8.
- [2] itself, in its Section 6.2, proposes to immunize the `k` nodes that "cause the maximal reduction" of `λ`,
  which is the criterion of Com-Eigs, and shows with an example that they need not be those with the highest
  degrees. The paper cites [2] for the threshold only, and says of the works on arbitrary graphs that none
  "solves the problem of optimal immunization".

The paper adds the Shield-value of a set, with the term for the edges inside it, and algorithms that select the
nodes.

### Concurrent work

- B. A. Prakash, D. Chakrabarti, M. Faloutsos, N. Valler and C. Faloutsos, "Got the flu (or mumps)? Check the
  eigenvalue!", preprint of 1 April 2010, <https://arxiv.org/abs/1004.0060>, by some of the authors of the
  paper, proved that the threshold depends only on `λ` for a wide class of models, SIR included. It was
  published as "Threshold conditions for arbitrary cascade models on arbitrary networks", Knowledge and
  Information Systems 33 (2012), 549–575, <https://doi.org/10.1007/s10115-012-0520-y>.

### Since the paper

- P. Van Mieghem, D. Stevanović, F. Kuipers, C. Li, R. van de Bovenkamp, D. Liu and H. Wang, "Decreasing the
  spectral radius of a graph by link removals", Physical Review E 84 (2011), 016101,
  <https://doi.org/10.1103/PhysRevE.84.016101>, proved that the removal of `m` nodes, or of `m` links, that
  minimizes `λ` is NP-hard, for the nodes by a reduction from the independent set problem, and bounded the
  decrease of `λ` for the links by their eigenvector components, with the argument that gives `Δλ(S) ≤ Sv(S)`
  for the nodes.
- C. Chen, H. Tong, B. A. Prakash, C. E. Tsourakakis, T. Eliassi-Rad, C. Faloutsos and D. H. Chau, "Node
  immunization on large graphs: theory and algorithms", IEEE Transactions on Knowledge and Data Engineering 28
  (2016), 113–126, <https://doi.org/10.1109/TKDE.2015.2465378>, is the journal version. It adds an error bound
  for the Shield-value, the NP-completeness of the immunization problem, the monotonicity and the submodularity
  of `Sv`, the cost `O(n k² + m)` of NetShield, and NetShield+, which computes `λ` and `u` again after each
  batch of `b` nodes. Its experiments compare NetShield with a heuristic, Greedy, that deletes the node with the
  highest `u(i)` and then computes `u` again. Its Theorem 2 states `Δλ(S) ≥ (1 - 1/e) Δλ(S̃)` for the sets `S`
  of NetShield and `S̃` of Com-Eval, with the eigen-drops. The proof is about the Shield-values, for which the
  inequality follows from the monotonicity and the submodularity. For the eigen-drops it fails on the path of E1
  with `k = 2`: NetShield leaves one edge, so its eigen-drop is `√3 - 1`, while Com-Eval leaves none and has
  `√3`, and `(√3 - 1)/√3 < 0.43 < 1 - 1/e`.
- S. Xu, W. Lu and L. Xu, "Push- and pull-based epidemic spreading in networks: thresholds and deeper insights",
  ACM Transactions on Autonomous and Adaptive Systems 7 (2012), article 32,
  <https://doi.org/10.1145/2348832.2348835>, <https://arxiv.org/abs/1603.07425>, found the error of [2] in the
  case of equality (E4).
- C. Li, H. Wang and P. Van Mieghem, "Bounds for the spectral radius of a graph when nodes are removed", Linear
  Algebra and its Applications 437 (2012), 319–323, <https://doi.org/10.1016/j.laa.2012.02.023>, proved the
  bound `λ⁽ˢ⁾ ≥ (1 - 2 Σ u(i)²) λ + Σ A(i,j) u(i) u(j)`, which is `Δλ(S) ≤ Sv(S)` (read in the abstract and in
  an excerpt of its Theorem 1).
- H. J. Ahn and B. Hassibi, "Global dynamics of epidemic spread over complex networks", CDC 2013, 4579–4585,
  <https://doi.org/10.1109/CDC.2013.6760600>, and N. Azizan Ruhi, H. J. Ahn and B. Hassibi, "Analysis of exact
  and approximated epidemic models over complex networks", preprint, <https://arxiv.org/abs/1609.09565>, showed
  that above the threshold the system of [2] converges to a unique nonzero fixed point from every initial state
  but the healthy one (the second work, Theorem 2.4; the first was read in the abstract). For `d < 1` this
  contains [`External.Chakrabarti2008.lingers`](../../Tong2010/External/Chakrabarti2008/Sis.lean#L265). For
  `d = 1` the system can oscillate on a bipartite graph: with `b = d = 1` on the path with three nodes, the
  states `(0, 1, 0)` and `(1, 0, 1)` alternate.
- H. Tong, B. A. Prakash, T. Eliassi-Rad, M. Faloutsos and C. Faloutsos, "Gelling, and melting, large graphs by
  edge manipulation", CIKM 2012, 245–254, <https://doi.org/10.1145/2396761.2396795>, treats the deletion and the
  addition of edges; C. Chen and others, "Eigen-optimization on large graphs by edge manipulation", ACM
  Transactions on Knowledge Discovery from Data 10 (2016), no. 4, <https://doi.org/10.1145/2903148>, continues
  it (both read in the abstract).
- B. A. Prakash, L. Adamic, T. Iwashyna, H. Tong and C. Faloutsos, "Fractional immunization in networks", SDM
  2013, 659–667, <https://doi.org/10.1137/1.9781611972832.73>, distributes partial protection over the nodes
  (read in the abstract).
- S. Saha, A. Adiga, B. A. Prakash and A. K. S. Vullikanti, "Approximation algorithms for reducing the spectral
  radius to control epidemic spread", SDM 2015, 568–576, <https://arxiv.org/abs/1501.06614>, gave algorithms
  with logarithmic guarantees for the least cost of a set of nodes or edges whose removal brings `λ` below a
  bound, and graphs on which heuristics for the edges perform poorly.
- J. Tariq, M. Ahmad, I. Khan and M. Shabbir, "Scalable approximation algorithm for network immunization", PACIS
  2017, <https://arxiv.org/abs/1711.00784>, selects the nodes by the closed walks through them.
- L. Torres, K. S. Chan, H. Tong and T. Eliassi-Rad, "Nonbacktracking eigenvalues under node removal:
  X-centrality and targeted immunization", SIAM Journal on Mathematics of Data Science 3 (2021), 656–675,
  <https://doi.org/10.1137/20M1352132>, <https://arxiv.org/abs/2002.12309>, uses the non-backtracking matrix
  (read in the abstract).
- S. Elahi, P. Mürmann and P. Thiran, "Learn to vaccinate: combining structure learning and effective
  vaccination for epidemic and outbreak control", ICML 2025, <https://arxiv.org/abs/2506.15397>, gives
  algorithms that find the largest eigen-drop, up to a precision, on trees and on graphs of bounded treewidth
  with a fixed number of deleted nodes. It names approximation guarantees for the heuristics as an open problem
  (read in the abstract and in part).
- L. Avena and others, "Network node immunization: improving Netshield algorithm through random rooted forests",
  preprint of June 2026, <https://arxiv.org/abs/2606.04131>, proposes a variant of NetShield (read in the
  abstract).

### Formalizations

- The Lean collection google-deepmind/formal-papers-2026 (December 2026) has a formalization of H. P. Dung and
  N. H. Phuc, "An epidemic threshold set for networks", <https://arxiv.org/abs/2607.14048>, in its directory
  [`arxiv/2607.14048`](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.14048). It has
  the same system of [2] on a connected graph, the exponential extinction below `1 / λ`, the persistence above
  it from some initial state, and the convergence to a unique positive fixed point for `d < 1`, which is
  stronger than [`Lingers`](../../palomar/Tong2010/Challenge.lean#L108) there. It is independent of this work,
  and does not treat the deletion of nodes, the SIR model or HITS.
- The theorem of Perron and Frobenius is formalized in several Lean libraries, among them that of M. Cipollina,
  M. Karatarakis and F. Wiedijk, <https://arxiv.org/abs/2512.07766>. This work uses lean4-markov-chains.
- D. B. Hulak, A. F. Ramos and R. J. G. B. de Queiroz, <https://arxiv.org/abs/2605.02474>, formalized in
  Isabelle/HOL facts on the SIR model of a well-mixed population, without a network.
- No formalization of the Shield-value, of NetShield or of HITS was found.

## 11. What's next

### Open directions

- *A guarantee for the eigen-drop.* NetShield is within `1 - 1/e` of the highest Shield-value (Section 10), but
  not within any constant factor of the largest eigen-drop. Join a complete graph on `a + 1` nodes and one on
  `a` nodes by an edge, and take `k = a`. NetShield selects all its nodes in the larger one, and its eigen-drop
  stays near 1, while for even `a` the choice of `a/2` nodes from each, the ends of the edge among them, gives
  an eigen-drop larger than `a/2` (computed for `a` up to 30). The question is which condition on the graph,
  such as a gap below `λ` that is large compared with `k`, gives a guarantee. The error bound of the journal
  version is of this kind.
- *Recomputing `λ` and `u`.* The journal version has two algorithms that compute them again, NetShield+ and
  Greedy, without a guarantee for the eigen-drop. On the graph above, the one that does so after each node
  deletes about half of its nodes from each complete graph (computed for `a` up to 12), as the good choice does.
- *The threshold itself.* At `b / d = 1 / λ` the infection dies out on every connected graph with at least two
  nodes, except on the single edge with `b = d = 1`, where a step exchanges the two probabilities. An argument
  on paper: the sum `⟨u, p⟩ = Σ u(i) p(i)` never increases. A step lowers it if two neighbors of a node can be
  infected, or if `d < 1` and a node and one of its neighbors can. For `d < 1`, or with at least three nodes,
  one of the two holds after at most two steps from every state but the healthy one. So for every `ε > 0` the
  loss in three steps has a positive minimum on the compact set of the states with `⟨u, p⟩ ≥ ε`, and `⟨u, p⟩`
  tends to `0`. This would settle the case of equality, in which Theorem 2 of [2] fails.
- *The other direction of immunization.* [`immunization`](../../Tong2010/Vulnerability/Threshold.lean#L74) gives
  the prevention for every `S`. When `b λ⁽ˢ⁾ > d`, the infection lingers on a component with the eigenvalue
  `λ⁽ˢ⁾`, if it starts there; the statement for graphs that are not connected needs the components.
- *Parallel computation*, and *other models of propagation*, are the directions that the paper names. The second
  is largely answered by the work of Prakash and others.

### Simpler proofs

The paper gives no proof that could be simplified. For the cited results: the exponential extinction follows
also from the sum `⟨u, p⟩`, without the powers of the matrix, for a connected graph; the source's argument
covers every graph.

### The formalization

- [`Tong2010/Basic/`](../../Tong2010/Basic) holds what others could reuse: the first eigenvalue of a symmetric
  matrix as the maximum of its form, its derivative at a matrix with a simple first eigenvalue, and the
  Perron–Frobenius theory of the adjacency matrix, with the criterion for bipartite graphs. The first part would
  go to `Mathlib/LinearAlgebra/Matrix`, the second to `Mathlib/Combinatorics/SimpleGraph`; both depend on
  lean4-markov-chains for the Perron root.
- [`Tong2010/External/Chakrabarti2008/`](../../Tong2010/External/Chakrabarti2008) and
  [`Tong2010/External/Kleinberg1999/`](../../Tong2010/External/Kleinberg1999) serve other papers that cite these
  works. For directed graphs, HITS needs the principal eigenvector of `AᵀA`.
- The programs [`Prog`](../../palomar/Tong2010/Challenge.lean#L129) and the bounds for NetShield are what a
  formalization of the journal version starts from: the submodularity of `Sv` and the guarantee for the
  Shield-values.
