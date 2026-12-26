# Tong, Prakash, Tsourakakis, Eliassi-Rad, Faloutsos, Chau 2010, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-tong2010/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-tong2010/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Hanghang Tong, B. Aditya Prakash, Charalampos Tsourakakis, Tina Eliassi-Rad, Christos
Faloutsos and Duen Horng Chau (2010), "On the Vulnerability of Large Graphs", 2010 IEEE International Conference
on Data Mining, 1091–1096, <https://doi.org/10.1109/icdm.2010.54>. It belongs to the hub
[lean4-netsci-connectivity](https://github.com/formal-network-science/lean4-netsci-connectivity) (Connectivity
optimization), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper measures the vulnerability of a connected graph by the first eigenvalue `λ` of its adjacency matrix
`A`: a virus whose strength `b / d` (infection rate over recovery rate) is below `1 / λ` dies out, and one above
it causes an epidemic. To delete the `k` nodes that lower `λ` the most, it replaces the decrease `Δλ(S)` of `λ`,
the eigen-drop of the set `S`, by the Shield-value

`Sv(S) = Σ_{i ∈ S} 2 λ u(i)² - Σ_{i, j ∈ S} A(i,j) u(i) u(j)`,

where `u` is the eigenvector of `λ`, and selects the nodes one at a time with the algorithm NetShield, whose
cost is linear in the size of the graph for a fixed `k`.

Every mathematical claim of the paper is formalized and proved, and so is every result of other works on which
the claims rest. The claims that do not hold as worded are proved in the closest correct form, with a theorem
that refutes the wording. The experiments are not formalized.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: `λ` and `u` | proved: they exist and are unique; footnote 1 for the graphs that are not bipartite (E2) |
| Section 3: the epidemic threshold, paths and loops | proved |
| Section 4: the Shield-value approximates the eigen-drop, and its intuition | proved |
| Section 5: Com-Eigs, Com-Eval and NetShield, with their costs | proved; Com-Eigs is optimal for the eigen-drop (E5), NetShield is greedy and not always optimal (E1), and one estimated time is corrected (E6) |
| Section 6: the claims on immunization, SIR and HITS | proved; HITS for the graphs that are not bipartite (E8) |
| Cited results: the threshold of the SIS model, the convergence of HITS | proved, with the threshold of the SIR model, which the cited work conjectures (E7) |

## Main results

`Sv(S)` and `Δλ(S)` are as above, `n` is the number of nodes and `m` the number of edges. All of these are in
the Challenge, [`palomar/Tong2010/Challenge.lean`](palomar/Tong2010/Challenge.lean), except the claims of footnotes 6 and 7, which are in the
library only.

| Paper | Lean | Statement |
| --- | --- | --- |
| Table 1 | [`first_eigenpair`](Tong2010/Vulnerability/FirstEigenvalue.lean#L64) | for a connected graph, `λ` is an eigenvalue of largest modulus, and it has a unique unit eigenvector `u ≥ 0`, which is positive |
| Footnote 1 | [`unique_eigenvalue_of_largest_modulus`](Tong2010/Vulnerability/FirstEigenvalue.lean#L77) | only one eigenvalue has the largest modulus if and only if the graph is not bipartite |
| §3.2 | [`epidemic_threshold`](Tong2010/Vulnerability/Threshold.lean#L102), [`quickly_extinguished`](Tong2010/Vulnerability/Threshold.lean#L51) | the threshold of the SIS model is `1 / λ`; below it, the expected number of infected nodes is at most `n (1 - d + b λ)ᵗ` |
| §3.2 | [`epidemic_of_larger_vulnerability`](Tong2010/Vulnerability/Threshold.lean#L135) | a graph with a larger `λ` is more vulnerable |
| §3.2 | [`paths`](Tong2010/Vulnerability/Paths.lean#L124), [`loops`](Tong2010/Vulnerability/Paths.lean#L139) | the numbers of paths and of loops of length `l` grow like `λˡ` |
| §4 | [`shield_value_approximates`](Tong2010/ShieldValue/Approximation.lean#L129) | `0 ≤ Δλ(S) ≤ Sv(S)`, and `Sv(S)` is the term of first order of the eigen-drop |
| §4 | [`shield_value_intuition`](Tong2010/ShieldValue/Basic.lean#L110) | of two sets matched node by node, the one whose scores are at least as high, with no more edges inside, has at least as high a Shield-value |
| §5.1 | [`com_eigs`](Tong2010/NetShield/Exhaustive.lean#L73), [`com_eval`](Tong2010/NetShield/Exhaustive.lean#L142) | Com-Eigs finds the largest eigen-drop in `O(C(n,k) m)`, if `λ` is computed in a time linear in `n + m`; Com-Eval finds the highest Shield-value, in `O(C(n,k) k²)` after the computation of `λ` and `u` |
| Footnote 2 | [`com_eigs_not_com_eval`](Tong2010/NetShield/Counterexamples.lean#L189) | the two can select different nodes |
| Algorithm 1 | [`net_shield`](Tong2010/NetShield/Greedy.lean#L196), [`net_shield_cost`](Tong2010/NetShield/Greedy.lean#L221) | each node that NetShield selects gives the highest Shield-value with those selected before it; the cost after the computation of `λ` and `u` is `O(n k² + n)`, and in all it is linear in `m`, for a fixed `k`, if they are computed in a time linear in `n + m` |
| §8 | [`net_shield_not_optimal`](Tong2010/NetShield/Counterexamples.lean#L60) | on a path of five nodes, NetShield misses the best pair |
| §6.2.2 | [`immunization`](Tong2010/Vulnerability/Threshold.lean#L74) | deleting `S` prevents an epidemic when `b λ⁽ˢ⁾ < d` |
| Footnote 6 | [`sir_threshold`](Tong2010/Vulnerability/Threshold.lean#L171) | `1 / λ` is a threshold for the SIR model too |
| Footnote 7 | [`hits_eq_eigs`](Tong2010/Experiments/Hits.lean#L21), [`hits_ne_eigs`](Tong2010/Experiments/Hits.lean#L85) | HITS converges to `u` if the graph is not bipartite, and on a tree it can rank the nodes in another order |

Every claim of the paper with its Lean name and its dependencies is in [`REPORT.md`](docs/Tong2010/REPORT.md), Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E1 | NetShield does not always find the set with the highest Shield-value, as the introduction and the conclusion say |
| E5 | Com-Eigs, said to give "the optimal solution of Problem 3", maximizes the eigen-drop, and not the Shield-value of equation (2) |
| E6 | Com-Eval needs 955 days for the paper's example, and not "about 3 months" |
| E7 | The threshold of the SIR model, attributed to a cited work, is a conjecture there |
| E8 | HITS is not equivalent to the ranking by `u` on a bipartite graph |
| E9 | On the published Karate network, NetShield and the ranking by `u` select the same five nodes, which does not explain the gap between them in Figure 1 (computed outside Lean) |

The full list is in [`REPORT.md`](docs/Tong2010/REPORT.md), Sections 3 to 5. The paper has no formal proofs. Where it gives a reason for a
claim, the formal proof follows it; the other arguments are the formalization's (Section 7).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the modules it uses from the
  libraries it requires beyond Mathlib, depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
  and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results of prior work that the paper cites for the
  claim.
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the paper and
  the sources by AI reviewers other than their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | graphs and their adjacency matrices, walks, the spectral theorem, the principle of Rayleigh |
| [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) (`MarkovChains`) | the theorem of Perron and Frobenius for irreducible matrices, and the convergence of the powers of a primitive one |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-connectivity](https://github.com/formal-network-science/lean4-netsci-connectivity) (`NetSciConnectivity`) | the libraries of the collection and of the hub, which every paper of the hub requires; the first has the eigenvalues of a matrix as the numbers with an eigenvector |

## Palomar

The submission is in [`palomar/Tong2010/`](palomar/Tong2010): [`Challenge.lean`](palomar/Tong2010/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Tong2010/Solution.lean) proves them from the library, and [`comparator.json`](palomar/Tong2010/comparator.json) configures Comparator. To run
it:

```sh
lake env lake comparator --config=palomar/Tong2010/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Tong2010/`](Tong2010) | the paper's library: `Defs` (the definitions of the Challenge), `Vulnerability`, `ShieldValue`, `NetShield`, `Experiments` |
| [`Tong2010/Basic/`](Tong2010/Basic) | general mathematics, in Mathlib's namespaces |
| [`Tong2010/External/`](Tong2010/External) | the cited results, one directory for each source |
| [`palomar/Tong2010/`](palomar/Tong2010) | the Palomar submission |
| [`docs/Tong2010/`](docs/Tong2010) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- Before the paper, Wang and others (2003) and Chakrabarti and others (2008) found the threshold `1 / λ`, and
  Restrepo, Ott and Hunt (2006) approximated the effect of deleting one node on `λ`. The journal version (Chen
  and others 2016) proves that NetShield is within `1 - 1/e` of the highest Shield-value. It states the same
  guarantee for the eigen-drop, which fails on the path of [`net_shield_not_optimal`](Tong2010/NetShield/Counterexamples.lean#L60).
- A Lean formalization of a paper of 2026, in
  [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026), has the threshold
  of the same SIS model, and above it, for `d < 1`, the convergence to a unique positive fixed point. It is
  independent of this work. No other formalization of the Shield-value, of NetShield or of HITS was found.
- The full account, with sources, is in [`REPORT.md`](docs/Tong2010/REPORT.md), Section 10; what could come next is in its Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le,
  who maintains it. Details in [`CREDITS.md`](docs/Tong2010/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
