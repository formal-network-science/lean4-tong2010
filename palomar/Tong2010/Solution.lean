module

public import Tong2010.Experiments.Bipartite
public import Tong2010.Experiments.Hits
public import Tong2010.NetShield.Counterexamples
public import Tong2010.NetShield.Times
public import Tong2010.ShieldValue.Approximation
public import Tong2010.Vulnerability.Paths
public import Tong2010.Vulnerability.Threshold

/-! # Tong, Prakash, Tsourakakis, Eliassi-Rad, Faloutsos, Chau 2010: the proofs of the statements of record

Restates each theorem of `Tong2010.Challenge` word for word, in the namespace `Tong2010Challenge`, and proves it
from the library. It is the entry point of the library. -/

@[expose] public section

namespace Tong2010Challenge

open Tong2010 Filter Matrix Topology

section Vulnerability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Section 2, Table 1** (`table1:u`). For a connected graph, `λ` is an eigenvalue of the adjacency
matrix, no eigenvalue has a larger modulus, and the eigenvector `u` exists and is unique, with positive
entries. -/
theorem first_eigenpair (hG : G.Connected) :
    vulnerability G ∈ spectrum ℝ (G.adjMatrix ℝ) ∧
      (∀ μ ∈ spectrum ℝ (G.adjMatrix ℝ), |μ| ≤ vulnerability G) ∧
      (∃! u, IsFirstEigenvector (G.adjMatrix ℝ) u) ∧
      ∀ u, IsFirstEigenvector (G.adjMatrix ℝ) u → ∀ i, 0 < u i :=
  Tong2010.first_eigenpair hG

/-- **Footnote 1** (`fn1`): "the eigenvalue with the largest module". For a connected graph there is only
one such eigenvalue exactly when the graph is not bipartite: a bipartite graph has the eigenvalue `-λ`
too. -/
theorem unique_eigenvalue_of_largest_modulus [Nontrivial V] (hG : G.Connected) :
    (∃! μ, μ ∈ spectrum ℝ (G.adjMatrix ℝ) ∧ |μ| = vulnerability G) ↔ ¬ G.IsBipartite :=
  Tong2010.unique_eigenvalue_of_largest_modulus hG

/-- **Section 3.2** (`sec3.2:threshold`): the epidemic threshold of the SIS model is `τ = 1 / λ`. -/
theorem epidemic_threshold [Nontrivial V] (hG : G.Connected) (τ : ℝ) :
    IsEpidemicThreshold G τ ↔ τ = 1 / vulnerability G :=
  Tong2010.epidemic_threshold hG τ

/-- **Section 3.2** (`sec3.2:extinguished`): if the strength `b / d` of the virus is below the threshold,
the epidemic is quickly extinguished. The expected number of infected nodes at time `t` is at most the
number of nodes times a power of `1 - d + b λ < 1`. -/
theorem quickly_extinguished [Nontrivial V] (hG : G.Connected) {b d : ℝ}
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1) (h : b / d < 1 / vulnerability G) :
    0 ≤ 1 - d + b * vulnerability G ∧ 1 - d + b * vulnerability G < 1 ∧
      ∀ p : V → ℝ, (∀ i, p i ∈ Set.Icc 0 1) →
        ∀ t, expectedInfected G b d p t ≤ Fintype.card V * (1 - d + b * vulnerability G) ^ t :=
  Tong2010.quickly_extinguished hG hb hd h

/-- **Section 3.2** (`sec3.2:larger`): the larger `λ` is, the more likely a given virus is to cause an
epidemic. If `λ` is larger for `H` than for `G`, then a virus that is not extinguished on `G` lingers on
`H`, and some virus is extinguished on `G` and lingers on `H`. -/
theorem epidemic_of_larger_vulnerability {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hG : G.Connected) (hH : H.Connected)
    (h : vulnerability G < vulnerability H) :
    (∀ b ∈ Set.Ioc (0 : ℝ) 1, ∀ d ∈ Set.Ioc (0 : ℝ) 1, ¬ Extinguished G b d → Lingers H b d) ∧
      ∃ b ∈ Set.Ioc (0 : ℝ) 1, ∃ d ∈ Set.Ioc (0 : ℝ) 1, Extinguished G b d ∧ Lingers H b d :=
  have _ := hG
  Tong2010.epidemic_of_larger_vulnerability hH h

/-- **Section 6.2.2** (`sec6.2.2:immunization`): deleting the nodes of `S` prevents an epidemic from breaking
out when `b λ⁽ˢ⁾ < d`: the larger the eigen-drop, the more viruses satisfy this. The graph that remains need
not be connected. -/
theorem immunization {b d : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (S : Finset V) (h : b * deletedEigenvalue (G.adjMatrix ℝ) S < d) :
    Extinguished (G.comap fun i : {i // i ∉ S} => (i : V)) b d :=
  Tong2010.immunization hb hd S h

/-- **Section 3.2** (`sec3.2:paths`): the number of paths of length `l` is, up to a factor at most the
number of nodes, `λˡ`; so `λ` is its rate of growth. -/
theorem paths (hG : G.Connected) :
    (∀ l, vulnerability G ^ l ≤ walkCount G l ∧
      (walkCount G l : ℝ) ≤ Fintype.card V * vulnerability G ^ l) ∧
    Tendsto (fun l : ℕ => (walkCount G l : ℝ) ^ (1 / (l : ℝ))) atTop (𝓝 (vulnerability G)) :=
  Tong2010.paths hG

/-- **Section 3.2** (`sec3.2:loops`): the number of loops of length `l` is at most the number of nodes times
`λˡ`, and at least `λˡ` when `l` is even. So `λ` is its rate of growth, along the even lengths for a bipartite
graph, which has no loop of odd length. -/
theorem loops (hG : G.Connected) :
    (∀ l, (loopCount G l : ℝ) ≤ Fintype.card V * vulnerability G ^ l) ∧
    (∀ l, Even l → vulnerability G ^ l ≤ loopCount G l) ∧
    (¬ G.IsBipartite →
      Tendsto (fun l : ℕ => (loopCount G l : ℝ) ^ (1 / (l : ℝ))) atTop (𝓝 (vulnerability G))) ∧
    (G.IsBipartite → (∀ l, Odd l → loopCount G l = 0) ∧
      Tendsto (fun m : ℕ => (loopCount G (2 * m) : ℝ) ^ (1 / ((2 * m : ℕ) : ℝ))) atTop
        (𝓝 (vulnerability G))) :=
  Tong2010.loops hG

end Vulnerability

section ShieldValue

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {u : V → ℝ}

/-- **Section 4** (`sec4:approximation`): `Sv(S)` approximates the eigen-drop `Δλ(S)`, from `λ`, `u` and the
entries of `A` inside `S`. It is an upper bound, and the term of first order: when the entries of `A` in
the rows and the columns of `S` are multiplied by `1 - t`, so that `S` is deleted at `t = 1`, the first
eigenvalue has the derivative `-Sv(S)` at `t = 0`. -/
theorem shield_value_approximates (hG : G.Connected) (hu : IsFirstEigenvector (G.adjMatrix ℝ) u)
    (S : Finset V) :
    0 ≤ eigenDrop (G.adjMatrix ℝ) S ∧
      eigenDrop (G.adjMatrix ℝ) S ≤ shieldValue (G.adjMatrix ℝ) u S ∧
      HasDerivAt (fun t : ℝ => firstEigenvalue (G.adjMatrix ℝ - t • incidentPart (G.adjMatrix ℝ) S))
        (-shieldValue (G.adjMatrix ℝ) u S) 0 ∧
      firstEigenvalue (G.adjMatrix ℝ - (1 : ℝ) • incidentPart (G.adjMatrix ℝ) S) =
        deletedEigenvalue (G.adjMatrix ℝ) S :=
  Tong2010.shield_value_approximates hG hu S

/-- **Section 4** (`sec4:intuition`): a set of nodes has a higher Shield-value if its nodes have higher
eigen-scores `u(i)`, and if they are more dissimilar with each other, that is, if `A(i,j)` is smaller. The
nodes of the two sets are matched by `e`. -/
theorem shield_value_intuition (hu : IsFirstEigenvector (G.adjMatrix ℝ) u) (S T : Finset V)
    (e : S ≃ T) (hscore : ∀ i : S, u (e i) ≤ u i)
    (hadj : ∀ i j : S, G.adjMatrix ℝ i.1 j.1 ≤ G.adjMatrix ℝ (e i).1 (e j).1) :
    shieldValue (G.adjMatrix ℝ) u T ≤ shieldValue (G.adjMatrix ℝ) u S :=
  Tong2010.shield_value_intuition hu S T e hscore hadj

end ShieldValue

section Algorithms

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- What the programs assume of the computation of eigenvalues exists for every connected graph. -/
theorem nonempty_eigenSolver (hG : G.Connected) : Nonempty (EigenSolver G) :=
  Tong2010.nonempty_eigenSolver hG

/-- **Section 5.1** (`sec5.1:com-eigs`): Com-Eigs returns `k` nodes whose deletion gives the smallest
first eigenvalue, hence the largest eigen-drop. If the first eigenvalue of each remaining graph is computed
in a time linear in its numbers of nodes and edges, then for a connected graph with at least two nodes
Com-Eigs takes `O(C(n,k) m)`, where `m` is the number of edges. -/
theorem com_eigs (E : EigenSolver G) {k : ℕ} (hk : k ≤ n) :
    let S := ((comEigs n k).run E).1.toFinset
    S.card = k ∧
      (∀ T : Finset (Fin n), T.card = k →
        deletedEigenvalue (G.adjMatrix ℝ) S ≤ deletedEigenvalue (G.adjMatrix ℝ) T ∧
          eigenDrop (G.adjMatrix ℝ) T ≤ eigenDrop (G.adjMatrix ℝ) S) ∧
      ∀ c : ℕ, 2 ≤ n → G.Connected →
        (∀ T : Finset (Fin n), T.card = k →
          E.ops T ≤ c * (Tᶜ.card + Nat.card (G.induce (Tᶜ : Set (Fin n))).edgeSet)) →
        ((comEigs n k).run E).2 ≤ (3 * c + 1) * (n.choose k * G.edgeFinset.card) :=
  Tong2010.com_eigs E hk

/-- **Section 5.1** (`sec5.1:com-eval-cost`): Com-Eval returns `k` nodes with the highest Shield-value,
and takes `O(C(n,k) k²)` once `λ` and `u` are computed. -/
theorem com_eval (E : EigenSolver G) {k : ℕ} (hk : k ≤ n) :
    let S := ((comEval (G.adjMatrix ℝ) k).run E).1.toFinset
    S.card = k ∧
      (∀ T : Finset (Fin n), T.card = k →
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) T ≤ shieldValue (G.adjMatrix ℝ) (E.vector ∅) S) ∧
      (1 ≤ k → ((comEval (G.adjMatrix ℝ) k).run E).2 ≤ E.ops ∅ + 14 * (n.choose k * k ^ 2)) :=
  Tong2010.com_eval E hk

/-- **Footnote 2** (`fn2`): Com-Eigs does not always solve Problem 3, the choice of `k` nodes with the
highest Shield-value of equation (2). On some connected graph, Com-Eigs and Com-Eval return nodes
with different Shield-values and different eigen-drops. -/
theorem com_eigs_not_com_eval :
    ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧ k ≤ n ∧
      ∀ E : EigenSolver G,
        let S := ((comEigs n k).run E).1.toFinset
        let T := ((comEval (G.adjMatrix ℝ) k).run E).1.toFinset
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) S < shieldValue (G.adjMatrix ℝ) (E.vector ∅) T ∧
          eigenDrop (G.adjMatrix ℝ) T < eigenDrop (G.adjMatrix ℝ) S :=
  Tong2010.com_eigs_not_com_eval

/-- **Section 5.2, Algorithm 1** (`alg:1`): NetShield returns `k` different nodes, and each of them, when
it is selected, is a node that gives, with the nodes selected before it, the highest Shield-value. The
list has the last selected node first. -/
theorem net_shield (hG : G.Connected) (E : EigenSolver G) {k : ℕ} (hk : k ≤ n) :
    let L := ((netShield (G.adjMatrix ℝ) k).run E).1
    L.length = k ∧ L.Nodup ∧
      ∀ L₁ j L₂, L = L₁ ++ j :: L₂ → ∀ i ∉ L₂,
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) (insert i L₂.toFinset) ≤
          shieldValue (G.adjMatrix ℝ) (E.vector ∅) (insert j L₂.toFinset) :=
  have _ := hG
  Tong2010.net_shield E hk

/-- **Sections 6.3 and 8** (`sec8:linear`): the cost of NetShield is that of `λ` and `u`, and
`O(n k² + n)` for the selection. If computing `λ` and `u` takes a time linear in the numbers of nodes and
edges, then for a fixed `k`, and a connected graph with at least two nodes, the cost is at most linear in
the number of edges. -/
theorem net_shield_cost (E : EigenSolver G) (k : ℕ) :
    ((netShield (G.adjMatrix ℝ) k).run E).2 ≤ E.ops ∅ + 6 * (n * k ^ 2 + n) ∧
      ∀ c : ℕ, 2 ≤ n → G.Connected → E.ops ∅ ≤ c * (n + G.edgeFinset.card) →
        ((netShield (G.adjMatrix ℝ) k).run E).2 ≤ (3 * c + 12 * (k ^ 2 + 1)) * G.edgeFinset.card :=
  Tong2010.net_shield_cost E k

/-- **Sections 1, 6.2.2 and 8** (`sec8:optimal`): NetShield does not always find the set of `k` nodes with the
highest Shield-value, already on a path of five nodes with `k = 2`. -/
theorem net_shield_not_optimal (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hG : G = SimpleGraph.pathGraph 5) (E : EigenSolver G) :
    ∃ T : Finset (Fin 5), T.card = 2 ∧
      shieldValue (G.adjMatrix ℝ) (E.vector ∅) ((netShield (G.adjMatrix ℝ) 2).run E).1.toFinset <
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) T :=
  Tong2010.net_shield_not_optimal G hG E

end Algorithms

end Tong2010Challenge
