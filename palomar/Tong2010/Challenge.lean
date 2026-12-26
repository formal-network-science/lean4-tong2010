module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
-- Fixes the instance `ContinuousSMul ℝ ℝ` in `HasDerivAt`, the same here as in the Solution.
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Tong, Prakash, Tsourakakis, Eliassi-Rad, Faloutsos, Chau 2010: the statements of record

H. Tong, B. A. Prakash, C. Tsourakakis, T. Eliassi-Rad, C. Faloutsos, D. H. Chau, *On the Vulnerability
of Large Graphs*, 2010 IEEE International Conference on Data Mining, 1091–1096,
<https://doi.org/10.1109/icdm.2010.54>.

The paper states its mathematical claims in its text, without numbers and without proofs. They are here,
with `sorry` proofs, in Mathlib's vocabulary. A graph is a finite simple graph with adjacency matrix
`A = G.adjMatrix ℝ`, connected as in the paper's problems.

Two claims of the paper do not hold as worded. NetShield does not always "find a set of nodes with highest
'Shield-value' score" (Sections 1 and 8): `net_shield_not_optimal`; it selects greedily, `net_shield`.
Com-Eigs is not always a "method to get the optimal solution of Problem 3" (footnote 2) for the Shield-value
of equation (2), `com_eigs_not_com_eval`, but it is one for the eigen-drop, `com_eigs`. Besides, "the
eigenvalue with the largest module" (footnote 1) is ambiguous for a bipartite graph:
`unique_eigenvalue_of_largest_modulus`. -/

-- BEGIN SHARED DEFINITIONS
@[expose] public section

namespace Tong2010

open Filter Matrix Topology

section Matrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first eigenvalue `λ` of a real matrix (Section 2, footnote 1): the largest modulus of its real
eigenvalues, which for a symmetric matrix are all its eigenvalues. It is `0` for the empty matrix. -/
noncomputable def firstEigenvalue (A : Matrix V V ℝ) : ℝ :=
  sSup ((fun μ : ℝ => |μ|) '' spectrum ℝ A)

/-- The first eigenvector `u` of `A` (Table 1): `A u = λ u`, and `u` is a unit vector with nonnegative
entries. The paper states neither the norm nor the sign. -/
structure IsFirstEigenvector (A : Matrix V V ℝ) (u : V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  sum_sq : ∑ i, u i ^ 2 = 1
  mulVec_eq : A *ᵥ u = firstEigenvalue A • u

/-- `λ⁽ˢ⁾` (Table 1): the first eigenvalue of `A` after deleting the rows and the columns of the nodes
in `S`. -/
noncomputable def deletedEigenvalue (A : Matrix V V ℝ) (S : Finset V) : ℝ :=
  firstEigenvalue (A.submatrix (fun i : {i // i ∉ S} => (i : V)) fun j : {j // j ∉ S} => (j : V))

/-- The eigen-drop `Δλ(S) = λ - λ⁽ˢ⁾` (Table 1). -/
noncomputable def eigenDrop (A : Matrix V V ℝ) (S : Finset V) : ℝ :=
  firstEigenvalue A - deletedEigenvalue A S

/-- Equation (2): the Shield-value `Sv(S) = ∑_{i ∈ S} 2 λ u(i)² - ∑_{i,j ∈ S} A(i,j) u(i) u(j)`. -/
noncomputable def shieldValue (A : Matrix V V ℝ) (u : V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, 2 * firstEigenvalue A * u i ^ 2 - ∑ i ∈ S, ∑ j ∈ S, A i j * u i * u j

/-- The entries of `A` in the rows and the columns of `S`, which the deletion of `S` removes. -/
def incidentPart (A : Matrix V V ℝ) (S : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => if i ∈ S ∨ j ∈ S then A i j else 0

end Matrices

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Equation (1): the Vulnerability `V(G) = λ` of a graph, the first eigenvalue of its adjacency
matrix. -/
noncomputable def vulnerability : ℝ := firstEigenvalue (G.adjMatrix ℝ)

/-- The number of paths of length `l` of `G` (Section 3.2), in the sense of walks: sequences of `l`
consecutive edges, in which nodes can repeat. -/
def walkCount (l : ℕ) : ℕ := ∑ v, ∑ w, Fintype.card {p : G.Walk v w | p.length = l}

/-- The number of loops of length `l` of `G` (Section 3.2), in the sense of closed walks. -/
def loopCount (l : ℕ) : ℕ := ∑ v, Fintype.card {p : G.Walk v v | p.length = l}

/-- One time step of the SIS model of Chakrabarti et al., reference [2] of the paper, equation (7) there:
`p i` is the probability that node `i` is infected, `b` the infection rate and `d` the host-recovery rate.
With `ζ i = ∏ (1 - b p j)`, over the neighbors `j` of `i`, the probability that no neighbor infects `i`, the
probability that `i` is healthy after the step is `(1 - p i) ζ i + d p i ζ i`. The model takes the states of
the nodes to be independent, which is an approximation of the random process. -/
noncomputable def sisStep (b d : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  1 - ((1 - p i) * ∏ j ∈ G.neighborFinset i, (1 - b * p j) +
    d * p i * ∏ j ∈ G.neighborFinset i, (1 - b * p j))

/-- The expected number of infected nodes at time `t` in this model, from the probabilities `p` at time
`0`. -/
noncomputable def expectedInfected (b d : ℝ) (p : V → ℝ) (t : ℕ) : ℝ :=
  ∑ i, (sisStep G b d)^[t] p i

/-- The epidemic is extinguished: from all initial probabilities of infection, the expected number of
infected nodes tends to `0`. -/
def Extinguished (b d : ℝ) : Prop :=
  ∀ p : V → ℝ, (∀ i, p i ∈ Set.Icc 0 1) → Tendsto (expectedInfected G b d p) atTop (𝓝 0)

/-- The epidemic lingers forever: the expected number of infected nodes is, from some time on, at least a
positive constant, the same for all initial probabilities of infection that are not all `0`. -/
def Lingers (b d : ℝ) : Prop :=
  ∃ ε > 0, ∀ p : V → ℝ, (∀ i, p i ∈ Set.Icc 0 1) → p ≠ 0 →
    ∀ᶠ t in atTop, ε ≤ expectedInfected G b d p t

/-- `τ` is the epidemic threshold of `G` (reference [2], Definition 1): for all rates `b` and `d` in `(0, 1]`,
the epidemic is extinguished if `b / d < τ`, and lingers if `b / d > τ`. -/
def IsEpidemicThreshold (τ : ℝ) : Prop :=
  ∀ b ∈ Set.Ioc (0 : ℝ) 1, ∀ d ∈ Set.Ioc (0 : ℝ) 1,
    (b / d < τ → Extinguished G b d) ∧ (τ < b / d → Lingers G b d)

end Graphs

/-! ### Programs

An algorithm is a program that computes with real numbers through the operations below. The algorithms of
the paper are written for an arbitrary type `R` in the place of the real numbers, so that these operations
are visibly the only ones that they use. The cost is the number of the operations, with the cost of the
computations of eigenvalues given apart. Reading an entry of a matrix or of a vector, and the handling of the
nodes and of the sets of nodes, are not counted. -/

/-- A program on the nodes `V`, with real numbers `R`, that returns an element of `α`. -/
inductive Prog (V R : Type) : Type → Type 1
  /-- Return a value. -/
  | ret {α : Type} (a : α) : Prog V R α
  /-- Write an integer constant. -/
  | const {α : Type} (z : ℤ) (k : R → Prog V R α) : Prog V R α
  /-- Add two numbers. -/
  | add {α : Type} (x y : R) (k : R → Prog V R α) : Prog V R α
  /-- Subtract two numbers. -/
  | sub {α : Type} (x y : R) (k : R → Prog V R α) : Prog V R α
  /-- Multiply two numbers. -/
  | mul {α : Type} (x y : R) (k : R → Prog V R α) : Prog V R α
  /-- Test whether `x ≤ y`. -/
  | le {α : Type} (x y : R) (k : Bool → Prog V R α) : Prog V R α
  /-- Compute the first eigenvalue of `A` without the rows and columns of `S`, and a vector. -/
  | eigs {α : Type} (S : Finset V) (k : R → (V → R) → Prog V R α) : Prog V R α

/-- What the computations of eigenvalues return for the graph `G`, and what they cost. The programs use the
vector for the whole graph only, and nothing is required of the others. -/
structure EigenSolver {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  /-- The first eigenvalue without the nodes of `S`. -/
  value : Finset V → ℝ
  /-- The vector returned with it, the first eigenvector for the whole graph. -/
  vector : Finset V → V → ℝ
  /-- The number of operations. -/
  ops : Finset V → ℕ
  value_eq : ∀ S, value S = deletedEigenvalue (G.adjMatrix ℝ) S
  vector_spec : IsFirstEigenvector (G.adjMatrix ℝ) (vector ∅)

namespace Prog

variable {V R α β : Type}

/-- Run `p`, then `f` on what `p` returns. -/
def bind : Prog V R α → (α → Prog V R β) → Prog V R β
  | ret a, f => f a
  | const z k, f => const z fun x => (k x).bind f
  | add x y k, f => add x y fun z => (k z).bind f
  | sub x y k, f => sub x y fun z => (k z).bind f
  | mul x y k, f => mul x y fun z => (k z).bind f
  | le x y k, f => le x y fun b => (k b).bind f
  | eigs S k, f => eigs S fun x u => (k x u).bind f

section Run

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- What a program returns, and the number of its operations. -/
noncomputable def run (E : EigenSolver G) : Prog V ℝ α → α × ℕ
  | ret a => (a, 0)
  | const z k => ((run E (k z)).1, (run E (k z)).2 + 1)
  | add x y k => ((run E (k (x + y))).1, (run E (k (x + y))).2 + 1)
  | sub x y k => ((run E (k (x - y))).1, (run E (k (x - y))).2 + 1)
  | mul x y k => ((run E (k (x * y))).1, (run E (k (x * y))).2 + 1)
  | le x y k => ((run E (k (decide (x ≤ y)))).1, (run E (k (decide (x ≤ y)))).2 + 1)
  | eigs S k => ((run E (k (E.value S) (E.vector S))).1,
      (run E (k (E.value S) (E.vector S))).2 + E.ops S)

end Run

/-- The sum of `f i` for `i` in a list. -/
def sum {ι : Type} (f : ι → Prog V R R) : List ι → Prog V R R
  | [] => const 0 ret
  | i :: l => (f i).bind fun x => (sum f l).bind fun s => add x s ret

/-- The vector with entries `f j`. -/
def vector : {n : ℕ} → (Fin n → Prog V R R) → Prog V R (Fin n → R)
  | 0, _ => ret Fin.elim0
  | _ + 1, f => (f 0).bind fun x => (vector fun j => f j.succ).bind fun v => ret (Fin.cons x v)

/-- The first element with the best score of a list, starting from `i` with score `x`: `better y x`
tests whether the score `y` of a new element replaces the best score `x` so far. -/
def bestFrom {ι : Type} (better : R → R → Prog V R Bool) (score : ι → Prog V R R) (i : ι) (x : R) :
    List ι → Prog V R ι
  | [] => ret i
  | j :: l => (score j).bind fun y => (better y x).bind fun b =>
      if b then bestFrom better score j y l else bestFrom better score i x l

/-- The first element with the best score of a list; `i₀` if the list is empty. -/
def best {ι : Type} (better : R → R → Prog V R Bool) (score : ι → Prog V R R) (i₀ : ι) :
    List ι → Prog V R ι
  | [] => ret i₀
  | i :: l => (score i).bind fun x => bestFrom better score i x l

/-- The first element of a list with the largest score. -/
def argmax {ι : Type} (score : ι → Prog V R R) (i₀ : ι) (l : List ι) : Prog V R ι :=
  best (fun y x => le y x fun b => ret !b) score i₀ l

/-- The first element of a list with the smallest score. -/
def argmin {ι : Type} (score : ι → Prog V R R) (i₀ : ι) (l : List ι) : Prog V R ι :=
  best (fun y x => le x y fun b => ret !b) score i₀ l

end Prog

open Prog

section Algorithms

variable {n : ℕ} {R : Type}

/-- The subsets of `k` nodes, each as a list. -/
def subsets (n k : ℕ) : List (List (Fin n)) := (List.finRange n).sublistsLen k

/-- Com-Eigs (Section 5.1): compute the first eigenvalue after the deletion of each subset of `k` nodes,
and return a subset with the smallest one. -/
def comEigs (n k : ℕ) : Prog (Fin n) R (List (Fin n)) :=
  argmin (fun S => eigs S.toFinset fun x _ => ret x) [] (subsets n k)

/-- The evaluation of `Sv(S)` by equation (2), from `A`, `λ` and `u`. -/
def evalShieldValue (A : Matrix (Fin n) (Fin n) R) (lam : R) (u : Fin n → R) (S : List (Fin n)) :
    Prog (Fin n) R R :=
  const 2 fun two =>
  (Prog.sum (fun i => mul two lam fun x => mul (u i) (u i) fun y => mul x y ret) S).bind fun p =>
  (Prog.sum (fun i => Prog.sum (fun j => mul (A i j) (u i) fun x => mul x (u j) ret) S) S).bind fun q =>
  sub p q ret

/-- Com-Eval (Section 5.1): evaluate `Sv(S)` for each subset `S` of `k` nodes, and return one with the
highest value. -/
def comEval (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Prog (Fin n) R (List (Fin n)) :=
  eigs ∅ fun lam u => argmax (evalShieldValue A lam u) [] (subsets n k)

/-- Steps 7 to 16 of Algorithm 1, for the set `S` selected so far: compute `b = A(:,S) u(S)`, then
`score(j) = -1` for `j ∈ S` and `score(j) = v(j) - 2 b(j) u(j)` for the other nodes, and add to `S` a node
with the highest score. -/
def netShieldRound (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) (S : List (Fin n)) :
    Prog (Fin n) R (List (Fin n)) :=
  (vector fun j => Prog.sum (fun i => mul (A j i) (u i) ret) S).bind fun b =>
  (vector fun j => if j ∈ S then const (-1) ret else
    const 2 fun two => mul two (b j) fun x => mul x (u j) fun y => sub (v j) y ret).bind fun score =>
  match List.finRange n with
  | [] => ret S
  | i₀ :: l => (argmax (fun j => ret (score j)) i₀ (i₀ :: l)).bind fun i => ret (i :: S)

/-- `k` rounds of steps 7 to 16 of Algorithm 1. -/
def netShieldRounds (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    ℕ → List (Fin n) → Prog (Fin n) R (List (Fin n))
  | 0, S => ret S
  | k + 1, S => (netShieldRound A u v S).bind (netShieldRounds A u v k)

/-- Algorithm 1, NetShield: compute `λ` and `u`, then `v(j) = (2 λ - A(j,j)) u(j)²`, and select `k` nodes
one after the other. The result lists the selected nodes, the last one first. -/
def netShield (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Prog (Fin n) R (List (Fin n)) :=
  eigs ∅ fun lam u =>
  (vector fun j => const 2 fun two => mul two lam fun x => sub x (A j j) fun y =>
    mul (u j) (u j) fun z => mul y z ret).bind fun v =>
  netShieldRounds A u v k []

end Algorithms

end Tong2010

end
-- END SHARED DEFINITIONS

public section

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
      ∀ u, IsFirstEigenvector (G.adjMatrix ℝ) u → ∀ i, 0 < u i := by
  sorry

/-- **Footnote 1** (`fn1`): "the eigenvalue with the largest module". For a connected graph there is only
one such eigenvalue exactly when the graph is not bipartite: a bipartite graph has the eigenvalue `-λ`
too. -/
theorem unique_eigenvalue_of_largest_modulus [Nontrivial V] (hG : G.Connected) :
    (∃! μ, μ ∈ spectrum ℝ (G.adjMatrix ℝ) ∧ |μ| = vulnerability G) ↔ ¬ G.IsBipartite := by
  sorry

/-- **Section 3.2** (`sec3.2:threshold`): the epidemic threshold of the SIS model is `τ = 1 / λ`. -/
theorem epidemic_threshold [Nontrivial V] (hG : G.Connected) (τ : ℝ) :
    IsEpidemicThreshold G τ ↔ τ = 1 / vulnerability G := by
  sorry

/-- **Section 3.2** (`sec3.2:extinguished`): if the strength `b / d` of the virus is below the threshold,
the epidemic is quickly extinguished. The expected number of infected nodes at time `t` is at most the
number of nodes times a power of `1 - d + b λ < 1`. -/
theorem quickly_extinguished [Nontrivial V] (hG : G.Connected) {b d : ℝ}
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1) (h : b / d < 1 / vulnerability G) :
    0 ≤ 1 - d + b * vulnerability G ∧ 1 - d + b * vulnerability G < 1 ∧
      ∀ p : V → ℝ, (∀ i, p i ∈ Set.Icc 0 1) →
        ∀ t, expectedInfected G b d p t ≤ Fintype.card V * (1 - d + b * vulnerability G) ^ t := by
  sorry

/-- **Section 3.2** (`sec3.2:larger`): the larger `λ` is, the more likely a given virus is to cause an
epidemic. If `λ` is larger for `H` than for `G`, then a virus that is not extinguished on `G` lingers on
`H`, and some virus is extinguished on `G` and lingers on `H`. -/
theorem epidemic_of_larger_vulnerability {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hG : G.Connected) (hH : H.Connected)
    (h : vulnerability G < vulnerability H) :
    (∀ b ∈ Set.Ioc (0 : ℝ) 1, ∀ d ∈ Set.Ioc (0 : ℝ) 1, ¬ Extinguished G b d → Lingers H b d) ∧
      ∃ b ∈ Set.Ioc (0 : ℝ) 1, ∃ d ∈ Set.Ioc (0 : ℝ) 1, Extinguished G b d ∧ Lingers H b d := by
  sorry

/-- **Section 6.2.2** (`sec6.2.2:immunization`): deleting the nodes of `S` prevents an epidemic from breaking
out when `b λ⁽ˢ⁾ < d`: the larger the eigen-drop, the more viruses satisfy this. The graph that remains need
not be connected. -/
theorem immunization {b d : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (S : Finset V) (h : b * deletedEigenvalue (G.adjMatrix ℝ) S < d) :
    Extinguished (G.comap fun i : {i // i ∉ S} => (i : V)) b d := by
  sorry

/-- **Section 3.2** (`sec3.2:paths`): the number of paths of length `l` is, up to a factor at most the
number of nodes, `λˡ`; so `λ` is its rate of growth. -/
theorem paths (hG : G.Connected) :
    (∀ l, vulnerability G ^ l ≤ walkCount G l ∧
      (walkCount G l : ℝ) ≤ Fintype.card V * vulnerability G ^ l) ∧
    Tendsto (fun l : ℕ => (walkCount G l : ℝ) ^ (1 / (l : ℝ))) atTop (𝓝 (vulnerability G)) := by
  sorry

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
        (𝓝 (vulnerability G))) := by
  sorry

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
        deletedEigenvalue (G.adjMatrix ℝ) S := by
  sorry

/-- **Section 4** (`sec4:intuition`): a set of nodes has a higher Shield-value if its nodes have higher
eigen-scores `u(i)`, and if they are more dissimilar with each other, that is, if `A(i,j)` is smaller. The
nodes of the two sets are matched by `e`. -/
theorem shield_value_intuition (hu : IsFirstEigenvector (G.adjMatrix ℝ) u) (S T : Finset V)
    (e : S ≃ T) (hscore : ∀ i : S, u (e i) ≤ u i)
    (hadj : ∀ i j : S, G.adjMatrix ℝ i.1 j.1 ≤ G.adjMatrix ℝ (e i).1 (e j).1) :
    shieldValue (G.adjMatrix ℝ) u T ≤ shieldValue (G.adjMatrix ℝ) u S := by
  sorry

end ShieldValue

section Algorithms

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- What the programs assume of the computation of eigenvalues exists for every connected graph. -/
theorem nonempty_eigenSolver (hG : G.Connected) : Nonempty (EigenSolver G) := by
  sorry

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
        ((comEigs n k).run E).2 ≤ (3 * c + 1) * (n.choose k * G.edgeFinset.card) := by
  sorry

/-- **Section 5.1** (`sec5.1:com-eval-cost`): Com-Eval returns `k` nodes with the highest Shield-value,
and takes `O(C(n,k) k²)` once `λ` and `u` are computed. -/
theorem com_eval (E : EigenSolver G) {k : ℕ} (hk : k ≤ n) :
    let S := ((comEval (G.adjMatrix ℝ) k).run E).1.toFinset
    S.card = k ∧
      (∀ T : Finset (Fin n), T.card = k →
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) T ≤ shieldValue (G.adjMatrix ℝ) (E.vector ∅) S) ∧
      (1 ≤ k → ((comEval (G.adjMatrix ℝ) k).run E).2 ≤ E.ops ∅ + 14 * (n.choose k * k ^ 2)) := by
  sorry

/-- **Footnote 2** (`fn2`): Com-Eigs does not always solve Problem 3, the choice of `k` nodes with the
highest Shield-value of equation (2). On some connected graph, Com-Eigs and Com-Eval return nodes
with different Shield-values and different eigen-drops. -/
theorem com_eigs_not_com_eval :
    ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧ k ≤ n ∧
      ∀ E : EigenSolver G,
        let S := ((comEigs n k).run E).1.toFinset
        let T := ((comEval (G.adjMatrix ℝ) k).run E).1.toFinset
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) S < shieldValue (G.adjMatrix ℝ) (E.vector ∅) T ∧
          eigenDrop (G.adjMatrix ℝ) T < eigenDrop (G.adjMatrix ℝ) S := by
  sorry

/-- **Section 5.2, Algorithm 1** (`alg:1`): NetShield returns `k` different nodes, and each of them, when
it is selected, is a node that gives, with the nodes selected before it, the highest Shield-value. The
list has the last selected node first. -/
theorem net_shield (hG : G.Connected) (E : EigenSolver G) {k : ℕ} (hk : k ≤ n) :
    let L := ((netShield (G.adjMatrix ℝ) k).run E).1
    L.length = k ∧ L.Nodup ∧
      ∀ L₁ j L₂, L = L₁ ++ j :: L₂ → ∀ i ∉ L₂,
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) (insert i L₂.toFinset) ≤
          shieldValue (G.adjMatrix ℝ) (E.vector ∅) (insert j L₂.toFinset) := by
  sorry

/-- **Sections 6.3 and 8** (`sec8:linear`): the cost of NetShield is that of `λ` and `u`, and
`O(n k² + n)` for the selection. If computing `λ` and `u` takes a time linear in the numbers of nodes and
edges, then for a fixed `k`, and a connected graph with at least two nodes, the cost is at most linear in
the number of edges. -/
theorem net_shield_cost (E : EigenSolver G) (k : ℕ) :
    ((netShield (G.adjMatrix ℝ) k).run E).2 ≤ E.ops ∅ + 6 * (n * k ^ 2 + n) ∧
      ∀ c : ℕ, 2 ≤ n → G.Connected → E.ops ∅ ≤ c * (n + G.edgeFinset.card) →
        ((netShield (G.adjMatrix ℝ) k).run E).2 ≤ (3 * c + 12 * (k ^ 2 + 1)) * G.edgeFinset.card := by
  sorry

/-- **Sections 1, 6.2.2 and 8** (`sec8:optimal`): NetShield does not always find the set of `k` nodes with the
highest Shield-value, already on a path of five nodes with `k = 2`. -/
theorem net_shield_not_optimal (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hG : G = SimpleGraph.pathGraph 5) (E : EigenSolver G) :
    ∃ T : Finset (Fin 5), T.card = 2 ∧
      shieldValue (G.adjMatrix ℝ) (E.vector ∅) ((netShield (G.adjMatrix ℝ) 2).run E).1.toFinset <
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) T := by
  sorry

end Algorithms

end Tong2010Challenge
