module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Tong2010/Challenge.lean`. This module imports exactly what the Challenge imports, which is
only Mathlib. -/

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
