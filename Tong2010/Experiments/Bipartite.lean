module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Basic.Real.Basic

/-! # The matrix of a bipartite graph (Section 6.1)

The paper represents the bipartite graph of users and movies by the block matrix with zero blocks on the
diagonal, and the blocks `B` and `B'`. -/

@[expose] public section

open Matrix SimpleGraph

namespace Tong2010

/-- **Section 6.1** (`sec6.1:bipartite`): for a matrix `B` with entries `0` and `1` between two sets of
nodes, `[0 B; B' 0]` is the adjacency matrix of a bipartite graph on the two sets. -/
theorem bipartite_matrix {M N : Type*} [DecidableEq M] [DecidableEq N] (B : Matrix M N ℝ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) :
    ∃ (G : SimpleGraph (M ⊕ N)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ G.adjMatrix ℝ = fromBlocks 0 B Bᵀ 0 := by
  classical
  let G : SimpleGraph (M ⊕ N) :=
    { Adj := fun a b => match a, b with
        | .inl i, .inr j => B i j = 1
        | .inr j, .inl i => B i j = 1
        | _, _ => False
      symm := ⟨fun a b h => by rcases a with a | a <;> rcases b with b | b <;> exact h⟩
      loopless := ⟨fun a h => by rcases a with a | a <;> exact h⟩ }
  refine ⟨G, Classical.decRel _, ⟨Coloring.mk (fun a => if a.isLeft then 0 else 1) fun {a b} h => ?_⟩, ?_⟩
  · rcases a with a | a <;> rcases b with b | b
    · exact h.elim
    · simp
    · simp
    · exact h.elim
  · ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [adjMatrix_apply, G]
    · rcases hB a b with h | h <;> simp [adjMatrix_apply, G, h]
    · rcases hB b a with h | h <;> simp [adjMatrix_apply, G, h]
    · simp [adjMatrix_apply, G]

end Tong2010
