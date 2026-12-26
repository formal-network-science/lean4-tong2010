module

public import Tong2010.NetShield.Programs
public import Tong2010.ShieldValue.Approximation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Com-Eigs and Com-Eval (Section 5.1)

The two exhaustive searches over the subsets of `k` nodes: what they return, and their costs. -/

@[expose] public section

open Matrix SimpleGraph

namespace Tong2010

open Prog

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- What the programs assume of the computation of eigenvalues exists for every connected graph. -/
theorem nonempty_eigenSolver (hG : G.Connected) : Nonempty (EigenSolver G) := by
  obtain ⟨u, hu, -⟩ := exists_isFirstEigenvector hG
  exact ⟨⟨deletedEigenvalue (G.adjMatrix ℝ), fun _ => u, fun _ => 0, fun _ => rfl, hu⟩⟩

theorem value_empty (E : EigenSolver G) : E.value ∅ = firstEigenvalue (G.adjMatrix ℝ) := by
  rw [E.value_eq, ← firstEigenvalue_sub_incidentPart adjMatrix_nonneg]
  congr 1
  ext i j
  rw [sub_incidentPart_apply]; simp

section Subsets

theorem mem_subsets {k : ℕ} {S : List (Fin n)} (hS : S ∈ subsets n k) :
    S.Nodup ∧ S.length = k ∧ S.toFinset.card = k := by
  obtain ⟨h1, h2⟩ := List.mem_sublistsLen.1 hS
  have h3 := h1.nodup (List.nodup_finRange n)
  exact ⟨h3, h2, by rw [List.toFinset_card_of_nodup h3, h2]⟩

theorem exists_mem_subsets (T : Finset (Fin n)) : ∃ S ∈ subsets n T.card, S.toFinset = T := by
  have h : ((List.finRange n).filter (· ∈ T)).toFinset = T := by ext i; simp
  refine ⟨(List.finRange n).filter (· ∈ T), List.mem_sublistsLen.2 ⟨List.filter_sublist, ?_⟩, h⟩
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), h]

theorem length_subsets (k : ℕ) : (subsets n k).length = n.choose k := by
  rw [subsets, List.length_sublistsLen, List.length_finRange]

theorem subsets_ne_nil {k : ℕ} (hk : k ≤ n) : subsets n k ≠ [] := fun h => by
  have := length_subsets (n := n) k
  rw [h, List.length_nil] at this
  exact (Nat.choose_pos hk).ne this

end Subsets

section ComEigs

/-- **Footnote 3** (`fn3`): after the deletion of nodes, the graph has at most the edges that it had. -/
theorem card_edgeSet_induce_le (S : Finset (Fin n)) :
    Nat.card (G.induce (Sᶜ : Set (Fin n))).edgeSet ≤ G.edgeFinset.card := by
  rw [← card_edgeSet, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ (SimpleGraph.Embedding.induce _).mapEdgeSet.injective

/-- A connected graph with at least two nodes has at most twice as many nodes as edges. -/
theorem card_le_two_mul (hn : 2 ≤ n) (hG : G.Connected) : n ≤ 2 * G.edgeFinset.card := by
  have h := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, card_edgeSet] at h
  omega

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
  intro S
  obtain ⟨h1, h2⟩ := argmin_spec E (fun S : List (Fin n) => eigs S.toFinset fun x _ => ret x) []
    (subsets_ne_nil hk)
  have hmin (T : Finset (Fin n)) (hT : T.card = k) :
      deletedEigenvalue (G.adjMatrix ℝ) S ≤ deletedEigenvalue (G.adjMatrix ℝ) T := by
    subst hT
    obtain ⟨L, hL, rfl⟩ := exists_mem_subsets T
    have := h2 L hL
    simp only [val_eigs, val_ret, E.value_eq] at this
    exact this
  refine ⟨(mem_subsets h1).2.2, fun T hT => ⟨hmin T hT, sub_le_sub_left (hmin T hT) _⟩, ?_⟩
  intro c hn hG hc
  have hn2 := card_le_two_mul hn hG
  have hcost : (comEigs n k).cost E ≤
      ((subsets n k).map fun S => E.ops S.toFinset + 1).sum := by
    have h := cost_argmin_le E (fun S : List (Fin n) => eigs S.toFinset fun x _ => ret x) []
      (subsets n k)
    simp only [cost_eigs, cost_ret, zero_add] at h
    exact h
  refine hcost.trans ?_
  have hterm : ∀ x ∈ (subsets n k).map fun S => E.ops S.toFinset + 1,
      x ≤ (3 * c + 1) * G.edgeFinset.card := by
    intro x hx
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
    have h3 : L.toFinsetᶜ.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have h4 := card_edgeSet_induce_le (G := G) L.toFinset
    have h5 : L.toFinsetᶜ.card + Nat.card (G.induce (L.toFinsetᶜ : Set (Fin n))).edgeSet ≤
        3 * G.edgeFinset.card := by omega
    have h6 := (hc L.toFinset (mem_subsets hL).2.2).trans (Nat.mul_le_mul_left c h5)
    calc E.ops L.toFinset + 1 ≤ c * (3 * G.edgeFinset.card) + G.edgeFinset.card := by omega
      _ = _ := by ring
  refine (List.sum_le_length_nsmul _ _ hterm).trans_eq ?_
  rw [List.length_map, length_subsets, smul_eq_mul]
  ring

end ComEigs

section ComEval

theorem val_evalShieldValue (E : EigenSolver G) {A : Matrix (Fin n) (Fin n) ℝ} {u : Fin n → ℝ}
    {S : List (Fin n)} (hS : S.Nodup) :
    (evalShieldValue A (firstEigenvalue A) u S).val E = shieldValue A u S.toFinset := by
  rw [shieldValue, List.sum_toFinset _ hS, List.sum_toFinset _ hS]
  simp only [evalShieldValue, val_const, val_bind, val_sum, val_mul, val_ret, val_sub,
    List.sum_toFinset _ hS]
  congr 2
  exact List.map_congr_left fun i _ => by push_cast; ring

theorem cost_evalShieldValue (E : EigenSolver G) (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (u : Fin n → ℝ)
    (S : List (Fin n)) :
    (evalShieldValue A lam u S).cost E = 3 * S.length ^ 2 + 6 * S.length + 4 := by
  simp only [evalShieldValue, cost_const, cost_bind, cost_sub, cost_ret]
  rw [cost_sum_const E (c := 3) _ (fun i => by simp),
    cost_sum_const E (c := 1 + S.length * 3) _ fun i => by
      rw [cost_sum_const E (c := 2) _ fun j => by simp]]
  ring

/-- **Section 5.1** (`sec5.1:com-eval-cost`): Com-Eval returns `k` nodes with the highest Shield-value,
and takes `O(C(n,k) k²)` once `λ` and `u` are computed. -/
theorem com_eval (E : EigenSolver G) {k : ℕ} (hk : k ≤ n) :
    let S := ((comEval (G.adjMatrix ℝ) k).run E).1.toFinset
    S.card = k ∧
      (∀ T : Finset (Fin n), T.card = k →
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) T ≤ shieldValue (G.adjMatrix ℝ) (E.vector ∅) S) ∧
      (1 ≤ k → ((comEval (G.adjMatrix ℝ) k).run E).2 ≤ E.ops ∅ + 14 * (n.choose k * k ^ 2)) := by
  intro S
  have hval := value_empty E
  obtain ⟨h1, h2⟩ := argmax_spec E (evalShieldValue (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅)) []
    (subsets_ne_nil hk)
  refine ⟨(mem_subsets h1).2.2, fun T hT => ?_, fun hk1 => ?_⟩
  · subst hT
    obtain ⟨L, hL, rfl⟩ := exists_mem_subsets T
    have := h2 L hL
    rw [hval, val_evalShieldValue E (mem_subsets hL).1,
      val_evalShieldValue E (hval ▸ (mem_subsets h1).1)] at this
    rw [← hval] at this
    exact this
  · have hcost : (comEval (G.adjMatrix ℝ) k).cost E ≤ ((subsets n k).map fun S =>
        (evalShieldValue (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅) S).cost E + 1).sum + E.ops ∅ := by
      rw [comEval, cost_eigs]
      exact Nat.add_le_add_right (cost_argmax_le E _ [] (subsets n k)) _
    refine hcost.trans ?_
    rw [add_comm]
    refine Nat.add_le_add_left ?_ _
    have hterm : ∀ x ∈ (subsets n k).map fun S =>
        (evalShieldValue (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅) S).cost E + 1, x ≤ 14 * k ^ 2 := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
      rw [cost_evalShieldValue, (mem_subsets hL).2.1]
      nlinarith
    refine (List.sum_le_length_nsmul _ _ hterm).trans_eq ?_
    rw [List.length_map, length_subsets, smul_eq_mul]
    ring

end ComEval

end Tong2010
