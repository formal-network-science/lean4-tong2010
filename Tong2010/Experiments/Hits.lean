module

public import Tong2010.External.Kleinberg1999.Iterate
public import Tong2010.NetShield.Counterexamples

/-! # Eigs and HITS (Section 6.2.2, footnote 7)

"For the un-directed graph which we focus on in this paper, 'Eigs' is equivalent to 'HITS'." On a connected
graph that is not bipartite, the authority weights and the hub weights of HITS both converge to the
eigenvector `u`, with which the method "Eigs" ranks the nodes. On a bipartite graph they need not rank the nodes
as `u` does, however many rounds HITS makes. -/

@[expose] public section

open Matrix SimpleGraph Filter Topology External.Kleinberg1999

namespace Tong2010

/-- **Footnote 7** (`fn7`) for a graph that is not bipartite: the weights of HITS converge to the
eigen-scores. -/
theorem hits_eq_eigs {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hb : ¬ G.IsBipartite) {u : V → ℝ}
    (hu : IsFirstEigenvector (G.adjMatrix ℝ) u) :
    Tendsto (fun k => (iterate (G.adjMatrix ℝ) k).1) atTop (𝓝 u) ∧
      Tendsto (fun k => (iterate (G.adjMatrix ℝ) k).2) atTop (𝓝 u) :=
  tendsto_iterate hG hb (hu.pos hG) hu.sum_sq hu.mulVec_eq'

/-- The tree on seven nodes with edges `03`, `04`, `12`, `13`, `14`, `15` and `16`. -/
def hitsGraph : SimpleGraph (Fin 7) where
  Adj i j := (i, j) ∈ [((0 : Fin 7), (3 : Fin 7)), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)] ∨
    (j, i) ∈ [((0 : Fin 7), (3 : Fin 7)), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by revert i; decide⟩

instance : DecidableRel hitsGraph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem hitsGraph_connected : hitsGraph.Connected := by
  have h {i j : Fin 7} (h : hitsGraph.Adj i j) : hitsGraph.Reachable i j := h.reachable
  have h3 : hitsGraph.Reachable 1 3 := h (by decide)
  refine connected_iff_exists_forall_reachable _ |>.2 ⟨1, fun i => ?_⟩
  fin_cases i
  exacts [h3.trans (h (by decide)), .refl _, h (by decide), h3, h (by decide), h (by decide),
    h (by decide)]

theorem hitsGraph_mulVec (x : Fin 7 → ℝ) :
    hitsGraph.adjMatrix ℝ *ᵥ x =
      ![x 3 + x 4, x 2 + x 3 + x 4 + x 5 + x 6, x 1, x 0 + x 1, x 0 + x 1, x 1, x 1] := by
  ext i
  simp only [mulVec, dotProduct, adjMatrix_apply, Fin.sum_univ_seven]
  fin_cases i <;> simp [hitsGraph]

/-- The numbers of paths of odd length from each node. -/
theorem hitsGraph_pow_odd (k : ℕ) : hitsGraph.adjMatrix ℝ ^ (2 * k + 1) *ᵥ 1 =
    ![(12 * 6 ^ k - 2) / 5, (24 * 6 ^ k + 1) / 5, (6 * 6 ^ k - 1) / 5, (9 * 6 ^ k + 1) / 5,
      (9 * 6 ^ k + 1) / 5, (6 * 6 ^ k - 1) / 5, (6 * 6 ^ k - 1) / 5] := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, pow_one, hitsGraph_mulVec]
    ext i
    fin_cases i <;> norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, pow_succ', pow_succ', ← mulVec_mulVec,
      ← mulVec_mulVec, ih, hitsGraph_mulVec, hitsGraph_mulVec]
    ext i
    fin_cases i <;> simp <;> ring

/-- The numbers of paths of even length from each node. -/
theorem hitsGraph_pow_even (k : ℕ) : hitsGraph.adjMatrix ℝ ^ (2 * k + 2) *ᵥ 1 =
    ![(18 * 6 ^ k + 2) / 5, (36 * 6 ^ k - 1) / 5, (24 * 6 ^ k + 1) / 5, (36 * 6 ^ k - 1) / 5,
      (36 * 6 ^ k - 1) / 5, (24 * 6 ^ k + 1) / 5, (24 * 6 ^ k + 1) / 5] := by
  rw [pow_succ' _ (2 * k + 1), ← mulVec_mulVec, hitsGraph_pow_odd, hitsGraph_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

/-- The normalization multiplies a vector that is not `0` by a positive number. -/
theorem exists_normalize_eq {V : Type*} [Fintype V] {x : V → ℝ} {i : V} (hx : x i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, normalize x j = c * x j := by
  have h : 0 < ∑ i, x i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, by positivity⟩
  exact ⟨_, inv_pos.2 (Real.sqrt_pos.2 h), fun j => rfl⟩

/-- **Footnote 7** (`fn7:bipartite`): Eigs is not equivalent to HITS on every undirected graph. On the
tree, `u(0) < u(3) < u(1)`; but from the second round on, the authority weight of the node `0` is larger
than that of the node `3`, and after every round the nodes `1` and `3` have the same hub weight. -/
theorem hits_ne_eigs :
    hitsGraph.Connected ∧ ∀ u, IsFirstEigenvector (hitsGraph.adjMatrix ℝ) u →
      u 0 < u 3 ∧ u 3 < u 1 ∧
      (∀ k, (iterate (hitsGraph.adjMatrix ℝ) (k + 2)).1 3 <
        (iterate (hitsGraph.adjMatrix ℝ) (k + 2)).1 0) ∧
      ∀ k, (iterate (hitsGraph.adjMatrix ℝ) k).2 1 = (iterate (hitsGraph.adjMatrix ℝ) k).2 3 := by
  refine ⟨hitsGraph_connected, fun u hu => ?_⟩
  have h6 : √(6 : ℝ) * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √(6 : ℝ) := by positivity
  obtain ⟨-, c, hc, rfl⟩ := hu.eq_smul hitsGraph_connected (μ := √6)
    (w := ![√6 / 2, √6, 1, 3 / 2, 3 / 2, 1, 1]) (fun i => by fin_cases i <;> simp) (by
      rw [hitsGraph_mulVec]
      ext i
      fin_cases i <;> simp <;> linarith)
  have h1 : √(6 : ℝ) < 3 := by nlinarith
  have h2 : 3 / 2 < √(6 : ℝ) := by nlinarith
  refine ⟨?_, ?_, fun k => ?_, fun k => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_lt_mul_of_pos_left ?_ hc
    simp; linarith
  · simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_lt_mul_of_pos_left ?_ hc
    simpa using h2
  · have hpow : (1 : ℝ) ≤ 6 ^ k := one_le_pow₀ (by norm_num)
    rw [iterate_succ hitsGraph.isSymm_adjMatrix, hitsGraph_pow_odd]
    obtain ⟨a, ha, h⟩ := exists_normalize_eq (i := 1) (x := ![(12 * 6 ^ (k + 1) - 2) / 5,
      (24 * 6 ^ (k + 1) + 1) / 5, (6 * 6 ^ (k + 1) - 1) / 5, (9 * 6 ^ (k + 1) + 1) / 5,
      (9 * 6 ^ (k + 1) + 1) / 5, (6 * 6 ^ (k + 1) - 1) / 5, (6 * 6 ^ (k + 1) - 1) / (5 : ℝ)])
      (by simp; positivity)
    simp only [h]
    refine mul_lt_mul_of_pos_left ?_ ha
    simp only [pow_succ]
    simp; linarith
  · cases k with
    | zero => simp [iterate]
    | succ k =>
      rw [iterate_succ hitsGraph.isSymm_adjMatrix, hitsGraph_pow_even]
      rfl

end Tong2010
