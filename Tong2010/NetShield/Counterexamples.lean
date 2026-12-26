module

public import Tong2010.NetShield.Greedy

/-! # What the algorithms do not find

NetShield does not always find the `k` nodes with the highest Shield-value (the abstract, Sections 1, 6.2.2
and 8): the path on five nodes, with `k = 2`. Com-Eigs, which maximizes the eigen-drop, does not always find
them either (footnote 2 and Section 5.1): a tree on seven nodes, with `k = 1`. -/

@[expose] public section

open Matrix SimpleGraph

namespace Tong2010

/-- A positive eigenvector is a multiple of the first eigenvector, and its eigenvalue is `λ`. -/
theorem IsFirstEigenvector.eq_smul {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V → ℝ} (hG : G.Connected)
    (hu : IsFirstEigenvector (G.adjMatrix ℝ) u) {w : V → ℝ} (hw : ∀ i, 0 < w i) {μ : ℝ}
    (h : G.adjMatrix ℝ *ᵥ w = μ • w) :
    firstEigenvalue (G.adjMatrix ℝ) = μ ∧ ∃ c : ℝ, 0 < c ∧ u = c • w := by
  have hw0 : w ≠ 0 := fun h0 => by
    obtain ⟨i⟩ := hG.nonempty
    exact (hw i).ne' (congrFun h0 i)
  obtain ⟨h1, c, hc, rfl⟩ := hG.isIrreducible_adjMatrix.eigenvector_eq_smul (hu.pos hG) hu.mulVec_eq'
    (fun i => (hw i).le) hw0 h
  exact ⟨by rw [firstEigenvalue_eq adjMatrix_nonneg, h1], c⁻¹, inv_pos.2 hc, by
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

/-- The Shield-value of two nodes. -/
theorem shieldValue_pair {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V → ℝ) {i j : V} (hij : i ≠ j) :
    shieldValue (G.adjMatrix ℝ) u {i, j} = 2 * firstEigenvalue (G.adjMatrix ℝ) * (u i ^ 2 + u j ^ 2) -
      2 * (G.adjMatrix ℝ i j * (u i * u j)) := by
  simp only [shieldValue, Finset.sum_pair hij, adjMatrix_apply, G.irrefl, ite_false, G.adj_comm j i]
  ring

section Path

/-- The eigenvector of the path on five nodes, for the eigenvalue `√3`. -/
noncomputable def pathVector : Fin 5 → ℝ := ![1, √3, 2, √3, 1]

theorem pathVector_pos (i : Fin 5) : 0 < pathVector i := by
  have : 0 < √(3 : ℝ) := by positivity
  fin_cases i <;> simp [pathVector, this]

theorem path_mulVec (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hG : G = pathGraph 5) :
    G.adjMatrix ℝ *ᵥ pathVector = √3 • pathVector := by
  have h3 : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  subst hG
  ext i
  simp only [mulVec, dotProduct, adjMatrix_apply, pathGraph_adj, Fin.sum_univ_five, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp [pathVector] <;> linarith

/-- **Sections 1, 6.2.2 and 8** (`sec8:optimal`): NetShield does not always find the set of `k` nodes with
the highest Shield-value. On the path of five nodes, with `k = 2`, it selects the center first, and every
pair with the center has a lower Shield-value than the two neighbors of the center. -/
theorem net_shield_not_optimal (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hG : G = pathGraph 5)
    (E : EigenSolver G) :
    ∃ T : Finset (Fin 5), T.card = 2 ∧
      shieldValue (G.adjMatrix ℝ) (E.vector ∅) ((netShield (G.adjMatrix ℝ) 2).run E).1.toFinset <
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) T := by
  have hconn : G.Connected := hG ▸ connected_pathGraph_add_one 4
  have hadj (i j : Fin 5) : G.adjMatrix ℝ i j =
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := by
    subst hG
    simp [adjMatrix_apply, pathGraph_adj]
  obtain ⟨hlam, c, hc, hu⟩ := E.vector_spec.eq_smul hconn pathVector_pos (path_mulVec G hG)
  obtain ⟨hlen, hnd, hgreedy⟩ := net_shield E (k := 2) (by norm_num)
  set L := ((netShield (G.adjMatrix ℝ) 2).run E).1
  obtain ⟨i, j, hL⟩ := List.length_eq_two.1 hlen
  have hs : 0 < √(3 : ℝ) := by positivity
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : √(3 : ℝ) < 2 := by nlinarith
  have hu' (i : Fin 5) : E.vector ∅ i = c * pathVector i := by rw [hu]; rfl
  -- The first selected node is the center.
  have hj : j = 2 := by
    have h := hgreedy [i] j [] (by simp [hL]) 2 (by simp)
    simp only [List.toFinset_nil, insert_empty_eq] at h
    rw [shieldValue_singleton_le_iff hconn E.vector_spec, hu', hu', mul_le_mul_iff_right₀ hc] at h
    by_contra hne
    fin_cases j <;> simp [pathVector] at h hne <;> linarith
  subst hj
  have hi : i ≠ 2 := by
    rw [hL] at hnd
    simpa using hnd
  refine ⟨{1, 3}, by decide, ?_⟩
  have hLs : L.toFinset = {i, 2} := by rw [hL]; simp
  have hc2 : 0 < c ^ 2 * √3 := by positivity
  have h1 : shieldValue (G.adjMatrix ℝ) (E.vector ∅) {i, 2} = 10 * (c ^ 2 * √3) := by
    rw [shieldValue_pair _ hi, hlam, hadj, hu', hu']
    fin_cases i
    · simp [pathVector]; ring
    · simp [pathVector]; linear_combination 2 * √3 * c ^ 2 * h3
    · exact absurd rfl hi
    · simp [pathVector]; linear_combination 2 * √3 * c ^ 2 * h3
    · simp [pathVector]; ring
  have h2 : shieldValue (G.adjMatrix ℝ) (E.vector ∅) {1, 3} = 12 * (c ^ 2 * √3) := by
    rw [shieldValue_pair _ (by decide), hlam, hadj, hu', hu']
    simp [pathVector]; linear_combination 4 * √3 * c ^ 2 * h3
  rw [hLs, h1, h2]
  linarith

end Path

section Tree

/-- The tree on seven nodes with edges `03`, `13`, `14`, `24`, `25` and `26`. -/
def tree : SimpleGraph (Fin 7) where
  Adj i j := (i, j) ∈ [((0 : Fin 7), (3 : Fin 7)), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6)] ∨
    (j, i) ∈ [((0 : Fin 7), (3 : Fin 7)), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6)]
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by revert i; decide⟩

instance : DecidableRel tree.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem tree_connected : tree.Connected := by
  have h {i j : Fin 7} (h : tree.Adj i j) : tree.Reachable i j := h.reachable
  have h3 : tree.Reachable 1 3 := h (by decide)
  have h4 : tree.Reachable 1 4 := h (by decide)
  have h2 : tree.Reachable 1 2 := h4.trans (h (by decide))
  refine connected_iff_exists_forall_reachable _ |>.2 ⟨1, fun i => ?_⟩
  fin_cases i
  exacts [h3.trans (h (by decide)), .refl _, h2, h3, h4, h2.trans (h (by decide)),
    h2.trans (h (by decide))]

/-- The first eigenvalue of the tree: `λ² = 2 + √3`. -/
noncomputable def treeValue : ℝ := √(2 + √3)

noncomputable def treeVector : Fin 7 → ℝ :=
  ![1, 1 + √3, 2 + √3, treeValue, √3 * treeValue, treeValue, treeValue]

theorem treeValue_pos : 0 < treeValue := Real.sqrt_pos.2 (by positivity)

theorem treeValue_sq : treeValue * treeValue = 2 + √3 := Real.mul_self_sqrt (by positivity)

theorem treeVector_pos (i : Fin 7) : 0 < treeVector i := by
  have h1 := treeValue_pos
  have h2 : 0 < √(3 : ℝ) := by positivity
  fin_cases i <;> simp [treeVector] <;> positivity

/-- The adjacency matrix of the tree applied to a vector. -/
theorem tree_mulVec_apply (x : Fin 7 → ℝ) :
    tree.adjMatrix ℝ *ᵥ x = ![x 3, x 3 + x 4, x 4 + x 5 + x 6, x 0 + x 1, x 1 + x 2, x 2, x 2] := by
  have h (i j : Fin 7) (p : Prop) [Decidable p] (hp : tree.Adj i j ↔ p) :
      tree.adjMatrix ℝ i j = if p then 1 else 0 := by simp [adjMatrix_apply, hp]
  ext i
  simp only [mulVec, dotProduct, adjMatrix_apply, Fin.sum_univ_seven]
  fin_cases i <;> simp [tree]

theorem tree_mulVec : tree.adjMatrix ℝ *ᵥ treeVector = treeValue • treeVector := by
  have h1 := treeValue_sq
  have h2 : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [tree_mulVec_apply]
  ext i
  fin_cases i <;> simp [treeVector] <;> nlinarith

/-- The matrix without node `4` has a first eigenvalue at most `10/7`: without this node, the tree is two
stars with two leaves. -/
theorem tree_deleted_four : deletedEigenvalue (tree.adjMatrix ℝ) {4} ≤ 10 / 7 := by
  have hZ (i j : Fin 7) : 0 ≤ (tree.adjMatrix ℝ - incidentPart (tree.adjMatrix ℝ) {4}) i j := by
    rw [sub_incidentPart_apply]; split_ifs
    exacts [le_rfl, adjMatrix_nonneg i j]
  rw [← firstEigenvalue_sub_incidentPart adjMatrix_nonneg, firstEigenvalue_eq hZ]
  refine perronRoot_le_of_mulVec_le_smul hZ (v := ![1, 1, 7 / 5, 7 / 5, 1, 1, 1])
    (fun i => by fin_cases i <;> norm_num) (by norm_num) fun i => ?_
  simp only [mulVec, dotProduct, sub_incidentPart_apply, adjMatrix_apply, Fin.sum_univ_seven]
  fin_cases i <;> simp [tree] <;> norm_num

/-- The matrix without node `2` has a first eigenvalue at least `3/2`: without this node, the tree has a
path on four nodes. -/
theorem tree_deleted_two : 3 / 2 ≤ deletedEigenvalue (tree.adjMatrix ℝ) {2} := by
  have hZ (i j : Fin 7) : 0 ≤ (tree.adjMatrix ℝ - incidentPart (tree.adjMatrix ℝ) {2}) i j := by
    rw [sub_incidentPart_apply]; split_ifs
    exacts [le_rfl, adjMatrix_nonneg i j]
  rw [← firstEigenvalue_sub_incidentPart adjMatrix_nonneg, firstEigenvalue_eq hZ]
  refine le_perronRoot_of_smul_le_mulVec hZ (u := ![2, 3, 0, 3, 2, 0, 0])
    (fun i => by fin_cases i <;> norm_num) (fun h => by simpa using congrFun h 0) (by norm_num)
    fun i => ?_
  simp only [mulVec, dotProduct, sub_incidentPart_apply, adjMatrix_apply, Fin.sum_univ_seven]
  fin_cases i <;> simp [tree] <;> norm_num

/-- **Footnote 2** (`fn2`): Com-Eigs does not always solve Problem 3, the choice of `k` nodes with the
highest Shield-value of equation (2). It does if the Shield-value is taken to be the eigen-drop (`com_eigs`).
On the tree, with `k = 1`, Com-Eval returns the node `2`, which has the highest eigen-score, but the deletion
of the node `4` has a larger eigen-drop. -/
theorem com_eigs_not_com_eval :
    ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧ k ≤ n ∧
      ∀ E : EigenSolver G,
        let S := ((comEigs n k).run E).1.toFinset
        let T := ((comEval (G.adjMatrix ℝ) k).run E).1.toFinset
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) S < shieldValue (G.adjMatrix ℝ) (E.vector ∅) T ∧
          eigenDrop (G.adjMatrix ℝ) T < eigenDrop (G.adjMatrix ℝ) S := by
  refine ⟨7, 1, tree, inferInstance, tree_connected, by norm_num, fun E => ?_⟩
  intro S T
  obtain ⟨hS1, hS2, -⟩ := com_eigs E (k := 1) (by norm_num)
  obtain ⟨hT1, hT2, -⟩ := com_eval E (k := 1) (by norm_num)
  change S.card = 1 at hS1
  change T.card = 1 at hT1
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hS1
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hT1
  obtain ⟨-, c, hc, hu⟩ := E.vector_spec.eq_smul tree_connected treeVector_pos tree_mulVec
  have hu' (i : Fin 7) : E.vector ∅ i = c * treeVector i := by rw [hu]; rfl
  -- The node `2` has the highest eigen-score.
  have hlt {i : Fin 7} (hi : i ≠ 2) : treeVector i < treeVector 2 := by
    have h1 := treeValue_sq
    have h2 : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3 : 0 < √(3 : ℝ) := by positivity
    have h4 := treeValue_pos
    have h5 : √(3 : ℝ) < 2 := by nlinarith
    have h6 : treeValue < 2 := by nlinarith
    have h7 : 1 < √(3 : ℝ) := by nlinarith
    have h8 : √3 * treeValue < 2 + √3 := by nlinarith
    fin_cases i <;> simp [treeVector] at hi ⊢ <;> linarith
  have hsv {i j : Fin 7} (h : treeVector i < treeVector j) :
      shieldValue (tree.adjMatrix ℝ) (E.vector ∅) {i} <
        shieldValue (tree.adjMatrix ℝ) (E.vector ∅) {j} := by
    refine not_le.1 fun h' => ?_
    rw [shieldValue_singleton_le_iff tree_connected E.vector_spec, hu', hu',
      mul_le_mul_iff_right₀ hc] at h'
    exact absurd h (not_lt.2 h')
  have ht2 : t = 2 := by
    by_contra hne
    have h : shieldValue (tree.adjMatrix ℝ) (E.vector ∅) {2} ≤
      shieldValue (tree.adjMatrix ℝ) (E.vector ∅) T := hT2 {2} (by simp)
    rw [ht] at h
    exact absurd (hsv (hlt hne)) (not_lt.2 h)
  subst ht2
  have hdrop : deletedEigenvalue (tree.adjMatrix ℝ) S < deletedEigenvalue (tree.adjMatrix ℝ) {2} :=
    ((hS2 {4} (by simp)).1.trans tree_deleted_four).trans_lt
      ((by norm_num : (10 / 7 : ℝ) < 3 / 2).trans_le tree_deleted_two)
  have hs2 : s ≠ 2 := by
    rintro rfl
    rw [hs] at hdrop
    exact lt_irrefl _ hdrop
  rw [ht]
  refine ⟨?_, sub_lt_sub_left hdrop _⟩
  rw [hs]
  exact hsv (hlt hs2)

end Tree

end Tong2010
