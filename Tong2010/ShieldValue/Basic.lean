module

public import Tong2010.Vulnerability.FirstEigenvalue

/-! # The Shield-value (Section 4)

The Shield-value `Sv(S)` of equation (2) as the quadratic form at `u` of the entries of `A` that the
deletion of `S` removes; its dependence on the eigen-scores and on the edges inside `S`; and its change
when a node joins `S`, which is the score of NetShield (Section 5.2). -/

@[expose] public section

open Matrix SimpleGraph

namespace Tong2010

variable {V : Type*} [Fintype V] [DecidableEq V]

section Matrices

variable {A : Matrix V V ℝ} {u : V → ℝ}

theorem IsFirstEigenvector.sum_mul (hu : IsFirstEigenvector A u) (i : V) :
    ∑ j, A i j * u j = firstEigenvalue A * u i := congrFun hu.mulVec_eq i

/-- `Sv(S)` is the value at `u` of the quadratic form of the entries of `A` in the rows and the columns
of `S`. -/
theorem shieldValue_eq (hs : A.IsSymm) (hu : IsFirstEigenvector A u) (S : Finset V) :
    shieldValue A u S = u ⬝ᵥ incidentPart A S *ᵥ u := by
  let c : V → ℝ := fun i => if i ∈ S then 1 else 0
  have h1 : u ⬝ᵥ incidentPart A S *ᵥ u = ∑ i, ∑ j, (c i * (A i j * u i * u j) +
      c j * (A i j * u i * u j) - c i * (c j * (A i j * u i * u j))) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [incidentPart, c, hi, hj] <;> ring
  have h2 (f : V → ℝ) : ∑ i, c i * f i = ∑ i ∈ S, f i := by
    simp [c, Finset.sum_ite_mem]
  have h3 (i : V) : ∑ j, A i j * u i * u j = firstEigenvalue A * u i ^ 2 := by
    calc ∑ j, A i j * u i * u j = u i * ∑ j, A i j * u j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hu.sum_mul]; ring
  have h4 : ∑ i, ∑ j, c i * (A i j * u i * u j) = ∑ i ∈ S, firstEigenvalue A * u i ^ 2 := by
    simp only [← Finset.mul_sum, h2, h3]
  have h5 : ∑ i, ∑ j, c j * (A i j * u i * u j) = ∑ i ∈ S, firstEigenvalue A * u i ^ 2 := by
    rw [Finset.sum_comm, ← h4]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs.apply]; ring
  have h6 : ∑ i, ∑ j, c i * (c j * (A i j * u i * u j)) = ∑ i ∈ S, ∑ j ∈ S, A i j * u i * u j := by
    simp only [← Finset.mul_sum, h2]
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h4, h5, h6, shieldValue, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Section 5.2** (`sec5.2:individual`): `v(j) = (2 λ - A(j,j)) u(j)²`, computed in steps 3 to 5 of
Algorithm 1, is the Shield-value of the single node `j`. -/
theorem shieldValue_singleton (j : V) :
    shieldValue A u {j} = (2 * firstEigenvalue A - A j j) * u j ^ 2 := by
  simp [shieldValue]; ring

/-- **Section 5.2** (`sec5.2:greedy`): the score `v(j) - 2 b(j) u(j)`, with `b = A(:,S) u(S)`, that
Algorithm 1 gives to a node `j` that is not in `S`, is the increase of the Shield-value when `j` joins
`S`. -/
theorem shieldValue_insert (hs : A.IsSymm) {S : Finset V} {j : V} (hj : j ∉ S) :
    shieldValue A u (insert j S) - shieldValue A u S =
      (2 * firstEigenvalue A - A j j) * u j ^ 2 - 2 * (∑ i ∈ S, A j i * u i) * u j := by
  have h1 : ∑ i ∈ S, A i j * u i * u j = (∑ i ∈ S, A j i * u i) * u j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hs.apply]
  have h2 : ∑ i ∈ S, A j i * u j * u i = (∑ i ∈ S, A j i * u i) * u j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [shieldValue, Finset.sum_insert hj, Finset.sum_add_distrib, h1, h2]
  ring

/-- Part of a row pairs with `u` to at most the eigenvalue. -/
theorem sum_mul_le (hA : ∀ i j, 0 ≤ A i j) (hu : IsFirstEigenvector A u) (S : Finset V) (j : V) :
    ∑ i ∈ S, A j i * u i ≤ firstEigenvalue A * u j := by
  rw [← hu.sum_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    fun i _ _ => mul_nonneg (hA j i) (hu.nonneg i)

end Matrices

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u : V → ℝ}

/-- For a graph, the score of a node that is not selected is nonnegative. So the score `-1` that Algorithm
1 gives to the selected nodes excludes them (`sec5.2:exclude`). -/
theorem score_nonneg (hu : IsFirstEigenvector (G.adjMatrix ℝ) u) (S : Finset V) (j : V) :
    0 ≤ (2 * firstEigenvalue (G.adjMatrix ℝ) - G.adjMatrix ℝ j j) * u j ^ 2 -
      2 * (∑ i ∈ S, G.adjMatrix ℝ j i * u i) * u j := by
  have h := mul_le_mul_of_nonneg_right (sum_mul_le adjMatrix_nonneg hu S j) (hu.nonneg j)
  have h0 : G.adjMatrix ℝ j j = 0 := by simp
  rw [h0]
  nlinarith

/-- **Section 6.2.2** (`sec6.2.2:individual`): the ranking of the nodes by `u`, the method "Eigs", is the
ranking by the Shield-values of the single nodes. -/
theorem shieldValue_singleton_le_iff [Nontrivial V] (hG : G.Connected)
    (hu : IsFirstEigenvector (G.adjMatrix ℝ) u) (i j : V) :
    shieldValue (G.adjMatrix ℝ) u {i} ≤ shieldValue (G.adjMatrix ℝ) u {j} ↔ u i ≤ u j := by
  have hpos : 0 < firstEigenvalue (G.adjMatrix ℝ) := vulnerability_pos hG
  have h0 (j : V) : G.adjMatrix ℝ j j = 0 := by simp
  rw [shieldValue_singleton, shieldValue_singleton, h0, h0, sub_zero,
    mul_le_mul_iff_right₀ (by linarith), sq_le_sq₀ (hu.nonneg i) (hu.nonneg j)]

/-- **Section 4** (`sec4:intuition`): a set of nodes has a higher Shield-value if its nodes have higher
eigen-scores `u(i)`, and if they are more dissimilar with each other, that is, if `A(i,j)` is smaller. -/
theorem shield_value_intuition (hu : IsFirstEigenvector (G.adjMatrix ℝ) u) (S T : Finset V)
    (e : S ≃ T) (hscore : ∀ i : S, u (e i) ≤ u i)
    (hadj : ∀ i j : S, G.adjMatrix ℝ i.1 j.1 ≤ G.adjMatrix ℝ (e i).1 (e j).1) :
    shieldValue (G.adjMatrix ℝ) u T ≤ shieldValue (G.adjMatrix ℝ) u S := by
  set A := G.adjMatrix ℝ with hA
  set r := firstEigenvalue A with hr
  have hr0 : 0 ≤ r := firstEigenvalue_nonneg adjMatrix_nonneg
  have hA0 : ∀ i j, 0 ≤ A i j := adjMatrix_nonneg
  have hT : shieldValue A u T = ∑ i : S, 2 * r * u (e i) ^ 2 -
      ∑ i : S, ∑ j : S, A (e i) (e j) * u (e i) * u (e j) := by
    rw [shieldValue, ← Finset.sum_coe_sort T, ← Finset.sum_coe_sort T, ← e.sum_comp, ← e.sum_comp]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_coe_sort T, ← e.sum_comp]
  have hS : shieldValue A u S = ∑ i : S, 2 * r * u i ^ 2 -
      ∑ i : S, ∑ j : S, A i j * u i * u j := by
    rw [shieldValue, ← Finset.sum_coe_sort S, ← Finset.sum_coe_sort S]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_coe_sort S]
  have hrow (i : S) : ∑ j : S, A i j * u j ≤ r * u i := by
    rw [Finset.sum_coe_sort S fun j => A i j * u j]
    exact sum_mul_le hA0 hu S i
  have hu0 := hu.nonneg
  -- The two halves of the change of the double sum.
  have h1 : ∑ i : S, ∑ j : S, A i j * u i * u j -
      ∑ i : S, ∑ j : S, A (e i) (e j) * u (e i) * u (e j) ≤
      ∑ i : S, ∑ j : S, (A i j * (u i - u (e i)) * u j + A i j * u i * (u j - u (e j))) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h2 := mul_le_mul_of_nonneg_right (hadj i j) (mul_nonneg (hu0 (e i)) (hu0 (e j)))
    have h3 := mul_nonneg (hA0 i j) (mul_nonneg (sub_nonneg.2 (hscore i)) (sub_nonneg.2 (hscore j)))
    nlinarith
  have h2 : ∑ i : S, ∑ j : S, A i j * u i * (u j - u (e j)) =
      ∑ i : S, ∑ j : S, A i j * (u i - u (e i)) * u j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show A j i = A i j from G.isSymm_adjMatrix.apply i j]; ring
  have h3 : ∑ i : S, ∑ j : S, A i j * (u i - u (e i)) * u j ≤
      ∑ i : S, r * u i * (u i - u (e i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j : S, A i j * (u i - u (e i)) * u j = (∑ j : S, A i j * u j) * (u i - u (e i)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (sub_nonneg.2 (hscore i))
  have h4 : 2 * ∑ i : S, r * u i * (u i - u (e i)) ≤
      ∑ i : S, 2 * r * u i ^ 2 - ∑ i : S, 2 * r * u (e i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg hr0 (mul_nonneg (hu0 (e i)) (sub_nonneg.2 (hscore i)))]
  simp only [Finset.sum_add_distrib, h2] at h1
  rw [hT, hS]
  linarith

end Tong2010
