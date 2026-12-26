module

public import Tong2010.ShieldValue.Basic

/-! # The Shield-value approximates the eigen-drop (Section 4)

The deletion of a set `S` of nodes replaces the entries of `A` in the rows and the columns of `S` by `0`,
up to eigenvalues `0`. The Shield-value is the term of first order of the change of the first eigenvalue,
and an upper bound of the eigen-drop. The paper gives neither statement. The upper bound is the lower bound
of C. Li, H. Wang and P. Van Mieghem for the spectral radius of a graph without `m` of its nodes, *Bounds for
the spectral radius of a graph when nodes are removed*, Linear Algebra and its Applications 437 (2012),
319–323. -/

@[expose] public section

open Matrix SimpleGraph Filter Topology

namespace Tong2010

variable {V : Type*} [Fintype V] [DecidableEq V]

section Matrices

variable {A : Matrix V V ℝ}

omit [Fintype V] in
theorem sub_incidentPart_apply (S : Finset V) (i j : V) :
    (A - incidentPart A S) i j = if i ∈ S ∨ j ∈ S then 0 else A i j := by
  rw [Matrix.sub_apply, incidentPart, of_apply]
  split_ifs <;> simp

/-- `λ⁽ˢ⁾` is the first eigenvalue of `A` with zeros in the rows and the columns of `S`. -/
theorem firstEigenvalue_sub_incidentPart (hA : ∀ i j, 0 ≤ A i j) (S : Finset V) :
    firstEigenvalue (A - incidentPart A S) = deletedEigenvalue A S := by
  have hZ : ∀ i j, 0 ≤ (A - incidentPart A S) i j := fun i j => by
    rw [sub_incidentPart_apply]; split_ifs
    exacts [le_rfl, hA i j]
  have hB : ∀ i j : {i // i ∉ S}, 0 ≤ A.submatrix (fun i : {i // i ∉ S} => (i : V))
    (fun j : {j // j ∉ S} => (j : V)) i j := fun i j => hA i j
  rw [deletedEigenvalue, firstEigenvalue_eq hZ, firstEigenvalue_eq hB]
  set Z := A - incidentPart A S with hZdef
  set B := A.submatrix (fun i : {i // i ∉ S} => (i : V)) fun j : {j // j ∉ S} => (j : V) with hBdef
  -- The two matrices act in the same way on a vector that vanishes on `S`, and `Z` ignores its values
  -- on `S`.
  have hact (w : V → ℝ) (i : {i // i ∉ S}) : (Z *ᵥ w) i = (B *ᵥ fun j => w j) i := by
    simp only [mulVec, dotProduct, hBdef, submatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
    simp only [hZdef, sub_incidentPart_apply]
    rw [Finset.sum_eq_zero fun j _ => by simp [j.2], zero_add]
    exact Finset.sum_congr rfl fun j _ => by simp [i.2, j.2]
  have hzero (w : V → ℝ) {i : V} (hi : i ∈ S) : (Z *ᵥ w) i = 0 := by
    simp only [mulVec, dotProduct, hZdef, sub_incidentPart_apply]
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  refine le_antisymm ?_ ?_
  · rcases (perronRoot_nonneg Z).eq_or_lt with h0 | h0
    · exact h0 ▸ perronRoot_nonneg B
    have hne : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [perronRoot, spectralRadius] at h0
    obtain ⟨z, hz, hz0, hZz⟩ := exists_nonneg_eigenvector_perronRoot hZ
    have hzS {i : V} (hi : i ∈ S) : z i = 0 := by
      have := congrFun hZz i
      rw [hzero z hi, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_left h0.ne'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
    have hiS : i ∉ S := fun h => hi (hzS h)
    refine le_perronRoot_of_smul_le_mulVec hB (u := fun j : {j // j ∉ S} => z j) (fun j => hz j)
      (fun h => hi (congrFun h ⟨i, hiS⟩)) h0.le fun j => ?_
    rw [← hact z j, hZz]; rfl
  · rcases (perronRoot_nonneg B).eq_or_lt with h0 | h0
    · exact h0 ▸ perronRoot_nonneg Z
    have hne : Nonempty {i // i ∉ S} := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [perronRoot, spectralRadius] at h0
    obtain ⟨w, hw, hw0, hBw⟩ := exists_nonneg_eigenvector_perronRoot hB
    let z : V → ℝ := fun i => if h : i ∈ S then 0 else w ⟨i, h⟩
    have hzw : (fun j : {j // j ∉ S} => z j) = w := funext fun j => by simp [z, j.2]
    refine le_perronRoot_of_smul_le_mulVec hZ (u := z) (fun i => ?_) (fun h => hw0 ?_) h0.le
      fun i => ?_
    · by_cases h : i ∈ S
      · simp [z, h]
      · simpa [z, h] using hw _
    · rw [← hzw, h]; rfl
    · by_cases h : i ∈ S
      · rw [hzero z h]; simp [z, h]
      · rw [hact z ⟨i, h⟩, hzw, hBw]; simp [z, h]

/-- The deletion of nodes does not increase the first eigenvalue. -/
theorem eigenDrop_nonneg (hA : ∀ i j, 0 ≤ A i j) (S : Finset V) : 0 ≤ eigenDrop A S := by
  have hZ : ∀ i j, 0 ≤ (A - incidentPart A S) i j := fun i j => by
    rw [sub_incidentPart_apply]; split_ifs
    exacts [le_rfl, hA i j]
  rw [eigenDrop, ← firstEigenvalue_sub_incidentPart hA, firstEigenvalue_eq hZ, firstEigenvalue_eq hA,
    sub_nonneg]
  refine perronRoot_le_of_le hZ fun i j => ?_
  rw [sub_incidentPart_apply]; split_ifs
  exacts [hA i j, le_rfl]

omit [Fintype V] in
theorem isSymm_incidentPart (hs : A.IsSymm) (S : Finset V) : (incidentPart A S).IsSymm := by
  ext i j
  simp only [incidentPart, transpose_apply, of_apply, hs.apply i j, or_comm]

/-- The Shield-value is an upper bound of the eigen-drop: the value at `u` of the quadratic form of the
matrix without `S` is `λ - Sv(S)`. -/
theorem eigenDrop_le_shieldValue (hA : ∀ i j, 0 ≤ A i j) (hs : A.IsSymm) {u : V → ℝ}
    (hu : IsFirstEigenvector A u) (S : Finset V) : eigenDrop A S ≤ shieldValue A u S := by
  have hZ : ∀ i j, 0 ≤ (A - incidentPart A S) i j := fun i j => by
    rw [sub_incidentPart_apply]; split_ifs
    exacts [le_rfl, hA i j]
  have hZs : (A - incidentPart A S).IsSymm := by
    rw [IsSymm, transpose_sub, hs.eq, (isSymm_incidentPart hs S).eq]
  have huu : u ⬝ᵥ u = 1 := by rw [← hu.sum_sq]; simp [dotProduct, sq]
  have h := hZs.dotProduct_mulVec_le u
  rw [sub_mulVec, dotProduct_sub, ← shieldValue_eq hs hu, hu.mulVec_eq, dotProduct_smul, smul_eq_mul,
    huu, mul_one, mul_one, ← firstEigenvalue_eq hZ, firstEigenvalue_sub_incidentPart hA] at h
  rw [eigenDrop]
  linarith

end Matrices

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u : V → ℝ}

/-- **Section 4** (`sec4:approximation`): `Sv(S)` approximates the eigen-drop `Δλ(S)` from `λ` and `u`
alone. It is an upper bound, and the term of first order: when the entries of `A` in the rows and the
columns of `S` are multiplied by `1 - t`, the first eigenvalue has the derivative `-Sv(S)` at `t = 0`. -/
theorem shield_value_approximates (hG : G.Connected) (hu : IsFirstEigenvector (G.adjMatrix ℝ) u)
    (S : Finset V) :
    0 ≤ eigenDrop (G.adjMatrix ℝ) S ∧
      eigenDrop (G.adjMatrix ℝ) S ≤ shieldValue (G.adjMatrix ℝ) u S ∧
      HasDerivAt (fun t : ℝ => firstEigenvalue (G.adjMatrix ℝ - t • incidentPart (G.adjMatrix ℝ) S))
        (-shieldValue (G.adjMatrix ℝ) u S) 0 ∧
      firstEigenvalue (G.adjMatrix ℝ - (1 : ℝ) • incidentPart (G.adjMatrix ℝ) S) =
        deletedEigenvalue (G.adjMatrix ℝ) S := by
  have hA : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := adjMatrix_nonneg
  have hs := G.isSymm_adjMatrix (α := ℝ)
  have := hG.nonempty
  refine ⟨eigenDrop_nonneg hA S, eigenDrop_le_shieldValue hA hs hu S, ?_, by
    rw [one_smul, firstEigenvalue_sub_incidentPart hA]⟩
  have hnn {t : ℝ} (ht : t ≤ 1) (i j : V) :
      0 ≤ (G.adjMatrix ℝ - t • incidentPart (G.adjMatrix ℝ) S) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, incidentPart, of_apply, smul_eq_mul]
    split_ifs
    · nlinarith [hA i j]
    · simpa using hA i j
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 1 := (gt_mem_nhds one_pos).mono fun _ => le_of_lt
  rw [shieldValue_eq hs hu]
  refine (hs.hasDerivAt_perronRoot (isSymm_incidentPart hs S) (hev.mono fun t ht => hnn ht) hu.sum_sq
    hu.mulVec_eq' fun w hw hw1 hAw => ?_).congr_of_eventuallyEq
    (hev.mono fun t ht => firstEigenvalue_eq (hnn ht))
  exact hG.eigenvector_unique (hu.pos hG) hu.sum_sq hu.mulVec_eq' hw hw1 hAw

end Tong2010
