module

public import Tong2010.Basic.LinearAlgebra.PerronRoot
public import MarkovChains.Period.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # The largest eigenvalue of a connected graph

Perron-Frobenius theory for the adjacency matrix `A` of a finite connected graph, with spectral radius
`ρ`: the positive unit eigenvector, the eigenvalue `-ρ`, which characterizes the bipartite graphs, and
the powers of `A` when the graph is not bipartite. -/

@[expose] public section

open Matrix Filter Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_nonneg (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  rw [adjMatrix_apply]; split <;> simp

/-- An entry of a power of the adjacency matrix is positive when there is a walk. -/
theorem Walk.adjMatrix_pow_pos {i j : V} (p : G.Walk i j) : 0 < (G.adjMatrix ℝ ^ p.length) i j := by
  rw [adjMatrix_pow_apply_eq_card_walk]
  exact_mod_cast Fintype.card_pos_iff.2 ⟨(⟨p, rfl⟩ : {q : G.Walk i j | q.length = p.length})⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Connected.exists_adj [Nontrivial V] (hG : G.Connected) (i : V) : ∃ j, G.Adj i j := by
  have := hG.preconnected.exists_adj_of_nontrivial i
  exact this

/-- The adjacency matrix of a connected graph with at least two vertices is irreducible. -/
theorem Connected.isIrreducible_adjMatrix [Nontrivial V] (hG : G.Connected) :
    (G.adjMatrix ℝ).IsIrreducible := by
  refine (isIrreducible_iff_exists_pow_pos adjMatrix_nonneg).2 fun i j => ?_
  obtain ⟨k, hk⟩ := hG.exists_adj i
  obtain ⟨p⟩ := hG.preconnected k j
  exact ⟨_, by simp, (Walk.cons hk p).adjMatrix_pow_pos⟩

/-- A connected graph has a unit eigenvector with positive entries for its spectral radius. -/
theorem Connected.exists_pos_eigenvector (hG : G.Connected) :
    ∃ u : V → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      G.adjMatrix ℝ *ᵥ u = perronRoot (G.adjMatrix ℝ) • u := by
  have hne := hG.nonempty
  obtain ⟨v, hv, h⟩ : ∃ v : V → ℝ, (∀ i, 0 < v i) ∧
      G.adjMatrix ℝ *ᵥ v = perronRoot (G.adjMatrix ℝ) • v := by
    rcases subsingleton_or_nontrivial V with hs | hs
    · refine ⟨1, fun _ => one_pos, ?_⟩
      have h0 : G.adjMatrix ℝ = 0 := by
        ext i j; simp [Subsingleton.elim i j]
      have := eq_perronRoot_of_pos_eigenvector (A := G.adjMatrix ℝ) (v := 1) (r := 0)
        adjMatrix_nonneg (fun _ => one_pos) (by simp [h0])
      rw [← this, h0]; simp
    · exact hG.isIrreducible_adjMatrix.exists_pos_eigenvector.2
  have hs : 0 < ∑ i, v i ^ 2 := Finset.sum_pos (fun i _ => pow_pos (hv i) 2) Finset.univ_nonempty
  refine ⟨(√(∑ i, v i ^ 2))⁻¹ • v, fun i => ?_, ?_, ?_⟩
  · have := hv i
    simp only [Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hs.le, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · rw [mulVec_smul, h, smul_comm]

theorem Connected.perronRoot_pos [Nontrivial V] (hG : G.Connected) :
    0 < perronRoot (G.adjMatrix ℝ) := hG.isIrreducible_adjMatrix.exists_pos_eigenvector.1

/-- A nonnegative unit eigenvector of a connected graph is the positive one. -/
theorem Connected.eigenvector_unique (hG : G.Connected) {u w : V → ℝ} (hu : ∀ i, 0 < u i)
    (hu1 : ∑ i, u i ^ 2 = 1) (hAu : G.adjMatrix ℝ *ᵥ u = perronRoot (G.adjMatrix ℝ) • u)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ^ 2 = 1) {μ : ℝ} (hAw : G.adjMatrix ℝ *ᵥ w = μ • w) :
    w = u := by
  have hne := hG.nonempty
  rcases subsingleton_or_nontrivial V with hs | hs
  · ext i
    have : Unique V := _root_.uniqueOfSubsingleton i
    rw [Fintype.sum_unique] at hu1 hw1
    rw [Subsingleton.elim i default]
    exact (sq_eq_sq₀ (hw _) (hu _).le).1 (hw1.trans hu1.symm)
  · have hw0 : w ≠ 0 := by rintro rfl; simp at hw1
    obtain ⟨-, c, hc, rfl⟩ := hG.isIrreducible_adjMatrix.eigenvector_eq_smul hu hAu hw hw0 hAw
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hu1, mul_one] at hw1
    rw [show c = 1 by nlinarith, one_smul]

/-- For a bipartite graph with spectral radius `ρ`, `-ρ` is an eigenvalue too: change the sign of the
eigenvector on one side. -/
theorem IsBipartite.neg_perronRoot_mem_spectrum [Nonempty V] (hG : G.IsBipartite) :
    -perronRoot (G.adjMatrix ℝ) ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  obtain ⟨c⟩ := hG
  obtain ⟨u, -, hu0, hu⟩ := exists_nonneg_eigenvector_perronRoot (A := G.adjMatrix ℝ) adjMatrix_nonneg
  refine mem_spectrum_iff_exists_mulVec_eq.2 ⟨fun i => (-1) ^ (c i : ℕ) * u i, fun h => hu0 ?_, ?_⟩
  · ext i
    simpa using congrFun h i
  · ext i
    have := congrFun hu i
    rw [adjMatrix_mulVec_apply] at this ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [show -perronRoot (G.adjMatrix ℝ) * ((-1) ^ (c i : ℕ) * u i) =
      -(-1) ^ (c i : ℕ) * (perronRoot (G.adjMatrix ℝ) * u i) by ring, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := c.valid ((G.mem_neighborFinset i j).1 hj)
    congr 1
    revert hij
    generalize c i = a
    generalize c j = b
    revert a b
    simp [Fin.forall_fin_two]

/-- If `-ρ` is an eigenvalue of a connected graph with spectral radius `ρ`, then the graph is
bipartite: the signs of the eigenvector are a coloring. -/
theorem Connected.isBipartite_of_neg_perronRoot_mem_spectrum [Nontrivial V] (hG : G.Connected)
    (h : -perronRoot (G.adjMatrix ℝ) ∈ spectrum ℝ (G.adjMatrix ℝ)) : G.IsBipartite := by
  obtain ⟨w, hw0, hw⟩ := mem_spectrum_iff_exists_mulVec_eq.1 h
  set A := G.adjMatrix ℝ with hA
  have hs : A.IsSymm := G.isSymm_adjMatrix
  let z : V → ℝ := fun i => |w i|
  have hzz : z ⬝ᵥ z = w ⬝ᵥ w := by simp [z, dotProduct]
  have hterm (i j : V) : 0 ≤ A i j * (z i * z j + w i * w j) := by
    refine mul_nonneg (adjMatrix_nonneg i j) ?_
    simp only [z, ← abs_mul]
    linarith [neg_abs_le (w i * w j)]
  have hform (x : V → ℝ) : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ i, ∑ j, A i j * (z i * z j + w i * w j) = z ⬝ᵥ A *ᵥ z + w ⬝ᵥ A *ᵥ w := by
    simp only [hform, mul_add, Finset.sum_add_distrib]
  have hww : w ⬝ᵥ A *ᵥ w = -(perronRoot A * (w ⬝ᵥ w)) := by
    rw [hw, dotProduct_smul, smul_eq_mul, neg_mul]
  have hle := hs.dotProduct_mulVec_le z
  have hge : 0 ≤ ∑ i, ∑ j, A i j * (z i * z j + w i * w j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  have heq : z ⬝ᵥ A *ᵥ z = perronRoot A * (z ⬝ᵥ z) := by
    rw [hsum, hww] at hge
    rw [hzz] at hle ⊢
    linarith
  have hz := hs.mulVec_eq_of_dotProduct_mulVec_eq heq
  have hzpos := hG.isIrreducible_adjMatrix.pos_of_nonneg_eigenvector (fun i => abs_nonneg (w i))
    (fun h0 => hw0 (funext fun i => abs_eq_zero.1 (congrFun h0 i))) hz
  have hzero : ∑ i, ∑ j, A i j * (z i * z j + w i * w j) = 0 := by
    rw [hsum, heq, hww, hzz]; ring
  have hadj {i j : V} (hij : G.Adj i j) : w i * w j < 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hterm i j).1 hzero i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).1 h1 j (Finset.mem_univ j)
    have h3 : A i j = 1 := by simp [hA, hij]
    rw [h3, one_mul] at h2
    have := mul_pos (hzpos i) (hzpos j)
    linarith
  refine ⟨Coloring.mk (fun i => if 0 < w i then 0 else 1) fun {i j} hij => ?_⟩
  have := hadj hij
  rcases mul_neg_iff.1 this with h | h
  · simp [h.1, h.2.le]
  · simp [h.2, h.1.le]

/-- A connected graph with spectral radius `ρ` is bipartite exactly when `-ρ` is an eigenvalue. -/
theorem Connected.neg_perronRoot_mem_spectrum_iff [Nontrivial V] (hG : G.Connected) :
    -perronRoot (G.adjMatrix ℝ) ∈ spectrum ℝ (G.adjMatrix ℝ) ↔ G.IsBipartite :=
  ⟨hG.isBipartite_of_neg_perronRoot_mem_spectrum, fun h => h.neg_perronRoot_mem_spectrum⟩

/-- The adjacency matrix of a connected graph that is not bipartite is primitive: its closed walks
have length `2`, and an odd length. -/
theorem Connected.isPrimitive_adjMatrix [Nontrivial V] (hG : G.Connected) (hb : ¬ G.IsBipartite) :
    (G.adjMatrix ℝ).IsPrimitive := by
  have hne := hG.nonempty
  refine (isPrimitive_iff_isIrreducible_and_isCircuitGcd_one adjMatrix_nonneg).2
    ⟨hG.isIrreducible_adjMatrix, fun m => ⟨fun hm => ?_, fun hm k _ => hm.trans (one_dvd k)⟩⟩
  obtain ⟨i⟩ := hne
  obtain ⟨j, hj⟩ := hG.exists_adj i
  have h2 : m ∣ 2 := hm 2 ⟨two_pos, i, (Walk.cons hj (Walk.cons hj.symm Walk.nil)).adjMatrix_pow_pos⟩
  rw [isBipartite_iff_forall_walk_even_length] at hb
  push Not at hb
  obtain ⟨v, p, hp⟩ := hb
  have h1 : m ∣ p.length := hm _ ⟨hp.pos, v, p.adjMatrix_pow_pos⟩
  obtain ⟨k, hk⟩ := hp
  exact (Nat.dvd_add_right (h2.trans ⟨k, rfl⟩)).1 (hk ▸ h1)

/-- For a connected graph that is not bipartite, `ρ⁻ᵐ Aᵐ` tends to `u uᵀ`, with `u` the positive unit
eigenvector. -/
theorem Connected.tendsto_adjMatrix_pow [Nontrivial V] (hG : G.Connected) (hb : ¬ G.IsBipartite)
    {u : V → ℝ} (hu : ∀ i, 0 < u i) (hu1 : ∑ i, u i ^ 2 = 1)
    (hAu : G.adjMatrix ℝ *ᵥ u = perronRoot (G.adjMatrix ℝ) • u) :
    Tendsto (fun m : ℕ => (perronRoot (G.adjMatrix ℝ) ^ m)⁻¹ • G.adjMatrix ℝ ^ m) atTop
      (𝓝 (vecMulVec u u)) := by
  refine (hG.isPrimitive_adjMatrix hb).tendsto_pow_div hu hAu ?_ ?_
  · rw [← mulVec_transpose, transpose_adjMatrix, hAu]
  · rw [← hu1]; simp [dotProduct, sq]

end SimpleGraph
