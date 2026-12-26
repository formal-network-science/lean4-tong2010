module

public import Tong2010.Basic.Combinatorics.SimpleGraph.Perron

/-! # Kleinberg 1999: the procedure Iterate (HITS)

J. M. Kleinberg, *Authoritative sources in a hyperlinked environment*, Journal of the ACM 46 (1999),
604–632, Section 3. The paper cites the version of the conference SODA 1998.

The procedure Iterate computes authority weights `x` and hub weights `y` of the pages of a linked
collection with adjacency matrix `A`. It starts from vectors of ones, and alternates the operations
`x ← Aᵀ y` and `y ← A x`, with a normalization of both to unit vectors. The source's Theorems 3.1 and 3.2
say that `x` and `y` converge to the principal eigenvectors of `Aᵀ A` and `A Aᵀ`, under the assumption
that the first eigenvalue of these matrices is larger than the second in modulus. They are stated here for
the adjacency matrix of a connected undirected graph that is not bipartite, for which the assumption
holds and both eigenvectors are the eigenvector `u` of `A`. The proof is the source's: `x` and `y` are the
unit vectors in the directions of powers of the matrix applied to `(1, …, 1)`. -/

@[expose] public section

open Matrix Filter Topology SimpleGraph

namespace External.Kleinberg1999

variable {V : Type*} [Fintype V]

/-- The vector scaled to a unit vector; `0` if it is `0`. -/
noncomputable def normalize (x : V → ℝ) : V → ℝ := (√(∑ i, x i ^ 2))⁻¹ • x

/-- One round of Iterate: the operation `I`, `x ← Aᵀ y`, then the operation `O`, `y ← A x`, then the
normalizations. -/
noncomputable def round (A : Matrix V V ℝ) (w : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (normalize (Aᵀ *ᵥ w.2), normalize (A *ᵥ (Aᵀ *ᵥ w.2)))

/-- `Iterate(G, k)`: the authority weights and the hub weights after `k` rounds. -/
noncomputable def iterate (A : Matrix V V ℝ) (k : ℕ) : (V → ℝ) × (V → ℝ) := (round A)^[k] (1, 1)

theorem normalize_smul {c : ℝ} (hc : 0 < c) (x : V → ℝ) : normalize (c • x) = normalize x := by
  have h : ∑ i, (c • x) i ^ 2 = c ^ 2 * ∑ i, x i ^ 2 := by
    simp [mul_pow, Finset.mul_sum]
  rw [normalize, normalize, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, smul_smul, mul_inv]
  congr 1
  field_simp

/-- A linear map followed by the normalization does not see an earlier normalization. -/
theorem normalize_mulVec_normalize (A : Matrix V V ℝ) (x : V → ℝ) :
    normalize (A *ᵥ normalize x) = normalize (A *ᵥ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [normalize]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h : 0 < ∑ i, x i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, by positivity [show x i ≠ 0 from hi]⟩
    rw [show A *ᵥ normalize x = (√(∑ i, x i ^ 2))⁻¹ • A *ᵥ x from mulVec_smul _ _ _]
    exact normalize_smul (inv_pos.2 (Real.sqrt_pos.2 h)) _

/-- The normalization of a unit vector. -/
theorem normalize_eq_self {x : V → ℝ} (hx : ∑ i, x i ^ 2 = 1) : normalize x = x := by
  rw [normalize, hx, Real.sqrt_one, inv_one, one_smul]

theorem tendsto_normalize {f : ℕ → V → ℝ} {x : V → ℝ} (hx : x ≠ 0) (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun k => normalize (f k)) atTop (𝓝 (normalize x)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h0 : 0 < ∑ i, x i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, by positivity [show x i ≠ 0 from hi]⟩
  refine Tendsto.smul (Tendsto.inv₀ ?_ (Real.sqrt_pos.2 h0).ne') h
  exact (Real.continuous_sqrt.tendsto _).comp
    (tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.1 h) i).pow 2)

variable [DecidableEq V]

/-- For a symmetric matrix, the weights after `k + 1` rounds are the unit vectors in the directions of
`A²ᵏ⁺¹ 1` and `A²ᵏ⁺² 1` (the source's proof of Theorem 3.1). -/
theorem iterate_succ {A : Matrix V V ℝ} (hA : A.IsSymm) (k : ℕ) :
    iterate A (k + 1) = (normalize (A ^ (2 * k + 1) *ᵥ 1), normalize (A ^ (2 * k + 2) *ᵥ 1)) := by
  induction k with
  | zero => simp [iterate, round, hA.eq, pow_two]
  | succ k ih =>
    have h (m : ℕ) (x : V → ℝ) : A *ᵥ (A ^ m *ᵥ x) = A ^ (m + 1) *ᵥ x := by
      rw [mulVec_mulVec, pow_succ']
    rw [iterate, Function.iterate_succ_apply', ← iterate, ih, round, hA.eq]
    refine Prod.ext ?_ ?_
    · rw [normalize_mulVec_normalize, h]; rfl
    · change normalize (A *ᵥ (A *ᵥ normalize _)) = _
      rw [mulVec_mulVec, normalize_mulVec_normalize, ← mulVec_mulVec, h, h]; rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorems 3.1 and 3.2** (`kleinberg1999:thm3.2`) for a connected undirected graph that is not
bipartite: the authority weights and the hub weights converge to the principal eigenvector. -/
theorem tendsto_iterate [Nontrivial V] (hG : G.Connected) (hb : ¬ G.IsBipartite) {u : V → ℝ}
    (hu : ∀ i, 0 < u i) (hu1 : ∑ i, u i ^ 2 = 1)
    (hAu : G.adjMatrix ℝ *ᵥ u = perronRoot (G.adjMatrix ℝ) • u) :
    Tendsto (fun k => (iterate (G.adjMatrix ℝ) k).1) atTop (𝓝 u) ∧
      Tendsto (fun k => (iterate (G.adjMatrix ℝ) k).2) atTop (𝓝 u) := by
  set A := G.adjMatrix ℝ with hA
  have hr : 0 < perronRoot A := hG.perronRoot_pos
  have hs : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hne : (∑ i, u i) • u ≠ 0 := fun h => by
    obtain ⟨i⟩ := hG.nonempty
    exact (mul_pos hs (hu i)).ne' (congrFun h i)
  have key : Tendsto (fun m : ℕ => normalize (A ^ m *ᵥ 1)) atTop (𝓝 u) := by
    have h1 : Tendsto (fun m : ℕ => ((perronRoot A ^ m)⁻¹ • A ^ m) *ᵥ (1 : V → ℝ)) atTop
        (𝓝 ((∑ i, u i) • u)) := by
      have h2 : vecMulVec u u *ᵥ (1 : V → ℝ) = (∑ i, u i) • u := by
        ext i
        simp [vecMulVec, mulVec, dotProduct, ← Finset.mul_sum, mul_comm]
      rw [← h2]
      exact ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp
        (hG.tendsto_adjMatrix_pow hb hu hu1 hAu)
    have h3 := tendsto_normalize hne h1
    rw [normalize_smul hs, normalize_eq_self hu1] at h3
    refine h3.congr fun m => ?_
    rw [smul_mulVec, normalize_smul (inv_pos.2 (pow_pos hr m))]
  constructor <;> refine (tendsto_add_atTop_iff_nat 1).1 ?_
  · have h : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    exact (key.comp h).congr fun k => by rw [iterate_succ G.isSymm_adjMatrix]; rfl
  · have h : Tendsto (fun k : ℕ => 2 * k + 2) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
    exact (key.comp h).congr fun k => by rw [iterate_succ G.isSymm_adjMatrix]; rfl

end External.Kleinberg1999
