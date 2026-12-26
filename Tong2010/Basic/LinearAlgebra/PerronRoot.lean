module

public import MarkovChains.PerronFrobenius.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! # The spectral radius of a symmetric nonnegative matrix

For a real matrix with nonnegative entries, `Matrix.perronRoot` is the largest modulus of its real
eigenvalues. When the matrix is symmetric it is also the maximum of its quadratic form over the unit
vectors, attained only at eigenvectors. -/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- A real number is an eigenvalue of a matrix exactly when it has an eigenvector. -/
theorem mem_spectrum_iff_exists_mulVec_eq {μ : ℝ} :
    μ ∈ spectrum ℝ A ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, eq_comm]

/-- A real eigenvalue is an eigenvalue of the complex matrix. -/
theorem ofReal_mem_spectrum {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    (μ : ℂ) ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)) := by
  obtain ⟨v, hv, h⟩ := mem_spectrum_iff_exists_mulVec_eq.1 hμ
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine ⟨fun i => (v i : ℂ), fun h0 => hv (funext fun i => by simpa using congrFun h0 i), ?_⟩
  rw [sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  ext i
  have := congrFun h i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_apply] at this ⊢
  exact_mod_cast this.symm

/-- Every real eigenvalue has modulus at most the spectral radius. -/
theorem abs_le_perronRoot {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) : |μ| ≤ perronRoot A := by
  simpa using norm_le_perronRoot A (ofReal_mem_spectrum hμ)

/-- The spectral radius of a nonnegative matrix is one of its eigenvalues. -/
theorem perronRoot_mem_spectrum [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) :
    perronRoot A ∈ spectrum ℝ A := by
  obtain ⟨v, -, hv, h⟩ := exists_nonneg_eigenvector_perronRoot hA
  exact mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, hv, h⟩

/-- The spectral radius of a nonnegative matrix is the largest modulus of its real eigenvalues. -/
theorem sSup_abs_spectrum [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) :
    sSup ((fun μ : ℝ => |μ|) '' spectrum ℝ A) = perronRoot A := by
  refine IsGreatest.csSup_eq ⟨⟨_, perronRoot_mem_spectrum hA, abs_of_nonneg (perronRoot_nonneg A)⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact abs_le_perronRoot hμ

/-- `perronRoot A - A` is positive semidefinite for a symmetric matrix `A`. -/
theorem IsSymm.posSemidef_perronRoot_sub (hA : A.IsSymm) :
    (perronRoot A • (1 : Matrix n n ℝ) - A).PosSemidef := by
  have hH : (perronRoot A • (1 : Matrix n n ℝ) - A).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
      transpose_one, hA.eq]
  refine hH.posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
  obtain ⟨v, hv, h⟩ := mem_spectrum_iff_exists_mulVec_eq.1 (hH.eigenvalues_mem_spectrum_real i)
  have : perronRoot A - hH.eigenvalues i ∈ spectrum ℝ A := by
    refine mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, hv, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec] at h
    rw [sub_smul, ← h, sub_sub_cancel]
  have := (abs_le.1 (abs_le_perronRoot this)).2
  simp only [Pi.zero_apply]
  linarith

/-- The quadratic form of a symmetric matrix is at most its spectral radius times the square of the
norm. -/
theorem IsSymm.dotProduct_mulVec_le (hA : A.IsSymm) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ perronRoot A * (x ⬝ᵥ x) := by
  have := hA.posSemidef_perronRoot_sub.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul] at this
  linarith

/-- The quadratic form of a symmetric matrix reaches the bound only at eigenvectors. -/
theorem IsSymm.mulVec_eq_of_dotProduct_mulVec_eq (hA : A.IsSymm) {x : n → ℝ}
    (hx : x ⬝ᵥ A *ᵥ x = perronRoot A * (x ⬝ᵥ x)) : A *ᵥ x = perronRoot A • x := by
  have h := hA.posSemidef_perronRoot_sub.dotProduct_mulVec_zero_iff.1 (by
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, hx, sub_self])
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

/-- The spectral radius of a power of a nonnegative matrix. -/
theorem perronRoot_pow_le [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    perronRoot (A ^ m) ≤ perronRoot A ^ m := by
  have h := ofReal_mem_spectrum (perronRoot_mem_spectrum (pow_apply_nonneg hA m))
  have hmap : (A ^ m).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) ^ m :=
    map_pow (Complex.ofRealHom.mapMatrix (m := n)) A m
  rw [hmap, spectrum.map_pow_of_nonempty
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at h
  obtain ⟨z, hz, h⟩ := h
  have h1 : ‖z‖ ^ m = perronRoot (A ^ m) := by
    rw [← norm_pow]
    simpa [abs_of_nonneg (perronRoot_nonneg _)] using congrArg norm h
  rw [← h1]
  exact pow_le_pow_left₀ (norm_nonneg z) (norm_le_perronRoot A hz) m

/-- The quadratic forms of the powers of a symmetric nonnegative matrix: `x ⬝ Aᵐ x ≤ ρᵐ x ⬝ x`. -/
theorem IsSymm.dotProduct_pow_mulVec_le [Nonempty n] (hs : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j) (m : ℕ)
    (x : n → ℝ) : x ⬝ᵥ (A ^ m) *ᵥ x ≤ perronRoot A ^ m * (x ⬝ᵥ x) := by
  have h : (A ^ m).IsSymm := by rw [IsSymm, transpose_pow, hs.eq]
  refine (h.dotProduct_mulVec_le x).trans (mul_le_mul_of_nonneg_right (perronRoot_pow_le hA m) ?_)
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

open Filter Topology in
/-- The derivative of the spectral radius of a symmetric nonnegative matrix, when the matrix moves on a
line and its nonnegative unit eigenvector `u` is unique: it is the value at `u` of the quadratic form of
the direction. The value at `u` bounds `ρ(A - t E)` from below, and the value at the eigenvectors of
`A - t E`, which tend to `u`, bounds it from above. -/
theorem IsSymm.hasDerivAt_perronRoot [Nonempty n] (hA : A.IsSymm) {E : Matrix n n ℝ} (hE : E.IsSymm)
    (hnn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, 0 ≤ (A - t • E) i j) {u : n → ℝ} (hu1 : ∑ i, u i ^ 2 = 1)
    (hAu : A *ᵥ u = perronRoot A • u)
    (huniq : ∀ w : n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i ^ 2 = 1 → A *ᵥ w = perronRoot A • w → w = u) :
    HasDerivAt (fun t : ℝ => perronRoot (A - t • E)) (-(u ⬝ᵥ E *ᵥ u)) 0 := by
  have hdot (x : n → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  have hform (x : n → ℝ) (t : ℝ) :
      x ⬝ᵥ (A - t • E) *ᵥ x = x ⬝ᵥ A *ᵥ x - t * (x ⬝ᵥ E *ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  -- A nonnegative unit eigenvector of `A - t E`.
  have hex (t : ℝ) : ∃ w : n → ℝ, (∀ i j, 0 ≤ (A - t • E) i j) → (∀ i, 0 ≤ w i) ∧
      ∑ i, w i ^ 2 = 1 ∧ (A - t • E) *ᵥ w = perronRoot (A - t • E) • w := by
    by_cases ht : ∀ i j, 0 ≤ (A - t • E) i j
    · obtain ⟨v, hv, hv0, h⟩ := exists_nonneg_eigenvector_perronRoot ht
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      have hs : 0 < ∑ i, v i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, by positivity [show v i ≠ 0 from hi]⟩
      refine ⟨(√(∑ i, v i ^ 2))⁻¹ • v, fun _ => ⟨fun i => ?_, ?_, ?_⟩⟩
      · exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hv i)
      · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hs.le,
          ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs.ne'
      · rw [mulVec_smul, h, smul_comm]
    · exact ⟨0, fun h => absurd h ht⟩
  choose w hw using hex
  -- The eigenvectors tend to `u`.
  have hcont : Continuous fun t : ℝ => A - t • E := by fun_prop
  have hlim : Tendsto w (𝓝 0) (𝓝 u) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Set.Icc (0 : n → ℝ) 1) ?_ ?_
    · filter_upwards [hnn] with t ht
      obtain ⟨h0, h1, -⟩ := hw t ht
      refine ⟨h0, fun i => (sq_le_one_iff₀ (h0 i)).1 ?_⟩
      exact (Finset.single_le_sum (f := fun i => w t i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)).trans_eq h1
    · intro y _ hy
      obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
      have hyi := tendsto_pi_nhds.1 hUy
      have hUn := hU hnn
      refine huniq y (fun i => ?_) ?_ ?_
      · refine ge_of_tendsto (hyi i) ?_
        filter_upwards [hUn] with t ht using (hw t ht).1 i
      · refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => (hyi i).pow 2)
          tendsto_const_nhds ?_
        filter_upwards [hUn] with t ht using (hw t ht).2.1
      · have hM : Tendsto (fun t : ℝ => A - t • E) U (𝓝 A) := by
          have := hcont.tendsto 0
          rw [zero_smul, sub_zero] at this
          exact this.mono_left hU
        have h1 : Tendsto (fun t => (A - t • E) *ᵥ w t) U (𝓝 (A *ᵥ y)) :=
          ((continuous_fst.matrix_mulVec continuous_snd).tendsto (A, y)).comp (hM.prodMk_nhds hUy)
        have h2 : Tendsto (fun t => perronRoot (A - t • E) • w t) U (𝓝 (perronRoot A • y)) :=
          ((continuous_perronRoot.tendsto A).comp hM).smul hUy
        refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
        filter_upwards [hUn] with t ht using (hw t ht).2.2
  have hq : Tendsto (fun t => w t ⬝ᵥ E *ᵥ w t - u ⬝ᵥ E *ᵥ u) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun x : n → ℝ => x ⬝ᵥ E *ᵥ x :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have := ((hc.tendsto u).comp hlim).sub_const (u ⬝ᵥ E *ᵥ u)
    rwa [sub_self] at this
  have hAA : perronRoot (A - (0 : ℝ) • E) = perronRoot A := by rw [zero_smul, sub_zero]
  have hAuu : u ⬝ᵥ A *ᵥ u = perronRoot A := by
    rw [hAu, dotProduct_smul, smul_eq_mul, hdot, hu1, mul_one]
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_norm_zero.comp (hq.mono_left nhdsWithin_le_nhds))
  filter_upwards [hnn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have ht0 : t ≠ 0 := ht0
  obtain ⟨-, h1, h2⟩ := hw t ht
  have hlow : perronRoot A - t * (u ⬝ᵥ E *ᵥ u) ≤ perronRoot (A - t • E) := by
    have hs : (A - t • E).IsSymm := by
      rw [IsSymm, transpose_sub, transpose_smul, hA.eq, hE.eq]
    have := hs.dotProduct_mulVec_le u
    rwa [hform, hAuu, hdot, hu1, mul_one] at this
  have hupp : perronRoot (A - t • E) ≤ perronRoot A - t * (w t ⬝ᵥ E *ᵥ w t) := by
    have h3 := hA.dotProduct_mulVec_le (w t)
    have h4 := hform (w t) t
    rw [h2, dotProduct_smul, smul_eq_mul, hdot, h1, mul_one] at h4
    rw [hdot, h1, mul_one] at h3
    linarith
  simp only [slope_def_field, Function.comp, Real.norm_eq_abs, hAA, sub_zero, sub_neg_eq_add]
  have h5 : (perronRoot (A - t • E) - perronRoot A) / t + u ⬝ᵥ E *ᵥ u =
      (perronRoot (A - t • E) - (perronRoot A - t * (u ⬝ᵥ E *ᵥ u))) / t := by
    field_simp; ring
  rw [h5, abs_div, div_le_iff₀ (abs_pos.2 ht0), ← abs_mul, abs_of_nonneg (sub_nonneg.2 hlow)]
  have h6 : (w t ⬝ᵥ E *ᵥ w t - u ⬝ᵥ E *ᵥ u) * t ≤ 0 := by linarith
  rw [abs_of_nonpos h6]
  linarith

end Matrix
