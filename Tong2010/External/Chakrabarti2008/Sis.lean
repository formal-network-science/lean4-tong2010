module

public import Tong2010.Basic.Combinatorics.SimpleGraph.Perron

/-! # Chakrabarti, Wang, Wang, Leskovec, Faloutsos 2008: the epidemic threshold

D. Chakrabarti, Y. Wang, C. Wang, J. Leskovec, C. Faloutsos, *Epidemic thresholds in real networks*, ACM
Transactions on Information and System Security 10 (2008), no. 4, article 13.

The system NLDS, equation (7) of the source, for a virus with infection rate `b` (the source's `β`) and
curing rate `d` (`δ`) on a connected graph with adjacency matrix `A`, and its Theorems 1 to 4: the
epidemic threshold is `1 / λ`, where `λ` is the largest eigenvalue of `A`.

The source derives the system from the random process under an independence assumption, and its `p i` are
the probabilities of this approximation. In the random process itself, on a finite graph and for `b < 1`, the
state without infection is reached with probability `1`.

Below the threshold the proof is the source's, which bounds the system by its linearization. Above it, the
source linearizes the system at `0` and quotes a criterion of the theory of dynamical systems, which gives
stability when the eigenvalues are less than `1` in modulus, and not instability in the other case. The
proof here pairs the state with the positive unit eigenvector `u` of `A`, and gives a lower bound that is the
same for all initial states.

At the threshold, `b / d = 1 / λ`, the source's Theorem 2 says that the infection does not die out. S. Xu,
W. Lu and L. Xu, *Push- and pull-based epidemic spreading in networks*, ACM Transactions on Autonomous and
Adaptive Systems 7 (2012), no. 3, article 32, found the error in its proof, and showed that the infection
can die out at the threshold, on a single edge. For the system NLDS on a single edge with `b = d < 1`, a step
from two equal probabilities `q` gives `q - d (1 - d) q²`. The case of equality is not stated here. -/

@[expose] public section

open Matrix Filter Topology SimpleGraph

namespace External.Chakrabarti2008

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The probability `ζ` that node `i` receives no infection from its neighbors (equation (6)). -/
noncomputable def noInfection (b : ℝ) (p : V → ℝ) (i : V) : ℝ := ∏ j ∈ G.neighborFinset i, (1 - b * p j)

/-- Equation (7), the system NLDS: `1 - p' = (1 - p) ζ + d p ζ`. -/
noncomputable def nlds (b d : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  1 - ((1 - p i) * noInfection G b p i + d * p i * noInfection G b p i)

variable {G}

/-- The Weierstrass product inequality: `1 - ∑ x ≤ ∏ (1 - x)`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := (hx a).1
    have h2 := (hx a).2
    have h3 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => (hx i).1
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x a)]

theorem prod_le_one_sub_sum_add_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∏ i ∈ s, (1 - x i) ≤ 1 - ∑ i ∈ s, x i + (∑ i ∈ s, x i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := (hx a).1
    have h2 := (hx a).2
    have h3 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => (hx i).1
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x a), mul_nonneg h1 h3,
      mul_nonneg h1 (sq_nonneg (∑ i ∈ s, x i))]

section Step

variable {b d : ℝ} {p : V → ℝ}

omit [Fintype V] in
theorem mul_mem_Icc (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    b * p i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hb.1.le (hp i).1, (mul_le_of_le_one_left (hp i).1 hb.2).trans (hp i).2⟩

theorem noInfection_mem (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    noInfection G b p i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun j _ => by linarith [(mul_mem_Icc hb hp j).2],
    Finset.prod_le_one₀ (fun j _ => by linarith [(mul_mem_Icc hb hp j).2])
      fun j _ => by linarith [(mul_mem_Icc hb hp j).1]⟩

theorem one_sub_le_noInfection (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (i : V) : 1 - b * (G.adjMatrix ℝ *ᵥ p) i ≤ noInfection G b p i := by
  rw [adjMatrix_mulVec_apply, Finset.mul_sum]
  exact one_sub_sum_le_prod _ _ (mul_mem_Icc hb hp)

theorem noInfection_le (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    noInfection G b p i ≤
      1 - b * (G.adjMatrix ℝ *ᵥ p) i + (b * (G.adjMatrix ℝ *ᵥ p) i) ^ 2 := by
  rw [adjMatrix_mulVec_apply, Finset.mul_sum]
  exact prod_le_one_sub_sum_add_sq _ _ (mul_mem_Icc hb hp)

theorem mulVec_nonneg (hp : ∀ i, 0 ≤ p i) (i : V) : 0 ≤ (G.adjMatrix ℝ *ᵥ p) i := by
  rw [adjMatrix_mulVec_apply]
  exact Finset.sum_nonneg fun j _ => hp j

theorem mulVec_le_sum (hp : ∀ i, 0 ≤ p i) (i : V) : (G.adjMatrix ℝ *ᵥ p) i ≤ ∑ j, p j := by
  rw [adjMatrix_mulVec_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hp j

theorem nlds_eq (i : V) :
    nlds G b d p i = 1 - noInfection G b p i + (1 - d) * p i * noInfection G b p i := by
  rw [nlds]; ring

/-- The system keeps the probabilities in `[0, 1]`. -/
theorem nlds_mem (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : V) : nlds G b d p i ∈ Set.Icc (0 : ℝ) 1 := by
  have hz := noInfection_mem (G := G) hb hp i
  have h1 : 0 ≤ (1 - d) * p i := mul_nonneg (by linarith [hd.2]) (hp i).1
  have h2 : (1 - d) * p i ≤ 1 := (mul_le_of_le_one_left (hp i).1 (by linarith [hd.1])).trans (hp i).2
  rw [nlds_eq]
  constructor
  · nlinarith [mul_nonneg h1 hz.1, hz.2]
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) hz.1]

theorem iterate_mem (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    (nlds G b d)^[t] p i ∈ Set.Icc (0 : ℝ) 1 := by
  induction t generalizing i with
  | zero => exact hp i
  | succ t ih => rw [Function.iterate_succ_apply']; exact nlds_mem hb hd ih i

/-- A step of the system is at most its linearization: `p' ≤ (1 - d) p + b A p`. -/
theorem nlds_le (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    nlds G b d p i ≤ (1 - d) * p i + b * (G.adjMatrix ℝ *ᵥ p) i := by
  have h1 : 0 ≤ (1 - d) * p i := mul_nonneg (by linarith [hd.2]) (hp i).1
  rw [nlds_eq]
  nlinarith [one_sub_le_noInfection (G := G) hb hp i,
    mul_nonneg h1 (sub_nonneg.2 (noInfection_mem (G := G) hb hp i).2)]

/-- A step of the system is at least its linearization, up to a factor of the infections:
`(1 - d) p + b (A p) (1 - 2 P) ≤ p'`, where `P` is the sum of `p`. -/
theorem le_nlds (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    (1 - d) * p i + b * (G.adjMatrix ℝ *ᵥ p) i * (1 - 2 * ∑ j, p j) ≤ nlds G b d p i := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).1
  have hS := mulVec_nonneg (G := G) hp0 i
  have hSP := mulVec_le_sum (G := G) hp0 i
  have hpP : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)
  have h1 : 0 ≤ (1 - d) * p i := mul_nonneg (by linarith [hd.2]) (hp0 i)
  have h2 : (1 - d) * p i ≤ p i := mul_le_of_le_one_left (hp0 i) (by linarith [hd.1])
  have hbS : 0 ≤ b * (G.adjMatrix ℝ *ᵥ p) i := mul_nonneg hb.1.le hS
  have hbS' : b * (G.adjMatrix ℝ *ᵥ p) i ≤ ∑ j, p j :=
    (mul_le_of_le_one_left hS hb.2).trans hSP
  rw [nlds_eq]
  nlinarith [noInfection_le (G := G) hb hp i,
    mul_le_mul_of_nonneg_left (one_sub_le_noInfection (G := G) hb hp i) h1,
    mul_le_mul_of_nonneg_left hbS' hbS, mul_le_mul_of_nonneg_left (h2.trans hpP) hbS]

/-- A node with an infected neighbor is infected at the next step with a positive probability. -/
theorem mul_le_nlds (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {i j : V} (hij : G.Adj i j) : b * p j ≤ nlds G b d p i := by
  have h1 : 0 ≤ (1 - d) * p i := mul_nonneg (by linarith [hd.2]) (hp i).1
  have h2 : noInfection G b p i ≤ 1 - b * p j := by
    classical
    rw [noInfection, ← Finset.mul_prod_erase _ _ ((G.mem_neighborFinset i j).2 hij)]
    refine mul_le_of_le_one_right (by linarith [(mul_mem_Icc hb hp j).2]) ?_
    exact Finset.prod_le_one₀ (fun j _ => by linarith [(mul_mem_Icc hb hp j).2])
      fun j _ => by linarith [(mul_mem_Icc hb hp j).1]
  rw [nlds_eq]
  nlinarith [mul_nonneg h1 (noInfection_mem (G := G) hb hp i).1]

end Step

/-- The pairing with an eigenvector of the symmetric matrix `A`. -/
theorem sum_mul_mulVec {u : V → ℝ} (hu : G.adjMatrix ℝ *ᵥ u = perronRoot (G.adjMatrix ℝ) • u)
    (p : V → ℝ) :
    ∑ i, u i * (G.adjMatrix ℝ *ᵥ p) i = perronRoot (G.adjMatrix ℝ) * ∑ i, u i * p i := by
  have h : u ⬝ᵥ G.adjMatrix ℝ *ᵥ p = p ⬝ᵥ G.adjMatrix ℝ *ᵥ u :=
    Matrix.IsSymm.dotProduct_mulVec_comm G.isSymm_adjMatrix
  rw [hu, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h
  simpa [dotProduct, mul_comm] using h

section Threshold

variable {b d : ℝ}

/-- A positive unit vector pairs with the probabilities between two multiples of their sum. -/
theorem exists_pairing_bounds {u : V → ℝ} (hu : ∀ i, 0 < u i) (hu1 : ∑ i, u i ^ 2 = 1) :
    (∃ m > 0, ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → m * ∑ i, p i ≤ ∑ i, u i * p i) ∧
      ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∑ i, u i * p i ≤ ∑ i, p i := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hu1
  refine ⟨?_, fun p hp => Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hp i) ?_⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min u
    refine ⟨u i₀, hu i₀, fun p hp => ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₀ i) (hp i)
  · have := Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg (u i))
      (Finset.mem_univ i)
    exact (sq_le_one_iff₀ (hu i).le).1 (this.trans_eq hu1)

variable [DecidableEq V]

/-- The matrix `S = (1 - d) I + b A` of the source, whose largest eigenvalue is `1 - d + b λ`. -/
theorem perronRoot_system_le [Nonempty V] (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1) :
    perronRoot ((1 - d) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ) ≤
      1 - d + b * perronRoot (G.adjMatrix ℝ) := by
  set S := (1 - d) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ with hS
  obtain ⟨v, -, hv0, h⟩ := exists_nonneg_eigenvector_perronRoot (A := S) fun i j => by
    rw [hS, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
    refine add_nonneg (mul_nonneg (by linarith [hd.2]) ?_) (mul_nonneg hb.1.le (adjMatrix_nonneg i j))
    split_ifs <;> simp
  have h1 : (perronRoot S - (1 - d)) / b ∈ spectrum ℝ (G.adjMatrix ℝ) := by
    refine mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, hv0, ?_⟩
    rw [hS, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at h
    rw [div_eq_inv_mul, mul_smul, sub_smul, ← h, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hb.1.ne', one_smul]
  have h2 := (abs_le.1 (abs_le_perronRoot h1)).2
  rw [div_le_iff₀' hb.1] at h2
  linarith

/-- **Theorems 3 and 4** (`chakrabarti2008:thm3`): the sum of the probabilities of infection is at most the
number of nodes times a power of `1 - d + b λ`, which is less than `1` below the threshold. The graph need
not be connected. The argument is the source's: the state is at most `Sᵗ` applied to the initial state, where
`S = (1 - d) I + b A`. The initial state is bounded here by the vector of ones. -/
theorem exponential_decay (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1) {p : V → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ∑ i, (nlds G b d)^[t] p i ≤
      Fintype.card V * (1 - d + b * perronRoot (G.adjMatrix ℝ)) ^ t := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  set S := (1 - d) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ with hS
  have hS0 (i j : V) : 0 ≤ S i j := by
    rw [hS, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
    refine add_nonneg (mul_nonneg (by linarith [hd.2]) ?_) (mul_nonneg hb.1.le (adjMatrix_nonneg i j))
    split_ifs <;> simp
  have hSs : S.IsSymm := by
    rw [hS, IsSymm, transpose_add, transpose_smul, transpose_smul, transpose_one,
      G.isSymm_adjMatrix.eq]
  have key (i : V) : (nlds G b d)^[t] p i ≤ ((S ^ t) *ᵥ 1) i := by
    induction t generalizing i with
    | zero => simpa using (hp i).2
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec]
      refine (nlds_le hb hd (iterate_mem hb hd hp t) i).trans ?_
      have h : (S *ᵥ (nlds G b d)^[t] p) i = (1 - d) * (nlds G b d)^[t] p i +
          b * (G.adjMatrix ℝ *ᵥ (nlds G b d)^[t] p) i := by
        rw [hS, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]; rfl
      rw [← h]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hS0 i j)
  calc ∑ i, (nlds G b d)^[t] p i ≤ 1 ⬝ᵥ (S ^ t) *ᵥ 1 := by
        simp only [dotProduct, Pi.one_apply, one_mul]
        exact Finset.sum_le_sum fun i _ => key i
    _ ≤ perronRoot S ^ t * ((1 : V → ℝ) ⬝ᵥ 1) := hSs.dotProduct_pow_mulVec_le hS0 t 1
    _ = Fintype.card V * perronRoot S ^ t := by simp [dotProduct, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (perronRoot_nonneg S) (perronRoot_system_le hb hd) t) (Nat.cast_nonneg _)

/-- **Theorem 2** (`chakrabarti2008:thm2`), for a strength that is not equal to the threshold: if
`1 / λ < b / d`, the sum of the probabilities of infection is eventually at least a positive constant, the
same for all initial probabilities that are not all `0`. The argument is not the source's: `⟨u, p⟩` grows by
a constant factor larger than `1` while the sum of the probabilities is small, and one step from a state in
which it is not small keeps a constant part of it. -/
theorem lingers [Nontrivial V] (hG : G.Connected) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (h : d < b * perronRoot (G.adjMatrix ℝ)) :
    ∃ ε > 0, ∀ p : V → ℝ, (∀ i, p i ∈ Set.Icc 0 1) → p ≠ 0 →
      ∀ᶠ t in atTop, ε ≤ ∑ i, (nlds G b d)^[t] p i := by
  obtain ⟨u, hu, hu1, hAu⟩ := hG.exists_pos_eigenvector
  obtain ⟨⟨m, hm, hlow⟩, hup⟩ := exists_pairing_bounds hu hu1
  set r := perronRoot (G.adjMatrix ℝ) with hrdef
  have hbr : 0 < b * r := hd.1.trans h
  set η := b * r - d with hη
  have hη0 : 0 < η := sub_pos.2 h
  set θ := η / (4 * (b * r)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set w := m * (b * θ / Fintype.card V) with hw
  have hw0 : 0 < w := by have := hb.1; positivity
  -- One step of the pairing with `u`.
  have step (p : V → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
      min w ((1 + η / 2) * ∑ i, u i * p i) ≤ ∑ i, u i * nlds G b d p i := by
    rcases le_or_gt (∑ i, p i) θ with hP | hP
    · refine (min_le_right _ _).trans ?_
      have hW : 0 ≤ ∑ i, u i * p i := Finset.sum_nonneg fun i _ => mul_nonneg (hu i).le (hp i).1
      calc (1 + η / 2) * ∑ i, u i * p i
          ≤ (1 - d + b * r * (1 - 2 * ∑ j, p j)) * ∑ i, u i * p i := by
            refine mul_le_mul_of_nonneg_right ?_ hW
            have : b * r * ∑ j, p j ≤ η / 4 := by
              calc b * r * ∑ j, p j ≤ b * r * θ := mul_le_mul_of_nonneg_left hP hbr.le
                _ = η / 4 := by rw [hθ, mul_div_assoc', mul_comm, mul_div_mul_right _ _ hbr.ne']
            nlinarith
        _ = (1 - d) * ∑ i, u i * p i +
              b * (1 - 2 * ∑ j, p j) * ∑ i, u i * (G.adjMatrix ℝ *ᵥ p) i := by
            rw [sum_mul_mulVec hAu]; ring
        _ = ∑ i, u i * ((1 - d) * p i + b * (G.adjMatrix ℝ *ᵥ p) i * (1 - 2 * ∑ j, p j)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (le_nlds hb hd hp i) (hu i).le
    · refine (min_le_left _ _).trans ?_
      obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
        (f := fun _ : V => (∑ i, p i) / Fintype.card V) (g := p) Finset.univ_nonempty (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne'])
      obtain ⟨i, hij⟩ := hG.exists_adj j
      have hnn : ∀ i, 0 ≤ nlds G b d p i := fun i => (nlds_mem hb hd hp i).1
      refine le_trans ?_ (hlow _ hnn)
      refine mul_le_mul_of_nonneg_left ?_ hm.le
      calc b * θ / Fintype.card V = b * (θ / Fintype.card V) := by ring
        _ ≤ b * p j := mul_le_mul_of_nonneg_left
            ((div_le_div_of_nonneg_right hP.le hn.le).trans hj) hb.1.le
        _ ≤ nlds G b d p i := mul_le_nlds hb hd hp hij.symm
        _ ≤ _ := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i)
  refine ⟨w, hw0, fun p hp hp0 => ?_⟩
  have hmem := iterate_mem (G := G) hb hd hp
  have hW0 : 0 < ∑ i, u i * p i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hp0
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hu i).le (hp i).1)
      ⟨i, Finset.mem_univ i, mul_pos (hu i) ((hp i).1.lt_of_ne' hi)⟩
  have key (t : ℕ) : min w ((1 + η / 2) ^ t * ∑ i, u i * p i) ≤ ∑ i, u i * (nlds G b d)^[t] p i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      refine le_trans ?_ (step _ (hmem t))
      refine le_min (min_le_left _ _) ?_
      rcases le_total w ((1 + η / 2) ^ t * ∑ i, u i * p i) with h | h
      · rw [min_eq_left h] at ih
        refine (min_le_left _ _).trans (ih.trans ?_)
        exact le_mul_of_one_le_left (hw0.le.trans ih) (by linarith)
      · rw [min_eq_right h] at ih
        refine (min_le_right _ _).trans ?_
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (by linarith)
  have hlim : Tendsto (fun t : ℕ => (1 + η / 2) ^ t * ∑ i, u i * p i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hW0
  filter_upwards [hlim.eventually_ge_atTop w] with t ht
  have := key t
  rw [min_eq_left ht] at this
  exact this.trans (hup _ fun i => (hmem t i).1)

end Threshold

end External.Chakrabarti2008
