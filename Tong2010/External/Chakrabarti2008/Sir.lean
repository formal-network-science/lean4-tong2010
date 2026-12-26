module

public import Tong2010.External.Chakrabarti2008.Sis

/-! # Chakrabarti, Wang, Wang, Leskovec, Faloutsos 2008: the SIR model

Section 6.3 of the source conjectures that its threshold `1 / λ` also governs the
susceptible-infective-recovered model: "above threshold, it will infect a significant portion of the
population, while below threshold it will not spread". The source writes no equations for this model. Here
they are those of its system NLDS (equation (7)), with the difference that a node that is cured recovers
for good: `s` and `x` are the probabilities that a node is susceptible and infective, and

`s' = s ζ`, `x' = (1 - d) x + s (1 - ζ)`.

Like the system NLDS, these equations take the states of the nodes to be independent. In the random process
itself, the expected number of nodes that are ever infected is at most the number of nodes times the initial
one, above the threshold too. The source gives no proof. The two proofs here pair the state with the positive
unit eigenvector `u` of the adjacency matrix. -/

@[expose] public section

open Matrix Filter Topology SimpleGraph

namespace External.Chakrabarti2008

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A step of the SIR model, for the pair of the probabilities of being susceptible and of being
infective. -/
noncomputable def sir (b d : ℝ) (y : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (fun i => y.1 i * noInfection G b y.2 i,
    fun i => (1 - d) * y.2 i + y.1 i * (1 - noInfection G b y.2 i))

/-- The state at time `t`, when at time `0` node `i` is infective with probability `x i` and susceptible
otherwise. -/
noncomputable def sirState (b d : ℝ) (x : V → ℝ) (t : ℕ) : (V → ℝ) × (V → ℝ) :=
  (sir G b d)^[t] (fun i => 1 - x i, x)

/-- The expected number of nodes that were infected until time `t`: those that are not susceptible. -/
noncomputable def everInfected (b d : ℝ) (x : V → ℝ) (t : ℕ) : ℝ := ∑ i, (1 - (sirState G b d x t).1 i)

variable {G} {b d : ℝ} {x : V → ℝ}

/-- The probabilities of a state: `0 ≤ s`, `0 ≤ x` and `s + x ≤ 1`. -/
theorem sirState_mem (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    0 ≤ (sirState G b d x t).1 i ∧ 0 ≤ (sirState G b d x t).2 i ∧
      (sirState G b d x t).1 i + (sirState G b d x t).2 i ≤ 1 := by
  induction t generalizing i with
  | zero =>
    simp only [sirState, Function.iterate_zero, id]
    exact ⟨by linarith [(hx i).2], (hx i).1, by linarith⟩
  | succ t ih =>
    rw [sirState, Function.iterate_succ_apply', ← sirState]
    set y := sirState G b d x t with hy
    have hmem : ∀ j, y.2 j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(ih j).2.1, by linarith [ih j]⟩
    have hz := noInfection_mem (G := G) hb hmem i
    obtain ⟨h1, h2, h3⟩ := ih i
    refine ⟨mul_nonneg h1 hz.1, add_nonneg (mul_nonneg (by linarith [hd.2]) h2)
      (mul_nonneg h1 (sub_nonneg.2 hz.2)), ?_⟩
    simp only [sir]
    nlinarith [mul_nonneg hd.1.le h2]

theorem sirState_snd_mem (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    (sirState G b d x t).2 i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := sirState_mem (G := G) hb hd hx t i
  exact ⟨h.2.1, by linarith⟩

/-- The expected number of nodes that were infected does not decrease. -/
theorem everInfected_mono (hb : b ∈ Set.Ioc (0 : ℝ) 1) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : Monotone (everInfected G b d x) := by
  refine monotone_nat_of_le_succ fun t => Finset.sum_le_sum fun i _ => ?_
  have h : (sirState G b d x (t + 1)).1 i =
      (sirState G b d x t).1 i * noInfection G b (sirState G b d x t).2 i := by
    rw [sirState, Function.iterate_succ_apply', ← sirState]; rfl
  rw [h]
  have := mul_le_of_le_one_right (sirState_mem (G := G) hb hd hx t i).1
    (noInfection_mem (G := G) hb (sirState_snd_mem (G := G) hb hd hx t) i).2
  linarith

variable [DecidableEq V]

/-- **Section 6.3** (`chakrabarti2008:sir-below`): below the threshold the virus does not spread. The
expected number of nodes that are ever infected is at most a constant multiple of the initial one.
Argument: `⟨u, 1 - s⟩ + b λ / (d - b λ) ⟨u, x⟩` does not increase. -/
theorem sir_below [Nontrivial V] (hG : G.Connected) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (h : b * perronRoot (G.adjMatrix ℝ) < d) :
    ∃ C, ∀ x : V → ℝ, (∀ i, x i ∈ Set.Icc 0 1) → ∀ t, everInfected G b d x t ≤ C * ∑ i, x i := by
  obtain ⟨u, hu, hu1, hAu⟩ := hG.exists_pos_eigenvector
  obtain ⟨⟨m, hm, hlow⟩, hup⟩ := exists_pairing_bounds hu hu1
  set r := perronRoot (G.adjMatrix ℝ) with hr
  have hbr : 0 ≤ b * r := mul_nonneg hb.1.le (perronRoot_nonneg _)
  have hgap : 0 < d - b * r := sub_pos.2 h
  set c := b * r / (d - b * r) with hc
  have hc0 : 0 ≤ c := div_nonneg hbr hgap.le
  have hcd : c * (d - b * r) = b * r := div_mul_cancel₀ _ hgap.ne'
  refine ⟨m⁻¹ * (1 + c), fun x hx t => ?_⟩
  have key : ∑ i, u i * (1 - (sirState G b d x t).1 i) + c * ∑ i, u i * (sirState G b d x t).2 i ≤
      (1 + c) * ∑ i, u i * x i := by
    induction t with
    | zero =>
      simp only [sirState, Function.iterate_zero, id, sub_sub_cancel]
      linarith
    | succ t ih =>
      refine le_trans ?_ ih
      have hmem := sirState_mem (G := G) hb hd hx t
      have hmem' := sirState_snd_mem (G := G) hb hd hx t
      rw [sirState, Function.iterate_succ_apply', ← sirState]
      set y := sirState G b d x t with hy
      have hinf (i : V) : y.1 i * (1 - noInfection G b y.2 i) ≤ b * (G.adjMatrix ℝ *ᵥ y.2) i := by
        have h1 := one_sub_le_noInfection (G := G) hb hmem' i
        have h2 := (noInfection_mem (G := G) hb hmem' i).2
        have h3 : y.1 i ≤ 1 := by linarith [hmem i]
        nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]
      have hsum : ∑ i, u i * (y.1 i * (1 - noInfection G b y.2 i)) ≤ b * r * ∑ i, u i * y.2 i := by
        calc _ ≤ ∑ i, u i * (b * (G.adjMatrix ℝ *ᵥ y.2) i) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hinf i) (hu i).le
          _ = b * ∑ i, u i * (G.adjMatrix ℝ *ᵥ y.2) i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [sum_mul_mulVec hAu]; ring
      have e1 : ∑ i, u i * (1 - (sir G b d y).1 i) = ∑ i, u i * (1 - y.1 i) +
          ∑ i, u i * (y.1 i * (1 - noInfection G b y.2 i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [sir]; ring
      have e2 : ∑ i, u i * (sir G b d y).2 i = (1 - d) * ∑ i, u i * y.2 i +
          ∑ i, u i * (y.1 i * (1 - noInfection G b y.2 i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [sir]; ring
      rw [e1, e2]
      set S := ∑ i, u i * (y.1 i * (1 - noInfection G b y.2 i))
      set W := ∑ i, u i * y.2 i
      have h4 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 1 + c)
      have h5 : (1 + c) * (b * r * W) = c * d * W := by linear_combination (-W) * hcd
      linarith
  have h0 : 0 ≤ c * ∑ i, u i * (sirState G b d x t).2 i := mul_nonneg hc0 <|
    Finset.sum_nonneg fun i _ => mul_nonneg (hu i).le (sirState_mem (G := G) hb hd hx t i).2.1
  have h1 := hlow (fun i => 1 - (sirState G b d x t).1 i) fun i => by
    have := sirState_mem (G := G) hb hd hx t i
    linarith
  have h2 := mul_le_mul_of_nonneg_left (hup x fun i => (hx i).1) (by linarith : (0 : ℝ) ≤ 1 + c)
  rw [everInfected, mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hm]
  linarith

/-- **Section 6.3** (`chakrabarti2008:sir-above`): above the threshold the virus infects at least a
constant number of nodes, in expectation, however small the initial probabilities of infection are,
provided that they are not all `0`. Argument: while few nodes were infected, `⟨u, x⟩` grows by a constant
factor larger than `1`, and it is bounded. -/
theorem sir_above [Nontrivial V] (hG : G.Connected) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (h : d < b * perronRoot (G.adjMatrix ℝ)) :
    ∃ ε > 0, ∀ x : V → ℝ, (∀ i, x i ∈ Set.Icc 0 1) → x ≠ 0 →
      ∀ᶠ t in atTop, ε ≤ everInfected G b d x t := by
  obtain ⟨u, hu, hu1, hAu⟩ := hG.exists_pos_eigenvector
  obtain ⟨-, hup⟩ := exists_pairing_bounds hu hu1
  set r := perronRoot (G.adjMatrix ℝ) with hrdef
  have hbr : 0 < b * r := hd.1.trans h
  set η := b * r - d with hη
  have hη0 : 0 < η := sub_pos.2 h
  set ε := η / (4 * (b * r)) with hε
  have hε0 : 0 < ε := by positivity
  have hbε : b * r * ε = η / 4 := by
    rw [hε, mul_div_assoc', mul_comm, mul_div_mul_right _ _ hbr.ne']
  refine ⟨ε, hε0, fun x hx hx0 => ?_⟩
  have hmono := everInfected_mono (G := G) hb hd hx
  suffices ∃ t, ε ≤ everInfected G b d x t by
    obtain ⟨t, ht⟩ := this
    filter_upwards [eventually_ge_atTop t] with s hs using ht.trans (hmono hs)
  by_contra! hsmall
  have hW0 : 0 < ∑ i, u i * x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hu i).le (hx i).1)
      ⟨i, Finset.mem_univ i, mul_pos (hu i) ((hx i).1.lt_of_ne' hi)⟩
  have key (t : ℕ) : (1 + η / 2) ^ t * ∑ i, u i * x i ≤ ∑ i, u i * (sirState G b d x t).2 i := by
    induction t with
    | zero => simp [sirState]
    | succ t ih =>
      have hmem := sirState_mem (G := G) hb hd hx t
      have hmem' := sirState_snd_mem (G := G) hb hd hx t
      have hlt := hsmall t
      rw [everInfected] at hlt
      rw [sirState, Function.iterate_succ_apply', ← sirState]
      set y := sirState G b d x t with hy
      have hsum : ∑ i, y.2 i ≤ ε :=
        (Finset.sum_le_sum fun i _ => by linarith [hmem i]).trans hlt.le
      have hpt (i : V) : (1 - d) * y.2 i + b * (G.adjMatrix ℝ *ᵥ y.2) i * (1 - 2 * ε) ≤
          (sir G b d y).2 i := by
        have hS := mulVec_nonneg (G := G) (fun i => (hmem i).2.1) i
        have hSε := (mulVec_le_sum (G := G) (fun i => (hmem i).2.1) i).trans hsum
        have hbS : 0 ≤ b * (G.adjMatrix ℝ *ᵥ y.2) i := mul_nonneg hb.1.le hS
        have hbS' : b * (G.adjMatrix ℝ *ᵥ y.2) i ≤ ε := (mul_le_of_le_one_left hS hb.2).trans hSε
        have hs : 1 - y.1 i ≤ ε :=
          (Finset.single_le_sum (f := fun i => 1 - y.1 i) (fun j _ => by linarith [hmem j])
            (Finset.mem_univ i)).trans hlt.le
        have hz := noInfection_le (G := G) hb hmem' i
        have hz' := one_sub_le_noInfection (G := G) hb hmem' i
        have hz1 := (noInfection_mem (G := G) hb hmem' i).2
        simp only [sir]
        nlinarith [mul_le_mul_of_nonneg_left hbS' hbS, (hmem i).1,
          mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hz1), mul_le_mul_of_nonneg_left hz' hε0.le]
      calc (1 + η / 2) ^ (t + 1) * ∑ i, u i * x i
          = (1 + η / 2) * ((1 + η / 2) ^ t * ∑ i, u i * x i) := by ring
        _ ≤ (1 + η / 2) * ∑ i, u i * y.2 i := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - d) * ∑ i, u i * y.2 i +
              b * (1 - 2 * ε) * ∑ i, u i * (G.adjMatrix ℝ *ᵥ y.2) i := by
            rw [sum_mul_mulVec hAu]
            linear_combination (2 * ∑ i, u i * y.2 i) * hbε + (∑ i, u i * y.2 i) * hη
        _ = ∑ i, u i * ((1 - d) * y.2 i + b * (G.adjMatrix ℝ *ᵥ y.2) i * (1 - 2 * ε)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hu i).le
  have hlim : Tendsto (fun t : ℕ => (1 + η / 2) ^ t * ∑ i, u i * x i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hW0
  obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop (Fintype.card V : ℝ)).exists
  have h1 := (key t).trans (hup _ fun i => (sirState_mem (G := G) hb hd hx t i).2.1)
  have h2 : ∑ i, (sirState G b d x t).2 i ≤ Fintype.card V := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      (sirState_snd_mem (G := G) hb hd hx t i).2
  linarith

end External.Chakrabarti2008
