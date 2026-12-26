module

public import Tong2010.NetShield.Exhaustive

/-! # NetShield (Section 5.2, Algorithm 1)

NetShield selects `k` different nodes, each of which gives, with the nodes selected before it, the highest
Shield-value; and its cost. -/

@[expose] public section

open Matrix SimpleGraph

namespace Tong2010

open Prog

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The score that Algorithm 1 gives to node `j` when the nodes of `S` are selected. -/
noncomputable def score (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (S : List (Fin n)) (j : Fin n) :
    ℝ :=
  if j ∈ S then -1 else v j - 2 * (S.map fun i => A j i * u i).sum * u j

/-- The program for the vector `b = A(:,S) u(S)`. -/
def bProg (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (S : List (Fin n)) (j : Fin n) :
    Prog (Fin n) ℝ ℝ := Prog.sum (fun i => mul (A j i) (u i) ret) S

/-- The program for the scores. -/
def scoreProg (u v b : Fin n → ℝ) (S : List (Fin n)) (j : Fin n) : Prog (Fin n) ℝ ℝ :=
  if j ∈ S then const (-1) ret else
    const 2 fun two => mul two (b j) fun x => mul x (u j) fun y => sub (v j) y ret

theorem netShieldRound_eq (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (S : List (Fin n)) :
    netShieldRound A u v S = (vector (bProg A u S)).bind fun b => (vector (scoreProg u v b S)).bind
      fun score => match List.finRange n with
        | [] => ret S
        | i₀ :: l => (argmax (fun j => ret (score j)) i₀ (i₀ :: l)).bind fun i => ret (i :: S) := rfl

/-- One round adds a node with the highest score. -/
theorem val_netShieldRound (E : EigenSolver G) (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (S : List (Fin n)) (hn : n ≠ 0) :
    ∃ i, (netShieldRound A u v S).val E = i :: S ∧ ∀ j, score A u v S j ≤ score A u v S i := by
  have hb : (vector (bProg A u S)).val E = fun j => (S.map fun i => A j i * u i).sum := by
    ext j
    simp [bProg]
  have hs : (vector (scoreProg u v ((vector (bProg A u S)).val E) S)).val E = score A u v S := by
    ext j
    rw [hb, val_vector, scoreProg, score]
    split_ifs <;> simp
  rw [netShieldRound_eq, val_bind, val_bind, hs]
  obtain ⟨i₀, l, hl⟩ := List.exists_cons_of_ne_nil (l := List.finRange n) (by simpa using hn)
  have hmem (j : Fin n) : j ∈ i₀ :: l := hl ▸ List.mem_finRange j
  rw [hl]
  obtain ⟨-, h⟩ := argmax_spec E (fun j => ret (score A u v S j)) i₀ (List.cons_ne_nil i₀ l)
  exact ⟨(argmax (fun j => ret (score A u v S j)) i₀ (i₀ :: l)).val E, by simp only [val_bind, val_ret],
    fun j => by simpa using h j (hmem j)⟩

theorem cost_netShieldRound_le (E : EigenSolver G) (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (S : List (Fin n)) : (netShieldRound A u v S).cost E ≤ n * (2 * S.length + 6) := by
  have h1 : (vector (bProg A u S)).cost E = n * (1 + S.length * 2) := by
    have h (j : Fin n) : (bProg A u S j).cost E = 1 + S.length * 2 := by
      rw [bProg, cost_sum_const E (c := 1) _ fun i => by simp]
    simp [cost_vector, h]
  have h2 (b : Fin n → ℝ) : (vector (scoreProg u v b S)).cost E ≤ n * 4 := by
    rw [cost_vector]
    refine (Finset.sum_le_sum fun j _ => (?_ : _ ≤ 4)).trans_eq (by simp)
    rw [scoreProg]
    split_ifs <;> simp
  rw [netShieldRound_eq, cost_bind, cost_bind, h1]
  have h3 (s : Fin n → ℝ) : Prog.cost E (match List.finRange n with
        | [] => ret S
        | i₀ :: l => (argmax (fun j => ret (s j)) i₀ (i₀ :: l)).bind fun i => ret (i :: S)) ≤ n := by
    have hlen : (List.finRange n).length = n := List.length_finRange
    split
    · simp
    · rename_i i₀ l hl
      rw [hl] at hlen
      rw [cost_bind, cost_ret, add_zero]
      refine (cost_argmax_le E _ i₀ (i₀ :: l)).trans_eq ?_
      simpa [add_comm] using hlen
  have := h2 ((vector (bProg A u S)).val E)
  have := h3 ((vector (scoreProg u v ((vector (bProg A u S)).val E) S)).val E)
  calc _ ≤ n * (1 + S.length * 2) + (n * 4 + n) := by omega
    _ = _ := by ring

/-- Each node of the list gives, with the nodes after it, the highest value of `f`. -/
def IsGreedy (f : Finset (Fin n) → ℝ) (L : List (Fin n)) : Prop :=
  ∀ L₁ j L₂, L = L₁ ++ j :: L₂ → ∀ i ∉ L₂, f (insert i L₂.toFinset) ≤ f (insert j L₂.toFinset)

theorem IsGreedy.cons {f : Finset (Fin n) → ℝ} {S : List (Fin n)} (hS : IsGreedy f S) {i : Fin n}
    (h : ∀ j ∉ S, f (insert j S.toFinset) ≤ f (insert i S.toFinset)) : IsGreedy f (i :: S) := by
  intro L₁ j L₂ hL
  cases L₁ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    exact h
  | cons a L₁ => exact hS L₁ j L₂ (List.cons.inj hL).2

section Rounds

variable (E : EigenSolver G)

/-- A node that is not selected has a score that is its contribution to the Shield-value. -/
theorem score_eq {u v : Fin n → ℝ} (hv : ∀ j, v j = (2 * firstEigenvalue (G.adjMatrix ℝ) -
    G.adjMatrix ℝ j j) * u j ^ 2) {S : List (Fin n)} (hS : S.Nodup) {j : Fin n} (hj : j ∉ S) :
    score (G.adjMatrix ℝ) u v S j = shieldValue (G.adjMatrix ℝ) u (insert j S.toFinset) -
      shieldValue (G.adjMatrix ℝ) u S.toFinset := by
  rw [shieldValue_insert G.isSymm_adjMatrix (by simpa using hj), score, ite_eq_right hj, hv,
    List.sum_toFinset _ hS]

/-- A round adds a node that is not selected yet, and gives the highest Shield-value. -/
theorem netShieldRound_spec {u v : Fin n → ℝ} (hu : IsFirstEigenvector (G.adjMatrix ℝ) u)
    (hv : ∀ j, v j = (2 * firstEigenvalue (G.adjMatrix ℝ) - G.adjMatrix ℝ j j) * u j ^ 2)
    {S : List (Fin n)} (hS : S.Nodup) (hlt : S.length < n) :
    ∃ i ∉ S, (netShieldRound (G.adjMatrix ℝ) u v S).val E = i :: S ∧
      ∀ j ∉ S, shieldValue (G.adjMatrix ℝ) u (insert j S.toFinset) ≤
        shieldValue (G.adjMatrix ℝ) u (insert i S.toFinset) := by
  obtain ⟨i, hi, hmax⟩ := val_netShieldRound E (G.adjMatrix ℝ) u v S (by omega)
  have hscore {j : Fin n} (hj : j ∉ S) : 0 ≤ score (G.adjMatrix ℝ) u v S j := by
    rw [score_eq hv hS hj, shieldValue_insert G.isSymm_adjMatrix (by simpa using hj)]
    exact score_nonneg hu _ j
  obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ S := by
    by_contra! h
    have h1 : S.toFinset = Finset.univ := by ext j; simp [h j]
    have h2 := S.toFinset_card_le
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hiS : i ∉ S := fun h => by
    have h1 := (hscore hj₀).trans (hmax j₀)
    rw [score, ite_eq_left h] at h1
    linarith
  refine ⟨i, hiS, hi, fun j hj => ?_⟩
  have := hmax j
  rw [score_eq hv hS hj, score_eq hv hS hiS] at this
  linarith

theorem netShieldRounds_spec {u v : Fin n → ℝ} (hu : IsFirstEigenvector (G.adjMatrix ℝ) u)
    (hv : ∀ j, v j = (2 * firstEigenvalue (G.adjMatrix ℝ) - G.adjMatrix ℝ j j) * u j ^ 2) (k : ℕ)
    {S : List (Fin n)} (hS : S.Nodup) (hk : k + S.length ≤ n)
    (hg : IsGreedy (shieldValue (G.adjMatrix ℝ) u) S) :
    ((netShieldRounds (G.adjMatrix ℝ) u v k S).val E).length = k + S.length ∧
      ((netShieldRounds (G.adjMatrix ℝ) u v k S).val E).Nodup ∧
      IsGreedy (shieldValue (G.adjMatrix ℝ) u) ((netShieldRounds (G.adjMatrix ℝ) u v k S).val E) := by
  induction k generalizing S with
  | zero => simpa [netShieldRounds] using ⟨hS, hg⟩
  | succ k ih =>
    obtain ⟨i, hi, h, hmax⟩ := netShieldRound_spec E hu hv hS (by omega)
    rw [netShieldRounds, val_bind, h]
    have := ih (S := i :: S) (List.nodup_cons.2 ⟨hi, hS⟩) (by rw [List.length_cons]; omega)
      (hg.cons hmax)
    refine ⟨this.1.trans ?_, this.2⟩
    rw [List.length_cons]; omega

theorem length_netShieldRound {A : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n → ℝ} {S : List (Fin n)}
    (hn : n ≠ 0) : ((netShieldRound A u v S).val E).length = S.length + 1 := by
  obtain ⟨i, h, -⟩ := val_netShieldRound E A u v S hn
  rw [h, List.length_cons]

theorem cost_netShieldRounds_le (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (k : ℕ)
    (S : List (Fin n)) :
    (netShieldRounds A u v k S).cost E ≤ n * (k * (k + 2 * S.length + 5)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · induction k generalizing S with
    | zero => simp [netShieldRounds]
    | succ k ih =>
      rw [netShieldRounds, cost_bind]
      have h1 := cost_netShieldRound_le E A u v S
      have h2 := ih ((netShieldRound A u v S).val E)
      rw [zero_mul] at h1 h2 ⊢
      omega
  · induction k generalizing S with
    | zero => simp [netShieldRounds]
    | succ k ih =>
      rw [netShieldRounds, cost_bind]
      have h1 := cost_netShieldRound_le E A u v S
      have h2 := ih ((netShieldRound A u v S).val E)
      rw [length_netShieldRound E hn] at h2
      calc _ ≤ n * (2 * S.length + 6) + n * (k * (k + 2 * (S.length + 1) + 5)) := add_le_add h1 h2
        _ = n * ((k + 1) * (k + 1 + 2 * S.length + 5)) := by ring

end Rounds

/-- The program for the vector `v`, steps 3 to 5 of Algorithm 1. -/
def vProg (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (u : Fin n → ℝ) (j : Fin n) : Prog (Fin n) ℝ ℝ :=
  const 2 fun two => mul two lam fun x => sub x (A j j) fun y =>
    mul (u j) (u j) fun z => mul y z ret

theorem netShield_eq (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    netShield A k = eigs ∅ fun lam u => (vector (vProg A lam u)).bind fun v =>
      netShieldRounds A u v k [] := rfl

/-- **Section 5.2, Algorithm 1** (`alg:1`): NetShield returns `k` different nodes, and each of them, when
it is selected, is a node that gives, with the nodes selected before it, the highest Shield-value. The
list has the last selected node first. -/
theorem net_shield (E : EigenSolver G) {k : ℕ} (hk : k ≤ n) :
    let L := ((netShield (G.adjMatrix ℝ) k).run E).1
    L.length = k ∧ L.Nodup ∧
      ∀ L₁ j L₂, L = L₁ ++ j :: L₂ → ∀ i ∉ L₂,
        shieldValue (G.adjMatrix ℝ) (E.vector ∅) (insert i L₂.toFinset) ≤
          shieldValue (G.adjMatrix ℝ) (E.vector ∅) (insert j L₂.toFinset) := by
  intro L
  have hL : L = (netShieldRounds (G.adjMatrix ℝ) (E.vector ∅)
      ((vector (vProg (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅))).val E) k []).val E := by
    change (netShield (G.adjMatrix ℝ) k).val E = _
    rw [netShield_eq, val_eigs, val_bind]
  have hv (j : Fin n) : (vector (vProg (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅))).val E j =
      (2 * firstEigenvalue (G.adjMatrix ℝ) - G.adjMatrix ℝ j j) * E.vector ∅ j ^ 2 := by
    rw [val_vector, vProg, value_empty]
    simp only [val_const, val_mul, val_sub, val_ret]
    push_cast; ring
  have h := netShieldRounds_spec E E.vector_spec hv k (S := []) List.nodup_nil (by simpa using hk)
    fun L₁ j L₂ h => by simp at h
  rw [hL]
  exact ⟨by simpa using h.1, h.2⟩

/-- **Sections 6.3 and 8** (`sec8:linear`): the cost of NetShield is that of `λ` and `u`, and
`O(n k² + n)` for the selection. If computing `λ` and `u` takes a time linear in the numbers of nodes and
edges, then for a fixed `k`, and a connected graph with at least two nodes, the cost is at most linear in
the number of edges. -/
theorem net_shield_cost (E : EigenSolver G) (k : ℕ) :
    ((netShield (G.adjMatrix ℝ) k).run E).2 ≤ E.ops ∅ + 6 * (n * k ^ 2 + n) ∧
      ∀ c : ℕ, 2 ≤ n → G.Connected → E.ops ∅ ≤ c * (n + G.edgeFinset.card) →
        ((netShield (G.adjMatrix ℝ) k).run E).2 ≤ (3 * c + 12 * (k ^ 2 + 1)) * G.edgeFinset.card := by
  have h : (netShield (G.adjMatrix ℝ) k).cost E ≤ E.ops ∅ + 6 * (n * k ^ 2 + n) := by
    rw [netShield_eq, cost_eigs, cost_bind]
    have h1 : (vector (vProg (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅))).cost E = n * 5 := by
      rw [cost_vector, Finset.sum_congr rfl fun j _ => (by simp [vProg] :
        (vProg (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅) j).cost E = 5)]
      simp
    have h2 := cost_netShieldRounds_le E (G.adjMatrix ℝ) (E.vector ∅)
      ((vector (vProg (G.adjMatrix ℝ) (E.value ∅) (E.vector ∅))).val E) k []
    rw [List.length_nil, mul_zero, add_zero] at h2
    have h3 : k * (k + 5) ≤ 6 * k ^ 2 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · nlinarith
    have h4 := h2.trans (Nat.mul_le_mul_left n h3)
    rw [h1]
    calc _ ≤ n * 5 + n * (6 * k ^ 2) + E.ops ∅ := by omega
      _ ≤ _ := by nlinarith [Nat.zero_le n]
  refine ⟨h, fun c hn hG hc => h.trans ?_⟩
  have hn2 := card_le_two_mul hn hG
  set m := G.edgeFinset.card
  calc E.ops ∅ + 6 * (n * k ^ 2 + n) = E.ops ∅ + 6 * (k ^ 2 + 1) * n := by ring
    _ ≤ c * (3 * m) + 6 * (k ^ 2 + 1) * (2 * m) :=
        add_le_add (hc.trans (Nat.mul_le_mul_left c (by omega))) (Nat.mul_le_mul_left _ hn2)
    _ = _ := by ring

end Tong2010
