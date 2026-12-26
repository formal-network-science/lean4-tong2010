module

public import Tong2010.Defs

/-! # What the programs return, and their cost

The value and the cost of the constructions of `Tong2010.Defs`: the sum over a list, the vector, and the
search of the best element of a list. -/

@[expose] public section

namespace Tong2010.Prog

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (E : EigenSolver G) {α β : Type}

/-- What a program returns. -/
noncomputable def val (p : Prog V ℝ α) : α := (p.run E).1

/-- The number of operations of a program. -/
noncomputable def cost (p : Prog V ℝ α) : ℕ := (p.run E).2

@[simp] theorem val_ret (a : α) : (ret a : Prog V ℝ α).val E = a := rfl
@[simp] theorem cost_ret (a : α) : (ret a : Prog V ℝ α).cost E = 0 := rfl
@[simp] theorem val_const (z : ℤ) (k : ℝ → Prog V ℝ α) : (const z k).val E = (k z).val E := rfl
@[simp] theorem cost_const (z : ℤ) (k : ℝ → Prog V ℝ α) :
    (const z k).cost E = (k z).cost E + 1 := rfl
@[simp] theorem val_add (x y : ℝ) (k : ℝ → Prog V ℝ α) : (add x y k).val E = (k (x + y)).val E := rfl
@[simp] theorem cost_add (x y : ℝ) (k : ℝ → Prog V ℝ α) :
    (add x y k).cost E = (k (x + y)).cost E + 1 := rfl
@[simp] theorem val_sub (x y : ℝ) (k : ℝ → Prog V ℝ α) : (sub x y k).val E = (k (x - y)).val E := rfl
@[simp] theorem cost_sub (x y : ℝ) (k : ℝ → Prog V ℝ α) :
    (sub x y k).cost E = (k (x - y)).cost E + 1 := rfl
@[simp] theorem val_mul (x y : ℝ) (k : ℝ → Prog V ℝ α) : (mul x y k).val E = (k (x * y)).val E := rfl
@[simp] theorem cost_mul (x y : ℝ) (k : ℝ → Prog V ℝ α) :
    (mul x y k).cost E = (k (x * y)).cost E + 1 := rfl
open Classical in
@[simp] theorem val_le (x y : ℝ) (k : Bool → Prog V ℝ α) :
    (le x y k).val E = (k (decide (x ≤ y))).val E := rfl
open Classical in
@[simp] theorem cost_le (x y : ℝ) (k : Bool → Prog V ℝ α) :
    (le x y k).cost E = (k (decide (x ≤ y))).cost E + 1 := rfl
@[simp] theorem val_eigs (S : Finset V) (k : ℝ → (V → ℝ) → Prog V ℝ α) :
    (eigs S k).val E = (k (E.value S) (E.vector S)).val E := rfl
@[simp] theorem cost_eigs (S : Finset V) (k : ℝ → (V → ℝ) → Prog V ℝ α) :
    (eigs S k).cost E = (k (E.value S) (E.vector S)).cost E + E.ops S := rfl

theorem run_bind (p : Prog V ℝ α) (f : α → Prog V ℝ β) :
    (p.bind f).val E = (f (p.val E)).val E ∧ (p.bind f).cost E = p.cost E + (f (p.val E)).cost E := by
  induction p with
  | ret a => simp [bind]
  | const z k ih => simp only [bind, val_const, cost_const, ih, true_and]; omega
  | add x y k ih => simp only [bind, val_add, cost_add, ih, true_and]; omega
  | sub x y k ih => simp only [bind, val_sub, cost_sub, ih, true_and]; omega
  | mul x y k ih => simp only [bind, val_mul, cost_mul, ih, true_and]; omega
  | le x y k ih => simp only [bind, val_le, cost_le, ih, true_and]; omega
  | eigs S k ih => simp only [bind, val_eigs, cost_eigs, ih, true_and]; omega

@[simp] theorem val_bind (p : Prog V ℝ α) (f : α → Prog V ℝ β) :
    (p.bind f).val E = (f (p.val E)).val E := (run_bind E p f).1

@[simp] theorem cost_bind (p : Prog V ℝ α) (f : α → Prog V ℝ β) :
    (p.bind f).cost E = p.cost E + (f (p.val E)).cost E := (run_bind E p f).2

section Sum

variable {ι : Type} (f : ι → Prog V ℝ ℝ)

@[simp] theorem val_sum (l : List ι) : (sum f l).val E = (l.map fun i => (f i).val E).sum := by
  induction l with
  | nil => simp [sum]
  | cons i l ih => simp [sum, ih]

theorem cost_sum (l : List ι) : (sum f l).cost E = 1 + (l.map fun i => (f i).cost E + 1).sum := by
  induction l with
  | nil => simp [sum]
  | cons i l ih => simp only [sum, cost_bind, cost_add, cost_ret, ih, List.map_cons, List.sum_cons]; omega

/-- The cost of a sum whose terms have the same cost. -/
theorem cost_sum_const {c : ℕ} (hf : ∀ i, (f i).cost E = c) (l : List ι) :
    (sum f l).cost E = 1 + l.length * (c + 1) := by
  simp [cost_sum, hf]

end Sum

@[simp] theorem val_vector {n : ℕ} (f : Fin n → Prog V ℝ ℝ) (j : Fin n) :
    (vector f).val E j = (f j).val E := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [vector, val_bind, val_ret]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [ih]

theorem cost_vector {n : ℕ} (f : Fin n → Prog V ℝ ℝ) : (vector f).cost E = ∑ j, (f j).cost E := by
  induction n with
  | zero => simp [vector]
  | succ n ih => simp [vector, ih, Fin.sum_univ_succ]

section Best

variable {ι : Type} {better : ℝ → ℝ → Prog V ℝ Bool} {score : ι → Prog V ℝ ℝ} {q : ℝ → ℝ}

/-- The search returns an element of the list with the best score, when `better y x` tests whether
`q x < q y`. -/
theorem bestFrom_spec (hb : ∀ y x, (better y x).val E = true ↔ q x < q y) (l : List ι) (i : ι) :
    (bestFrom better score i ((score i).val E) l).val E ∈ i :: l ∧
      ∀ j ∈ i :: l, q ((score j).val E) ≤
        q ((score ((bestFrom better score i ((score i).val E) l).val E)).val E) := by
  induction l generalizing i with
  | nil => simp [bestFrom]
  | cons j l ih =>
    simp only [bestFrom, val_bind]
    by_cases h : (better ((score j).val E) ((score i).val E)).val E = true
    · rw [ite_eq_left h]
      obtain ⟨h1, h2⟩ := ih j
      refine ⟨List.mem_cons_of_mem _ h1, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ((hb _ _).1 h).le.trans (h2 j (List.mem_cons_self ..))
      · exact h2 m hm
    · rw [ite_eq_right h]
      obtain ⟨h1, h2⟩ := ih i
      refine ⟨?_, fun m hm => ?_⟩
      · rcases List.mem_cons.1 h1 with h1 | h1
        · rw [h1]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact h2 m (List.mem_cons_self ..)
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact (not_lt.1 fun h' => h ((hb _ _).2 h')).trans (h2 i (List.mem_cons_self ..))
          · exact h2 m (List.mem_cons_of_mem _ hm)

theorem cost_bestFrom (hc : ∀ y x, (better y x).cost E = 1) (l : List ι) (i : ι) (x : ℝ) :
    (bestFrom better score i x l).cost E = (l.map fun j => (score j).cost E + 1).sum := by
  induction l generalizing i x with
  | nil => simp [bestFrom]
  | cons j l ih =>
    simp only [bestFrom, cost_bind, hc, List.map_cons, List.sum_cons]
    split_ifs <;> rw [ih] <;> omega

theorem best_spec (hb : ∀ y x, (better y x).val E = true ↔ q x < q y) (i₀ : ι) {l : List ι}
    (hl : l ≠ []) :
    (best better score i₀ l).val E ∈ l ∧
      ∀ j ∈ l, q ((score j).val E) ≤ q ((score ((best better score i₀ l).val E)).val E) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons i l => simpa only [best, val_bind] using bestFrom_spec E hb l i

theorem cost_best_le (hc : ∀ y x, (better y x).cost E = 1) (i₀ : ι) (l : List ι) :
    (best better score i₀ l).cost E ≤ (l.map fun j => (score j).cost E + 1).sum := by
  cases l with
  | nil => simp [best]
  | cons i l =>
    simp only [best, cost_bind, cost_bestFrom E hc, List.map_cons, List.sum_cons]
    omega

theorem argmax_spec (score : ι → Prog V ℝ ℝ) (i₀ : ι) {l : List ι} (hl : l ≠ []) :
    (argmax score i₀ l).val E ∈ l ∧
      ∀ j ∈ l, (score j).val E ≤ (score ((argmax score i₀ l).val E)).val E :=
  best_spec E (q := id) (fun y x => by simp) i₀ hl

theorem argmin_spec (score : ι → Prog V ℝ ℝ) (i₀ : ι) {l : List ι} (hl : l ≠ []) :
    (argmin score i₀ l).val E ∈ l ∧
      ∀ j ∈ l, (score ((argmin score i₀ l).val E)).val E ≤ (score j).val E := by
  have h := best_spec E (better := fun y x => le x y fun b => ret !b) (score := score) (q := fun x => -x)
    (fun y x => by simp) i₀ hl
  exact ⟨h.1, fun j hj => neg_le_neg_iff.1 (h.2 j hj)⟩

theorem cost_argmax_le (score : ι → Prog V ℝ ℝ) (i₀ : ι) (l : List ι) :
    (argmax score i₀ l).cost E ≤ (l.map fun j => (score j).cost E + 1).sum :=
  cost_best_le E (fun y x => by simp) i₀ l

theorem cost_argmin_le (score : ι → Prog V ℝ ℝ) (i₀ : ι) (l : List ι) :
    (argmin score i₀ l).cost E ≤ (l.map fun j => (score j).cost E + 1).sum :=
  cost_best_le E (fun y x => by simp) i₀ l

end Best

end Tong2010.Prog
