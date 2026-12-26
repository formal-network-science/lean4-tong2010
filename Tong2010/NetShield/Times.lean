module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.Positivity

/-! # The times of the exhaustive searches (Section 5.1)

The two estimates of the paper for the best `5` nodes of a graph with `1000` nodes. Times are in seconds, and
a year has `365.25` days. -/

@[expose] public section

namespace Tong2010

/-- The number of seconds of a year. -/
noncomputable def year : ℝ := 365.25 * 24 * 60 * 60

/-- **Section 5.1** (`sec5.1:years`): at `0.01` second for each eigenvalue, Com-Eigs takes about `2615`
years. -/
theorem com_eigs_time :
    2614 * year < (Nat.choose 1000 5 : ℝ) * 0.01 ∧ (Nat.choose 1000 5 : ℝ) * 0.01 < 2615 * year := by
  have h : Nat.choose 1000 5 = 8250291250200 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  rw [h, year]
  norm_num

/-- **Section 5.1** (`sec5.1:months`): at `0.00001` second for each Shield-value, Com-Eval takes more than
two and a half years, and not about three months as printed. Three months (a quarter of a year) is about the
time at `0.000001` second for each. -/
theorem com_eval_time :
    2.6 * year < (Nat.choose 1000 5 : ℝ) * 0.00001 ∧
      |(Nat.choose 1000 5 : ℝ) * 0.000001 - year / 4| < year / 12 / 6 := by
  have h : Nat.choose 1000 5 = 8250291250200 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  rw [h, year]
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

end Tong2010
