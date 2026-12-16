import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Hereditary-distance budget: arithmetic kernel

Uncompiled proof draft targeting Lean 4.19.0 / Mathlib v4.19.0.
This file does not formalize the combinatorial interpretation of the moments.
No changes to the earlier Subset Sum Lean modules.
-/
namespace SmallLayer

/-- A division-free scalar step for the two sections of a hereditary family.
`a,b` are section cardinalities. `x,y` are weighted deletion moments, where
`y` is the minimum-distance moment for the section including the last bit.
`C` is the previous dimension's budget (6^n in the application).
The constraint `b*y ≤ C` remains meaningful if `b=0`. -/
theorem section_budget_rat (a b x y C : ℚ)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 ≤ C)
    (hax : a*x ≤ C) (hby : b*y ≤ C) (hyx : y ≤ 2*x) :
    (a+b)*(2*x+y) ≤ 6*C := by
  by_cases hs : 2*b ≤ a
  · have hs1 : 2*x+y ≤ 4*x := by linarith
    have hs2 : 2*(a+b) ≤ 3*a := by linarith
    calc
      (a+b)*(2*x+y) ≤ (a+b)*(4*x) :=
        mul_le_mul_of_nonneg_left hs1 (add_nonneg ha.le hb)
      _ = (2*(a+b))*(2*x) := by ring
      _ ≤ (3*a)*(2*x) :=
        mul_le_mul_of_nonneg_right hs2 (by linarith)
      _ = 6*(a*x) := by ring
      _ ≤ 6*C := mul_le_mul_of_nonneg_left hax (by norm_num)
  · have hbpos : 0 < b := by linarith
    have hab : 0 < a*b := mul_pos ha hbpos
    have h1 : (a*b)*(2*x+y) ≤ (2*b+a)*C := by
      have hleft := mul_le_mul_of_nonneg_left hax (show 0 ≤ 2*b by linarith)
      have hright := mul_le_mul_of_nonneg_left hby ha.le
      calc
        (a*b)*(2*x+y) = (2*b)*(a*x)+a*(b*y) := by ring
        _ ≤ (2*b)*C+a*C := add_le_add hleft hright
        _ = (2*b+a)*C := by ring
    have h2 : (a+b)*(2*b+a) ≤ 6*(a*b) := by
      have hgap := mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ 2*b-a by linarith)
      nlinarith only [hgap]
    have h3 : (a*b)*((a+b)*(2*x+y)) ≤ (a*b)*(6*C) := by
      calc
        (a*b)*((a+b)*(2*x+y)) = (a+b)*((a*b)*(2*x+y)) := by ring
        _ ≤ (a+b)*((2*b+a)*C) :=
          mul_le_mul_of_nonneg_left h1 (add_nonneg ha.le hb)
        _ = ((a+b)*(2*b+a))*C := by ring
        _ ≤ (6*(a*b))*C := mul_le_mul_of_nonneg_right h2 hC
        _ = (a*b)*(6*C) := by ring
    by_contra! hbad
    exact (not_lt_of_ge h3) (mul_lt_mul_of_pos_left hbad hab)

/-- Natural-number version, with no division, real logarithms, or limits. -/
theorem section_budget_nat (a b x y C : ℕ)
    (ha : 0 < a) (hba : b ≤ a)
    (hax : a*x ≤ C) (hby : b*y ≤ C) (hyx : y ≤ 2*x) :
    (a+b)*(2*x+y) ≤ 6*C := by
  have h := section_budget_rat (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) (C : ℚ)
    (by exact_mod_cast ha) (by positivity) (by exact_mod_cast hba)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hax) (by exact_mod_cast hby) (by exact_mod_cast hyx)
  exact_mod_cast h

/-- With no upper section, its count is zero and its moment is `2*x`. -/
theorem empty_upper_budget (a x C : ℕ)
    (ha : 0 < a) (hax : a*x ≤ C) : a*(4*x) ≤ 6*C := by
  have h := section_budget_nat a 0 x (2*x) C ha (Nat.zero_le _) hax (by simp) (by rfl)
  simpa [show 2*x+2*x = 4*x by ring] using h

/-- Specialized recurrence suitable for induction on the dimension. -/
theorem hereditary_budget_step (n a b x y : ℕ)
    (ha : 0 < a) (hba : b ≤ a)
    (hax : a*x ≤ 6^n) (hby : b*y ≤ 6^n) (hyx : y ≤ 2*x) :
    (a+b)*(2*x+y) ≤ 6^(n+1) := by
  calc
    (a+b)*(2*x+y) ≤ 6*6^n := section_budget_nat a b x y (6^n) ha hba hax hby hyx
    _ = 6^(n+1) := by rw [pow_succ]; exact Nat.mul_comm _ _

#print axioms section_budget_rat
#print axioms section_budget_nat
#print axioms empty_upper_budget
#print axioms hereditary_budget_step

end SmallLayer
