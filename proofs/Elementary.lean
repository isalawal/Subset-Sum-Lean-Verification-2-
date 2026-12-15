import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Stage46
open Finset

theorem machin :
    Real.pi = 16 * Real.arctan (5:ℝ)⁻¹ - 4 * Real.arctan (239:ℝ)⁻¹ := by
  linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

theorem exponential_remainder (x : ℝ) (hx : |x| ≤ 1/2) (n : ℕ) (hn : 0 < n) :
    |Real.exp x - ∑ m ∈ range n, x ^ m / m.factorial| ≤ (1/2:ℝ)^n * (2/n.factorial) := by
  apply (Real.exp_bound (by linarith : |x| ≤ 1) hn).trans
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx n) ?_ (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n.succ : ℝ) ≤ 2*(n:ℝ) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring)

def logPoly (z : ℝ) (n : ℕ) := ∑ i ∈ range n, z^(i+1)/((i:ℝ)+1)

/-- Subtract the positive- and negative-argument expansions before
    rounding. At n = 180 the even powers cancel exactly. -/
theorem logarithm_remainder (z : ℝ) (hz : |z| ≤ 1/2) (n : ℕ) :
    |Real.log ((1+z)/(1-z)) - (logPoly z n - logPoly (-z) n)| ≤
      4*|z|^(n+1) := by
  have ht (x : ℝ) (h : |x| ≤ 1/2) :
      |logPoly x n + Real.log (1-x)| ≤ 2*|x|^(n+1) := by
    refine (Real.abs_log_sub_add_sum_range_le (by linarith : |x| < 1) n).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
    nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |x|^(n+1))]
  have hh := ht (-z) (by simpa using hz)
  rw [sub_neg_eq_add,abs_neg] at hh
  have h := abs_le.mp hz
  rw [Real.log_div (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0)]
  obtain ⟨a,b⟩ := abs_le.mp hh
  obtain ⟨c,d⟩ := abs_le.mp (ht z hz)
  exact abs_le.mpr ⟨by linarith only [a,d], by linarith only [b,c]⟩

/-- Error invariant of the reduced-exponential Horner loop. The floor
    error is below one unit and each step contracts by at least a half. -/
theorem horner_step (u v x e : ℝ) (hu : |u-v| ≤ 2) (hx : |x| ≤ 1/2)
    (he : |e| ≤ 1) : |(1+x*u+e)-(1+x*v)| ≤ 2 := by
  rw [show (1+x*u+e)-(1+x*v) = x*(u-v)+e by ring]
  have h := mul_le_mul hx hu (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  exact (abs_add_le _ _).trans (by linarith)

#print axioms machin
#print axioms exponential_remainder
#print axioms logarithm_remainder
#print axioms horner_step
end Stage46
