import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset Complex
namespace Stage46

/-- The exponents z include the ln 2 factor. We do not compare the
    moduli of each complex weight to its value on the real line. -/
theorem sector_bounds {ι : Type*} [Fintype ι] [Nonempty ι] (z v : ι → ℂ)
    (b R : ℝ) (hb : 0 < b) (hr : 0 ≤ R)
    (phase : ∀ i, b ≤ Real.cos (z i).im)
    (size : ∀ i, ‖v i‖ ≤ R) (center : ∑ i, (z i).re = 0) :
    (Fintype.card ι : ℝ)*b ≤ (∑ i, Complex.exp (z i)).re ∧
    ‖(∑ i, Complex.exp (z i)*v i)/(∑ i, Complex.exp (z i))‖ ≤ R/b := by
  have h₁ : (Fintype.card ι : ℝ) ≤ ∑ i, Real.exp (z i).re := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Real.add_one_le_exp (z i).re)
    simpa [Finset.sum_add_distrib, center] using h
  have h₂ : (∑ i, Real.exp (z i).re)*b ≤ (∑ i, Complex.exp (z i)).re := by
    rw [Finset.sum_mul,Complex.re_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [Complex.exp_re]
      exact mul_le_mul_of_nonneg_left (phase i) (Real.exp_pos _).le)
  have h₃ := (mul_le_mul_of_nonneg_right h₁ hb.le).trans h₂
  have h₄ := h₂.trans (Complex.re_le_norm _)
  have pos : 0 < ‖∑ i, Complex.exp (z i)‖ :=
    lt_of_lt_of_le (by positivity) (h₃.trans (Complex.re_le_norm _))
  refine ⟨h₃,?_⟩
  rw [norm_div, div_le_div_iff₀ pos hb]
  have hy : ‖∑ i, Complex.exp (z i)*v i‖ ≤ (∑ i, Real.exp (z i).re)*R := by
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun i _ => by
      rw [norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (size i) (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right hy hb.le).trans
    (by rw [mul_comm _ R, mul_assoc]; exact mul_le_mul_of_nonneg_left h₄ hr)

/-- Use the coefficient of H/C after combining a*omega - u. -/
theorem outer_exponents (p q a k Δ K L X B m : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hl : m ≤ L) (hx : |X| ≤ B) :
    p*(Δ-((k-1)*X+L-K)) ≤ p*(Δ+K-m+|k-1| *B) ∧
    q*(a*((2-k)*X-2*L+K)-((k-1)*X+L-K)) ≤
      q*((1+a)*K-(1+2*a)*m+|a*(2-k)-(k-1)| *B) := by
  have lin (c : ℝ) : c*X ≤ |c| *B := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  constructor
  · apply mul_le_mul_of_nonneg_left _ hp
    have h := lin (-(k-1))
    rw [abs_neg] at h
    linarith only [hl,h]
  · apply mul_le_mul_of_nonneg_left _ hq
    linarith only [lin (a*(2-k)-(k-1)), mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ 1+2*a)]

#print axioms sector_bounds
#print axioms outer_exponents
end Stage46
