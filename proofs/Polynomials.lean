import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Stage46
open Complex Finset
set_option maxHeartbeats 800000

theorem trig_strip (z : ℂ) (t : ℝ) (ht : |z.im| ≤ t) :
    ‖cos z‖ ≤ Real.cosh t ∧ ‖sin z‖ ≤ Real.cosh t ∧
    |(cos z).im| ≤ Real.sinh t ∧ |(sin z).im| ≤ Real.sinh t := by
  have h₁ : Real.cosh z.im ≤ Real.cosh t :=
    Real.cosh_le_cosh.mpr (ht.trans (le_abs_self _))
  have h₂ : |Real.sinh z.im| ≤ Real.sinh t := by
    rw [Real.abs_sinh]; exact Real.sinh_le_sinh.mpr ht
  have e₁ : ‖exp (z*I)‖ = Real.exp (-z.im) := by simp [norm_exp,mul_re]
  have e₂ : ‖exp (-z*I)‖ = Real.exp z.im := by simp [norm_exp,mul_re]
  have hc : 2 * ‖cos z‖ ≤ Real.exp (-z.im) + Real.exp z.im := by
    have h := norm_add_le (exp (z*I)) (exp (-z*I))
    rw [← two_cos, norm_mul, e₁, e₂] at h
    simpa using h
  have hs : 2 * ‖sin z‖ ≤ Real.exp z.im + Real.exp (-z.im) := by
    have h := norm_sub_le (exp (-z*I)) (exp (z*I))
    have he := congrArg norm (two_sin z)
    rw [norm_mul,norm_mul,norm_I,mul_one] at he
    rw [e₂,e₁,← he] at h
    simpa using h
  have ci : (cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
    conv => lhs; rw [← re_add_im z,cos_add,cos_mul_I,sin_mul_I]
    simp [mul_im,mul_re]
    rfl
  have si : (sin z).im = Real.cos z.re * Real.sinh z.im := by
    conv => lhs; rw [← re_add_im z,sin_add,cos_mul_I,sin_mul_I]
    simp [mul_im,mul_re]
    rfl
  rw [Real.cosh_eq] at h₁
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [ci,abs_neg,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans h₂
  · rw [si,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h₂

def poly (a b : Fin 16 → ℝ) (z : ℂ) : ℂ :=
  ∑ j, ((a j : ℂ)*cos (((j.val:ℂ)+1)*z) + (b j : ℂ)*sin (((j.val:ℂ)+1)*z))

def envelope (a b : Fin 16 → ℝ) (h : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ j, (|a j|+|b j|)*g (((j.val:ℝ)+1)*h)

theorem poly_strip (a b : Fin 16 → ℝ) (z : ℂ) (h : ℝ) (hh : |z.im| ≤ h) :
    ‖poly a b z‖ ≤ envelope a b h Real.cosh ∧
    |(poly a b z).im| ≤ envelope a b h Real.sinh := by
  have steps (j : Fin 16) :
      |((((j.val:ℂ)+1)*z)).im| ≤ ((j.val:ℝ)+1)*h := by
    simp only [mul_im,add_re,add_im,natCast_re,natCast_im,one_re,one_im,
      zero_add,zero_mul,add_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j.val:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  unfold poly envelope
  constructor
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    obtain ⟨hc,hs,_,_⟩ := trig_strip _ _ (steps j)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,add_mul |a j| |b j|]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  · rw [im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    obtain ⟨_,_,hc,hs⟩ := trig_strip _ _ (steps j)
    rw [add_im,add_mul |a j| |b j|]
    refine (abs_add_le _ _).trans ?_
    simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

#print axioms trig_strip
#print axioms poly_strip
end Stage46
