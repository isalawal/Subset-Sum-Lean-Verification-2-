import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Contour estimate and absolute Fourier convergence on the radian circle. -/
noncomputable section
open Complex Set
open scoped Real
namespace Stage46
set_option maxHeartbeats 1200000

abbrev T : ℝ := 2 * Real.pi
local instance periodPositive : Fact (0 < T) := ⟨by unfold T; positivity⟩

structure Strip (H : ℂ → ℂ) (h M : ℝ) : Prop where
  width : 0 < h
  bound : 0 ≤ M
  periodic : Function.Periodic H (T : ℂ)
  hol : ∀ z : ℂ, |z.im| ≤ h → DifferentiableAt ℂ H z
  sup : ∀ z : ℂ, |z.im| ≤ h → ‖H z‖ ≤ M

def wave (n : ℤ) (z : ℂ) := Complex.exp (n * I * z)
def integrand (H : ℂ → ℂ) (n : ℤ) (z : ℂ) := wave (-n) z * H z
def coeff (H : ℂ → ℂ) (n : ℤ) : ℂ :=
  (1/T) • intervalIntegral (fun x : ℝ => integrand H n x) 0 T MeasureTheory.volume

variable {H : ℂ → ℂ} {h M : ℝ}

theorem contour_shift (A : Strip H h M) (n : ℤ) (y : ℝ) (hy : |y| ≤ h) :
    coeff H n = (1/T) • intervalIntegral (fun x : ℝ => integrand H n (x + y*I)) 0 T MeasureTheory.volume := by
  have per (z : ℂ) : integrand H n (z + T) = integrand H n z := by
    unfold integrand wave
    rw [A.periodic z, mul_add, Complex.exp_add]
    have e : Complex.exp ((↑(-n) : ℂ) * I * T) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
      unfold T
      push_cast
      ring
    rw [e, mul_one]
  have vert (v : ℝ) : integrand H n (↑T + v * I) = integrand H n (v * I) := by
    rw [add_comm, per]
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (integrand H n) (0 : ℂ) ⟨T,y⟩ (by
      intro z hz
      have hz' : z.im ∈ uIcc (0 : ℝ) y := hz.2
      have him : |z.im| ≤ h := by
        rw [mem_uIcc] at hz'
        rw [abs_le] at hy ⊢
        rcases hz' with hz' | hz' <;> constructor <;> linarith [A.width]
      exact ((show DifferentiableAt ℂ (wave (-n)) z by unfold wave; fun_prop).mul
        (A.hol z him)).differentiableWithinAt)
  simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero, zero_add, vert] at hr
  rw [add_sub_cancel_right] at hr
  exact congrArg (fun z : ℂ => (1/T) • z) (sub_eq_zero.mp hr)

theorem coefficient_bound (A : Strip H h M) (n : ℤ) :
    ‖coeff H n‖ ≤ M * Real.exp (-h * |(n : ℝ)|) := by
  let y : ℝ := if 0 ≤ (n : ℝ) then -h else h
  have hy : |y| ≤ h := by
    unfold y
    split <;> simp [abs_of_pos A.width]
  have he : (n : ℝ) * y = -h * |(n : ℝ)| := by
    unfold y
    split
    · rename_i hn; rw [abs_of_nonneg hn]; ring
    · rename_i hn; rw [abs_of_neg (lt_of_not_ge hn)]; ring
  have hw (x : ℝ) : ‖integrand H n (x+y*I)‖ ≤ M * Real.exp (-h * |(n : ℝ)|) := by
    have hv : ‖H (x+y*I)‖ ≤ M := A.sup _ (by simpa using hy)
    rw [integrand, norm_mul, wave, Complex.norm_exp]
    have hre : ((↑(-n) : ℂ) * I * (x + y * I)).re = -h * |(n : ℝ)| := by
      rw [← he]; simp [Complex.mul_re,Complex.mul_im]
    rw [hre,mul_comm]
    exact mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
  have ht : 0 < T := periodPositive.out
  rw [contour_shift A n y hy,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/T)]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (fun x _ => hw x))
    (by positivity : 0 ≤ 1/T)).trans ?_
  rw [sub_zero, abs_of_pos ht]
  field_simp <;> exact le_rfl

theorem coeff_summable (A : Strip H h M) : Summable (coeff H) := by
  have q : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr A.width)
  have g := (summable_geometric_of_lt_one (Real.exp_pos _).le q).mul_left M
  apply Summable.of_nat_of_neg
  · apply Summable.of_norm_bounded g
    intro n
    simpa [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← Real.exp_nat_mul, mul_comm]
      using coefficient_bound A (n : ℤ)
  · apply Summable.of_norm_bounded g
    intro n
    simpa [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← Real.exp_nat_mul, mul_comm]
      using coefficient_bound A (-(n : ℤ))

theorem fourier_real (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle T) = wave n x := by
  rw [fourier_coe_apply, wave]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold T
  push_cast
  field_simp <;> ring

theorem fourier_equality (A : Strip H h M) (x : ℝ) :
    HasSum (fun n : ℤ => coeff H n * wave n x) (H x) := by
  have per : Function.Periodic (fun t : ℝ => H (t : ℂ)) T := by
    intro t; simp only [ofReal_add,A.periodic t]
  have hc : Continuous (fun t : ℝ => H (t : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (A.hol t (by simp [A.width.le])).continuousAt.comp continuous_ofReal.continuousAt
  let f : C(AddCircle T, ℂ) := ⟨per.lift, continuous_quot_lift _ hc⟩
  have ef (t : ℝ) : f (t : AddCircle T) = H t := rfl
  have e : fourierCoeff f = coeff H := by
    funext n
    rw [fourierCoeff_eq_intervalIntegral _ n 0,zero_add]
    simp only [fourier_real,smul_eq_mul,ef,coeff,integrand]
  have hsum : Summable (fourierCoeff f) := e.symm ▸ coeff_summable A
  simpa only [e, fourier_real, smul_eq_mul, ef] using
    has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle T)

#print axioms contour_shift
#print axioms coefficient_bound
#print axioms coeff_summable
#print axioms fourier_equality
end Stage46
