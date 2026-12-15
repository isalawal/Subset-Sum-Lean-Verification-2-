import SeriesBridge51
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Analytic identification of the actual real recurrences.  The finite
exp2 sum is the frozen loop 0 through 192, with its stored argument. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 3000000

theorem idealTerm_normalized (scale t : Int) (hs : 0 < scale) (j : ℕ) :
    idealTerm scale t j/(scale:ℝ) =
      ((t:ℝ)/(scale:ℝ))^j/(j.factorial:ℝ) := by
  rw [idealTerm_closed]
  have hn : (scale:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hf : (j.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hn,hf] <;> ring

theorem idealLog_normalized (scale z : Int) (hs : 0 < scale) (j : ℕ) :
    idealLog scale z j/(scale:ℝ) = ((z:ℝ)/(scale:ℝ))^(2*j+1) := by
  rw [idealLog_closed scale z hs]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hs.ne')

theorem exp_identification (scale t : Int) (hs : 0 < scale) :
    HasSum (fun j => idealTerm scale t j/(scale:ℝ)) (Real.exp ((t:ℝ)/(scale:ℝ))) := by
  simp_rw [idealTerm_normalized scale t hs]
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem cos_identification (scale t : Int) (hs : 0 < scale) :
    HasSum (fun j : ℕ => (-1:ℝ)^j * (idealTerm scale t (2*j)/(scale:ℝ)))
      (Real.cos ((t:ℝ)/(scale:ℝ))) := by
  simp_rw [idealTerm_normalized scale t hs]
  simpa only [mul_div_assoc] using Real.hasSum_cos ((t:ℝ)/(scale:ℝ))

theorem sin_identification (scale t : Int) (hs : 0 < scale) :
    HasSum (fun j : ℕ => (-1:ℝ)^j * (idealTerm scale t (2*j+1)/(scale:ℝ)))
      (Real.sin ((t:ℝ)/(scale:ℝ))) := by
  simp_rw [idealTerm_normalized scale t hs]
  simpa only [mul_div_assoc] using Real.hasSum_sin ((t:ℝ)/(scale:ℝ))

theorem log_identification (scale z : Int) (hs : 0 < scale)
    (hz : |(z:ℝ)/(scale:ℝ)| < 1) :
    HasSum (fun j : ℕ => 2*(idealLog scale z j/(scale:ℝ))/(2*(j:ℝ)+1))
      (Real.log ((1+(z:ℝ)/(scale:ℝ))/(1-(z:ℝ)/(scale:ℝ)))) := by
  have zlo := (abs_lt.mp hz).1
  have zhi := (abs_lt.mp hz).2
  rw [Real.log_div (by linarith : 1+(z:ℝ)/(scale:ℝ) ≠ 0)
      (by linarith : 1-(z:ℝ)/(scale:ℝ) ≠ 0)]
  have h := Real.hasSum_log_sub_log_of_abs_lt_one hz
  convert h using 1
  funext j
  rw [idealLog_normalized scale z hs]
  ring

/-- The actual pi routine uses these two arctangent arguments, not the
historical alternative 1/5,1/239 formula. -/
theorem pi_identity : Real.pi = 4*(Real.arctan (1/2)+Real.arctan (1/3)) := by
  rw [Real.arctan_add (by norm_num : (1/2:ℝ)*(1/3)<1)]
  norm_num [Real.arctan_one] <;> ring

/-- Mathlib's complex exponential tail bound applies directly to the
actual frozen signed exponent; no range reduction is substituted. -/
theorem exp_tail193 (x : ℝ) (hx : |x| ≤ 6) :
    |Real.exp x - ∑ j ∈ range 193, x^j/(j.factorial:ℝ)| ≤ 1/2^160 := by
  have h : ‖(x:ℂ)‖ / ((193:ℕ).succ:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  have h' := Complex.exp_bound' h
  have e : (↑(Real.exp x - ∑ j ∈ range 193, x^j/(j.factorial:ℝ)):ℂ) =
      Complex.exp (x:ℂ) - ∑ j ∈ range 193, (x:ℂ)^j/(j.factorial:ℂ) := by
    push_cast <;> rfl
  rw [← e, Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at h'
  apply h'.trans
  have hp := pow_le_pow_left₀ (abs_nonneg x) hx 193
  have hfac : (0:ℝ) < (193:ℕ).factorial := by positivity
  calc
    _ ≤ (6:ℝ)^193/(193:ℕ).factorial*2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hfac.le) (by norm_num)
    _ ≤ 1/2^160 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hfac]
      norm_num [Nat.factorial]

/-- Actual fixed.py exp2 loop, before perturbing the stored exponent. -/
def expSum (t : Int) : Int := ∑ j ∈ range 193, taylorTerm (2^160) t j

theorem expSum_accuracy (t : Int) (ht : |(t:ℝ)/2^160| ≤ 6) :
    |(expSum t:ℝ)/2^160-Real.exp ((t:ℝ)/2^160)| ≤ 2^14/2^160 := by
  let s : Int := 2^160
  have sp : (0:ℝ) < (s:ℝ) := by norm_num [s]
  have h := taylor_sum_error s t (by decide : 0<s)
    (by norm_num [s] at *; linarith : |(t:ℝ)/(s:ℝ)| ≤ 7) 193
  have he : (expSum t:ℝ)/(s:ℝ) =
    (∑ j ∈ range 193, (taylorTerm s t j:ℝ))/(s:ℝ) := by
    unfold expSum s
    push_cast
    rfl
  have hi : (∑ j ∈ range 193, idealTerm s t j)/(s:ℝ) =
    ∑ j ∈ range 193, ((t:ℝ)/(s:ℝ))^j/(j.factorial:ℝ) := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    exact idealTerm_normalized s t (by decide) j
  have hd : |(expSum t:ℝ)/(s:ℝ) -
    ∑ j ∈ range 193, ((t:ℝ)/(s:ℝ))^j/(j.factorial:ℝ)| ≤ 64*193/(s:ℝ) := by
    rw [he,←hi,←sub_div,abs_div,abs_of_pos sp]
    exact div_le_div_of_nonneg_right h sp.le
  have ht' : |(t:ℝ)/(s:ℝ)| ≤ 6 := by norm_num [s] at ht ⊢; exact ht
  have hh := exp_tail193 _ ht'
  let a := (expSum t:ℝ)/(s:ℝ)
  let b := ∑ j ∈ range 193, ((t:ℝ)/(s:ℝ))^j/(j.factorial:ℝ)
  let c := Real.exp ((t:ℝ)/(s:ℝ))
  have htri : |a-c| ≤ |a-b|+|c-b| := by
    rw [show a-c=(a-b)-(c-b) by ring]
    exact abs_sub _ _
  change |a-b| ≤ _ at hd
  change |c-b| ≤ _ at hh
  have hf := htri.trans (add_le_add hd hh)
  norm_num [a,c,s] at hf ⊢
  exact hf.trans (by norm_num)

#print axioms idealTerm_normalized
#print axioms idealLog_normalized
#print axioms exp_identification
#print axioms cos_identification
#print axioms sin_identification
#print axioms log_identification
#print axioms pi_identity
#print axioms exp_tail193
#print axioms expSum_accuracy
end
end GateB.Numerics
