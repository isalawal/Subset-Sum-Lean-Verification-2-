import Densities

/-! Uniform *inner* quadrature for actual execution at any real shift.
The shifted numerator needed by A and E individually matters here. -/
namespace Stage48.Eval
open Stage46 Stage47 Complex
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def size (P : ℕ) := min P 1024

private theorem large {P : ℕ} (hp : 1024 ≤ P) :
    (2:ℝ)^147 < Real.exp (1/10 * (P:ℝ)) := by
  have t := pow_lt_pow_left₀ grow256 (by norm_num) (show 4 ≠ 0 by decide)
  rw [← Real.exp_nat_mul] at t
  have h : (1024:ℝ) ≤ P := by exact_mod_cast hp
  apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr
    (show (4:ℝ)*(1/10*256) ≤ 1/10*(P:ℝ) by linarith))
  exact lt_trans (by norm_num) t

private theorem err {F : ℂ → ℂ} (h : Strip F (1/10) 2048)
    {P : ℕ} (hp : 1024 ≤ P) :
    ‖mean P F - coeff F 0‖ ≤ 1/(2:ℝ)^129 := by
  rw [mean,if_neg (show P ≠ 0 by omega)]
  refine (trapezoid h P (by omega)).trans ?_
  have t := large hp
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

theorem gap {F : ℂ → ℂ} (h : Strip F (1/10) 2048) (P : ℕ) :
    |(mean P F).re - (mean (size P) F).re| ≤ 1/(2:ℝ)^128 := by
  by_cases hp : P ≤ 1024
  · rw [size,min_eq_left hp,sub_self,abs_zero]; positivity
  rw [size,min_eq_right (by omega),← sub_re]
  refine (abs_re_le_norm _).trans ?_
  rw [← dist_eq_norm]
  apply (dist_triangle _ (coeff F 0) _).trans
  rw [dist_comm (coeff F 0),dist_eq_norm,dist_eq_norm]
  exact (add_le_add (err h (by omega : 1024 ≤ P)) (err h (le_refl 1024))).trans (by norm_num)

def weighted (P : ℕ) (x : ℝ) (a : List ℤ) (z : ℝ) :=
  expectation P (fun w => unitWeight (pair x w) * trigR a (z+w))

def weightedF (x : ℝ) (a : List ℤ) (z : ℝ) (w : ℂ) :=
  kernelF 0 x w * waveR a (z+w)

theorem weighted_eq (P : ℕ) (x : ℝ) (a : List ℤ) (z : ℝ) :
    (mean P (weightedF x a z)).re = weighted P x a z := by
  apply mean_real_eq
  intro w
  simp only [weightedF,kernelF,kernel,unitWeight,pair,pow_zero,mul_one,ofReal_exp,
    ofReal_mul,ofReal_add,coe_trig,waveR,ra,rb,sa,sb]

theorem weighted_strip (x : ℝ) {a : List ℤ} (ha : env a Real.cosh < 4) (z : ℝ) :
    Strip (weightedF x a z) (1/10) 2048 := by
  have h := c_strip x
  refine ⟨h.width,by norm_num,?_,?_,?_⟩
  · intro w
    simp only [weightedF,h.periodic w,waveR,← add_assoc,poly_period _ _ (z+w)]
  · intro w hw
    apply (h.hol w hw).mul
    unfold waveR poly
    fun_prop
  · intro w hw
    have hc : ‖waveR a (z+w)‖ ≤ 4 :=
      (poly_strip (co a 0) (co a 16) (z+w) (1/10) (by simpa using hw)).1.trans ha.le
    rw [weightedF,norm_mul]
    exact (mul_le_mul (h.sup w hw) hc (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem scores (P : ℕ) (x : ℝ) :
    highScore P x = κ * (weighted P x rCoeffs x / mass P x) - lg (normOne P rCoeffs) ∧
    lowScore P x = κ * (weighted P x sCoeffs 0 / mass P x) - lg (normOne P sCoeffs) := by
  have score (a : List ℤ) (z : ℝ) :
      tilted P x (fun w => lg (marginal P a (z+w))) =
        κ * (weighted P x a z / mass P x) - lg (normOne P a) := by
    have e : (fun w => density P x w * lg (marginal P a (z+w))) =
        (fun w => κ * (density P x w * trigR a (z+w)) + (-lg (normOne P a)) * density P x w) := by
      funext w
      rw [marginal,log_ratio _ _ (normOne_pos P a)]
      ring
    have h : expectation P (fun w => density P x w * trigR a (z+w)) =
        weighted P x a z / mass P x := by
      unfold density weighted
      simp_rw [div_eq_inv_mul,mul_assoc]
      rw [mean_scale]
    unfold tilted
    rw [e,mean_add P (f := fun w => κ * (density P x w * trigR a (z+w)))
      (g := fun w => (-lg (normOne P a)) * density P x w)
      (continuous_const.mul ((density_cont P x).mul ((trig_cont a).comp
         (continuous_const.add continuous_id))))
      (continuous_const.mul (density_cont P x)),mean_scale,mean_scale,h,mean_density]
    ring
  exact ⟨score _ _,by simpa only [lowScore,zero_add] using score sCoeffs 0⟩

/-- Five primitive means needed for all three tilted scores and both tests.
The quadrature budget is per mean, before division and logarithms. -/
theorem inner_errors (P : ℕ) (x : ℝ) :
    |mass P x - mass (size P) x| ≤ 1/(2:ℝ)^128 ∧
    |weighted P x rCoeffs x - weighted (size P) x rCoeffs x| ≤ 1/(2:ℝ)^128 ∧
    |weighted P x sCoeffs 0 - weighted (size P) x sCoeffs 0| ≤ 1/(2:ℝ)^128 ∧
    |normOne P rCoeffs - normOne (size P) rCoeffs| ≤ 1/(2:ℝ)^128 ∧
    |normOne P sCoeffs - normOne (size P) sCoeffs| ≤ 1/(2:ℝ)^128 := by
  have hr : env rCoeffs Real.cosh < 4 := by linarith [normR]
  have hs : env sCoeffs Real.cosh < 4 := by linarith [normS]
  simp only [← mass_eq,← weighted_eq,← norm_eq,Z,C]
  exact ⟨gap (relax (c_strip x) (by norm_num)) P,
    gap (weighted_strip x hr x) P, gap (weighted_strip x hs 0) P,
    gap (relax (z_strip _ hr) (by norm_num)) P,
    gap (relax (z_strip _ hs) (by norm_num)) P⟩

#print axioms gap
#print axioms weighted_strip
#print axioms scores
#print axioms inner_errors
end
end Stage48.Eval
