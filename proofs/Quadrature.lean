import Constants
namespace Stage47
open Stage46 Complex Finset
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def mean (P : ℕ) (F : ℂ → ℂ) : ℂ := if P=0 then coeff F 0 else grid P F
def Large (P : ℕ) := P = 0 ∨ 256 ≤ P

theorem grow256 : 131000000001 < Real.exp ((1/10:ℝ)*256) := by
  have h : 131000000001 < Real.exp (256/10) := by
    simpa using strict_ok (whole_ok 131000000001) (ex_ok (frac_ok 256 10)) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem grow288 : 2900000000001 < Real.exp ((1/10:ℝ)*288) := by
  have h : 2900000000001 < Real.exp (288/10) := by
    simpa using strict_ok (whole_ok 2900000000001) (ex_ok (frac_ok 288 10)) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem mean_gap {F : ℂ → ℂ} {M : ℝ} (h : Strip F (1/10) M)
    {P : ℕ} (hp : Large P) : ‖mean P F - grid 288 F‖ ≤ M * val largeError := by
  have hm := h.bound
  have a : ‖mean P F - coeff F 0‖ ≤ M*(153/10000000000000) := by
    rcases hp with rfl|hp
    · simp only [mean,if_true,sub_self,norm_zero]; positivity
    have he : (131000000001:ℝ) < Real.exp (1/10 * (P:ℝ)) :=
      grow256.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hp) (by norm_num)))
    rw [mean,if_neg (show P≠0 by omega)]
    refine (trapezoid h P (by omega)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left he.le hm]
  have b : ‖grid 288 F - coeff F 0‖ ≤ M*(7/10000000000000) := by
    refine (trapezoid h 288 (by decide)).trans ?_
    push_cast
    rw [div_le_iff₀ (by linarith [grow288])]
    nlinarith [mul_le_mul_of_nonneg_left grow288.le hm]
  rw [← dist_eq_norm]
  apply (dist_triangle _ (coeff F 0) _).trans
  rw [dist_comm (coeff F 0),dist_eq_norm,dist_eq_norm]
  refine (add_le_add a b).trans_eq ?_
  norm_num [val,largeError,D]
  <;> ring

abbrev ra := co rCoeffs 0
abbrev rb := co rCoeffs 16
abbrev sa := co sCoeffs 0
abbrev sb := co sCoeffs 16
abbrev kernelF := kernel ra rb sa sb lambda₂
def normalF (a : List ℤ) := kernel (co a 0) (co a 16) (fun _ => 0) (fun _ => 0) (lambda₂*κ) 0 0
def Z (P : ℕ) (a : List ℤ) := (mean P (normalF a)).re
def lg (x : ℝ) := Real.log x / lambda₂
def K (P : ℕ) := lg (Z P rCoeffs) + lg (Z P sCoeffs)
def C (P : ℕ) (m : ℕ) (x : ℂ) := mean P (kernelF m x)
def A := env rCoeffs Real.cosh + env sCoeffs Real.cosh
theorem exp_bits (n : ℕ) : Real.exp (lambda₂*n) = 2^n := by
  rw [mul_comm,Real.exp_nat_mul,lambda₂,Real.exp_log (by norm_num)]
theorem relax {F : ℂ → ℂ} {M B : ℝ} {h : ℝ} (s : Strip F h M) (e : M ≤ B) :
    Strip F h B := ⟨s.width,s.bound.trans e,s.periodic,s.hol,fun z hz => (s.sup z hz).trans e⟩
theorem kernel_bound (m : ℕ) (x : ℝ) :
    Strip (kernelF m x) (1/10) (Real.exp (lambda₂*A) * A^m) := by
  have t := kernel_strip ra rb sa sb lambda₂ lambda_pos.le m x 0 (1/10) (by simp) (by norm_num)
  simpa only [zero_add, A, env] using t
theorem expA : Real.exp (lambda₂*A) ≤ 256 := by
  have ha : A ≤ (8:ℕ) := by unfold A; push_cast; linarith [normR,normS]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha lambda_pos.le)).trans
    ((exp_bits 8).trans_le (by norm_num))
theorem c_strip (x : ℝ) : Strip (kernelF 0 x) (1/10) 256 :=
  relax (kernel_bound 0 x) (by simpa using expA)
theorem h_strip (x : ℝ) : Strip (kernelF 1 x) (1/10) 2048 := by
  apply relax (kernel_bound 1 x)
  rw [pow_one]
  have ha : A ≤ 8 := by unfold A; linarith [normR,normS]
  exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans (by linarith [expA])
theorem z_strip (a : List ℤ) (ha : env a Real.cosh < 4) : Strip (normalF a) (1/10) 32 := by
  have hl := mul_pos lambda_pos (show 0 < κ by norm_num [κ])
  have h0 : envelope (fun _ => 0) (fun _ => 0) (1/10) Real.cosh = 0 := by simp [envelope]
  have t := kernel_strip (co a 0) (co a 16) (fun _ => 0) (fun _ => 0) _ hl.le 0 0 0 (1/10)
    (by simp) (by norm_num)
  simp only [zero_add,h0,add_zero,pow_zero,mul_one] at t
  apply relax t
  have hu : κ*env a Real.cosh ≤ (5:ℕ) := by unfold κ; push_cast; linarith
  rw [mul_assoc]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu lambda_pos.le)).trans
    ((exp_bits 5).trans_le (by norm_num))

#print axioms mean_gap
#print axioms c_strip
#print axioms h_strip
#print axioms z_strip
end
end Stage47
