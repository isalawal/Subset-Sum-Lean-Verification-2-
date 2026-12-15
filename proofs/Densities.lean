import Original
namespace Stage47
open Stage46 Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem mean_add (P : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    expectation P (fun w => f w + g w) = expectation P f + expectation P g := by
  unfold expectation
  split
  · rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        mul_add]
  · rw [sum_add_distrib, add_div]

theorem mean_scale (P : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    expectation P (fun w => a * f w) = a * expectation P f := by
  unfold expectation
  split
  · rw [intervalIntegral.integral_const_mul]; ring
  · rw [← mul_sum]; ring

theorem mean_pos (P : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ w, 0 < f w) :
    0 < expectation P f := by
  unfold expectation
  split
  · have ht : 0 < T := periodPositive.out
    exact mul_pos (by positivity) (intervalIntegral.integral_pos ht hf.continuousOn
      (fun x _ => (h x).le) ⟨0,⟨le_rfl,ht.le⟩,h 0⟩)
  · rename_i hp
    exact div_pos (sum_pos (fun i _ => h _)
      ⟨0,mem_range.mpr (Nat.pos_of_ne_zero hp)⟩) (by positivity)

theorem trig_cont (a : List ℤ) : Continuous (trigR a) := by
  unfold trigR
  exact continuous_finset_sum _ (fun i _ => by fun_prop)
theorem pair_cont (x : ℝ) : Continuous (pair x) :=
  ((trig_cont rCoeffs).comp (continuous_const.add continuous_id)).add (trig_cont sCoeffs)
theorem weight_cont (x : ℝ) : Continuous (fun w => unitWeight (pair x w)) :=
  (continuous_const.mul (pair_cont x)).rexp
theorem mass_pos (P : ℕ) (x : ℝ) : 0 < mass P x :=
  mean_pos P (weight_cont x) (fun _ => Real.exp_pos _)
theorem normOne_pos (P : ℕ) (a : List ℤ) : 0 < normOne P a :=
  mean_pos P (continuous_const.mul (continuous_const.mul (trig_cont a))).rexp
    (fun _ => Real.exp_pos _)

def density (P : ℕ) (x w : ℝ) := unitWeight (pair x w) / mass P x
def marginal (P : ℕ) (a : List ℤ) (w : ℝ) :=
  unitWeight (κ * trigR a w) / normOne P a
def tilted (P : ℕ) (x : ℝ) (f : ℝ → ℝ) := expectation P (fun w => density P x w * f w)
def lrScore (P : ℕ) (x : ℝ) := tilted P x (fun w => lg (density P x w))
def highScore (P : ℕ) (x : ℝ) := tilted P x (fun w => lg (marginal P rCoeffs (x+w)))
def lowScore (P : ℕ) (x : ℝ) := tilted P x (fun w => lg (marginal P sCoeffs w))

theorem mean_density (P : ℕ) (x : ℝ) : expectation P (density P x) = 1 := by
  unfold density
  simp_rw [div_eq_inv_mul]
  rw [mean_scale]
  exact inv_mul_cancel₀ (mass_pos P x).ne'
theorem mean_marginal (P : ℕ) (a : List ℤ) : expectation P (marginal P a) = 1 := by
  unfold marginal
  simp_rw [div_eq_inv_mul]
  rw [mean_scale]
  exact inv_mul_cancel₀ (normOne_pos P a).ne'

theorem density_cont (P : ℕ) (x : ℝ) : Continuous (density P x) :=
  (weight_cont x).div_const _
theorem log_ratio (v z : ℝ) (hz : 0 < z) : lg (unitWeight v / z) = v - lg z := by
  unfold lg unitWeight
  rw [Real.log_div (Real.exp_pos _).ne' hz.ne',Real.log_exp,sub_div,mul_div_cancel_left₀ _ lambda_pos.ne']

theorem tilt_affine (P : ℕ) (x a b : ℝ) :
    tilted P x (fun w => a * pair x w - b) = a * (numerator P x / mass P x) - b := by
  have e : (fun w => density P x w * (a * pair x w - b)) =
      (fun w => a * (density P x w * pair x w) + (-b) * density P x w) := by
    funext w; ring
  have h : expectation P (fun w => density P x w * pair x w) = numerator P x / mass P x := by
    unfold density numerator
    simp_rw [div_eq_inv_mul,mul_assoc]
    rw [mean_scale]
  unfold tilted
  rw [e]
  have hc : Continuous (fun w => a * (density P x w * pair x w)) :=
    continuous_const.mul ((density_cont P x).mul (pair_cont x))
  have hd : Continuous (fun w => (-b) * density P x w) :=
    continuous_const.mul (density_cont P x)
  rw [mean_add P hc hd,mean_scale,mean_scale,h,mean_density]
  ring

theorem lr_eq (P : ℕ) (x : ℝ) :
    lrScore P x = numerator P x / mass P x - lg (mass P x) := by
  unfold lrScore
  have e : (fun w => lg (density P x w)) = (fun w => 1 * pair x w - lg (mass P x)) := by
    funext w
    rw [density,log_ratio _ _ (mass_pos _ _),one_mul]
  rw [e,tilt_affine,one_mul]

theorem high_low_eq (P : ℕ) (x : ℝ) :
    highScore P x + lowScore P x = κ * (numerator P x / mass P x) -
      (lg (normOne P rCoeffs) + lg (normOne P sCoeffs)) := by
  unfold highScore lowScore tilted marginal
  simp_rw [log_ratio _ _ (normOne_pos _ _)]
  rw [← mean_add P
    (f := fun w => density P x w * (κ * trigR rCoeffs (x+w) - lg (normOne P rCoeffs)))
    (g := fun w => density P x w * (κ * trigR sCoeffs w - lg (normOne P sCoeffs)))
    ((density_cont P x).mul
        ((continuous_const.mul ((trig_cont rCoeffs).comp
          (continuous_const.add continuous_id))).sub continuous_const))
        ((density_cont P x).mul ((continuous_const.mul (trig_cont sCoeffs)).sub continuous_const)),
    ← tilt_affine]
  unfold tilted
  apply congrArg (expectation P)
  funext w
  unfold pair
  ring

/-- Literal log-density scores under the tilted law. No reduction to H/C in this definition. -/
def densityMoment (P : ℕ) (b : Bool) :=
  lg (expectation P (fun x =>
    let d := lrScore P x
    let a := highScore P x
    let e := lowScore P x
    let u := a + e - d
    let w := 2*d - (a + e)
    (2 + 2*Real.cos x) * unitWeight (if b then q*(α*w-u) else p*(Δ-u))))

theorem density_eq (P : ℕ) (b : Bool) : densityMoment P b = actual P b := by
  unfold densityMoment actual
  apply congrArg lg
  apply congrArg (expectation P)
  funext x
  dsimp only [unitWeight,lambda₂]
  rw [high_low_eq,lr_eq]
  split <;> ring_nf
#print axioms mean_density
#print axioms mean_marginal
#print axioms lr_eq
#print axioms high_low_eq
#print axioms density_eq
end
end Stage47
