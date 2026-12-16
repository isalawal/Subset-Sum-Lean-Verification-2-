import FilterReplay
open SubsetSumTransfer
noncomputable section
namespace Stage46
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def lnZ (f : G → ℝ) := Real.log (circleMean (fun i => Real.exp (f i)))
def score (w f : G → ℝ) := circleMean (fun i => w i * Real.log (f i))

private theorem normalized_log (w f : G → ℝ) (hw : circleMean w = 1) :
    score w (expDensity f) = circleMean (fun i => w i*f i) - lnZ f := by
  have hZ := circle_mean_positive (fun i => Real.exp (f i)) (fun _ => Real.exp_pos _)
  have h (i : G) : Real.log (expDensity f i) = f i - lnZ f := by
    rw [expDensity,Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp,lnZ]
  unfold score
  simp_rw [h,mul_sub]
  unfold circleMean at hw ⊢
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div]
  congr 1
  rw [mul_div_right_comm, hw, one_mul]

/-- Natural-log units throughout. Y is the numerator for r+s. The equality
    accounts for the normalization of K and both separate normalizations. -/
theorem filter_reduction (r s : G → ℝ) (κ : ℝ) (x : G) :
    let v := fun i => r (x+i) + s i
    let w := filterK r s x
    let D := score w w
    let A := score w (fun i => filterF r κ (x+i))
    let E := score w (filterG s κ)
    let Y := circleMean (fun i => Real.exp (v i)*v i)
    let C := circleMean (fun i => Real.exp (v i))
    let K := lnZ (fun i => κ*r i) + lnZ (fun i => κ*s i)
    A + E - D = (κ-1)*(Y/C) + Real.log C - K ∧
    2*D - A - E = (2-κ)*(Y/C) - 2*Real.log C + K := by
  intro v w D A E Y C K
  have hw : circleMean w = 1 := exp_density_mean v
  have hc : 0 < C := circle_mean_positive _ (fun _ => Real.exp_pos _)
  have he : circleMean (fun i => w i * v i) = Y/C := by
    have h (i : G) : w i * v i = Real.exp (v i)*v i / C := by
      change Real.exp (v i) / C * v i = _
      ring
    simp_rw [h]
    unfold Y
    rw [circleMean, ← Finset.sum_div, circleMean]
    ring
  have hd : D = Y/C - Real.log C := by
    exact (normalized_log w v hw).trans (by rw [he]; rfl)
  have hf : (fun i => filterF r κ (x+i)) = expDensity (fun i => κ*r (x+i)) := by
    funext i
    unfold filterF expDensity
    rw [circle_mean_shift (fun j => Real.exp (κ*r j)) x]
  have hfZ : lnZ (fun i => κ*r (x+i)) = lnZ (fun i => κ*r i) := by
    unfold lnZ
    rw [circle_mean_shift (fun j => Real.exp (κ*r j)) x]
  have hsum : A + E = κ * (Y/C) - K := by
    unfold A E filterG
    rw [hf,normalized_log _ _ hw,normalized_log _ _ hw,hfZ,← he]
    have hs : circleMean (fun i => w i*(κ*r (x+i))) + circleMean (fun i => w i*(κ*s i)) =
        κ * circleMean (fun i => w i*v i) := by
      unfold circleMean
      rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum]
      apply congrArg (fun y : ℝ => y / (Fintype.card G : ℝ))
      exact Finset.sum_congr rfl (fun i _ => by unfold v; ring)
    unfold K
    linarith only [hs]
  constructor <;> linarith only [hsum,hd]

#print axioms filter_reduction
end Stage46
