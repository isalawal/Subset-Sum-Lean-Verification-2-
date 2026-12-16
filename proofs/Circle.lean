import Densities
import Checksum

namespace Stage47
open SubsetSumTransfer Stage46 Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {P : ℕ} [NeZero P]

def angleAt (i : Fin P) := node P i.val
def fieldAt (a : List ℤ) (i : Fin P) := lambda₂ * trigR a (angleAt i)

theorem circle_eq (f : Fin P → ℝ) (g : ℝ → ℝ)
    (h : ∀ i, f i = g (angleAt i)) : circleMean f = expectation P g := by
  rw [circleMean,Fintype.card_fin,expectation,if_neg (NeZero.ne P),← Fin.sum_univ_eq_sum_range]
  exact congrArg (fun s : ℝ => s/P) (sum_congr rfl (fun i _ => h i))

theorem shifted (a : List ℤ) (x w : Fin P) :
    trigR a (angleAt (x+w)) = trigR a (angleAt x + angleAt w) := by
  apply Complex.ofReal_injective
  rw [coe_trig a (angleAt x + _),Complex.ofReal_add]
  exact (sample_shift a (NeZero.pos P) x.val w.val).symm

theorem exp_pair (x w : Fin P) :
    Real.exp (fieldAt rCoeffs (x+w) + fieldAt sCoeffs w) = unitWeight (pair (angleAt x) (angleAt w)) := by
  rw [fieldAt,fieldAt,shifted,← mul_add]
  rfl

theorem filter_density (x w : Fin P) :
    filterK (fieldAt rCoeffs) (fieldAt sCoeffs) x w = density P (angleAt x) (angleAt w) := by
  unfold filterK expDensity density mass
  rw [exp_pair, circle_eq _ (fun t => unitWeight (pair (angleAt x) t)) (exp_pair x)]

theorem filter_marginal (a : List ℤ) (w : Fin P) :
    expDensity (fun j => κ * fieldAt a j) w = marginal P a (angleAt w) := by
  have e (i : Fin P) : Real.exp (κ * fieldAt a i) = unitWeight (κ * trigR a (angleAt i)) := by
    rw [fieldAt,mul_left_comm]; rfl
  unfold expDensity marginal normOne
  rw [e,circle_eq _ (fun t => unitWeight (κ * trigR a t)) e]

theorem score_bits (x : Fin P) (f : Fin P → ℝ) (g : ℝ → ℝ) (h : ∀ i, f i = g (angleAt i)) :
    score (filterK (fieldAt rCoeffs) (fieldAt sCoeffs) x) f / lambda₂ =
      tilted P (angleAt x) (fun w => lg (g w)) := by
  unfold score
  rw [circle_eq _ (fun w => density P (angleAt x) w * Real.log (g w)) (fun i => by
    rw [filter_density,h])]
  unfold tilted lg
  rw [div_eq_inv_mul,← mean_scale]
  apply congrArg (expectation P)
  funext w; ring

def circleWeight (b : Bool) (x : Fin P) :=
  let r : Fin P → ℝ := fieldAt rCoeffs
  let s : Fin P → ℝ := fieldAt sCoeffs
  let z := filterK r s x
  let d := score z z / lambda₂
  let a := score z (fun j => filterF r κ (x+j)) / lambda₂
  let e := score z (filterG s κ) / lambda₂
  let u := a + e - d
  let w := 2*d - (a+e)
  (2 + 2*Real.cos (angleAt x)) * unitWeight (if b then q*(α*w-u) else p*(Δ-u))

theorem circle_actual (b : Bool) :
    lg (circleMean (circleWeight (P := P) b)) = actual P b := by
  rw [← density_eq,densityMoment]
  apply congrArg lg
  apply circle_eq
  intro i
  have h (j : Fin P) : filterF (fieldAt rCoeffs) κ (i+j) =
      marginal P rCoeffs (angleAt i + angleAt j) := by
    rw [filterF, filter_marginal, marginal, shifted]
    rfl
  unfold circleWeight
  dsimp only
  rw [score_bits _ _ _ (filter_density i),
    score_bits i _ (fun w => marginal P rCoeffs (angleAt i + w)) h,
    score_bits i (filterG (fieldAt sCoeffs) κ) (marginal P sCoeffs) (filter_marginal sCoeffs)]
  rfl
#print axioms filter_density
#print axioms filter_marginal
#print axioms circle_actual
end
end Stage47
