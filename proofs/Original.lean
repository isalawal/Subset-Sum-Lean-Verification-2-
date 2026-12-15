import Moments
namespace Stage47
open Stage46 Complex
noncomputable section
set_option maxHeartbeats 1200000

/-- P = 0 denotes Haar probability. Positive P uses exactly P points. -/
def expectation (P : ℕ) (f : ℝ → ℝ) :=
  if P = 0 then (1/T) * intervalIntegral f 0 T MeasureTheory.volume
  else (∑ j ∈ Finset.range P, f (T*j/P)) / P

def pair (x w : ℝ) := trigR rCoeffs (x+w) + trigR sCoeffs w
def mass (P : ℕ) (x : ℝ) := expectation P (fun w => unitWeight (pair x w))
def numerator (P : ℕ) (x : ℝ) := expectation P (fun w => unitWeight (pair x w)*pair x w)
def normOne (P : ℕ) (a : List ℤ) := expectation P (fun w => unitWeight (κ*trigR a w))
def actual (P : ℕ) (b : Bool) : ℝ :=
  lg (expectation P (fun x =>
    let c := mass P x
    let y := numerator P x/c
    let k := lg (normOne P rCoeffs) + lg (normOne P sCoeffs)
    let u := (κ-1)*y + lg c - k
    let w := (2-κ)*y - 2*lg c + k
    (2+2*Real.cos x) * Real.exp (Real.log 2 * (if b then q*(α*w-u) else p*(Δ-u)))))

theorem mean_real_eq (P : ℕ) (F : ℂ → ℂ) (f : ℝ → ℝ) (h : ∀ x : ℝ, F x = ↑(f x)) :
    (mean P F).re = expectation P f := by
  unfold mean expectation
  split
  · simp only [coeff,integrand,wave,neg_zero,Int.cast_zero,zero_mul,Complex.exp_zero,one_mul,h]
    rw [intervalIntegral.integral_ofReal]
    simp
  · rw [grid_eq P F (fun j => f (node P j)) (fun j => h _),ofReal_re]
    rfl

theorem mass_eq (P : ℕ) (x : ℝ) : (C P 0 x).re = mass P x := by
  apply mean_real_eq
  intro w
  simp only [kernelF,kernel,unitWeight,pair,pow_zero,mul_one,ofReal_exp,ofReal_mul,ofReal_add,
    coe_trig,waveR,ra,rb,sa,sb]

theorem numerator_eq (P : ℕ) (x : ℝ) : (C P 1 x).re = numerator P x := by
  apply mean_real_eq
  intro w
  simp only [kernelF,kernel,unitWeight,pair,pow_one,ofReal_exp,ofReal_mul,ofReal_add,
    coe_trig,waveR,ra,rb,sa,sb]

theorem norm_eq (P : ℕ) (a : List ℤ) : Z P a = normOne P a := by
  apply mean_real_eq
  intro w
  have hz : poly (fun _ => 0) (fun _ => 0) w = 0 := by simp [poly]
  simp only [normalF,kernel,zero_add,hz,add_zero,pow_zero,mul_one,unitWeight,
    ofReal_exp,ofReal_mul,coe_trig,waveR,mul_assoc]

theorem original_eq {P : ℕ} (hp : P = 0 ∨ 16 < P) (b : Bool) :
    logMoment P b = actual P b := by
  unfold logMoment moment
  rw [mean_real_eq P _ _ (weight_real hp b)]
  unfold actual
  apply congrArg lg
  apply congrArg (expectation P)
  funext x
  simp only [realWeight,mass_eq,numerator_eq,K,norm_eq]
  rfl
#print axioms original_eq
end
end Stage47
