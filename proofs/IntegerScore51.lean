import Std.Tactic

/-! Integer lemmas for the actual fixed.py rounding and projection.
No analytical approximation is asserted by this module. -/
namespace GateB.Numerics

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def near (a d : Int) : Int := (2*a+d)/(2*d)

/-- Python floor, including negative numerators, for a positive divisor. -/
theorem floor_residual (a d : Int) (hd : 0 < d) :
    0 ≤ a - (a/d)*d ∧ a - (a/d)*d < d := by
  have h1 := Int.ediv_mul_le a (Int.ne_of_gt hd)
  have h2 := Int.lt_ediv_add_one_mul_self a hd
  rw [Int.add_mul, Int.one_mul] at h2
  omega

/-- Exact signed nearest rounding, ties toward positive infinity. -/
theorem near_residual (a d : Int) (hd : 0 < d) :
    -d ≤ 2*(near a d*d-a) ∧ 2*(near a d*d-a) ≤ d := by
  have h := floor_residual (2*a+d) (2*d) (by omega)
  change 0 ≤ 2*a+d-near a d*(2*d) ∧
    2*a+d-near a d*(2*d) < 2*d at h
  rw [Int.mul_comm 2 d, ← Int.mul_assoc, Int.mul_comm (near a d*d) 2] at h
  omega

/-- Last rounding needs only half a test unit of pre-round error.
All quantities are integers at a common scale; the analytical score
may first be enclosed between rational endpoints. -/
theorem final_budget (r v q h : Int) (_hh : 0 < h)
    (pre : -h ≤ 2*(v-q) ∧ 2*(v-q) ≤ h)
    (post : -h ≤ 2*(r-v) ∧ 2*(r-v) ≤ h) :
    -h ≤ r-q ∧ r-q ≤ h := by omega

/-- Raw translation before reducing modulo P; no prime or independence premise. -/
theorem translated (x h B l c theta : Int) :
    x+(h*B+l)*c+(-l*c-theta) = x+h*B*c-theta := by
  rw [Int.add_mul, Int.neg_mul]
  omega

theorem translated_mod (x h B l c theta P : Int) :
    (x+(h*B+l)*c+(-l*c-theta))%P = (x+h*B*c-theta)%P := by
  rw [translated]

/-- Exponent bookkeeping for the uncapped first moments, in common units.
H, L, M here are upper exponents, not random variables. -/
theorem moment_exponents
    (tau eta ep g d a e : Int)
    (hW : 2*d-a-e ≤ 2*tau-eta) :
    (tau-(d-a)+d-a+8*ep+g+2 ≤ tau+8*ep+g+2) ∧
    (eta-tau+(d-a)+d-e+8*ep+g+1 ≤ tau+8*ep+g+1) ∧
    (eta+d-a-e+12*ep+g+3 ≤ eta-(a+e-d)+12*ep+g+3) := by omega

theorem normalize_exponents (tau eta ep g u : Int) (he : 0 ≤ ep) :
    (tau+8*ep+g+2-(tau+20*ep) ≤ -6*ep+g+3) ∧
    (tau+8*ep+g+1-(tau+20*ep) ≤ -6*ep+g+3) ∧
    (eta-u+12*ep+g+3-(eta-u+18*ep) ≤ -6*ep+g+3) := by omega

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

/-- Kernel-reducible exact integer comparisons for Taylor and log tails.
Their analytic connection is a separate obligation. -/
theorem char_tail_certificate : 7^241 * 2^241 < fact 241 := by decide
theorem exp_tail_certificate : 729 * 6^193 * 2^160 < fact 193 := by decide
theorem log_tail_certificate : 9 * 2^160 < 4 * 3^193 := by decide
theorem error_budget_certificate :
    192*729 + 1 + 729*2^15 < (2:Nat)^26 ∧
    4*2^26 + 512*1024 + 1024 < (2:Nat)^30 ∧
    2^46 + 2^45 < (2:Nat)^119 := by decide

#print axioms floor_residual
#print axioms near_residual
#print axioms final_budget
#print axioms translated_mod
#print axioms moment_exponents
#print axioms normalize_exponents
#print axioms char_tail_certificate
#print axioms exp_tail_certificate
#print axioms log_tail_certificate
#print axioms error_budget_certificate

/-- Actual Python scaled Taylor recurrence, with the constant term at the
chosen scale.  Used at scales 2^448 and 2^160 respectively. -/
def taylorTerm (scale t : Int) : Nat → Int
  | 0 => scale
  | j+1 => (taylorTerm scale t j * t) / (scale * (Int.ofNat (j+1)))

/-- The actual odd-power recurrence in log_ratio. -/
def logTerm (scale z : Int) : Nat → Int
  | 0 => z
  | j+1 => (logTerm scale z j * z * z) / (scale*scale)

/-- Every actual Taylor step, including negative terms, has one signed
floor residual of magnitude less than one integer unit. -/
theorem taylor_residual (scale t : Int) (hs : 0 < scale) (j : Nat) :
    let d := scale * Int.ofNat (j+1)
    let a := taylorTerm scale t j * t
    0 ≤ a - taylorTerm scale t (j+1)*d ∧
    a - taylorTerm scale t (j+1)*d < d := by
  have hj : 0 < Int.ofNat (j+1) := Int.natCast_pos.mpr (Nat.succ_pos j)
  exact floor_residual _ _ (Int.mul_pos hs hj)

/-- Every actual log_ratio odd-power step has the same floor guarantee. -/
theorem log_residual (scale z : Int) (hs : 0 < scale) (j : Nat) :
    let d := scale*scale
    let a := logTerm scale z j * z*z
    0 ≤ a - logTerm scale z (j+1)*d ∧
    a - logTerm scale z (j+1)*d < d := by
  exact floor_residual _ _ (Int.mul_pos hs hs)

/-- Exact signed error propagation in integer cross-multiplied coordinates.
A rational exact current term num/den is compared with the stored u.
After multiplying by t/div and flooring, the entire change in the
cross-multiplied error is the new floor residual. -/
theorem propagation (u t div num den : Int) :
    let v := (u*t)/div
    den*div*v-num*t =
      (den*u-num)*t - den*(u*t-v*div) := by
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  rw [Int.mul_comm div (u*t/div)]
  omega

def ceil (a d : Int) : Int := -((-a)/d)

/-- Directional integer grid rounding, including signed scores. -/
theorem ceil_residual (a d : Int) (hd : 0 < d) :
    0 ≤ ceil a d*d-a ∧ ceil a d*d-a < d := by
  have h := floor_residual (-a) d hd
  unfold ceil
  rw [Int.neg_mul]
  omega

/-- The high/low translation is an invertible raw integer map. In the
finite residue model this is then read modulo P. -/
theorem translation_inverse (x theta hB l : Int) :
    let high := x+hB-theta
    let low := -l-theta
    (-l-low = theta) ∧ (high-hB+(-l-low) = x) := by
  dsimp
  omega

/-- Exact expansion of the integer pass threshold in symmetric.py. -/
theorem pass_expansion (z test m den num b grid K slack : Int) :
    z*K*den*grid ≥ test*m*(K*num*b-slack*den*grid) ↔
    z*K*den*grid + test*m*(slack*den*grid) ≥ test*m*(K*num*b) := by
  rw [Int.mul_sub]
  omega

#print axioms taylor_residual
#print axioms log_residual
#print axioms propagation
#print axioms ceil_residual
#print axioms translation_inverse
#print axioms pass_expansion

end GateB.Numerics
