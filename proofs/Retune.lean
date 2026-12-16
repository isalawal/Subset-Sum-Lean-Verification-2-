import Envelope
import Entropy
namespace Stage48.Retune
open Stage47 Stage46 SubsetSumTransfer Finset Stage48.Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

/-- false moves one core. true moves both. Only moment costs are asserted here. -/
def time (j : Bool) : ℝ := if j then 487148/1000000 else 487335/1000000
def size (j : Bool) : ℝ := if j then 515766/1000000 else 515989/1000000
def gap (j : Bool) := size j - time j
def pivot (j : Bool) := 2*time j - size j
def tilt (j : Bool) := gap j / pivot j
def mix (j : Bool) := tilt j / α
def slope (j : Bool) := 1 / (mix j / q + (1-mix j)/p)
def θ (j : Bool) := slope j * mix j / q
def rawCap (j : Bool) := size j - 1/100000

theorem parameters (j : Bool) :
    0 < θ j ∧ θ j < 1 ∧ θ j*q + (1-θ j)*p = slope j ∧
    θ j*q*α = slope j * tilt j ∧
    rhoF + p*(gap j-Δ) ≤ rawCap j ∧
    rhoF - (1-θ j)*p*Δ ≤ rawCap j ∧ 1 ≤ slope j ∧
    slope j * (4*tilt j + 3) ≤ 32 ∧ 0 < tilt j ∧ 0 < pivot j := by
  cases j <;> norm_num [θ,slope,mix,tilt,gap,pivot,rawCap,time,size,α,Δ,η,τ,p,q,rhoF]

theorem convex_exp (x y a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Real.exp (a*x+(1-a)*y) ≤ a*Real.exp x+(1-a)*Real.exp y := by
  let z := a*x+(1-a)*y
  have h (v : ℝ) : (v-z+1)*Real.exp z ≤ Real.exp v := by
    rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    exact Real.add_one_le_exp _
  have hx := mul_le_mul_of_nonneg_left (h x) ha
  have hy := mul_le_mul_of_nonneg_left (h y) (sub_nonneg.mpr ha')
  unfold z at *
  linarith only [hx,hy]

variable {P n : ℕ} [NeZero P]
def power (j b : Bool) (x : Fin P) :=
  if b then slope j * (tilt j * (scores x).W - (scores x).U)
  else p * (gap j - (scores x).U)
def weight (j b : Bool) (x : Fin P) := lam x * unitWeight (power j b x)

theorem low (j : Bool) (x : Fin P) :
    weight j false x = unitWeight (p*(gap j-Δ))*circleWeight false x := by
  rw [circle_split, ← mul_assoc, mul_comm _ (lam _), mul_assoc]
  unfold weight power R unitWeight
  simp only [Bool.false_eq_true,if_false,← Real.exp_add]
  congr 2
  ring

theorem high (j : Bool) (x : Fin P) :
    weight j true x ≤ unitWeight (-(1-θ j)*p*Δ)*
      (θ j*circleWeight true x + (1-θ j)*circleWeight false x) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := parameters j
  have e : power j true x =
      -(1-θ j)*p*Δ + (θ j * R true x + (1-θ j)*R false x) := by
    simp only [power,R,Bool.false_eq_true,if_true,if_false]
    linarith only [congrArg (· * (scores x).U) hc,congrArg (· * (scores x).W) hd]
  have hh : 0 ≤ lam x := by rw [← norm_factor]; exact sq_nonneg _
  rw [weight,e,circle_split,circle_split]
  unfold unitWeight
  rw [mul_add,Real.exp_add,mul_add, mul_left_comm lambda₂ (θ j),mul_left_comm lambda₂ (1-θ j)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (convex_exp _ _ _ ha.le hb.le) (Real.exp_pos _).le) hh).trans_eq ?_
  ring

omit [NeZero P] in
private theorem scale (u : ℝ) (f : Fin P → ℝ) :
    circleMean (fun x => u * f x) = u * circleMean f := by
  rw [circleMean,← mul_sum,mul_div_assoc,circleMean]

theorem cap (j b : Bool) (hp : 36 ≤ P) :
    circleMean (weight (P := P) j b) < unitWeight (rawCap j) := by
  obtain ⟨ha,hb,_,_,hc,hd,_⟩ := parameters j
  have r := finite36 P hp
  have h0 := raw_moment r.1
  have h1 := raw_moment r.2
  have h (u : ℝ) (hu : rhoF + u ≤ rawCap j) :
      unitWeight u * unitWeight rhoF ≤ unitWeight (rawCap j) := by
    unfold unitWeight
    rw [← Real.exp_add,← mul_add,Real.exp_le_exp,add_comm]
    exact mul_le_mul_of_nonneg_left hu lambda_pos.le
  cases b
  · rw [show weight (P:=P) j false = _ from funext (low j),scale]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h0 (Real.exp_pos _)) (h _ hc)
  · have hu := Entropy.avg_le (fun x : Fin P => high j x)
    rw [scale] at hu
    refine lt_of_le_of_lt hu (lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ (Real.exp_pos _))
      (h _ (by linarith only [hd])))
    unfold circleMean at *
    rw [sum_add_distrib,← mul_sum,← mul_sum,add_div,mul_div_assoc,mul_div_assoc]
    linarith only [mul_lt_mul_of_pos_left h1 ha,mul_lt_mul_of_pos_left h0 (sub_pos.mpr hb)]

#print axioms parameters
#print axioms cap
end
end Stage48.Retune
