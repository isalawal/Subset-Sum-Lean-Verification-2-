import CircleScore51
import Score

/-! Identification of the actual fixed-point grid with the exact
historical real scores, followed by score_gap and asTest. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000
open Stage46 Stage47 Stage48.Eval

def realAngle (x p : Int) : ℝ := 2*Real.pi*((x%p:Int):ℝ)/(p:ℝ)
def phaseRoot (a : ℝ) : ℂ := Complex.exp (⟨0,a⟩:ℂ)

theorem unitChar_eq_phaseRoot (x p : Int) : unitChar x p=phaseRoot (realAngle x p) := by
  apply Complex.ext <;> simp [unitChar,phaseRoot,realAngle,Complex.exp_re,Complex.exp_im]

theorem phaseRoot_add (a b : ℝ) : phaseRoot a*phaseRoot b=phaseRoot (a+b) := by
  unfold phaseRoot
  rw [←Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

theorem phaseRoot_pow (a : ℝ) (j : ℕ) :
    phaseRoot a^j=phaseRoot ((j:ℝ)*a) := by
  unfold phaseRoot
  rw [←Complex.exp_nat_mul]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem wave_trig (a : List Int) (x : ℝ) : waveExact (phaseRoot x) a=trigR a x := by
  unfold waveExact trigR
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  rw [phaseRoot_pow]
  simp only [phaseRoot,Complex.exp_re,Complex.exp_im,Real.exp_zero,one_mul,
    waveEntry,entry,coeffDen]
  push_cast
  ring

theorem rFrozen_eq : rFrozen=rCoeffs := by rfl
theorem sFrozen_eq : sFrozen=sCoeffs := by rfl
theorem kappa_eq : kappaReal=κ := by rfl

private theorem node_angle (P j : ℕ) (hj : j<circleSize P) :
    realAngle (j:Int) (circleSize P)=T*j/(circleSize P) := by
  have h : (j:Int)<(circleSize P:Int) := by exact_mod_cast hj
  unfold realAngle
  rw [Int.emod_eq_of_lt (by positivity) h]
  push_cast
  rfl

theorem node_wave_real (P : ℕ) (a : List Int) (j : ℕ) (hj : j<circleSize P) :
    nodeWaveExact P a j=trigR a (T*j/(circleSize P)) := by
  unfold nodeWaveExact nodeExact
  rw [unitChar_eq_phaseRoot,node_angle P j hj,wave_trig]

theorem shifted_wave_real (P : ℕ) (x : Int) (j : ℕ) (hj : j<circleSize P) :
    shiftedExact P x j=trigR rCoeffs (realAngle x P+T*j/(circleSize P)) := by
  unfold shiftedExact nodeExact
  rw [unitChar_eq_phaseRoot,unitChar_eq_phaseRoot,node_angle P j hj,phaseRoot_add,wave_trig,rFrozen_eq]

theorem test_kappa_real (P : ℕ) (y : Int) (a : List Int) :
    testKappaExact P y a=κ*trigR a (realAngle y P) := by
  unfold testKappaExact
  rw [unitChar_eq_phaseRoot,wave_trig,kappa_eq]

private theorem mean_grid (P : ℕ) (hp : 0<P) (f : ℝ→ℝ) :
    expectation (circleSize P) f=avgNode (circleSize P) (fun j=>f (T*j/(circleSize P))) := by
  have hn : circleSize P≠0 := by unfold circleSize; omega
  simp [expectation,avgNode,hn]

theorem grid_mass_real (P : ℕ) (hp : 0<P) (x : Int) :
    exactMass (circleSize P) (shiftedExact P x) (nodeWaveExact P sFrozen)=
      mass (size P) (realAngle x P) := by
  have n : size P=circleSize P := rfl
  unfold mass exactMass
  rw [n,mean_grid P hp]
  unfold avgNode
  congr 1
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [shifted_wave_real P x j (mem_range.mp hj),node_wave_real P sFrozen j (mem_range.mp hj),sFrozen_eq]
  rfl

theorem grid_norm_real (P : ℕ) (hp : 0<P) (a : List Int) :
    exactNorm (circleSize P) (nodeWaveExact P a)=normOne (size P) a := by
  have n : size P=circleSize P := rfl
  unfold normOne exactNorm
  rw [n,mean_grid P hp]
  unfold avgNode
  congr 1
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [node_wave_real P a j (mem_range.mp hj),kappa_eq]
  rfl

theorem grid_weighted_real (P : ℕ) (hp : 0<P) (x : Int) :
    exactWeighted (circleSize P) (shiftedExact P x) (nodeWaveExact P sFrozen) (shiftedExact P x)=
      weighted (size P) (realAngle x P) rCoeffs (realAngle x P) ∧
    exactWeighted (circleSize P) (shiftedExact P x) (nodeWaveExact P sFrozen) (nodeWaveExact P sFrozen)=
      weighted (size P) (realAngle x P) sCoeffs 0 := by
  have n : size P=circleSize P := rfl
  constructor <;> unfold exactWeighted weighted <;> rw [n,mean_grid P hp] <;>
    unfold avgNode <;> congr 1 <;> apply sum_congr rfl <;> intro j hj <;> dsimp only <;>
    rw [shifted_wave_real P x j (mem_range.mp hj),node_wave_real P sFrozen j (mem_range.mp hj),sFrozen_eq] <;>
    simp [pair,bitsWeight,unitWeight,lambda₂]

def realScoresAt (N : ℕ) (x y : ℝ) : Fin 5→ℝ :=
  ![lrScore N x,highScore N x,lowScore N x,
    lg (marginal N rCoeffs y),lg (marginal N sCoeffs y)]

def fullScores (P : ℕ) (x y : Int) : Fin 5→ℝ :=
  realScoresAt P (realAngle x P) (realAngle y P)

theorem gridIdeal_eq (P : ℕ) (hp : 0<P) (x y : Int) :
    gridIdeal P x y=realScoresAt (size P) (realAngle x P) (realAngle y P) := by
  obtain ⟨wr,ws⟩ := grid_weighted_real P hp x
  have nm := grid_mass_real P hp x
  have nr := grid_norm_real P hp rFrozen
  have ns := grid_norm_real P hp sFrozen
  have e : numerator (size P) (realAngle x P)=
    weighted (size P) (realAngle x P) rCoeffs (realAngle x P)+
    weighted (size P) (realAngle x P) sCoeffs 0 := by
    unfold numerator weighted
    have cr : Continuous (fun w=>unitWeight (pair (realAngle x P) w)*trigR rCoeffs (realAngle x P+w)) :=
      (weight_cont _).mul ((trig_cont _).comp (continuous_const.add continuous_id))
    have cs : Continuous (fun w=>unitWeight (pair (realAngle x P) w)*trigR sCoeffs (0+w)) := by
      simp only [zero_add]
      exact (weight_cont _).mul (trig_cont _)
    rw [←mean_add _ cr cs]
    simp [pair,mul_add]
  funext i
  fin_cases i <;> simp [gridIdeal,exactScores,realScoresAt,nm,wr,ws,nr,ns]
  · rw [lr_eq,e,add_div]
    rfl
  · rw [(scores (size P) (realAngle x P)).1,kappa_eq,rFrozen_eq]
    rfl
  · rw [(scores (size P) (realAngle x P)).2,kappa_eq,sFrozen_eq]
    rfl
  · rw [test_kappa_real,rFrozen_eq,marginal,log_ratio _ _ (normOne_pos _ _)]
    rfl
  · rw [test_kappa_real,sFrozen_eq,marginal,log_ratio _ _ (normOne_pos _ _)]
    rfl

/-- Uniform all five *actual integer* outputs in units 2^-40, at
arbitrary signed phases. No evaluator-specific accuracy premise. -/
theorem five_actual_scores (P : ℕ) (hp : 0<P) (x y : Int) :
    ∀ i, |(circleTestScores P x y i:ℝ)/2^40-fullScores P x y i|<1/2^40 := by
  apply five_tolerance_transfer
    (fun i=>(circleTestScores P x y i:ℝ)/2^40)
    (fun i=>(circleRaw P x y i:ℝ)/scoreScale)
    (gridIdeal P x y) (fullScores P x y)
  · intro i
    exact asTest_accuracy (circleRaw P x y i)
  · exact circle_raw_accuracy P hp x y
  · rw [gridIdeal_eq P hp x y]
    obtain ⟨d,a,e,r,s⟩ := score_gap hp (realAngle x P) (realAngle y P)
    intro i
    fin_cases i <;> simp [fullScores,realScoresAt,abs_sub_comm] at * <;> assumption

#print axioms unitChar_eq_phaseRoot
#print axioms phaseRoot_add
#print axioms phaseRoot_pow
#print axioms wave_trig
#print axioms node_wave_real
#print axioms shifted_wave_real
#print axioms grid_mass_real
#print axioms grid_norm_real
#print axioms grid_weighted_real
#print axioms gridIdeal_eq
#print axioms five_actual_scores
end
end GateB.Numerics
