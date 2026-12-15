import GridScoreBridge51
import Mathlib.Analysis.Complex.Norm

/-! Actual signed complex multiply/scale, sixteen successive powers and
polynomial accumulator from fixed.py. The input character guarantee is
an explicit hypothesis; it will be discharged by the char routine. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000

abbrev IPair := Int × Int

def waveScale : Int := 2^160

def decodePair (z : IPair) : ℂ :=
  ⟨(z.1:ℝ)/scoreScale,(z.2:ℝ)/scoreScale⟩

def mulPair (a b : IPair) : IPair :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def scalePair (z : IPair) (a b : Int) : IPair :=
  (near (z.1*a) b,near (z.2*a) b)

def roundMul (a b : IPair) : IPair := scalePair (mulPair a b) 1 waveScale

private theorem waveScale_real : (waveScale:ℝ)=scoreScale := by norm_num [waveScale,scoreScale]
private theorem scoreScale_pos : 0<scoreScale := by norm_num [scoreScale]

/-- Componentwise nearest rounding is charged exactly once in mul+scale. -/
theorem roundMul_accuracy (a b : IPair) :
    ‖decodePair (roundMul a b)-decodePair a*decodePair b‖ ≤ 1/scoreScale := by
  have hp : 0<waveScale := by decide
  have hr := near_scaled (a.1*b.1-a.2*b.2) waveScale hp
  have hi := near_scaled (a.1*b.2+a.2*b.1) waveScale hp
  push_cast at hr hi
  rw [waveScale_real] at hr hi
  have er : ((decodePair (roundMul a b)-decodePair a*decodePair b).re) =
      (near (a.1*b.1-a.2*b.2) waveScale:ℝ)/scoreScale -
        ((a.1:ℝ)*(b.1:ℝ)-(a.2:ℝ)*(b.2:ℝ))/scoreScale/scoreScale := by
    simp [decodePair,roundMul,scalePair,mulPair,Complex.mul_re]
    ring
  have ei : ((decodePair (roundMul a b)-decodePair a*decodePair b).im) =
      (near (a.1*b.2+a.2*b.1) waveScale:ℝ)/scoreScale -
        ((a.1:ℝ)*(b.2:ℝ)+(a.2:ℝ)*(b.1:ℝ))/scoreScale/scoreScale := by
    simp [decodePair,roundMul,scalePair,mulPair,Complex.mul_im]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [er,ei]
  norm_num [scoreScale] at *
  linarith

/-- The actual shifted character uses one rounded complex product, with
both input errors and their cross term accounted for. -/
theorem shifted_accuracy (a b : IPair) (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (ha : ‖decodePair a-u‖≤2/scoreScale) (hb : ‖decodePair b-v‖≤2/scoreScale) :
    ‖decodePair (roundMul a b)-u*v‖≤6/scoreScale := by
  let A := decodePair a
  let B := decodePair b
  have hB : ‖B‖≤1+2/scoreScale := by
    have h := norm_add_le (B-v) v
    rw [sub_add_cancel,hv] at h
    exact h.trans (by dsimp [B] at *; linarith)
  have e : ‖A*B-u*v‖≤‖A-u‖*‖B‖+‖u‖*‖B-v‖ := by
    rw [show A*B-u*v=(A-u)*B+u*(B-v) by ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
  have mul := mul_le_mul ha hB (norm_nonneg _) (div_nonneg (by norm_num) scoreScale_pos.le)
  rw [hu,one_mul] at e
  have hr := roundMul_accuracy a b
  have ht := norm_add_le (decodePair (roundMul a b)-A*B) (A*B-u*v)
  rw [show decodePair (roundMul a b)-A*B+(A*B-u*v)=decodePair (roundMul a b)-u*v by ring] at ht
  dsimp [A,B] at *
  norm_num [scoreScale] at *
  linarith

def wavePower (z : IPair) : ℕ → IPair
  | 0 => z
  | j+1 => roundMul (wavePower z j) z

/-- Power at loop index j is the (j+1)-st power. Includes the unused
seventeenth power computed in the final multiplication. -/
theorem wavePower_accuracy (z : IPair) (u : ℂ) (hu : ‖u‖=1)
    (hz : ‖decodePair z-u‖≤6/scoreScale) (j : ℕ) (hj : j≤16) :
    ‖decodePair (wavePower z j)-u^(j+1)‖≤10*((j:ℝ)+1)/scoreScale := by
  have hZ : ‖decodePair z‖≤1+6/scoreScale := by
    have h := norm_add_le (decodePair z-u) u
    rw [sub_add_cancel,hu] at h
    exact h.trans (by linarith)
  induction j with
  | zero =>
    simp only [wavePower,pow_one,Nat.cast_zero,zero_add,mul_one]
    exact hz.trans (by norm_num [scoreScale])
  | succ j ih =>
    have hj' : j≤16 := by omega
    have ih' := ih hj'
    let A := decodePair (wavePower z j)
    let U := u^(j+1)
    have hU : ‖U‖=1 := by simp [U,norm_pow,hu]
    have e : ‖A*decodePair z-U*u‖≤‖A-U‖*‖decodePair z‖+‖U‖*‖decodePair z-u‖ := by
      rw [show A*decodePair z-U*u=(A-U)*decodePair z+U*(decodePair z-u) by ring]
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
    have hm := mul_le_mul ih' hZ (norm_nonneg _) (div_nonneg (by positivity) scoreScale_pos.le)
    have hr := roundMul_accuracy (wavePower z j) z
    have ht := norm_add_le (decodePair (roundMul (wavePower z j) z)-A*decodePair z) (A*decodePair z-U*u)
    rw [show decodePair (roundMul (wavePower z j) z)-A*decodePair z+(A*decodePair z-U*u)=
      decodePair (roundMul (wavePower z j) z)-U*u by ring] at ht
    rw [hU,one_mul] at e
    rw [wavePower,pow_succ]
    change ‖decodePair (roundMul (wavePower z j) z)-U*u‖≤_
    have jbound : (j:ℝ)≤16 := by exact_mod_cast hj'
    push_cast
    dsimp [A,U] at *
    have bound : 1/scoreScale+10*((j:ℝ)+1)/scoreScale*(1+6/scoreScale)+6/scoreScale ≤ 10*((j:ℝ)+1+1)/scoreScale := by
      norm_num [scoreScale]
      linarith only [jbound]
    linarith only [ht,hr,e,hm,hz,bound]

def waveEntry (a : List Int) (j : ℕ) := a[j]?.getD 0

def waveAccumulator (z : IPair) (a : List Int) : Int :=
  ∑ j ∈ range 16, (waveEntry a j*(wavePower z j).1 +
    waveEntry a (j+16)*(wavePower z j).2)

def waveInt (z : IPair) (a : List Int) : Int := near (waveAccumulator z a) 100000000

def waveExact (u : ℂ) (a : List Int) : ℝ :=
  (∑ j ∈ range 16, ((waveEntry a j:ℝ)*(u^(j+1)).re +
      (waveEntry a (j+16):ℝ)*(u^(j+1)).im))/100000000

def coeffSize (a : List Int) : Int :=
  ∑ j ∈ range 16, (|waveEntry a j|+|waveEntry a (j+16)|)

def rFrozen : List Int :=
  [-21906005, -57136765, 2029217, 3551486, -29980185, -20394946, 12081306, -4071583, -3584483, -660591, -397568, 735657, 755777, -395701, 11408, 118944, 91094482, 978939, 47965898, -34814355, -7188544, 4893526, 1238565, -11736225, -1523226, -2207372, 278004, 168841, -661187, -334316, 232815, -7321]

def sFrozen : List Int :=
  [-20768810, 61179054, 2610896, 833729, -22022497, 21035204, 20472932, 2052141, -4696229, -1896746, 2939626, 690519, -355518, -299964, -5183, 129567, 96406193, 1400760, 38659280, 31952202, -7687640, -961920, -2874402, 10172019, -1842775, -3534599, -1090244, 275432, 606609, -344306, -147865, -5656]

theorem frozen_coeff_sizes : coeffSize rFrozen≤364000000 ∧ coeffSize sFrozen≤364000000 := by
  norm_num [coeffSize,Finset.sum_range_succ,waveEntry,rFrozen,sFrozen]

/-- Absolute coefficient envelope with the actual power-loop errors. -/
theorem wave_accuracy (z : IPair) (u : ℂ) (a : List Int) (hu : ‖u‖=1)
    (hz : ‖decodePair z-u‖≤6/scoreScale) (ha : coeffSize a≤364000000) :
    |(waveInt z a:ℝ)/scoreScale-waveExact u a|≤1024/scoreScale := by
  have step (j : ℕ) (hj : j<16) :
    |(wavePower z j).1/scoreScale-(u^(j+1)).re|≤160/scoreScale ∧
    |(wavePower z j).2/scoreScale-(u^(j+1)).im|≤160/scoreScale := by
    have h := wavePower_accuracy z u hu hz j (by omega)
    have j' : (j:ℝ)+1≤16 := by exact_mod_cast (show j+1≤16 by omega)
    have h' : ‖decodePair (wavePower z j)-u^(j+1)‖≤160/scoreScale :=
      h.trans (div_le_div_of_nonneg_right (by linarith) scoreScale_pos.le)
    exact ⟨(Complex.abs_re_le_norm _).trans h',(Complex.abs_im_le_norm _).trans h'⟩
  let f : ℕ → ℝ := fun j =>
    (waveEntry a j:ℝ)*((wavePower z j).1:ℝ)/scoreScale+
      (waveEntry a (j+16):ℝ)*((wavePower z j).2:ℝ)/scoreScale
  let g : ℕ → ℝ := fun j =>
    (waveEntry a j:ℝ)*(u^(j+1)).re+(waveEntry a (j+16):ℝ)*(u^(j+1)).im
  let sz : ℕ → ℝ := fun j => |(waveEntry a j:ℝ)|+|(waveEntry a (j+16):ℝ)|
  have hb : ∀ j∈range 16, |f j-g j|≤sz j*(160/scoreScale) := by
    intro j hj
    obtain ⟨r,s⟩ := step j (mem_range.mp hj)
    dsimp [f,g,sz]
    rw [show (waveEntry a j:ℝ)*((wavePower z j).1:ℝ)/scoreScale+
      (waveEntry a (j+16):ℝ)*((wavePower z j).2:ℝ)/scoreScale-
      ((waveEntry a j:ℝ)*(u^(j+1)).re+(waveEntry a (j+16):ℝ)*(u^(j+1)).im)=
      (waveEntry a j:ℝ)*(((wavePower z j).1:ℝ)/scoreScale-(u^(j+1)).re)+
      (waveEntry a (j+16):ℝ)*(((wavePower z j).2:ℝ)/scoreScale-(u^(j+1)).im) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left r (abs_nonneg _))
      (mul_le_mul_of_nonneg_left s (abs_nonneg _))
  have hsz : (∑ j∈range 16, sz j)≤364000000 := by
    unfold coeffSize at ha
    dsimp [sz]
    exact_mod_cast ha
  have hsum : |(∑ j∈range 16, f j)-(∑ j∈range 16,g j)|≤364000000*(160/scoreScale) := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right hsz (div_nonneg (by norm_num) scoreScale_pos.le)
  have hA : (waveAccumulator z a:ℝ)/scoreScale=∑ j∈range 16,f j := by
    unfold waveAccumulator
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    ring
  have hr := near_scaled (waveAccumulator z a) 100000000 (by decide)
  have hpoly : |(waveAccumulator z a:ℝ)/100000000/scoreScale-waveExact u a|≤
      (364000000:ℝ)*(160/scoreScale)/100000000 := by
    unfold waveExact
    rw [div_right_comm _ 100000000 scoreScale,hA,←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤100000000)]
    exact div_le_div_of_nonneg_right hsum (by norm_num)
  have ht := abs_add_le ((waveInt z a:ℝ)/scoreScale-(waveAccumulator z a:ℝ)/100000000/scoreScale)
    ((waveAccumulator z a:ℝ)/100000000/scoreScale-waveExact u a)
  rw [show (waveInt z a:ℝ)/scoreScale-(waveAccumulator z a:ℝ)/100000000/scoreScale+
      ((waveAccumulator z a:ℝ)/100000000/scoreScale-waveExact u a)=
      (waveInt z a:ℝ)/scoreScale-waveExact u a by ring] at ht
  change |(waveInt z a:ℝ)/scoreScale-(waveAccumulator z a:ℝ)/100000000/scoreScale|≤1/2^161 at hr
  norm_num [scoreScale] at *
  linarith

def kappaInt (x : Int) : Int := near (103462910*x) 100000000

theorem kappa_accuracy (x : Int) (v : ℝ)
    (h : |(x:ℝ)/scoreScale-v|≤1024/scoreScale) :
    |(kappaInt x:ℝ)/scoreScale-kappaReal*v|≤4096/scoreScale := by
  have hr := near_scaled (103462910*x) 100000000 (by decide)
  push_cast at hr
  have eq : (103462910:ℝ)*(x:ℝ)/100000000/scoreScale=kappaReal*((x:ℝ)/scoreScale) := by
    unfold kappaReal
    ring
  rw [eq] at hr
  have hm := mul_le_mul_of_nonneg_left h (by norm_num [kappaReal] : 0≤kappaReal)
  rw [←abs_of_nonneg (by norm_num [kappaReal] : 0≤kappaReal),←abs_mul] at hm
  have he : kappaReal*((x:ℝ)/scoreScale-v)=kappaReal*((x:ℝ)/scoreScale)-kappaReal*v := by ring
  rw [he] at hm
  have ht := abs_add_le ((kappaInt x:ℝ)/scoreScale-kappaReal*((x:ℝ)/scoreScale))
    (kappaReal*((x:ℝ)/scoreScale)-kappaReal*v)
  rw [show (kappaInt x:ℝ)/scoreScale-kappaReal*((x:ℝ)/scoreScale)+
      (kappaReal*((x:ℝ)/scoreScale)-kappaReal*v)=(kappaInt x:ℝ)/scoreScale-kappaReal*v by ring] at ht
  change |(kappaInt x:ℝ)/scoreScale-kappaReal*((x:ℝ)/scoreScale)|≤_ at hr
  norm_num [kappaReal,scoreScale] at *
  linarith

#print axioms roundMul_accuracy
#print axioms shifted_accuracy
#print axioms wavePower_accuracy
#print axioms frozen_coeff_sizes
#print axioms wave_accuracy
#print axioms kappa_accuracy
end
end GateB.Numerics
