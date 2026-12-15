import AnalyticSeries51
import Alternating
import Mathlib.Analysis.Real.Pi.Bounds

/-! Actual q=160 pi and angle reduction for the score evaluator. The
variable-q weighted checksum is a separate RAM contract. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

def angleScale : Int := 2^448
private theorem angleScale_pos : 0<angleScale := by decide
private theorem angleScale_real : (angleScale:ℝ)=2^448 := by norm_num [angleScale]

def atanPower (u : Int) : ℕ → Int
  | 0 => u
  | j+1 => atanPower u j * u*u

theorem atanPower_eq (u : Int) (j : ℕ) : atanPower u j=u^(2*j+1) := by
  induction j with
  | zero => simp [atanPower]
  | succ j ih =>
    rw [atanPower,ih,show 2*(j+1)+1=2*j+1+2 by omega,pow_add]
    ring

def atanInt (u : Int) : Int :=
  ∑ j ∈ range 240, ((-1:Int)^j * (angleScale / ((2*(j:Int)+1)*atanPower u j)))

def piInt : Int := 4*(atanInt 2+atanInt 3)

def angleInt (x p : Int) : Int := 2*(x%p)*piInt/p

theorem atanInt_rounding (u : Int) (hu : 2≤u) :
    |(atanInt u:ℝ)/(angleScale:ℝ) -
      ∑ j ∈ range 240, (-1:ℝ)^j*(1/(u:ℝ))^(2*j+1)/(2*(j:ℝ)+1)| ≤ 240/(angleScale:ℝ) := by
  have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have sp : (0:ℝ)<angleScale := by exact_mod_cast angleScale_pos
  unfold atanInt
  push_cast
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range 240, 1/(angleScale:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [atanPower_eq]
      have dp : 0<(2*(j:Int)+1)*u^(2*j+1) := by positivity
      have h := floor_real angleScale _ dp
      push_cast at h
      have dj : (0:ℝ)<2*(j:ℝ)+1 := by positivity
      rw [show (-1:ℝ)^j*((angleScale/((2*(j:Int)+1)*u^(2*j+1)):Int):ℝ)/(angleScale:ℝ) -
        (-1:ℝ)^j*(1/(u:ℝ))^(2*j+1)/(2*(j:ℝ)+1)=
        (-1:ℝ)^j*(((angleScale/((2*(j:Int)+1)*u^(2*j+1)):Int):ℝ) -
          (angleScale:ℝ)/((2*(j:ℝ)+1)*(u:ℝ)^(2*j+1)))/(angleScale:ℝ) by
          rw [div_pow,one_pow]
          field_simp [sp.ne',up.ne',dj.ne'] <;> ring,
        abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos sp]
      exact div_le_div_of_nonneg_right h sp.le
    _ = _ := by simp [div_eq_mul_inv]

theorem atan_tail240 (r : ℝ) (hr : 0≤r) (hR : r≤1/2) :
    |Real.arctan r -
       ∑ j ∈ range 240, (-1:ℝ)^j*r^(2*j+1)/(2*(j:ℝ)+1)|≤1/2^448 := by
  let f (j : ℕ) := r^(2*j+1)/((2*(j:ℝ))+1)
  have hs : HasSum (fun j => (-1:ℝ)^j*f j) (Real.arctan r) := by
    have hh : ‖r‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg hr]; linarith
    convert Real.hasSum_arctan hh using 1
    funext j
    simp [f,mul_div_assoc]
  have dec (j : ℕ) (_ : 2*120≤j) : f (j+1)≤f j := by
    unfold f
    apply div_le_div₀ (by positivity)
      (pow_le_pow_of_le_one hr (by linarith) (show 2*j+1≤2*(j+1)+1 by omega))
      (by positivity)
    push_cast
    linarith
  have h := Stage46.even_tail f _ 120 hs dec
  have ht : |Real.arctan r - ∑ j∈range 240, (-1:ℝ)^j*r^(2*j+1)/(2*(j:ℝ)+1)|≤
       r^481/481 := by
    simpa [f,mul_div_assoc,show (2:ℝ)*240+1=481 by norm_num] using h
  exact ht.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hR 481)
    (by norm_num : (0:ℝ)≤481)).trans (by norm_num))

theorem atanInt_accuracy (u : Int) (hu : 2≤u) :
    |(atanInt u:ℝ)/2^448-Real.arctan (1/(u:ℝ))|≤241/2^448 := by
  have h := atanInt_rounding u hu
  rw [angleScale_real] at h
  have up : (2:ℝ)≤u := by exact_mod_cast hu
  have h' := atan_tail240 (1/(u:ℝ)) (by positivity) (by
    apply (div_le_iff₀ (by linarith : (0:ℝ)<u)).mpr
    linarith)
  let a := (atanInt u:ℝ)/2^448
  let b := ∑ j∈range 240, (-1:ℝ)^j*(1/(u:ℝ))^(2*j+1)/(2*(j:ℝ)+1)
  let c := Real.arctan (1/(u:ℝ))
  change |a-b|≤_ at h
  change |c-b|≤_ at h'
  change |a-c|≤_
  rw [show a-c=(a-b)-(c-b) by ring]
  exact (abs_sub _ _).trans ((add_le_add h h').trans (by norm_num))

theorem piInt_accuracy : |(piInt:ℝ)/2^448-Real.pi|≤2048/2^448 := by
  have h1 := atanInt_accuracy 2 (by decide)
  have h2 := atanInt_accuracy 3 (by decide)
  push_cast at h1 h2
  unfold piInt
  push_cast
  rw [pi_identity,show (4:ℝ)*((atanInt 2:ℝ)+(atanInt 3:ℝ))/2^448-
    4*(Real.arctan (1/2)+Real.arctan (1/3)) =
    4*((atanInt 2:ℝ)/2^448-Real.arctan (1/2)+
      ((atanInt 3:ℝ)/2^448-Real.arctan (1/3))) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  have h := abs_add_le ((atanInt 2:ℝ)/2^448-Real.arctan (1/2))
    ((atanInt 3:ℝ)/2^448-Real.arctan (1/3))
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4)
  norm_num at *
  linarith

theorem angleInt_accuracy (x p : Int) (hp : 0<p) :
    |(angleInt x p:ℝ)/2^448-2*Real.pi*((x%p:Int):ℝ)/(p:ℝ)|≤1/2^435 ∧
    0≤(angleInt x p:ℝ)/2^448 ∧ (angleInt x p:ℝ)/2^448≤7 := by
  let r : Int := x%p
  let a := (angleInt x p:ℝ)/2^448
  let b := 2*(piInt:ℝ)/2^448*((r:ℝ)/(p:ℝ))
  let c := 2*Real.pi*((r:ℝ)/(p:ℝ))
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have rp : 0≤r := Int.emod_nonneg _ hp.ne'
  have rr : r<p := Int.emod_lt_of_pos _ hp
  have hR : (0:ℝ)≤(r:ℝ)/(p:ℝ) := div_nonneg (by exact_mod_cast rp) pp.le
  have hR' : (r:ℝ)/(p:ℝ)≤1 := (div_le_one pp).mpr (by exact_mod_cast rr.le)
  have πp : 0<piInt := by
    have hh := (abs_le.mp piInt_accuracy).1
    have hp' : (0:ℝ)<(piInt:ℝ) := by
      by_contra! h
      have he := div_nonpos_of_nonpos_of_nonneg h (by positivity : (0:ℝ)≤2^448)
      norm_num at hh
      linarith [Real.pi_gt_three]
    exact_mod_cast hp'
  have a0 : 0≤angleInt x p := Int.ediv_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) rp) πp.le) hp.le
  have ap : 0≤a := div_nonneg (by exact_mod_cast a0) (by positivity)
  have h := floor_real (2*r*piInt) p hp
  push_cast at h
  have ex : (2:ℝ)*(r:ℝ)*(piInt:ℝ)/(p:ℝ)=2^448*b := by dsimp [b]; ring
  rw [ex] at h
  change |(angleInt x p:ℝ)-2^448*b|≤1 at h
  have ha : |a-b|≤1/2^448 := by
    dsimp [a]
    rw [show (angleInt x p:ℝ)/2^448-b=((angleInt x p:ℝ)-2^448*b)/2^448 by ring,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<2^448)]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hb : |b-c|≤4096/2^448 := by
    dsimp [b,c]
    rw [show 2*(piInt:ℝ)/2^448*((r:ℝ)/(p:ℝ))-2*Real.pi*((r:ℝ)/(p:ℝ))=
      2*((piInt:ℝ)/2^448-Real.pi)*((r:ℝ)/(p:ℝ)) by ring,abs_mul,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg hR]
    have hm := mul_le_mul piInt_accuracy hR' hR (by positivity : (0:ℝ)≤2048/2^448)
    norm_num at *
    linarith
  have t := abs_add_le (a-b) (b-c)
  rw [show a-b+(b-c)=a-c by ring] at t
  have hfinal : |a-c|≤1/2^435 := t.trans ((add_le_add ha hb).trans (by norm_num))
  have cp : c≤2*Real.pi := by
    dsimp [c]
    exact mul_le_of_le_one_right (by positivity) hR'
  have ac := (abs_le.mp hfinal).2
  have a7 : a≤7 := by
    norm_num at ac
    linarith [Real.pi_lt_d2]
  refine ⟨?_,ap,a7⟩
  change |a-2*Real.pi*((r:ℝ))/(p:ℝ)|≤_
  convert hfinal using 1 <;> dsimp [c] <;> ring

#print axioms atanPower_eq
#print axioms atanInt_rounding
#print axioms atan_tail240
#print axioms atanInt_accuracy
#print axioms piInt_accuracy
#print axioms angleInt_accuracy
end
end GateB.Numerics
