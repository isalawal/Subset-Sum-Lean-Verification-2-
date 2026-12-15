import PrimitiveAngle51
import PrimitiveWave51
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The actual q=160 character loop, with its signed even/odd sums.
The variable precision packet routine is not identified by this file. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

private theorem Upos : 0<angleScale := by decide
private theorem Ur : (angleScale:ℝ)=2^448 := by norm_num [angleScale]

def charReSum (t : Int) : Int :=
  ∑ j∈range 121, ((-1:Int)^j * taylorTerm angleScale t (2*j))
def charImSum (t : Int) : Int :=
  ∑ j∈range 120, ((-1:Int)^j * taylorTerm angleScale t (2*j+1))

def char160 (x p : Int) : IPair :=
  let t := angleInt x p
  (near (charReSum t * 2^160) angleScale,
   near (charImSum t * 2^160) angleScale)

def trigIdeal (v : ℝ) (d j : ℕ) :=
  v^(2*j+d)/(2*j+d).factorial

private theorem trig_decrease (v : ℝ) (hv : 0≤v) (hV : v≤7)
    (d j : ℕ) (hj : 240≤j*2) :
    trigIdeal v d (j+1) ≤ trigIdeal v d j := by
  unfold trigIdeal
  rw [show 2*(j+1)+d=(2*j+d)+1+1 by omega]
  generalize hm : 2*j+d=m
  have hml : (7:ℝ)≤m := by exact_mod_cast (show 7≤m by omega)
  rw [Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : v*v ≤ ((m:ℝ)+1+1)*(m+1) := mul_le_mul (by linarith) (by linarith) hv (by positivity)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (pow_nonneg hv m)

/-- Alternating bounds for the actual stored angle, including the
additional even term at degree 240. -/
theorem trig_tail160 (v : ℝ) (hv : 0≤v) (hV : v≤7) :
    |Real.cos v-∑ j∈range 121, (-1:ℝ)^j*trigIdeal v 0 j|≤1/2^220 ∧
    |Real.sin v-∑ j∈range 120, (-1:ℝ)^j*trigIdeal v 1 j|≤1/2^220 := by
  have hc : HasSum (fun j => (-1:ℝ)^j*trigIdeal v 0 j) (Real.cos v) := by
    simpa [trigIdeal,mul_div_assoc] using Real.hasSum_cos v
  have hs : HasSum (fun j => (-1:ℝ)^j*trigIdeal v 1 j) (Real.sin v) := by
    simpa [trigIdeal,mul_div_assoc] using Real.hasSum_sin v
  have c := Stage46.even_tail _ _ 60 hc (fun j hj => trig_decrease v hv hV 0 j (by omega))
  have s := Stage46.even_tail _ _ 60 hs (fun j hj => trig_decrease v hv hV 1 j (by omega))
  have c' : |Real.cos v-∑ j∈range 120, (-1:ℝ)^j*trigIdeal v 0 j|≤v^240/(240:ℕ).factorial := by simpa [trigIdeal] using c
  have s' : |Real.sin v-∑ j∈range 120, (-1:ℝ)^j*trigIdeal v 1 j|≤v^241/(241:ℕ).factorial := by simpa [trigIdeal] using s
  have cBound : v^240/(240:ℕ).factorial ≤ 1/2^221 := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv hV 240) (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have sBound : v^241/(241:ℕ).factorial ≤ 1/2^220 := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv hV 241) (by positivity)).trans ?_
    norm_num [Nat.factorial]
  refine ⟨?_,s'.trans sBound⟩
  rw [show (121:ℕ)=120+1 by decide,sum_range_succ,show Real.cos v-((∑ j∈range 120, (-1:ℝ)^j*trigIdeal v 0 j)+(-1:ℝ)^120*trigIdeal v 0 120)=
    (Real.cos v-∑ j∈range 120,(-1:ℝ)^j*trigIdeal v 0 j)-(-1:ℝ)^120*trigIdeal v 0 120 by ring]
  refine (abs_sub _ _).trans ?_
  have h : |(-1:ℝ)^120*trigIdeal v 0 120|≤1/2^221 := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by unfold trigIdeal; positivity)]
    simpa [trigIdeal] using cBound
  exact (add_le_add (c'.trans cBound) h).trans (by norm_num)

private theorem signed_sum_rounding (t : Int) (ht : |(t:ℝ)/(angleScale:ℝ)|≤7)
    (N d : ℕ) :
    |((∑ j∈range N, ((-1:Int)^j*taylorTerm angleScale t (2*j+d)) : Int):ℝ)/(angleScale:ℝ) -
      ∑ j∈range N, (-1:ℝ)^j*trigIdeal ((t:ℝ)/(angleScale:ℝ)) d j|≤64*N/(angleScale:ℝ) := by
  have sp : 0<(angleScale:ℝ) := by exact_mod_cast Upos
  push_cast
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j∈range N, 64/(angleScale:ℝ) := by
      apply sum_le_sum
      intro j _
      have hbudget : (budget (2*j+d):ℝ)≤64 := by exact_mod_cast budget_le (2*j+d)
      have e := (taylor_real_error angleScale t Upos ht (2*j+d)).trans hbudget
      have eq : idealTerm angleScale t (2*j+d)/(angleScale:ℝ)=trigIdeal ((t:ℝ)/(angleScale:ℝ)) d j :=
        idealTerm_normalized angleScale t Upos (2*j+d)
      rw [←eq,show (-1:ℝ)^j*(taylorTerm angleScale t (2*j+d):ℝ)/(angleScale:ℝ)-
        (-1:ℝ)^j*(idealTerm angleScale t (2*j+d)/(angleScale:ℝ))=
        (-1:ℝ)^j*((taylorTerm angleScale t (2*j+d):ℝ)-idealTerm angleScale t (2*j+d))/(angleScale:ℝ) by ring,
        abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos sp]
      exact div_le_div_of_nonneg_right e sp.le
    _ = _ := by simp [div_eq_mul_inv]; ring

theorem char_sums_accuracy (t : Int) (ht : 0≤(t:ℝ)/2^448) (hT : (t:ℝ)/2^448≤7) :
    |(charReSum t:ℝ)/2^448-Real.cos ((t:ℝ)/2^448)|≤1/2^219 ∧
    |(charImSum t:ℝ)/2^448-Real.sin ((t:ℝ)/2^448)|≤1/2^219 := by
  have h : |(t:ℝ)/(angleScale:ℝ)|≤7 := by rw [Ur,abs_of_nonneg ht]; exact hT
  obtain ⟨c,s⟩ := trig_tail160 _ ht hT
  have a := signed_sum_rounding t h 121 0
  have b := signed_sum_rounding t h 120 1
  rw [Ur] at a b
  simp only [Nat.add_zero] at a
  change |(charReSum t:ℝ)/2^448-∑ j∈range 121,(-1:ℝ)^j*trigIdeal ((t:ℝ)/2^448) 0 j|≤_ at a
  change |(charImSum t:ℝ)/2^448-∑ j∈range 120,(-1:ℝ)^j*trigIdeal ((t:ℝ)/2^448) 1 j|≤_ at b
  constructor
  · rw [show (charReSum t:ℝ)/2^448-Real.cos ((t:ℝ)/2^448)=
      ((charReSum t:ℝ)/2^448-∑ j∈range 121,(-1:ℝ)^j*trigIdeal ((t:ℝ)/2^448) 0 j)-
      (Real.cos ((t:ℝ)/2^448)-∑ j∈range 121,(-1:ℝ)^j*trigIdeal ((t:ℝ)/2^448) 0 j) by ring]
    exact (abs_sub _ _).trans ((add_le_add a c).trans (by norm_num))
  · rw [show (charImSum t:ℝ)/2^448-Real.sin ((t:ℝ)/2^448)=
      ((charImSum t:ℝ)/2^448-∑ j∈range 120,(-1:ℝ)^j*trigIdeal ((t:ℝ)/2^448) 1 j)-
      (Real.sin ((t:ℝ)/2^448)-∑ j∈range 120,(-1:ℝ)^j*trigIdeal ((t:ℝ)/2^448) 1 j) by ring]
    exact (abs_sub _ _).trans ((add_le_add b s).trans (by norm_num))

private theorem char_round (z : Int) :
    |(near (z*2^160) angleScale:ℝ)/2^160-(z:ℝ)/2^448|≤1/2^161 := by
  have h := near_real (z*2^160) angleScale Upos
  push_cast at h
  rw [Ur] at h
  rw [show (near (z*2^160) angleScale:ℝ)/2^160-(z:ℝ)/2^448=
    ((near (z*2^160) angleScale:ℝ)-(z:ℝ)*2^160/2^448)/2^160 by ring,
    abs_div,abs_of_pos (by positivity : (0:ℝ)<2^160)]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^160)).mpr
  norm_num at h ⊢
  exact h

def unitChar (x p : Int) : ℂ :=
  ⟨Real.cos (2*Real.pi*((x%p:Int):ℝ)/(p:ℝ)),
   Real.sin (2*Real.pi*((x%p:Int):ℝ)/(p:ℝ))⟩

theorem unitChar_norm (x p : Int) : ‖unitChar x p‖=1 := by
  rw [show unitChar x p=Complex.exp (⟨0,2*Real.pi*((x%p:Int):ℝ)/(p:ℝ)⟩ : ℂ) by
    apply Complex.ext <;> simp [unitChar,Complex.exp_re,Complex.exp_im]]
  rw [Complex.norm_exp]
  simp

theorem char160_accuracy (x p : Int) (hp : 0<p) :
    ‖decodePair (char160 x p)-unitChar x p‖≤2/scoreScale := by
  let t := angleInt x p
  let a := (t:ℝ)/2^448
  let b := 2*Real.pi*((x%p:Int):ℝ)/(p:ℝ)
  obtain ⟨hab,ha0,ha7⟩ := angleInt_accuracy x p hp
  obtain ⟨hc,hs⟩ := char_sums_accuracy t ha0 ha7
  have cl : |Real.cos a-Real.cos b|≤|a-b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  have sl : |Real.sin a-Real.sin b|≤|a-b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  have cr := char_round (charReSum t)
  have sr := char_round (charImSum t)
  change |a-b|≤_ at hab
  change |(charReSum t:ℝ)/2^448-Real.cos a|≤_ at hc
  change |(charImSum t:ℝ)/2^448-Real.sin a|≤_ at hs
  have r : |(decodePair (char160 x p)-unitChar x p).re|≤1/2^160 := by
    change |(near (charReSum t*2^160) angleScale:ℝ)/scoreScale-Real.cos b|≤_
    have h := abs_add_le ((near (charReSum t*2^160) angleScale:ℝ)/2^160-(charReSum t:ℝ)/2^448)
      ((charReSum t:ℝ)/2^448-Real.cos a)
    have h' := abs_add_le ((near (charReSum t*2^160) angleScale:ℝ)/2^160-(charReSum t:ℝ)/2^448+
      ((charReSum t:ℝ)/2^448-Real.cos a)) (Real.cos a-Real.cos b)
    rw [show (near (charReSum t*2^160) angleScale:ℝ)/2^160-(charReSum t:ℝ)/2^448+
      ((charReSum t:ℝ)/2^448-Real.cos a)+(Real.cos a-Real.cos b)=
      (near (charReSum t*2^160) angleScale:ℝ)/2^160-Real.cos b by ring] at h'
    norm_num [scoreScale] at *
    linarith
  have i : |(decodePair (char160 x p)-unitChar x p).im|≤1/2^160 := by
    change |(near (charImSum t*2^160) angleScale:ℝ)/scoreScale-Real.sin b|≤_
    have h := abs_add_le ((near (charImSum t*2^160) angleScale:ℝ)/2^160-(charImSum t:ℝ)/2^448)
      ((charImSum t:ℝ)/2^448-Real.sin a)
    have h' := abs_add_le ((near (charImSum t*2^160) angleScale:ℝ)/2^160-(charImSum t:ℝ)/2^448+
      ((charImSum t:ℝ)/2^448-Real.sin a)) (Real.sin a-Real.sin b)
    rw [show (near (charImSum t*2^160) angleScale:ℝ)/2^160-(charImSum t:ℝ)/2^448+
      ((charImSum t:ℝ)/2^448-Real.sin a)+(Real.sin a-Real.sin b)=
      (near (charImSum t*2^160) angleScale:ℝ)/2^160-Real.sin b by ring] at h'
    norm_num [scoreScale] at *
    linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add r i).trans (by norm_num [scoreScale]))

#print axioms trig_tail160
#print axioms signed_sum_rounding
#print axioms char_sums_accuracy
#print axioms unitChar_norm
#print axioms char160_accuracy
end
end GateB.Numerics
