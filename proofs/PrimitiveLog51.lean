import AnalyticSeries51

/-! Exact log_ratio and LOG2 of the frozen evaluator.  All sums run over
the actual 96 terms. No floating point values or sampled arguments. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def logScale : Int := 2^160

def logSum (z : Int) : Int :=
  2 * ∑ j ∈ range 96, logTerm logScale z j / (2*(j:Int)+1)

def logRatio (x y : Int) : Int :=
  logSum ((x-y)*logScale/(x+y))

def logTwo : Int := logRatio 2 1

private theorem logScale_pos : 0 < logScale := by decide

private theorem logScale_real : (logScale:ℝ) = 2^160 := by norm_num [logScale]

/-- Both floors, the odd-power recurrence and the actual division by
2j+1, are included in the finite sum bound. -/
theorem logSum_rounding (z : Int) (hz : |(z:ℝ)/(logScale:ℝ)| ≤ 1/3) :
    |(logSum z:ℝ)/(logScale:ℝ) -
       ∑ j ∈ range 96, 2*((z:ℝ)/(logScale:ℝ))^(2*j+1)/(2*(j:ℝ)+1)| ≤
       576/(logScale:ℝ) := by
  have sp : 0 < (logScale:ℝ) := by exact_mod_cast logScale_pos
  have step (j : ℕ) :
    |((logTerm logScale z j / (2*(j:Int)+1):Int):ℝ) -
      idealLog logScale z j/(2*(j:ℝ)+1)| ≤ 3 := by
    have jp : (0:ℝ) < 2*(j:ℝ)+1 := by positivity
    have di : (0:Int) < 2*(j:Int)+1 := by omega
    have h := floor_real (logTerm logScale z j) _ di
    push_cast at h
    have e := log_real_error logScale z logScale_pos hz j
    have h' : |(logTerm logScale z j:ℝ)/(2*(j:ℝ)+1) -
      idealLog logScale z j/(2*(j:ℝ)+1)| ≤ 2 := by
      rw [←sub_div,abs_div,abs_of_pos jp,div_le_iff₀ jp]
      linarith [show (0:ℝ) ≤ j by positivity]
    have hh := abs_add_le
      (((logTerm logScale z j/(2*(j:Int)+1):Int):ℝ) -
        (logTerm logScale z j:ℝ)/(2*(j:ℝ)+1))
      ((logTerm logScale z j:ℝ)/(2*(j:ℝ)+1) -
        idealLog logScale z j/(2*(j:ℝ)+1))
    rw [show ((logTerm logScale z j/(2*(j:Int)+1):Int):ℝ) -
        (logTerm logScale z j:ℝ)/(2*(j:ℝ)+1) +
        ((logTerm logScale z j:ℝ)/(2*(j:ℝ)+1) -
        idealLog logScale z j/(2*(j:ℝ)+1)) =
        ((logTerm logScale z j/(2*(j:Int)+1):Int):ℝ) -
        idealLog logScale z j/(2*(j:ℝ)+1) by ring] at hh
    linarith
  unfold logSum
  push_cast
  rw [Finset.mul_sum,Finset.sum_div,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range 96, (6:ℝ)/(logScale:ℝ) := by
      apply sum_le_sum
      intro j _
      have h := step j
      rw [idealLog_closed logScale z logScale_pos] at h
      rw [show 2*((logTerm logScale z j/(2*(j:Int)+1):Int):ℝ)/(logScale:ℝ) -
        2*((z:ℝ)/(logScale:ℝ))^(2*j+1)/(2*(j:ℝ)+1) =
        2*(((logTerm logScale z j/(2*(j:Int)+1):Int):ℝ) -
        (logScale:ℝ)*((z:ℝ)/(logScale:ℝ))^(2*j+1)/(2*(j:ℝ)+1))/(logScale:ℝ) by
          field_simp [sp.ne',show (2*(j:ℝ)+1) ≠ 0 by positivity] <;> ring,
        abs_div,abs_of_pos sp,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right (by linarith) sp.le
    _ = _ := by simp; ring

/-- A geometric majorant of the omitted odd terms, uniform on [0,1/3]. -/
theorem log_tail96 (r : ℝ) (hr : 0 ≤ r) (hR : r ≤ 1/3) :
    |Real.log ((1+r)/(1-r)) -
      ∑ j ∈ range 96, 2*r^(2*j+1)/(2*(j:ℝ)+1)| ≤ 1/2^160 := by
  have ha : |r| < 1 := by rw [abs_of_nonneg hr]; linarith
  have hp : 0 < 1-r := by linarith
  let f : ℕ → ℝ := fun j => 2*r^(2*j+1)/(2*(j:ℝ)+1)
  have hs : HasSum f (Real.log ((1+r)/(1-r))) := by
    rw [Real.log_div (by linarith : 1+r ≠ 0) hp.ne']
    convert Real.hasSum_log_sub_log_of_abs_lt_one ha using 1
    funext j
    dsimp [f]
    ring
  have e := hs.summable.sum_add_tsum_nat_add 96
  rw [hs.tsum_eq] at e
  change |Real.log ((1+r)/(1-r)) - ∑ j ∈ range 96, f j| ≤ _
  rw [←e,add_sub_cancel_left]
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
      (by norm_num : (1:ℝ)/9 < 1)).mul_left (2*(1/3:ℝ)^193)
  have bound := tsum_of_norm_bounded (f := fun j => f (j+96)) g (by
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f]; positivity)]
    dsimp [f]
    have d : (1:ℝ) ≤ 2*((j+96:ℕ):ℝ)+1 := by linarith [show (0:ℝ) ≤ ((j+96:ℕ):ℝ) by positivity]
    have h := pow_le_pow_left₀ hr hR (2*(j+96)+1)
    calc
      _ ≤ 2*r^(2*(j+96)+1) := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact le_mul_of_one_le_right (by positivity) d
      _ ≤ 2*(1/3:ℝ)^(2*(j+96)+1) := by gcongr
      _ = _ := by
        rw [show 2*(j+96)+1=193+2*j by omega,pow_add,pow_mul]
        norm_num
        ring)
  rw [Real.norm_eq_abs] at bound
  exact bound.trans (by norm_num)

theorem logSum_accuracy (z : Int) (hz : 0 ≤ (z:ℝ)/(logScale:ℝ))
    (hZ : (z:ℝ)/(logScale:ℝ) ≤ 1/3) :
    |(logSum z:ℝ)/(logScale:ℝ) -
      Real.log ((1+(z:ℝ)/(logScale:ℝ))/(1-(z:ℝ)/(logScale:ℝ)))| ≤ 577/2^160 := by
  have h := logSum_rounding z (by rw [abs_of_nonneg hz]; exact hZ)
  have ht := log_tail96 _ hz hZ
  let a := (logSum z:ℝ)/(logScale:ℝ)
  let b := ∑ j ∈ range 96, 2*((z:ℝ)/(logScale:ℝ))^(2*j+1)/(2*(j:ℝ)+1)
  let c := Real.log ((1+(z:ℝ)/(logScale:ℝ))/(1-(z:ℝ)/(logScale:ℝ)))
  change |a-b| ≤ _ at h
  change |c-b| ≤ _ at ht
  change |a-c| ≤ _
  rw [show a-c=(a-b)-(c-b) by ring]
  exact (abs_sub _ _).trans ((add_le_add h ht).trans (by rw [logScale_real]; norm_num))

/-- Log difference on the positive interval [2/3,infinity). -/
theorem log_lipschitz_two (a b : ℝ) (ha : 2/3 ≤ a) (hb : 2/3 ≤ b)
    (δ : ℝ) (h : |a-b| ≤ δ) : |Real.log a - Real.log b| ≤ 2*δ := by
  have δp : 0 ≤ δ := (abs_nonneg _).trans h
  have step (u v : ℝ) (hu : 2/3 ≤ u) (hv : 2/3 ≤ v)
      (hd : u-v ≤ δ) : Real.log u-Real.log v ≤ 2*δ := by
    have up : 0<u := by linarith
    have vp : 0<v := by linarith
    rw [←Real.log_div up.ne' vp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos up vp)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ vp]
    have hm := mul_le_mul_of_nonneg_left hv δp
    nlinarith
  obtain ⟨l,r⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [step b a hb ha (by linarith)],step a b ha hb r⟩

/-- Range reduction and the initial floor are part of the actual log_ratio. -/
theorem logRatio_accuracy (x y : Int) (hy : 0<y) (hyx : y≤x) (hxy : x≤2*y) :
    |(logRatio x y:ℝ)/2^160-Real.log ((x:ℝ)/(y:ℝ))| ≤ 1024/2^160 := by
  let z : Int := (x-y)*logScale/(x+y)
  let r : ℝ := ((x:ℝ)-(y:ℝ))/((x:ℝ)+(y:ℝ))
  let u : ℝ := (z:ℝ)/(logScale:ℝ)
  have yp : (0:ℝ)<y := by exact_mod_cast hy
  have xp : (0:ℝ)<x := by exact_mod_cast (lt_of_lt_of_le hy hyx)
  have h1 : (y:ℝ)≤x := by exact_mod_cast hyx
  have h2 : (x:ℝ)≤2*(y:ℝ) := by exact_mod_cast hxy
  have den : 0<x+y := by omega
  have sp : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos
  have rp : 0≤r := by dsimp [r]; positivity
  have r3 : r≤1/3 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have zp : 0≤z := Int.ediv_nonneg (Int.mul_nonneg (by omega) logScale_pos.le) den.le
  have up : 0≤u := div_nonneg (by exact_mod_cast zp) sp.le
  have f := floor_real ((x-y)*logScale) (x+y) den
  push_cast at f
  have eq : ((x:ℝ)-(y:ℝ))*(logScale:ℝ)/((x:ℝ)+(y:ℝ)) = r*(logScale:ℝ) := by dsimp [r]; ring
  rw [eq] at f
  change |(z:ℝ)-r*(logScale:ℝ)| ≤ 1 at f
  have res := (floor_residual ((x-y)*logScale) (x+y) den).1
  have res' : 0≤((x:ℝ)-(y:ℝ))*(logScale:ℝ) - (z:ℝ)*((x:ℝ)+(y:ℝ)) := by exact_mod_cast res
  have ur : u≤r := by
    dsimp [u,r]
    apply (div_le_div_iff₀ sp (by positivity : 0<(x:ℝ)+(y:ℝ))).mpr
    linarith
  have ue : |u-r| ≤ 1/(logScale:ℝ) := by
    dsimp [u]
    rw [show (z:ℝ)/(logScale:ℝ)-r=((z:ℝ)-r*(logScale:ℝ))/(logScale:ℝ) by field_simp [sp.ne'],
      abs_div,abs_of_pos sp]
    exact div_le_div_of_nonneg_right f sp.le
  have hlog := logSum_accuracy z up (ur.trans r3)
  have hplus := log_lipschitz_two (1+u) (1+r) (by linarith) (by linarith) (1/(logScale:ℝ)) (by
    rw [show 1+u-(1+r)=u-r by ring] <;> exact ue)
  have hminus := log_lipschitz_two (1-u) (1-r) (by linarith) (by linarith) (1/(logScale:ℝ)) (by
    rw [show 1-u-(1-r)=-(u-r) by ring,abs_neg] <;> exact ue)
  have er : (1+r)/(1-r)=(x:ℝ)/(y:ℝ) := by
    dsimp [r]
    field_simp [yp.ne',show (x:ℝ)+(y:ℝ)≠0 by positivity] <;> ring
  have hh : |Real.log ((1+u)/(1-u))-Real.log ((x:ℝ)/(y:ℝ))| ≤ 4/(logScale:ℝ) := by
    rw [←er,Real.log_div (by linarith : 1+u≠0) (by linarith : 1-u≠0),
      Real.log_div (by linarith : 1+r≠0) (by linarith : 1-r≠0),
      show Real.log (1+u)-Real.log (1-u)-(Real.log (1+r)-Real.log (1-r))=
        (Real.log (1+u)-Real.log (1+r))-(Real.log (1-u)-Real.log (1-r)) by ring]
    exact (abs_sub _ _).trans ((add_le_add hplus hminus).trans (by ring_nf <;> exact le_rfl))
  rw [logScale_real] at hh
  let a := (logSum z:ℝ)/(logScale:ℝ)
  let b := Real.log ((1+u)/(1-u))
  let c := Real.log ((x:ℝ)/(y:ℝ))
  change |a-b|≤_ at hlog
  change |b-c|≤_ at hh
  have tr := abs_add_le (a-b) (b-c)
  rw [show a-b+(b-c)=a-c by ring] at tr
  have hfinal := tr.trans ((add_le_add hlog hh).trans (by norm_num : (577:ℝ)/2^160+4/2^160≤1024/2^160))
  simpa only [a,c,z,logRatio,logScale_real] using hfinal

theorem logTwo_accuracy :
    |(logTwo:ℝ)/2^160-Real.log 2| ≤ 1024/2^160 := by
  simpa [logTwo] using logRatio_accuracy 2 1 (by decide) (by decide) (by decide)

#print axioms logSum_rounding
#print axioms log_tail96
#print axioms logSum_accuracy
#print axioms log_lipschitz_two
#print axioms logRatio_accuracy
#print axioms logTwo_accuracy
end
end GateB.Numerics
