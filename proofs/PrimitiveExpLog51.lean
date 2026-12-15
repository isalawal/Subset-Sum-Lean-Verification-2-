import PrimitiveLog51
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Actual log2 range reduction and exp2 argument rounding. -/
namespace GateB.Numerics
noncomputable section
set_option maxHeartbeats 4000000

private theorem lnTwo_bounds : (1:ℝ)/2 < Real.log 2 ∧ Real.log 2 < 7/10 := by
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem stored_lnTwo_bounds :
    (1:ℝ)/2 ≤ (logTwo:ℝ)/2^160 ∧ (logTwo:ℝ)/2^160≤7/10 := by
  obtain ⟨l,u⟩ := abs_le.mp logTwo_accuracy
  norm_num at l u ⊢
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem logTwo_pos : 0<logTwo := by
  have h := stored_lnTwo_bounds.1
  have p : (0:ℝ)<(logTwo:ℝ) := by
    by_contra! hc
    have := div_nonpos_of_nonpos_of_nonneg hc (by positivity : (0:ℝ)≤2^160)
    linarith
  exact_mod_cast p

def lgInt (y : ℕ) : Int :=
  ((y.log2:Int)-160)*logScale +
  near (logRatio y (2^y.log2)*logScale) logTwo

theorem lg_range (y : ℕ) (hlo : 2^151≤y) (hhi : y≤2^169) :
    150≤y.log2 ∧ y.log2≤170 := by
  have hn : y≠0 := by omega
  have h1 := (Nat.le_log2 hn).2 hlo
  have h2 : y.log2<170 := (Nat.log2_lt hn).2 (lt_of_le_of_lt hhi (by decide))
  omega

theorem lgInt_accuracy (y : ℕ) (hy : 0<y) :
    |(lgInt y:ℝ)/2^160-Real.log ((y:ℝ)/2^160)/Real.log 2|≤2^14/2^160 := by
  let k := y.log2
  let L := Real.log ((y:ℝ)/2^k)
  let A := (logRatio y (2^k):ℝ)/2^160
  let B := (logTwo:ℝ)/2^160
  let lam := Real.log 2
  have y0 : (0:ℝ)<y := by exact_mod_cast hy
  have k0 : (0:ℝ)<2^k := by positivity
  have hk := Nat.log2_self_le hy.ne'
  have hk' := Nat.lt_log2_self (n := y)
  change 2^k≤y at hk
  change y<2^(k+1) at hk'
  have hkr : (2:ℝ)^k≤y := by exact_mod_cast hk
  have hk'r : (y:ℝ)<2^(k+1) := by exact_mod_cast hk'
  have hY : (y:Int)≤2*(2^k:Int) := by
    rw [pow_succ,mul_comm] at hk'
    exact_mod_cast hk'.le
  have errA := logRatio_accuracy (y:Int) (2^k) (by positivity) (by exact_mod_cast hk) hY
  push_cast at errA
  change |A-L|≤_ at errA
  have errB := logTwo_accuracy
  change |B-lam|≤_ at errB
  have hB : 1/2≤B := stored_lnTwo_bounds.1
  have hBp : 0<B := by linarith
  have hlam : 0<lam := by dsimp [lam]; linarith [lnTwo_bounds.1]
  have Lp : 0≤L := Real.log_nonneg ((le_div_iff₀ k0).mpr (by linarith))
  have Lu : L≤lam := by
    unfold L lam
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ k0).mpr
    rw [pow_succ] at hk'r
    linarith
  have hL : |L/lam|≤1 := by rw [abs_of_nonneg (div_nonneg Lp hlam.le),div_le_one hlam]; exact Lu
  have hd : |A/B-L/lam|≤4096/2^160 := by
    rw [show A/B-L/lam=((A-L)-(L/lam)*(B-lam))/B by field_simp [hBp.ne',hlam.ne'] <;> ring,
        abs_div,abs_of_pos hBp,div_le_iff₀ hBp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have m := mul_le_mul hL errB (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    norm_num at *
    linarith
  have hr := near_real (logRatio y (2^k)*logScale) logTwo logTwo_pos
  push_cast at hr
  have hScale : (logScale:ℝ)=2^160 := by norm_num [logScale]
  rw [hScale] at hr
  have eq : (logRatio y (2^k):ℝ)*2^160/(logTwo:ℝ)=2^160*(A/B) := by
    dsimp [A,B]
    have p : (logTwo:ℝ)≠0 := by exact_mod_cast logTwo_pos.ne'
    field_simp [p] <;> ring
  rw [eq] at hr
  have nr : |(near (logRatio y (2^k)*logScale) logTwo:ℝ)/2^160-A/B|≤1/2^161 := by
    rw [show (near (logRatio y (2^k)*logScale) logTwo:ℝ)/2^160-A/B =
        ((near (logRatio y (2^k)*logScale) logTwo:ℝ)-2^160*(A/B))/2^160 by ring,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<2^160)]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^160)).mpr
    norm_num at hr ⊢
    exact hr
  have lr : Real.log ((y:ℝ)/2^160)/Real.log 2 = (k:ℝ)-160+L/lam := by
    dsimp [L,lam]
    rw [Real.log_div y0.ne' (by positivity),Real.log_div y0.ne' k0.ne',Real.log_pow,Real.log_pow]
    have h : Real.log 2≠0 := hlam.ne'
    field_simp [h] <;> ring
  rw [lr]
  unfold lgInt
  change |(((((k:Int)-160)*logScale+near (logRatio y (2^k)*logScale) logTwo):Int):ℝ)/2^160-
    ((k:ℝ)-160+L/lam)|≤_
  push_cast
  rw [hScale]
  have ex : (((k:ℝ)-160)*2^160+(near (logRatio y (2^k)*logScale) logTwo:ℝ))/2^160-
     ((k:ℝ)-160+L/lam) =
     (near (logRatio y (2^k)*logScale) logTwo:ℝ)/2^160-A/B+(A/B-L/lam) := by ring
  rw [ex]
  exact (abs_add_le _ _).trans ((add_le_add nr hd).trans (by norm_num))

def expArgument (y : Int) : Int := near (y*logTwo) logScale
def exp2Int (y : Int) : Int := expSum (expArgument y)

theorem expArgument_accuracy (y : Int) (v : ℝ)
    (hv : |v|≤728/100) (h : |(y:ℝ)/2^160-v|≤4096/2^160) :
    |(expArgument y:ℝ)/2^160-Real.log 2*v|≤2^15/2^160 ∧
    |(expArgument y:ℝ)/2^160|<6 := by
  let A := (y:ℝ)/2^160
  let B := (logTwo:ℝ)/2^160
  let lam := Real.log 2
  have b : |B-lam|≤1024/2^160 := logTwo_accuracy
  have a : |A-v|≤4096/2^160 := h
  have a8 : |A|≤8 := by
    have ht := abs_add_le (A-v) v
    rw [sub_add_cancel] at ht
    norm_num at a hv
    linarith
  have lamp : 0≤lam := by dsimp [lam]; linarith [lnTwo_bounds.1]
  have lamb : |lam|≤7/10 := by rw [abs_of_nonneg lamp]; exact lnTwo_bounds.2.le
  have p : |A*B-v*lam|≤(8*1024+(7/10)*4096)/2^160 := by
    rw [show A*B-v*lam=A*(B-lam)+lam*(A-v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul a8 b (abs_nonneg _) (by norm_num : (0:ℝ)≤8)
    have h₂ := mul_le_mul lamb a (abs_nonneg _) (by norm_num : (0:ℝ)≤7/10)
    linarith
  have nr := near_real (y*logTwo) logScale (by decide)
  push_cast at nr
  have hs : (logScale:ℝ)=2^160 := by norm_num [logScale]
  rw [hs] at nr
  have er : (y:ℝ)*(logTwo:ℝ)/2^160=2^160*(A*B) := by dsimp [A,B]; ring
  rw [er] at nr
  have nr' : |(expArgument y:ℝ)/2^160-A*B|≤1/2^161 := by
    rw [show (expArgument y:ℝ)/2^160-A*B=((expArgument y:ℝ)-2^160*(A*B))/2^160 by ring,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<2^160)]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^160)).mpr
    norm_num at nr ⊢
    exact nr
  have ht := abs_add_le ((expArgument y:ℝ)/2^160-A*B) (A*B-v*lam)
  rw [show (expArgument y:ℝ)/2^160-A*B+(A*B-v*lam)=(expArgument y:ℝ)/2^160-lam*v by ring] at ht
  have hfinal : |(expArgument y:ℝ)/2^160-lam*v|≤2^15/2^160 :=
    ht.trans ((add_le_add nr' p).trans (by norm_num))
  refine ⟨hfinal,?_⟩
  have hV : |lam*v|≤(7/10)*(728/100) := by rw [abs_mul]; exact mul_le_mul lamb hv (abs_nonneg _) (by norm_num)
  have htot := abs_add_le ((expArgument y:ℝ)/2^160-lam*v) (lam*v)
  rw [sub_add_cancel] at htot
  rw [abs_mul] at htot
  norm_num at hfinal hV htot ⊢
  linarith

theorem exp2Int_accuracy (y : Int) (v : ℝ)
    (hv : |v|≤728/100) (h : |(y:ℝ)/2^160-v|≤4096/2^160) :
    |(exp2Int y:ℝ)/2^160-Real.exp (Real.log 2*v)|≤2^26/2^160 := by
  obtain ⟨he,ht⟩ := expArgument_accuracy y v hv h
  let a := (expArgument y:ℝ)/2^160
  let b := Real.log 2*v
  change |a-b|≤_ at he
  change |a|<6 at ht
  have b6 : b≤6 := by
    have l : |Real.log 2|≤7/10 := by rw [abs_of_pos (by linarith [lnTwo_bounds.1])]; exact lnTwo_bounds.2.le
    have h := mul_le_mul l hv (abs_nonneg _) (by norm_num : (0:ℝ)≤7/10)
    rw [←abs_mul] at h
    exact (le_abs_self b).trans (h.trans (by norm_num))
  have bExp : Real.exp b≤729 := by
    apply (Real.exp_le_exp_of_le b6).trans
    rw [show (6:ℝ)=((6:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 6).trans (by norm_num)
  have hdiff := Real.abs_exp_sub_one_le (show |a-b|≤1 from he.trans (by norm_num))
  have heq : Real.exp a-Real.exp b=Real.exp b*(Real.exp (a-b)-1) := by
    rw [Real.exp_sub]
    field_simp [(Real.exp_pos b).ne'] <;> ring
  have e : |Real.exp a-Real.exp b|≤729*(2*(2^15/2^160)) := by
    rw [heq,abs_mul,abs_of_pos (Real.exp_pos b)]
    exact mul_le_mul bExp (hdiff.trans (by linarith)) (abs_nonneg _) (by norm_num)
  have hex := expSum_accuracy (expArgument y) ht.le
  change |(exp2Int y:ℝ)/2^160-Real.exp a|≤_ at hex
  have tr := abs_add_le ((exp2Int y:ℝ)/2^160-Real.exp a) (Real.exp a-Real.exp b)
  rw [show (exp2Int y:ℝ)/2^160-Real.exp a+(Real.exp a-Real.exp b)=
    (exp2Int y:ℝ)/2^160-Real.exp b by ring] at tr
  exact tr.trans ((add_le_add hex e).trans (by norm_num))

#print axioms stored_lnTwo_bounds
#print axioms logTwo_pos
#print axioms lg_range
#print axioms lgInt_accuracy
#print axioms expArgument_accuracy
#print axioms exp2Int_accuracy
end
end GateB.Numerics
