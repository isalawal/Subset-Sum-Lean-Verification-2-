import PrimitiveExpLog51
import PrimitiveWave51

/-! Actual uncapped inner node accumulators, with the input wave bounds
made explicit.  No probabilistic claim or assumed score conclusion. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def bitsWeight (v : ℝ) := Real.exp (Real.log 2*v)
def avgNode (N : ℕ) (f : ℕ → ℝ) := (∑ j∈range N, f j)/(N:ℝ)

theorem bitsWeight_bounds (v : ℝ) (hv : |v|≤8) :
    1/256≤bitsWeight v ∧ bitsWeight v≤256 := by
  have lp : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have e : Real.exp (Real.log 2*8)=256 := by
    rw [mul_comm,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  have en : Real.exp (Real.log 2*(-8))=1/256 := by
    rw [mul_neg,Real.exp_neg,e]
    norm_num
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  unfold bitsWeight
  constructor
  · rw [←en]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl lp)
  · rw [←e]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu lp)

theorem avgNode_bounds (N : ℕ) (hN : 0<N) (f : ℕ → ℝ) (l u : ℝ)
    (h : ∀ j<N, l≤f j ∧ f j≤u) :
    l≤avgNode N f ∧ avgNode N f≤u := by
  have np : (0:ℝ)<N := by exact_mod_cast hN
  unfold avgNode
  constructor
  · apply (le_div_iff₀ np).mpr
    have hs := sum_le_sum (s:=range N) (f:=fun _=>l) (g:=f) (fun j hj => (h j (mem_range.mp hj)).1)
    simpa [mul_comm] using hs
  · apply (div_le_iff₀ np).mpr
    have hs := sum_le_sum (s:=range N) (f:=f) (g:=fun _=>u) (fun j hj => (h j (mem_range.mp hj)).2)
    simpa [mul_comm] using hs

/-- For the actual stored exp2 values, the bound on their exact input
also ensures strict positivity and controls the magnitude of each term. -/
theorem exp2_positive (y : Int) (v : ℝ) (hv : |v|≤728/100)
    (h : |(y:ℝ)/2^160-v|≤4096/2^160) :
    0<exp2Int y ∧ |(exp2Int y:ℝ)/2^160|≤512 := by
  have e := exp2Int_accuracy y v hv h
  obtain ⟨l,u⟩ := bitsWeight_bounds v (hv.trans (by norm_num))
  change 1/256≤Real.exp (Real.log 2*v) at l
  change Real.exp (Real.log 2*v)≤256 at u
  obtain ⟨el,eu⟩ := abs_le.mp e
  have pos : (0:ℝ)<(exp2Int y:ℝ)/2^160 := by norm_num at el; linarith
  have ip : (0:ℝ)<(exp2Int y:ℝ) := (div_pos_iff.mp pos).resolve_right (by norm_num) |>.1
  refine ⟨by exact_mod_cast ip,?_⟩
  rw [abs_of_pos pos]
  norm_num at eu
  linarith

def massInt (N : ℕ) (r s : ℕ → Int) := ∑ j∈range N, exp2Int (r j+s j)
def weightInt (N : ℕ) (r s a : ℕ → Int) := ∑ j∈range N, exp2Int (r j+s j)*a j
def normalizerInt (N : ℕ) (a : ℕ → Int) := ∑ j∈range N, exp2Int (kappaInt (a j))

def exactMass (N : ℕ) (r s : ℕ → ℝ) := avgNode N (fun j=>bitsWeight (r j+s j))
def exactWeighted (N : ℕ) (r s a : ℕ → ℝ) := avgNode N (fun j=>bitsWeight (r j+s j)*a j)
def exactNorm (N : ℕ) (a : ℕ → ℝ) := avgNode N (fun j=>bitsWeight (kappaReal*a j))

/-- Actual pair exponent error from both stored waves. -/
theorem pair_exp_error (r s : Int) (R T : ℝ) (hR : |R|≤364/100) (hT : |T|≤364/100)
    (hr : |(r:ℝ)/scoreScale-R|≤1024/scoreScale)
    (hs : |(s:ℝ)/scoreScale-T|≤1024/scoreScale) :
    |(exp2Int (r+s):ℝ)/2^160-bitsWeight (R+T)|≤2^26/2^160 ∧
    0<exp2Int (r+s) ∧ |(exp2Int (r+s):ℝ)/2^160|≤512 := by
  have hv : |R+T|≤728/100 := (abs_add_le _ _).trans ((add_le_add hR hT).trans (by norm_num))
  have he : |((r+s:Int):ℝ)/2^160-(R+T)|≤4096/2^160 := by
    push_cast
    rw [show ((r:ℝ)+(s:ℝ))/2^160-(R+T)=((r:ℝ)/2^160-R)+((s:ℝ)/2^160-T) by ring]
    unfold scoreScale at hr hs
    exact (abs_add_le _ _).trans ((add_le_add hr hs).trans (show (1024:ℝ)/2^160+1024/2^160≤4096/2^160 by norm_num))
  exact ⟨exp2Int_accuracy _ _ hv he, exp2_positive _ _ hv he⟩

theorem norm_exp_error (a : Int) (A : ℝ) (hA : |A|≤364/100)
    (ha : |(a:ℝ)/scoreScale-A|≤1024/scoreScale) :
    |(exp2Int (kappaInt a):ℝ)/2^160-bitsWeight (kappaReal*A)|≤2^26/2^160 ∧
    0<exp2Int (kappaInt a) := by
  have hv : |kappaReal*A|≤728/100 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hA (abs_nonneg kappaReal)
    exact h.trans (by norm_num [kappaReal])
  have h := kappa_accuracy a A ha
  unfold scoreScale at h
  exact ⟨exp2Int_accuracy _ _ hv h,(exp2_positive _ _ hv h).1⟩

/-- A weighted-product mean includes signed numerators; the multiplication
is exact before the single final quotient, as in fixed.py. -/
theorem weighted_mean_accuracy (N : ℕ) (hN : 0<N) (r s a : ℕ→Int) (R T A : ℕ→ℝ)
    (hR : ∀ j<N, |R j|≤364/100) (hT : ∀ j<N, |T j|≤364/100)
    (hA : ∀ j<N, |A j|≤364/100)
    (hr : ∀ j<N, |(r j:ℝ)/scoreScale-R j|≤1024/scoreScale)
    (hs : ∀ j<N, |(s j:ℝ)/scoreScale-T j|≤1024/scoreScale)
    (ha : ∀ j<N, |(a j:ℝ)/scoreScale-A j|≤1024/scoreScale) :
    |(weightInt N r s a:ℝ)/2^320/N-exactWeighted N R T A|≤1/2^130 := by
  have hh (j : ℕ) (hj : j<N) :
      |(exp2Int (r j+s j):ℝ)/2^160*((a j:ℝ)/2^160)-bitsWeight (R j+T j)*A j|≤1/2^130 := by
    obtain ⟨e,p,b⟩ := pair_exp_error (r j) (s j) (R j) (T j) (hR j hj) (hT j hj) (hr j hj) (hs j hj)
    have h := product_error (A j) (bitsWeight (R j+T j)) ((a j:ℝ)/2^160)
      ((exp2Int (r j+s j):ℝ)/2^160) (364/100) 512 (1024/2^160) (2^26/2^160)
      (hA j hj) b (by simpa only [scoreScale] using ha j hj) e (by norm_num) (by norm_num)
    rw [mul_comm ((a j:ℝ)/2^160),mul_comm (A j)] at h
    exact h.trans (by norm_num)
  have h := mean_error N hN _ _ _ hh
  unfold weightInt exactWeighted avgNode
  push_cast
  rw [Finset.sum_div]
  have e : (∑ j∈range N, (exp2Int (r j+s j):ℝ)*(a j:ℝ)/2^320) =
    ∑ j∈range N, (exp2Int (r j+s j):ℝ)/2^160*((a j:ℝ)/2^160) := by
    apply sum_congr rfl
    intro j _
    norm_num <;> ring
  rw [e]
  exact h

theorem mass_mean_accuracy (N : ℕ) (hN : 0<N) (r s : ℕ→Int) (R T : ℕ→ℝ)
    (hR : ∀ j<N, |R j|≤364/100) (hT : ∀ j<N, |T j|≤364/100)
    (hr : ∀ j<N, |(r j:ℝ)/scoreScale-R j|≤1024/scoreScale)
    (hs : ∀ j<N, |(s j:ℝ)/scoreScale-T j|≤1024/scoreScale) :
    |(massInt N r s:ℝ)/2^160/N-exactMass N R T|≤1/2^131 := by
  have h := mean_error N hN (fun j=>(exp2Int (r j+s j):ℝ)/2^160)
    (fun j=>bitsWeight (R j+T j)) (2^26/2^160)
    (fun j hj=>(pair_exp_error _ _ _ _ (hR j hj) (hT j hj) (hr j hj) (hs j hj)).1)
  unfold massInt exactMass avgNode
  push_cast
  rw [Finset.sum_div]
  exact h.trans (by norm_num)

theorem norm_mean_accuracy (N : ℕ) (hN : 0<N) (a : ℕ→Int) (A : ℕ→ℝ)
    (hA : ∀ j<N, |A j|≤364/100) (ha : ∀ j<N, |(a j:ℝ)/scoreScale-A j|≤1024/scoreScale) :
    |(normalizerInt N a:ℝ)/2^160/N-exactNorm N A|≤1/2^131 := by
  have h := mean_error N hN (fun j=>(exp2Int (kappaInt (a j)):ℝ)/2^160)
    (fun j=>bitsWeight (kappaReal*A j)) (2^26/2^160)
    (fun j hj=>(norm_exp_error _ _ (hA j hj) (ha j hj)).1)
  unfold normalizerInt exactNorm avgNode
  push_cast
  rw [Finset.sum_div]
  exact h.trans (by norm_num)

/-- Denominator interval before and after the actual nearest mean division.
It also discharges lgInt's bit-length assertion. -/
theorem mean_denominator (N : ℕ) (hN : 0<N) (c : Int) (C : ℝ)
    (hc : 1/256≤C) (hC : C≤256)
    (he : |(c:ℝ)/2^160/N-C|≤1/2^131) :
    0<c ∧ 0<near c N ∧
    1/512≤(near c N:ℝ)/2^160 ∧ (near c N:ℝ)/2^160≤512 ∧
    |(near c N:ℝ)/2^160-C|≤1/2^130 ∧
    2^151≤(near c N).toNat ∧ (near c N).toNat≤2^169 := by
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have ni : (0:Int)<N := by exact_mod_cast hN
  have h := near_scaled c N ni
  unfold scoreScale at h
  push_cast at h
  rw [div_right_comm] at h
  have ht := abs_add_le ((near c N:ℝ)/2^160-(c:ℝ)/2^160/N) ((c:ℝ)/2^160/N-C)
  rw [show (near c N:ℝ)/2^160-(c:ℝ)/2^160/N+((c:ℝ)/2^160/N-C)=(near c N:ℝ)/2^160-C by ring] at ht
  have e : |(near c N:ℝ)/2^160-C|≤1/2^130 := ht.trans ((add_le_add h he).trans (by norm_num))
  obtain ⟨l,u⟩ := abs_le.mp e
  obtain ⟨l',u'⟩ := abs_le.mp he
  have lo : 1/512≤(near c N:ℝ)/2^160 := by norm_num at l; linarith
  have hi : (near c N:ℝ)/2^160≤512 := by norm_num at u; linarith
  have cp : (0:ℝ)<(c:ℝ)/2^160/N := by norm_num at l'; linarith
  have ci : (0:ℝ)<(c:ℝ) := by
    by_contra! h0
    have h1 := div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h0 (by positivity : (0:ℝ)≤2^160)) np.le
    linarith
  have dp : (0:ℝ)<(near c N:ℝ) := by
    norm_num at lo
    linarith
  have di : (0:Int)<near c N := by exact_mod_cast dp
  have dn : ((near c N).toNat:Int)=near c N := Int.toNat_of_nonneg di.le
  have dlow : (2^151:ℝ)≤(near c N:ℝ) := by norm_num at lo ⊢; linarith
  have dhigh : (near c N:ℝ)≤2^169 := by norm_num at hi ⊢; linarith
  refine ⟨by exact_mod_cast ci,di,lo,hi,e,?_,?_⟩
  · have h : (2^151:Int)≤near c N := by exact_mod_cast dlow
    rw [←dn] at h
    exact_mod_cast h
  · have h : near c N≤(2^169:Int) := by exact_mod_cast dhigh
    rw [←dn] at h
    exact_mod_cast h

theorem actual_mean_log_accuracy (N : ℕ) (hN : 0<N) (c : Int) (C : ℝ)
    (hc : 1/256≤C) (hC : C≤256)
    (he : |(c:ℝ)/2^160/N-C|≤1/2^131) :
    |(lgInt (near c N).toNat:ℝ)/2^160-Real.log C/Real.log 2|≤1/2^119 := by
  obtain ⟨_,pos,lo,hi,e,_,_⟩ := mean_denominator N hN c C hc hC he
  have hn : 0<(near c N).toNat := by omega
  have h := lgInt_accuracy (near c N).toNat hn
  have dn : ((near c N).toNat:Int)=near c N := Int.toNat_of_nonneg pos.le
  have dr : ((near c N).toNat:ℝ)=(near c N:ℝ) := by exact_mod_cast dn
  rw [dr] at h
  have q := log2_error _ C lo (by linarith) (by linarith [Real.log_two_gt_d9]) e
  have t := abs_add_le ((lgInt (near c N).toNat:ℝ)/2^160-Real.log ((near c N:ℝ)/2^160)/Real.log 2)
    (Real.log ((near c N:ℝ)/2^160)/Real.log 2-Real.log C/Real.log 2)
  rw [show (lgInt (near c N).toNat:ℝ)/2^160-Real.log ((near c N:ℝ)/2^160)/Real.log 2+
    (Real.log ((near c N:ℝ)/2^160)/Real.log 2-Real.log C/Real.log 2)=
    (lgInt (near c N).toNat:ℝ)/2^160-Real.log C/Real.log 2 by ring] at t
  exact t.trans ((add_le_add h q).trans (by norm_num))


theorem exactMass_bounds (N : ℕ) (hN : 0<N) (R T : ℕ→ℝ)
    (hR : ∀ j<N, |R j|≤364/100) (hT : ∀ j<N, |T j|≤364/100) :
    1/256≤exactMass N R T ∧ exactMass N R T≤256 := by
  apply avgNode_bounds N hN
  intro j hj
  exact bitsWeight_bounds _ ((abs_add_le _ _).trans ((add_le_add (hR j hj) (hT j hj)).trans (by norm_num)))

theorem exactNorm_bounds (N : ℕ) (hN : 0<N) (A : ℕ→ℝ)
    (hA : ∀ j<N, |A j|≤364/100) :
    1/256≤exactNorm N A ∧ exactNorm N A≤256 := by
  apply avgNode_bounds N hN
  intro j hj
  apply bitsWeight_bounds
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hA j hj) (abs_nonneg kappaReal)).trans (by norm_num [kappaReal])

theorem exactWeighted_ratio (N : ℕ) (hN : 0<N) (R T A : ℕ→ℝ)
    (hR : ∀ j<N, |R j|≤364/100) (hT : ∀ j<N, |T j|≤364/100)
    (hA : ∀ j<N, |A j|≤364/100) :
    |exactWeighted N R T A/exactMass N R T|≤4 := by
  have Cpos : 0<exactMass N R T := lt_of_lt_of_le (by norm_num) (exactMass_bounds N hN R T hR hT).1
  have np : (0:ℝ)<N := by exact_mod_cast hN
  rw [abs_div,abs_of_pos Cpos,div_le_iff₀ Cpos]
  unfold exactWeighted exactMass avgNode
  rw [abs_div,abs_of_pos np,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ np.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have h := (hA j (mem_range.mp hj)).trans (by norm_num : (364:ℝ)/100≤4)
  have wp : 0<bitsWeight (R j+T j) := Real.exp_pos _
  rw [abs_mul,abs_of_pos wp,mul_comm 4]
  exact mul_le_mul_of_nonneg_left h wp.le

/-- Actual raw ratio, with both mass and weighted product accumulation
budgets discharged before applying the verified perturbation lemma. -/
theorem actual_weighted_ratio (N : ℕ) (hN : 0<N) (r s a : ℕ→Int) (R T A : ℕ→ℝ)
    (hR : ∀ j<N, |R j|≤364/100) (hT : ∀ j<N, |T j|≤364/100)
    (hA : ∀ j<N, |A j|≤364/100)
    (hr : ∀ j<N, |(r j:ℝ)/scoreScale-R j|≤1024/scoreScale)
    (hs : ∀ j<N, |(s j:ℝ)/scoreScale-T j|≤1024/scoreScale)
    (ha : ∀ j<N, |(a j:ℝ)/scoreScale-A j|≤1024/scoreScale) :
    0<massInt N r s ∧
    |(weightInt N r s a:ℝ)/(massInt N r s:ℝ)/scoreScale-
      exactWeighted N R T A/exactMass N R T|≤1/2^118 := by
  let c := massInt N r s
  let C := exactMass N R T
  let w := weightInt N r s a
  let W := exactWeighted N R T A
  have cm := mass_mean_accuracy N hN r s R T hR hT hr hs
  have wm := weighted_mean_accuracy N hN r s a R T A hR hT hA hr hs ha
  have cb := exactMass_bounds N hN R T hR hT
  have rb := exactWeighted_ratio N hN R T A hR hT hA
  change |(c:ℝ)/2^160/N-C|≤_ at cm
  change |(w:ℝ)/2^320/N-W|≤_ at wm
  change 1/256≤C ∧ C≤256 at cb
  change |W/C|≤4 at rb
  have cp := (mean_denominator N hN c C cb.1 cb.2 cm).1
  have lo : 1/512≤(c:ℝ)/2^160/N := by
    have h := (abs_le.mp cm).1
    norm_num at h
    linarith [cb.1]
  have e := ratio_error ((w:ℝ)/2^320/N) ((c:ℝ)/2^160/N) W C lo cb.1 rb wm
    (cm.trans (by norm_num))
  refine ⟨cp,?_⟩
  have cc : (c:ℝ)≠0 := by exact_mod_cast cp.ne'
  have nn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have eq : ((w:ℝ)/2^320/N)/((c:ℝ)/2^160/N)=(w:ℝ)/(c:ℝ)/scoreScale := by
    unfold scoreScale
    field_simp [cc,nn] <;> ring
  rw [eq] at e
  exact e

#print axioms exactMass_bounds
#print axioms exactNorm_bounds
#print axioms exactWeighted_ratio
#print axioms actual_weighted_ratio

#print axioms bitsWeight_bounds
#print axioms avgNode_bounds
#print axioms exp2_positive
#print axioms pair_exp_error
#print axioms norm_exp_error
#print axioms weighted_mean_accuracy
#print axioms mass_mean_accuracy
#print axioms norm_mean_accuracy
#print axioms mean_denominator
#print axioms actual_mean_log_accuracy
end
end GateB.Numerics
