import ConcreteTables51
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Sort

/-! Actual frozen parameters, block row powers and uncapped multiplicity
first moments, in real bit units. No successful-plan conditioning. -/
namespace GateB.Numerics
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem actual_high_mean {P D n g : ℕ} [NeZero P] [NeZero D]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) :
    finiteMean (fun seed : WholeSeed P D R block => (highCount a H B c pat seed:ℝ)) ≤
      (H*(∏ b,R b):ℕ)/bitsWeight (passThreshold D a block pat false) := by
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  letI : Nonempty (Fin D) := ⟨⟨0,NeZero.pos D⟩⟩
  have he := finite_count_bound (G:=WholeSeed P D R block)
    (I:=Fin H × RowTuple R)
    (fun v seed => passBoth a B v.1.val 0 c pat true false seed v.2)
    (1/bitsWeight (thresholdBoth D a block pat true false))
    (fun v => actual_row_bound a B v.1.val 0 c pat true false v.2)
  have hc : Fintype.card (Fin H × RowTuple R)=H*(∏ b,R b) := by
    simp [RowTuple,Fintype.card_pi]
  rw [hc] at he
  unfold highCount
  push_cast
  simpa [passBoth,thresholdBoth,div_eq_mul_inv] using he

theorem actual_low_mean {P D n g : ℕ} [NeZero P] [NeZero D]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) :
    finiteMean (fun seed : WholeSeed P D R block => (lowCount a B c pat seed:ℝ)) ≤
      (B*(∏ b,R b):ℕ)/bitsWeight (passThreshold D a block pat true) := by
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  letI : Nonempty (Fin D) := ⟨⟨0,NeZero.pos D⟩⟩
  have he := finite_count_bound (G:=WholeSeed P D R block)
    (I:=Fin B × RowTuple R)
    (fun v seed => passBoth a B 0 v.1.val c pat false true seed v.2)
    (1/bitsWeight (thresholdBoth D a block pat false true))
    (fun v => actual_row_bound a B 0 v.1.val c pat false true v.2)
  have hc : Fintype.card (Fin B × RowTuple R)=B*(∏ b,R b) := by
    simp [RowTuple,Fintype.card_pi]
  rw [hc] at he
  unfold lowCount
  push_cast
  simpa [passBoth,thresholdBoth,div_eq_mul_inv] using he

def totalD {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : Int :=
  ∑ b, (blockSize block b:Int)*blockD pat b
def totalA {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : Int :=
  ∑ b, (blockSize block b:Int)*blockScore pat false b
def totalE {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : Int :=
  ∑ b, (blockSize block b:Int)*blockScore pat true b

def rawActivation {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : Int × Int :=
  let num : Int := 4585300000*2^28*n
  let den : Int := 10000000000*(2*totalD block pat-totalA block pat-totalE block pat)
  if den≤num then (1,1) else (num,den)

def exactRows {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) (b : Fin g) : ℕ :=
  let nd := rawActivation block pat
  2^(ceil ((10000000000*nd.1*blockD pat b+400*nd.2*2^28)*blockSize block b)
      (10000000000*nd.2*2^28)).toNat
def exactHeight (P B : ℕ) : ℕ := (ceil P B).toNat

def rawRate {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : ℝ :=
  ((rawActivation block pat).1:ℝ)/((rawActivation block pat).2:ℝ)

theorem blockSize_sum {n g : ℕ} (block : Fin n→Fin g) :
    ∑ b,blockSize block b=n := by
  have e := sum_fiberwise (univ : Finset (Fin n)) block (fun _=> (1:ℕ))
  simpa [blockSize] using e

theorem block_order {g : ℕ} (pat : PatternMenu g) (b : Fin g) :
    0≤blockD pat b ∧ blockScore pat false b≤blockD pat b ∧
    blockScore pat true b≤blockD pat b := by
  have h := (pat b).property
  change (pat b).val.2.1.val≤(pat b).val.1.val+extent ∧
    (pat b).val.2.2.val≤(pat b).val.1.val+extent at h
  unfold blockD blockScore
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

theorem totals_order {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) :
    0≤totalD block pat ∧ totalA block pat≤totalD block pat ∧
      totalE block pat≤totalD block pat := by
  unfold totalD totalA totalE
  exact ⟨sum_nonneg (fun b _=>mul_nonneg (by positivity) (block_order pat b).1),
    sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (block_order pat b).2.1 (by positivity)),
    sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (block_order pat b).2.2 (by positivity))⟩

theorem rawActivation_pos {n g : ℕ} (hn : 0<n) (block : Fin n→Fin g) (pat : PatternMenu g) :
    0<(rawActivation block pat).1 ∧ (rawActivation block pat).1≤(rawActivation block pat).2 := by
  unfold rawActivation
  dsimp only
  split
  · decide
  · rename_i h
    have hpos : 0<(4585300000:Int)*2^28*n := by positivity
    exact ⟨hpos,le_of_lt (lt_of_not_ge h)⟩

theorem rate_budget {n g : ℕ} (hn : 0<n) (block : Fin n→Fin g) (pat : PatternMenu g) :
    0<rawRate block pat ∧ rawRate block pat≤1 ∧
      rawRate block pat*((2*(totalD block pat:ℝ)-(totalA block pat:ℝ)-(totalE block pat:ℝ))/2^28)
        ≤(45853/100000:ℝ)*n := by
  let nd := rawActivation block pat
  obtain ⟨hp,hpd⟩ := rawActivation_pos hn block pat
  have h1 : (0:ℝ)<nd.1 := by exact_mod_cast hp
  have h2 : (nd.1:ℝ)≤nd.2 := by exact_mod_cast hpd
  have h3 : (0:ℝ)<nd.2 := h1.trans_le h2
  refine ⟨div_pos h1 h3,(div_le_one h3).mpr h2,?_⟩
  unfold rawRate rawActivation
  dsimp only
  split
  · rename_i h
    have e : (10000000000:ℝ)*(2*(totalD block pat:ℝ)-(totalA block pat:ℝ)-(totalE block pat:ℝ))≤
      4585300000*2^28*(n:ℝ) := by exact_mod_cast h
    norm_num at e ⊢
    linarith
  · rename_i h
    have hD : 0<(10000000000:Int)*(2*totalD block pat-totalA block pat-totalE block pat) :=
      lt_trans (by positivity : 0<(4585300000:Int)*2^28*n) (lt_of_not_ge h)
    have he : (0:ℝ)<(10000000000:ℝ)*(2*(totalD block pat:ℝ)-(totalA block pat:ℝ)-(totalE block pat:ℝ)) := by
      exact_mod_cast hD
    push_cast
    have hw : (2*(totalD block pat:ℝ)-(totalA block pat:ℝ)-(totalE block pat:ℝ))≠0 := by
      intro hz
      rw [hz,mul_zero] at he
      exact (lt_irrefl _ he)
    field_simp [hw] <;> ring_nf <;> norm_num

private theorem bitsWeight_nat (m : ℕ) : bitsWeight m=(2:ℝ)^m := by
  unfold bitsWeight
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]

private theorem bitsWeight_mono {x y : ℝ} (h : x≤y) : bitsWeight x≤bitsWeight y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num)))
private theorem bitsWeight_add (x y : ℝ) : bitsWeight (x+y)=bitsWeight x*bitsWeight y := by
  simp only [bitsWeight,mul_add,Real.exp_add]

theorem ceil_real_bounds (a d : Int) (ha : 0≤a) (hd : 0<d) :
    0≤ceil a d ∧
    (a:ℝ)/(d:ℝ)≤(ceil a d:ℝ) ∧
    (ceil a d:ℝ)≤(a:ℝ)/(d:ℝ)+1 := by
  obtain ⟨l,u⟩ := ceil_residual a d hd
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have lo : (0:ℝ)≤(ceil a d:ℝ)*(d:ℝ)-(a:ℝ) := by exact_mod_cast l
  have hi : (ceil a d:ℝ)*(d:ℝ)-(a:ℝ)<(d:ℝ) := by exact_mod_cast u
  have e : (a:ℝ)/(d:ℝ)≤(ceil a d:ℝ) := (div_le_iff₀ dp).mpr (by linarith)
  have e' : (ceil a d:ℝ)≤(a:ℝ)/(d:ℝ)+1 := by
    rw [show (a:ℝ)/(d:ℝ)+1=((a:ℝ)+(d:ℝ))/(d:ℝ) by field_simp [dp.ne']]
    exact (le_div_iff₀ dp).mpr (by linarith)
  have h : (0:ℝ)≤(ceil a d:ℝ) := (div_nonneg (by exact_mod_cast ha) dp.le).trans e
  exact ⟨by exact_mod_cast h,e,e'⟩

theorem ceil_power_bounds (a d : Int) (ha : 0≤a) (hd : 0<d) :
    bitsWeight ((a:ℝ)/(d:ℝ))≤((2:ℕ)^(ceil a d).toNat:ℝ) ∧
    ((2:ℕ)^(ceil a d).toNat:ℝ)≤bitsWeight ((a:ℝ)/(d:ℝ)+1) := by
  obtain ⟨h,l,u⟩ := ceil_real_bounds a d ha hd
  have e : ((ceil a d).toNat:ℝ)=(ceil a d:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h
  push_cast
  rw [←bitsWeight_nat,e]
  exact ⟨bitsWeight_mono l,bitsWeight_mono u⟩

/-- Actual labels_for row count, with the upward rounding direction
needed by Realizes. Empty blocks retain their one row. -/
theorem exactRows_bounds {n g : ℕ} (hn : 0<n)
    (block : Fin n→Fin g) (pat : PatternMenu g) (b : Fin g) :
    bitsWeight ((rawRate block pat*(blockD pat b:ℝ)/2^28+4/100000000)*(blockSize block b:ℝ))
      ≤(exactRows block pat b:ℝ) ∧
    (exactRows block pat b:ℝ)≤bitsWeight
      ((rawRate block pat*(blockD pat b:ℝ)/2^28+4/100000000)*(blockSize block b:ℝ)+1) := by
  obtain ⟨a,ad⟩ := rawActivation_pos hn block pat
  let nd := rawActivation block pat
  have d : 0<nd.2 := a.trans_le ad
  have dd : (nd.2:ℝ)≠0 := by exact_mod_cast d.ne'
  have num : 0≤(10000000000*nd.1*blockD pat b+400*nd.2*2^28)*blockSize block b :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) a.le) (block_order pat b).1)
      (by positivity)) (by positivity)
  have den : 0<10000000000*nd.2*2^28 := by positivity
  have h := ceil_power_bounds _ _ num den
  have e : (((10000000000*nd.1*blockD pat b+400*nd.2*2^28)*blockSize block b:Int):ℝ)/
      ((10000000000*nd.2*2^28:Int):ℝ)=
      (rawRate block pat*(blockD pat b:ℝ)/2^28+4/100000000)*(blockSize block b:ℝ) := by
    push_cast
    change _ = (((nd.1:ℝ)/(nd.2:ℝ))*(blockD pat b:ℝ)/2^28+4/100000000)*(blockSize block b:ℝ)
    field_simp [dd] <;> ring
  rw [e] at h
  simpa only [exactRows, Nat.cast_pow, Nat.cast_ofNat] using h

theorem exactRows_product {n g : ℕ} (hn : 0<n)
    (block : Fin n→Fin g) (pat : PatternMenu g) :
    (∏ b,(exactRows block pat b:ℝ))≤
      bitsWeight (rawRate block pat*(totalD block pat:ℝ)/2^28+4*(n:ℝ)/100000000+g) := by
  have h := prod_le_prod₀ (s:=univ) (f:=fun b=> (exactRows block pat b:ℝ))
    (g:=fun b=>bitsWeight ((rawRate block pat*(blockD pat b:ℝ)/2^28+4/100000000)*(blockSize block b:ℝ)+1))
    (fun b _=>by positivity) (fun b _=>(exactRows_bounds hn block pat b).2)
  refine h.trans_eq ?_
  unfold bitsWeight
  rw [←Real.exp_sum,←mul_sum]
  congr 2
  have len : (∑ b,(blockSize block b:ℝ))=(n:ℝ) := by exact_mod_cast blockSize_sum block
  unfold totalD
  push_cast
  simp_rw [add_mul,sum_add_distrib]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have e : ∑ b,rawRate block pat*(blockD pat b:ℝ)/2^28*(blockSize block b:ℝ)=
      rawRate block pat*(∑ b,(blockSize block b:ℝ)*(blockD pat b:ℝ))/2^28 := by
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro b _
    ring
  rw [e,←mul_sum,len]
  ring


/-- The two integer parameters used by labels_for; no reduction of the
fraction, so its activation alphabet is the actual denominator. -/
def activationNum {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : ℕ :=
  (rawActivation block pat).1.toNat

def activationDen {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : ℕ :=
  (rawActivation block pat).2.toNat

theorem activation_natural {n g : ℕ} (hn : 0<n) (block : Fin n→Fin g)
    (pat : PatternMenu g) :
    0 < activationDen block pat ∧
    activationNum block pat ≤ activationDen block pat ∧
    (activationNum block pat:ℝ)/(activationDen block pat:ℝ)=rawRate block pat := by
  obtain ⟨ha,had⟩ := rawActivation_pos hn block pat
  have hd : 0<(rawActivation block pat).2 := ha.trans_le had
  have ea : ((activationNum block pat:Int))=(rawActivation block pat).1 :=
    Int.toNat_of_nonneg ha.le
  have ed : ((activationDen block pat:Int))=(rawActivation block pat).2 :=
    Int.toNat_of_nonneg hd.le
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · unfold rawRate
    rw [show (activationNum block pat:ℝ)=((rawActivation block pat).1:ℝ) by exact_mod_cast ea,
      show (activationDen block pat:ℝ)=((rawActivation block pat).2:ℝ) by exact_mod_cast ed]

private theorem width_bounds {n g : ℕ} (hn : 0<n) (block : Fin n→Fin g)
    (pat : PatternMenu g) :
    let X := (28618/1000000:ℝ)*n+rawRate block pat*((totalD block pat:ℝ)-(totalA block pat:ℝ))/2^28
    bitsWeight X ≤ (digitWidth block pat:ℝ) ∧
    (digitWidth block pat:ℝ) ≤ bitsWeight (X+1) := by
  dsimp only
  obtain ⟨ha,had⟩ := rawActivation_pos hn block pat
  let nd := rawActivation block pat
  have hd : 0<nd.2 := ha.trans_le had
  have he : 0≤totalD block pat-totalA block pat := sub_nonneg.mpr (totals_order block pat).2.1
  have hn' : 0≤(286180000:Int)*n*nd.2*2^28+10000000000*nd.1*(totalD block pat-totalA block pat) := by
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) he)
  have hd' : 0<10000000000*nd.2*2^28 := by positivity
  have h := ceil_power_bounds _ _ hn' hd'
  have e : (((286180000:Int)*n*nd.2*2^28+10000000000*nd.1*(totalD block pat-totalA block pat):Int):ℝ)/
      ((10000000000*nd.2*2^28:Int):ℝ)=
      (28618/1000000:ℝ)*n+rawRate block pat*((totalD block pat:ℝ)-(totalA block pat:ℝ))/2^28 := by
    have hdR : (nd.2:ℝ)≠0 := by exact_mod_cast hd.ne'
    push_cast
    change _ = (28618/1000000:ℝ)*n+((nd.1:ℝ)/(nd.2:ℝ))*((totalD block pat:ℝ)-(totalA block pat:ℝ))/2^28
    field_simp [hdR] <;> ring
  rw [e] at h
  have hWidth : digitWidth block pat =
      (2:ℕ)^(ceil (286180000*n*nd.2*2^28+
        10000000000*nd.1*(totalD block pat-totalA block pat))
        (10000000000*nd.2*2^28)).toNat := by
    rfl
  simpa only [hWidth, Nat.cast_pow, Nat.cast_ofNat] using h

theorem height_bounds (P B : ℕ) (hb : 0<B) :
    P≤exactHeight P B*B ∧
    (exactHeight P B:ℝ)≤(P:ℝ)/B+1 := by
  have h := ceil_real_bounds (P:Int) (B:Int) (by positivity) (by exact_mod_cast hb)
  have e : ((exactHeight P B:Int))=ceil P B := Int.toNat_of_nonneg h.1
  have ec : (exactHeight P B:ℝ)=(ceil P B:ℝ) := by exact_mod_cast e
  have b : (0:ℝ)<B := by exact_mod_cast hb
  constructor
  · have hh := (div_le_iff₀ b).mp h.2.1
    rw [←ec] at hh
    exact_mod_cast hh
  · rw [ec]
    exact h.2.2

private theorem threshold_exact {n g : ℕ} (block : Fin n→Fin g)
    (pat : PatternMenu g) (D a : ℕ) (lo : Bool) :
    passThreshold D a block pat lo =
      (a:ℝ)/D*((if lo then totalE block pat else totalA block pat:Int):ℝ)/2^28-
      4*(n:ℝ)/100000000 := by
  have hlen : (∑ b,(blockSize block b:ℝ))=(n:ℝ) := by exact_mod_cast blockSize_sum block
  unfold passThreshold
  simp_rw [mul_sub,sum_sub_distrib]
  have e : ∑ b,(blockSize block b:ℝ)*((a:ℝ)/D*((blockScore pat lo b:ℝ)/2^28)) =
      (a:ℝ)/D*(∑ b,(blockSize block b:ℝ)*(blockScore pat lo b:ℝ))/2^28 := by
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro b _
    ring
  rw [e,←sum_mul,hlen]
  cases lo <;> simp [totalA,totalE] <;> push_cast <;> ring

private theorem weight_sub (u v : ℝ) :
    bitsWeight u / bitsWeight v = bitsWeight (u-v) := by
  unfold bitsWeight
  rw [←Real.exp_sub]
  congr 1
  ring

/-- Exactly the three normalized first moments required by Grid.load,
for the frozen width, height, row counts and unreduced activation menu.
There is no eligibility, coverage, capacity or prime-separation conditioning.
The only prime hypothesis is the original upper envelope. -/
theorem actual_normalized_counts {P n g : ℕ} [NeZero P] (hn : 0<n)
    (hp : (P:ℝ)≤bitsWeight ((515766/1000000:ℝ)*n+1))
    (block : Fin n→Fin g) (pat : PatternMenu g) (c : Fin n→Fin P) :
    let a := activationNum block pat
    let D := activationDen block pat
    let B := digitWidth block pat
    let H := exactHeight P B
    let R := exactRows block pat
    let C := bitsWeight ((487148/1000000:ℝ)*n+20*(n:ℝ)/100000000)
    let L := bitsWeight ((515766/1000000:ℝ)*n-
      rawRate block pat*((totalA block pat:ℝ)+(totalE block pat:ℝ)-(totalD block pat:ℝ))/2^28+
      18*(n:ℝ)/100000000)
    let K := bitsWeight (-6*(n:ℝ)/100000000+g+3)
    (finiteMean (fun seed : WholeSeed P D R block => (highCount a H B c pat seed:ℝ)))/C≤K ∧
    (finiteMean (fun seed : WholeSeed P D R block => (lowCount a B c pat seed:ℝ)))/C≤K ∧
    (finiteMean (fun seed : WholeSeed P D R block => (matchCount a H B c pat seed:ℝ)))/L≤K := by
  dsimp only
  let a := activationNum block pat
  let D := activationDen block pat
  let B := digitWidth block pat
  let H := exactHeight P B
  let R := exactRows block pat
  let r := rawRate block pat
  let d := (totalD block pat:ℝ)/2^28
  let u := (totalA block pat:ℝ)/2^28
  let v := (totalE block pat:ℝ)/2^28
  let X := (28618/1000000:ℝ)*n+r*(d-u)
  let Y := (487148/1000000:ℝ)*n-r*(d-u)
  let Z := r*d+4*(n:ℝ)/100000000+g
  let T₁ := r*u-4*(n:ℝ)/100000000
  let T₂ := r*v-4*(n:ℝ)/100000000
  let C := (487148/1000000:ℝ)*n+20*(n:ℝ)/100000000
  let L := (515766/1000000:ℝ)*n-r*(u+v-d)+18*(n:ℝ)/100000000
  let K := -6*(n:ℝ)/100000000+g+3
  have ha := activation_natural hn block pat
  letI : NeZero D := ⟨ha.1.ne'⟩
  have hb : 0<B := by dsimp [B]; unfold digitWidth; positivity
  have hR := exactRows_product hn block pat
  have hR' : (∏ b,(R b:ℝ))≤bitsWeight Z := by
    convert hR using 1 <;> dsimp [Z,r,d,R] <;> ring
  have hB := width_bounds hn block pat
  have hB' : bitsWeight X≤(B:ℝ) ∧ (B:ℝ)≤bitsWeight (X+1) := by
    convert hB using 1 <;> dsimp [X,r,d,u,B] <;> ring
  obtain ⟨hr,_,hw⟩ := rate_budget hn block pat
  change 0<r at hr
  have hw' : r*(2*d-u-v)≤(45853/100000:ℝ)*n := by
    convert hw using 1 <;> dsimp [r,d,u,v] <;> ring
  have hu : u≤d := by
    dsimp [u,d]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (totals_order block pat).2.1) (by norm_num)
  have hv : v≤d := by
    dsimp [v,d]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (totals_order block pat).2.2) (by norm_num)
  have hY : 0≤Y := by
    have he := mul_nonneg hr.le (sub_nonneg.mpr hv)
    dsimp [Y]
    nlinarith only [hw',he,show (0:ℝ)≤n by positivity]
  have hXY : X+Y=(515766/1000000:ℝ)*n := by dsimp [X,Y]; ring
  have hP : (P:ℝ)/B≤bitsWeight (Y+1) := by
    apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<B)).mpr
    calc
      _ ≤ bitsWeight ((515766/1000000:ℝ)*n+1) := hp
      _ = bitsWeight (Y+1)*bitsWeight X := by
        rw [←bitsWeight_add,show Y+1+X=(515766/1000000:ℝ)*n+1 by linarith only [hXY]]
      _ ≤ _ := mul_le_mul_of_nonneg_left hB'.1 (by unfold bitsWeight; positivity)
  have hOne : 1≤bitsWeight (Y+1) := by
    simpa [bitsWeight] using bitsWeight_mono (show (0:ℝ)≤Y+1 by linarith)
  have hH : (H:ℝ)≤bitsWeight (Y+2) := by
    calc
      _ ≤ (P:ℝ)/B+1 := (height_bounds P B hb).2
      _ ≤ bitsWeight (Y+1)+bitsWeight (Y+1) := add_le_add hP hOne
      _ = _ := by
        have e : bitsWeight 1=2 := by simpa using bitsWeight_nat 1
        rw [show Y+2=(Y+1)+1 by ring, bitsWeight_add (Y+1) 1,e]
        ring
  have e₁ : passThreshold D a block pat false=T₁ := by
    rw [threshold_exact]
    change ((a:ℝ)/D)*(totalA block pat:ℝ)/2^28-4*(n:ℝ)/100000000=T₁
    rw [show (a:ℝ)/D=r from ha.2.2]
    dsimp [T₁,u]
    ring
  have e₂ : passThreshold D a block pat true=T₂ := by
    rw [threshold_exact]
    change ((a:ℝ)/D)*(totalE block pat:ℝ)/2^28-4*(n:ℝ)/100000000=T₂
    rw [show (a:ℝ)/D=r from ha.2.2]
    dsimp [T₂,v]
    ring
  have e₃ : thresholdBoth D a block pat true true=T₁+T₂ := by simp [thresholdBoth,e₁,e₂]
  have hi := actual_high_mean (D:=D) (R:=R) (block:=block) a H B c pat
  have lo := actual_low_mean (D:=D) (R:=R) (block:=block) a B c pat
  have hm := actual_match_mean (D:=D) (R:=R) (block:=block) a H B c pat
  rw [e₁] at hi
  rw [e₂] at lo
  rw [e₃] at hm
  push_cast at hi lo hm
  have boundH := mul_le_mul hH hR' (by positivity : 0≤∏ b,(R b:ℝ))
    (by unfold bitsWeight; positivity)
  have boundB := mul_le_mul hB'.2 hR' (by positivity : 0≤∏ b,(R b:ℝ))
    (by unfold bitsWeight; positivity)
  have boundHB := mul_le_mul hH hB'.2 (by positivity : 0≤(B:ℝ))
    (by unfold bitsWeight; positivity)
  have boundM := mul_le_mul boundHB hR' (by positivity : 0≤∏ b,(R b:ℝ))
    (by unfold bitsWeight; positivity)
  have hH' : (H:ℝ)*(∏ b,(R b:ℝ))≤bitsWeight (Y+2+Z) := by
    rw [bitsWeight_add]; exact boundH
  have hB'' : (B:ℝ)*(∏ b,(R b:ℝ))≤bitsWeight (X+1+Z) := by
    rw [bitsWeight_add]; exact boundB
  have hM' : (H:ℝ)*(B:ℝ)*(∏ b,(R b:ℝ))≤bitsWeight ((Y+2)+(X+1)+Z) := by
    rw [bitsWeight_add,bitsWeight_add]; exact boundM
  have calcH : Y+2+Z-T₁-C≤K := by
    dsimp [Y,Z,T₁,C,K]
    ring_nf
    nlinarith only [show (0:ℝ)≤n by positivity]
  have calcB : X+1+Z-T₂-C≤K := by
    dsimp [X,Z,T₂,C,K]
    nlinarith only [hw',show (0:ℝ)≤n by positivity]
  have calcM : (Y+2)+(X+1)+Z-(T₁+T₂)-L≤K := by
    dsimp [Z,T₁,T₂,L,K]
    linarith only [hXY]
  have hdH := div_le_div_of_nonneg_right (hi.trans
    (div_le_div_of_nonneg_right hH' (by unfold bitsWeight; positivity)))
    (show 0≤bitsWeight C by unfold bitsWeight; positivity)
  have hdB := div_le_div_of_nonneg_right (lo.trans
    (div_le_div_of_nonneg_right hB'' (by unfold bitsWeight; positivity)))
    (show 0≤bitsWeight C by unfold bitsWeight; positivity)
  have hdM := div_le_div_of_nonneg_right (hm.trans
    (div_le_div_of_nonneg_right hM' (by unfold bitsWeight; positivity)))
    (show 0≤bitsWeight L by unfold bitsWeight; positivity)
  rw [weight_sub,weight_sub] at hdH hdB hdM
  have fH := hdH.trans (bitsWeight_mono calcH)
  have fB := hdB.trans (bitsWeight_mono calcB)
  have fM := hdM.trans (bitsWeight_mono calcM)
  refine ⟨fH,fB,?_⟩
  have eL : L=(515766/1000000:ℝ)*n-
      rawRate block pat*((totalA block pat:ℝ)+(totalE block pat:ℝ)-(totalD block pat:ℝ))/2^28+
      18*(n:ℝ)/100000000 := by
    dsimp [L,r,u,v,d]
    ring
  rw [eL] at fM
  exact fM


/-! The concrete numerical parameters of PhysicalInstance.  The inverse
interval formula is exact for the floor boundaries in symmetric.py; it
is not the alternative floor(i*g/n) partition. -/
def frozenG (n : ℕ) : ℕ := Nat.sqrt (n-1)+1
def frozenL (n : ℕ) : ℕ := frozenG n-2

theorem frozen_geometry (n : ℕ) (hn : 2^256≤n) :
    n≤(frozenG n)^2 ∧ (frozenG n-1)^2<n ∧
      frozenG n-1≤2*frozenL n ∧ 2^128≤frozenG n := by
  have h0 : 0<n := by omega
  have lo := Nat.sqrt_le' (n-1)
  have hi := Nat.lt_succ_sqrt' (n-1)
  change n-1 < (Nat.sqrt (n-1)+1)^2 at hi
  have hg : 2^128-1≤Nat.sqrt (n-1) := Nat.le_sqrt'.mpr (by omega)
  unfold frozenL frozenG
  have eq : Nat.sqrt (n-1)+1-1=Nat.sqrt (n-1) := by omega
  rw [eq]
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem frozenG_pos (n : ℕ) : 0<frozenG n := by unfold frozenG; omega

def frozenBlock {n : ℕ} (hn : 0<n) (i : Fin n) : Fin (frozenG n) :=
  ⟨((i.val+1)*frozenG n-1)/n, (Nat.div_lt_iff_lt_mul hn).mpr (by
    have h := Nat.mul_le_mul_right (frozenG n) (show i.val+1≤n by omega)
    have hpos : 0<(i.val+1)*frozenG n := Nat.mul_pos (by omega) (frozenG_pos n)
    rw [Nat.mul_comm (frozenG n) n]
    omega)⟩

theorem frozenBlock_mem {n : ℕ} (hn : 0<n) (i : Fin n) (b : Fin (frozenG n)) :
    frozenBlock hn i=b ↔
      b.val*n/frozenG n ≤ i.val ∧ i.val < (b.val+1)*n/frozenG n := by
  let g := frozenG n
  have hg : 0<g := frozenG_pos n
  have hpos : 0<(i.val+1)*g := Nat.mul_pos (by omega) hg
  rw [Fin.ext_iff]
  change ((i.val+1)*g-1)/n=b.val ↔ _
  have e₁ : b.val≤((i.val+1)*g-1)/n ↔ b.val*n≤(i.val+1)*g-1 := Nat.le_div_iff_mul_le hn
  have e₂ : ((i.val+1)*g-1)/n<b.val+1 ↔ (i.val+1)*g-1<(b.val+1)*n := Nat.div_lt_iff_lt_mul hn
  have e₃ : b.val*n/g < i.val+1 ↔ b.val*n < (i.val+1)*g := Nat.div_lt_iff_lt_mul hg
  have e₄ : i.val+1≤(b.val+1)*n/g ↔ (i.val+1)*g≤(b.val+1)*n := Nat.le_div_iff_mul_le hg
  change _ ↔ b.val*n/g ≤ i.val ∧ i.val < (b.val+1)*n/g
  omega

theorem frozenBlock_card {n : ℕ} (hn : 0<n) (b : Fin (frozenG n)) :
    blockSize (frozenBlock hn) b=(b.val+1)*n/frozenG n-b.val*n/frozenG n := by
  let g := frozenG n
  let lo := b.val*n/g
  let hi := (b.val+1)*n/g
  have hg : 0<g := frozenG_pos n
  have hiN : hi≤n := by
    have h := Nat.mul_le_mul_right n (show b.val+1≤g by omega)
    have e : (b.val+1)*n<(n+1)*g := by
      calc
        _ ≤ g*n := h
        _ = n*g := Nat.mul_comm _ _
        _ < (n+1)*g := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hg
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hg).mpr e)
  change (univ.filter (fun i : Fin n=>frozenBlock hn i=b)).card=hi-lo
  rw [←card_range (hi-lo)]
  refine card_bij' (fun i _=>i.val-lo) (fun j hj=>⟨lo+j,by
    have h := mem_range.mp hj
    omega⟩) ?_ ?_ ?_ ?_
  · intro i h
    obtain ⟨hl,hu⟩ := (frozenBlock_mem hn i b).mp (mem_filter.mp h).2
    change lo ≤ i.val at hl
    change i.val<hi at hu
    exact mem_range.mpr (by omega)
  · intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,(frozenBlock_mem hn _ b).mpr ?_⟩
    change lo≤lo+j ∧ lo+j<hi
    have h := mem_range.mp hj
    omega
  · intro i h
    apply Fin.ext
    have e := ((frozenBlock_mem hn i b).mp (mem_filter.mp h).2).1
    change lo ≤ i.val at e
    change lo+(i.val-lo)=i.val
    omega
  · intro j hj
    change lo+j-lo=j
    omega

theorem frozenBlock_bounds {n : ℕ} (hn : 2^256≤n) (b : Fin (frozenG n)) :
    frozenL n≤blockSize (frozenBlock (by omega : 0<n)) b ∧
      blockSize (frozenBlock (by omega : 0<n)) b≤frozenG n := by
  let g := frozenG n
  let lo := b.val*n/g
  let hi := (b.val+1)*n/g
  obtain ⟨hup,hdown,_,hgBig⟩ := frozen_geometry n hn
  have hg : 0<g := frozenG_pos n
  have e₁ : lo*g≤b.val*n := Nat.div_mul_le_self _ _
  have e₂ : b.val*n<(lo+1)*g := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self lo)
  have e₃ : (g-2)*g≤n := by
    have eg : g=(g-2)+2 := by dsimp [g]; omega
    have eg' : g-1=(g-2)+1 := by omega
    change (g-1)^2<n at hdown
    rw [eg'] at hdown
    nlinarith only [hdown,congrArg (fun t : ℕ=> (g-2)*t) eg]
  have hlow : lo+(g-2)≤hi := (Nat.le_div_iff_mul_le hg).mpr (by
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add e₁ e₃)
  have hhigh : hi<lo+g+1 := (Nat.div_lt_iff_lt_mul hg).mpr (by
    change n≤g^2 at hup
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    have he := Nat.add_lt_add_of_lt_of_le e₂ hup
    nlinarith only [he])
  rw [frozenBlock_card]
  change g-2≤hi-lo ∧ hi-lo≤g
  omega

theorem frozenBlock_large {n : ℕ} (hn : 2^256≤n) (b : Fin (frozenG n)) :
    13500000000000000000≤blockSize (frozenBlock (by omega : 0<n)) b := by
  have h := (frozenBlock_bounds hn b).1
  have hg := (frozen_geometry n hn).2.2.2
  unfold frozenL at h
  omega

/-! Physical lexicographic menu: rank comparison uses the biased signed
coordinates in the same most-significant-first order as patterns_for.
Sorting is only the proof-side enumeration; the RAM uses the existing
carry enumerator. -/
private def blockKey (a : ValidBlock) : ℕ :=
  (a.val.1.val*2^34+a.val.2.1.val)*2^34+a.val.2.2.val

private theorem blockKey_lt (a : ValidBlock) : blockKey a<2^102 := by
  have hd := a.val.1.isLt
  have ha := a.val.2.1.isLt
  have he := a.val.2.2.isLt
  norm_num [extent] at hd ha he
  unfold blockKey
  omega

private theorem blockKey_inj : Function.Injective blockKey := by
  intro a b h
  have ad := a.val.1.isLt; have aa := a.val.2.1.isLt; have ae := a.val.2.2.isLt
  have bd := b.val.1.isLt; have ba := b.val.2.1.isLt; have be := b.val.2.2.isLt
  norm_num [extent] at ad aa ae bd ba be
  unfold blockKey at h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext; omega
  · apply Prod.ext <;> apply Fin.ext <;> omega

private def patternKey : (g : ℕ) → PatternMenu g → ℕ
  | 0,_=>0
  | g+1,p=>patternKey g (fun i=>p i.succ)+(2^102)^g*blockKey (p 0)

private theorem patternKey_lt (g : ℕ) (p : PatternMenu g) : patternKey g p<(2^102)^g := by
  induction g with
  | zero => simp [patternKey]
  | succ g ih =>
    rw [patternKey,pow_succ]
    calc
      _ < (2^102)^g+(2^102)^g*blockKey (p 0) := Nat.add_lt_add_right (ih _) _
      _ = (2^102)^g*(blockKey (p 0)+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (blockKey_lt _)

private theorem patternKey_inj (g : ℕ) : Function.Injective (patternKey g) := by
  induction g with
  | zero => intro p q _; funext i; exact Fin.elim0 i
  | succ g ih =>
    intro p q h
    have hp : 0<(2^102:ℕ)^g := by positivity
    have head (v : PatternMenu (g+1)) : patternKey (g+1) v/(2^102)^g=blockKey (v 0) := by
      let t : PatternMenu g := fun i => v i.succ
      change (patternKey g t+(2^102)^g*blockKey (v 0))/(2^102)^g=blockKey (v 0)
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (patternKey_lt g t),zero_add]
    have tail (v : PatternMenu (g+1)) : patternKey (g+1) v%(2^102)^g=patternKey g (fun i=>v i.succ) := by
      let t : PatternMenu g := fun i => v i.succ
      change (patternKey g t+(2^102)^g*blockKey (v 0))%(2^102)^g=patternKey g t
      rw [Nat.add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (patternKey_lt g t)]
    have h₁ := congrArg (fun k : ℕ=>k/(2^102)^g) h
    rw [head,head] at h₁
    have h₂ := congrArg (fun k : ℕ=>k%(2^102)^g) h
    rw [tail,tail] at h₂
    have he := ih h₂
    funext i
    refine Fin.cases (blockKey_inj h₁) (fun j=>congrFun he j) i

private instance patternKey_trans (g : ℕ) : IsTrans (PatternMenu g) (fun a b=>patternKey g a≤patternKey g b) :=
  ⟨by intro a b c h₁ h₂; exact le_trans h₁ h₂⟩
private instance patternKey_antisymm (g : ℕ) : Std.Antisymm (fun a b : PatternMenu g=>patternKey g a≤patternKey g b) :=
  ⟨by intro a b h₁ h₂; exact patternKey_inj g (le_antisymm h₁ h₂)⟩
private instance patternKey_total (g : ℕ) : Std.Total (fun a b : PatternMenu g=>patternKey g a≤patternKey g b) :=
  ⟨fun a b=>le_total (patternKey g a) (patternKey g b)⟩

def frozenPatterns (g : ℕ) : List (PatternMenu g) :=
  (univ : Finset (PatternMenu g)).sort (fun a b=>patternKey g a≤patternKey g b)

def frozenJ (n : ℕ) : ℕ := (frozenPatterns (frozenG n)).length

def frozenMenu (n : ℕ) : Fin (frozenJ n)≃PatternMenu (frozenG n) :=
  Equiv.ofBijective (fun i=>(frozenPatterns (frozenG n)).get i) (by
    constructor
    · intro i j h
      have nd : (frozenPatterns (frozenG n)).Nodup := Finset.sort_nodup _ _
      exact nd.get_inj_iff.mp h
    · intro p
      have h : p∈frozenPatterns (frozenG n) := by simp [frozenPatterns]
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
      exact ⟨i,hi⟩)

theorem frozenJ_bound (n : ℕ) : frozenJ n≤2^(102*frozenG n) := by
  unfold frozenJ frozenPatterns
  rw [Finset.length_sort,card_univ]
  exact pattern_menu_count _

-- This is the order/uniqueness witness consumed by the concrete carry
-- enumeration proof.  It is not a claim about the RAM instruction trace.
theorem frozenMenu_order (g : ℕ) :
    (frozenPatterns g).Pairwise (fun a b=>patternKey g a≤patternKey g b) ∧
    (frozenPatterns g).Nodup ∧ ∀ p, p∈frozenPatterns g := by
  exact ⟨Finset.pairwise_sort _ _,Finset.sort_nodup _ _,fun p=>by simp [frozenPatterns]⟩


-- These are the actual values supplied for g,l,J,Z in PhysicalInstance.
def frozenZ (n : ℕ) : ℕ := 2^(17*frozenG n)
def frozenEntryCap (n : ℕ) : ℕ := 2^(ceil (4871482000*(n:Int)) 10000000000).toNat

theorem frozenBlock_pos {n : ℕ} (hn : 2^256≤n) (b : Fin (frozenG n)) :
    0<blockSize (frozenBlock (by omega : 0<n)) b :=
  lt_of_lt_of_le (by norm_num) (frozenBlock_large hn b)

theorem frozenRows_bound {n : ℕ} (hn : 2^256≤n) (pat : PatternMenu (frozenG n))
    (b : Fin (frozenG n)) :
    exactRows (frozenBlock (by omega : 0<n)) pat b≤frozenZ n := by
  let block := frozenBlock (by omega : 0<n)
  let g := frozenG n
  have h := exactRows_bounds (by omega : 0<n) block pat b
  have hr := (rate_budget (by omega : 0<n) block pat).2.1
  have hd₀ : 0≤(blockD pat b:ℝ)/2^28 := by
    exact div_nonneg (by exact_mod_cast (block_order pat b).1) (by positivity)
  have hd₁ : (blockD pat b:ℝ)/2^28≤16 := by
    have hh := (pat b).val.1.isLt
    change (pat b).val.1.val<extent+1 at hh
    have hd : blockD pat b≤(2^32:Int) := by
      unfold blockD extent at *
      omega
    have hR : (blockD pat b:ℝ)≤2^32 := by exact_mod_cast hd
    linarith only [hR]
  have e := mul_le_mul_of_nonneg_right hr hd₀
  have ht : rawRate block pat*(blockD pat b:ℝ)/2^28+4/100000000≤16+4/100000000 := by
    linarith only [e,hd₁]
  have hm : (blockSize block b:ℝ)≤g := by exact_mod_cast (frozenBlock_bounds hn b).2
  have hbig : (2:ℝ)≤g := by
    have hg := (frozen_geometry n hn).2.2.2
    exact_mod_cast (by omega : 2≤frozenG n)
  have hnum : (rawRate block pat*(blockD pat b:ℝ)/2^28+4/100000000)*(blockSize block b:ℝ)+1≤17*(g:ℝ) := by
    have e := mul_le_mul ht hm (by positivity : 0≤(blockSize block b:ℝ)) (by norm_num)
    linarith only [e,hbig]
  have hh := h.2.trans (bitsWeight_mono hnum)
  rw [show (17:ℝ)*g=((17*g:ℕ):ℝ) by push_cast <;> rfl,bitsWeight_nat] at hh
  exact_mod_cast hh

theorem frozenLabelSlots_bound {n : ℕ} (hn : 2^256≤n) (pat : PatternMenu (frozenG n)) :
    (∑ b,blockSize (frozenBlock (by omega : 0<n)) b*
      exactRows (frozenBlock (by omega : 0<n)) pat b)≤n*frozenZ n := by
  let block := frozenBlock (by omega : 0<n)
  calc
    _ ≤ ∑ b,blockSize block b*frozenZ n :=
      sum_le_sum (fun b _=>Nat.mul_le_mul_left _ (frozenRows_bound hn pat b))
    _ = _ := by rw [←sum_mul,blockSize_sum]

private theorem frozen_n_ge (n : ℕ) (hn : 2^256≤n) : 102*frozenG n≤n := by
  let g := frozenG n
  obtain ⟨_,h,_,hg⟩ := frozen_geometry n hn
  have ht : 103≤g-1 := by dsimp [g]; omega
  have hmul := Nat.mul_le_mul_right (g-1) ht
  have e : g-1+1=g := by dsimp [g]; omega
  have h' : 102*g≤(g-1)^2 := by nlinarith only [hmul,e,ht]
  exact h'.trans h.le

theorem frozenEntryCap_bound (n : ℕ) (hn : 2^256≤n) : frozenEntryCap n≤2^(n/2) := by
  unfold frozenEntryCap
  obtain ⟨hl,hu⟩ := ceil_residual (4871482000*(n:Int)) 10000000000 (by norm_num)
  have h : ceil (4871482000*(n:Int)) 10000000000≤((n/2:ℕ):Int) := by
    omega
  have h' : (ceil (4871482000*(n:Int)) 10000000000).toNat≤n/2 := by omega
  exact Nat.pow_le_pow_right (by decide) h'

theorem frozenContribution_bound (n : ℕ) (hn : 2^256≤n) :
    frozenJ n*frozenEntryCap n≤2^(2*n) ∧ frozenEntryCap n*frozenEntryCap n≤2^n := by
  have hJ := (frozenJ_bound n).trans (Nat.pow_le_pow_right (by decide) (frozen_n_ge n hn))
  have hC := frozenEntryCap_bound n hn
  constructor
  · calc
      _ ≤ 2^n*2^(n/2) := Nat.mul_le_mul hJ hC
      _ = 2^(n+n/2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 2^(n/2)*2^(n/2) := Nat.mul_le_mul hC hC
      _ = 2^(n/2+n/2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)


/-- Actual unreduced activation alphabet.  This bound is on the exact
integer denominator used in the tape menu, not the reduced fraction. -/
theorem frozenActivationDen_bound {n : ℕ} (hn : 2^256≤n) (pat : PatternMenu (frozenG n)) :
    0<activationDen (frozenBlock (by omega : 0<n)) pat ∧
      activationDen (frozenBlock (by omega : 0<n)) pat≤2^(2*n) := by
  let block := frozenBlock (by omega : 0<n)
  have hblock (b : Fin (frozenG n)) :
      2*blockD pat b-blockScore pat false b-blockScore pat true b≤(64*2^28:Int) := by
    have hd := (pat b).val.1.isLt
    have ha := (pat b).val.2.1.isLt
    have he := (pat b).val.2.2.isLt
    unfold blockD blockScore
    simp only [Bool.false_eq_true,if_false,if_true]
    norm_num [extent] at hd ha he ⊢
    omega
  have e : 2*totalD block pat-totalA block pat-totalE block pat=
      ∑ b,(blockSize block b:Int)*(2*blockD pat b-blockScore pat false b-blockScore pat true b) := by
    unfold totalD totalA totalE
    rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    ring
  have hsum : 2*totalD block pat-totalA block pat-totalE block pat≤(64*2^28:Int)*n := by
    rw [e]
    calc
      _ ≤ ∑ b,(blockSize block b:Int)*(64*2^28:Int) :=
        sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (hblock b) (by positivity))
      _ = _ := by
        rw [←sum_mul]
        have he : (∑ b,(blockSize block b:Int))=(n:Int) := by exact_mod_cast blockSize_sum block
        rw [he,mul_comm]
  have hh : (rawActivation block pat).2≤(2^68:Int)*n := by
    unfold rawActivation
    dsimp only
    split
    · have hn' : (1:Int)≤n := by exact_mod_cast (show 1≤n by omega)
      linarith only [hn']
    · have e := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:Int)≤10000000000)
      have hn' : (0:Int)≤n := by positivity
      linarith only [e,hn']
  obtain ⟨ha,had⟩ := rawActivation_pos (by omega : 0<n) block pat
  have hd : 0<(rawActivation block pat).2 := ha.trans_le had
  have eq : (activationDen block pat:Int)=(rawActivation block pat).2 := Int.toNat_of_nonneg hd.le
  have hnat : activationDen block pat≤2^68*n := by
    rw [←eq] at hh
    exact_mod_cast hh
  have nle : ∀ j : ℕ,j+1≤2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  refine ⟨(activation_natural (by omega : 0<n) block pat).1,hnat.trans ?_⟩
  calc
    _ ≤ 2^68*2^n := Nat.mul_le_mul_left _ (by have := nle n; omega)
    _ = 2^(68+n) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem frozenSampleCount_bound (n : ℕ) :
    2^((487148*n+999999)/1000000)≤frozenEntryCap n := by
  unfold frozenEntryCap
  obtain ⟨hl,hu⟩ := ceil_residual (4871482000*(n:Int)) 10000000000 (by norm_num)
  have h : 0≤ceil (4871482000*(n:Int)) 10000000000 := by omega
  have he : ((ceil (4871482000*(n:Int)) 10000000000).toNat:Int)=
      ceil (4871482000*(n:Int)) 10000000000 := Int.toNat_of_nonneg h
  apply Nat.pow_le_pow_right (by decide)
  omega

#print axioms frozenActivationDen_bound
#print axioms frozenSampleCount_bound
#print axioms frozen_geometry
#print axioms frozenBlock_card
#print axioms frozenBlock_bounds
#print axioms frozenJ_bound
#print axioms frozenMenu_order
#print axioms frozenLabelSlots_bound
#print axioms frozenContribution_bound
#print axioms activation_natural
#print axioms actual_normalized_counts

#print axioms actual_high_mean
#print axioms actual_low_mean
#print axioms blockSize_sum
#print axioms block_order
#print axioms totals_order
#print axioms rawActivation_pos
#print axioms rate_budget
#print axioms ceil_real_bounds
#print axioms ceil_power_bounds
#print axioms exactRows_bounds
#print axioms exactRows_product
end
end GateB.Numerics
