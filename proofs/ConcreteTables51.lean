import ScoreClosure51
import TableMoments51
import PatternSize51
import Mathlib.Logic.Equiv.Prod

/-! Concrete uncapped fixed-pattern table menu. Every high/low digit
and every common row tuple is represented once, even when hB+l>=P.
Actual tape refinement and historical Setup/Realizes are distinct
obligations; this file contains no asserted realization premise. -/
namespace GateB.Numerics
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open Stage46 Stage47 Stage48.Eval

private theorem mean_instance {G : Type*} (f : G→ℝ) (a b : Fintype G) :
    @finiteMean G a f = @finiteMean G b f := by
  rw [Subsingleton.elim a b]

theorem finiteMean_pair {G H : Type*} [Fintype G] [Fintype H] (f : G×H→ℝ) :
    finiteMean f=finiteMean (fun x=>finiteMean (fun y=>f (x,y))) := by
  unfold finiteMean
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,←sum_div,div_div]
  rw [mul_comm (Fintype.card H:ℝ)]

theorem finiteMean_swap {G H : Type*} [Fintype G] [Fintype H] (f : G→H→ℝ) :
    finiteMean (fun x=>finiteMean (f x))=finiteMean (fun y=>finiteMean (fun x=>f x y)) := by
  unfold finiteMean
  rw [←sum_div,←sum_div,div_div,div_div,sum_comm,mul_comm (Fintype.card H:ℝ)]

theorem finiteMean_equiv {G H : Type*} [Fintype G] [Fintype H] (e : G≃H) (f : H→ℝ) :
    finiteMean (fun x=>f (e x))=finiteMean f := by
  unfold finiteMean
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _=>rfl)

/-- Reading one row from a full bank leaves its unconditional uniform
law. Other rows are not dropped from the seed type. -/
theorem finiteMean_read {I V : Type*} [Fintype I] [Fintype V] [Nonempty V]
    (i : I) (f : V→ℝ) : finiteMean (fun z : I→V=>f (z i))=finiteMean f := by
  classical
  let e := Equiv.piSplitAt i (fun _ : I=>V)
  have h := finiteMean_equiv e (fun z : V×({j : I // j≠i}→V)=>f z.1)
  change finiteMean (fun z : I→V=>f (z i))=
    finiteMean (fun z : V×({j : I // j≠i}→V)=>f z.1) at h
  rw [h,finiteMean_pair]
  simp only [finiteMean_const]

def testActual (P : ℕ) (lo : Bool) (z : Fin P) : Int :=
  circleTestScores P 0 z.val (if lo then 4 else 3)
def testIdeal (P : ℕ) (lo : Bool) (z : Fin P) : ℝ :=
  lg (marginal P (if lo then sCoeffs else rCoeffs) (realAngle z.val P))

theorem testActual_accuracy (P : ℕ) (hp : 0<P) (lo : Bool) (z : Fin P) :
    |(testActual P lo z:ℝ)/2^40-testIdeal P lo z|≤1/2^40 := by
  cases lo
  · simpa [testActual,testIdeal,fullScores,realScoresAt] using
      (five_actual_scores P hp 0 z.val 3).le
  · simpa [testActual,testIdeal,fullScores,realScoresAt] using
      (five_actual_scores P hp 0 z.val 4).le

theorem residue_angle (P : ℕ) (z : Fin P) :
    realAngle z.val P=T*(z.val:ℝ)/P := by
  unfold realAngle
  have h : (z.val:Int)<(P:Int) := by exact_mod_cast z.isLt
  rw [Int.emod_eq_of_lt (by positivity) h]
  push_cast
  rfl

theorem marginal_fin_mean (P : ℕ) [NeZero P] (a : List Int) :
    finiteMean (fun z : Fin P=>marginal P a (realAngle z.val P))=1 := by
  simp_rw [residue_angle]
  unfold finiteMean
  simp only [Fintype.card_fin]
  change (∑ z : Fin P, (fun j : ℕ => marginal P a (T*(j:ℝ)/P)) z.val) / (P:ℝ) = 1
  have e := Fin.sum_univ_eq_sum_range (n:=P) (fun j : ℕ => marginal P a (T*(j:ℝ)/P))
  rw [e]
  simpa [expectation,NeZero.ne P] using mean_marginal P a

theorem testIdeal_factor (P : ℕ) (lo : Bool) (z : Fin P) :
    bitsWeight (testIdeal P lo z)=marginal P (if lo then sCoeffs else rCoeffs) (realAngle z.val P) := by
  unfold testIdeal bitsWeight lg
  have h : 0<marginal P (if lo then sCoeffs else rCoeffs) (realAngle z.val P) :=
    div_pos (Real.exp_pos _) (normOne_pos _ _)
  rw [show Real.log 2*(Real.log (marginal P (if lo then sCoeffs else rCoeffs) (realAngle z.val P))/lambda₂)=
    Real.log (marginal P (if lo then sCoeffs else rCoeffs) (realAngle z.val P)) by
      unfold lambda₂; field_simp [lambda_pos.ne']]
  exact Real.exp_log h

theorem testIdeal_mean (P : ℕ) [NeZero P] (lo : Bool) :
    finiteMean (fun z : Fin P=>bitsWeight (testIdeal P lo z))=1 := by
  simp_rw [testIdeal_factor]
  exact marginal_fin_mean _ _

/-- Exact frozen signed integer threshold converted to bits. -/
theorem pass_integer_iff (z b : Int) (m a D : ℕ) (hD : 0<D) :
    z*10000000000*D*2^28≥(2^40:Int)*m*(10000000000*a*b-300*D*2^28) ↔
    (z:ℝ)/2^40≥(m:ℝ)*(((a:ℝ)/D)*((b:ℝ)/2^28)-3/100000000) := by
  have dp : (0:ℝ)<D := by exact_mod_cast hD
  have e : (z:ℝ)*10000000000*(D:ℝ)*2^28-
    (2^40:ℝ)*(m:ℝ)*(10000000000*(a:ℝ)*(b:ℝ)-300*(D:ℝ)*2^28)=
    (10000000000*(D:ℝ)*2^28*2^40)*
      ((z:ℝ)/2^40-(m:ℝ)*(((a:ℝ)/D)*((b:ℝ)/2^28)-3/100000000)) := by
    field_simp [dp.ne']
    ring
  have pos : (0:ℝ)<10000000000*(D:ℝ)*2^28*2^40 := by positivity
  constructor
  · intro h
    have h' : (2^40:ℝ)*(m:ℝ)*(10000000000*(a:ℝ)*(b:ℝ)-300*(D:ℝ)*2^28)≤
      (z:ℝ)*10000000000*(D:ℝ)*2^28 := by exact_mod_cast h
    have h'' := sub_nonneg.mpr h'
    rw [e] at h''
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h'' pos)
  · intro h
    have h' := mul_nonneg pos.le (sub_nonneg.mpr h)
    rw [←e] at h'
    exact_mod_cast sub_nonneg.mp h'

abbrev TableToken (D P : ℕ) := Fin D×Fin P
abbrev CoordSeed (P D R : ℕ) := Fin P×(Fin R→TableToken D P)
abbrev RowTuple {g : ℕ} (R : Fin g→ℕ) := ∀ b, Fin (R b)
abbrev WholeSeed (P D : ℕ) {n g : ℕ} (R : Fin g→ℕ) (block : Fin n→Fin g) :=
  ∀ i : Fin n, CoordSeed P D (R (block i))

def blockScore {g : ℕ} (pat : PatternMenu g) (lo : Bool) (b : Fin g) : Int :=
  (if lo then (pat b).val.2.2.val else (pat b).val.2.1.val) - (extent:Int)

def blockD {g : ℕ} (pat : PatternMenu g) (b : Fin g) : Int := (pat b).val.1.val

def blockSize {n g : ℕ} (block : Fin n→Fin g) (b : Fin g) :=
  (univ.filter (fun i=>block i=b)).card

def digitWidth {n g : ℕ} (block : Fin n→Fin g) (pat : PatternMenu g) : ℕ :=
  let d := ∑ b, (blockSize block b:Int)*blockD pat b
  let a := ∑ b, (blockSize block b:Int)*blockScore pat false b
  let e := ∑ b, (blockSize block b:Int)*blockScore pat true b
  let num : Int := 4585300000*2^28*n
  let den := 10000000000*(2*d-a-e)
  let nd := if den≤num then (1,1) else (num,den)
  2^(ceil (286180000*n*nd.2*2^28+10000000000*nd.1*(d-a)) (10000000000*nd.2*2^28)).toNat

def tokenAt {P D n g : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (seed : WholeSeed P D R block) (row : RowTuple R) (i : Fin n) := (seed i).2 (row (block i))
def phaseAt {P D n g : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (seed : WholeSeed P D R block) (i : Fin n) := (seed i).1

def residueNat (P d : ℕ) [NeZero P] : Fin P := ⟨d%P,Nat.mod_lt _ (NeZero.pos P)⟩

def residueAt {P : ℕ} [NeZero P] (lo : Bool) (B digit : ℕ) (c x theta : Fin P) : Fin P :=
  if lo then -(residueNat P digit)*c-theta else x+(residueNat P (digit*B))*c-theta

def slotActual {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B digit : ℕ) (c : Fin n→Fin P) (lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R) (i : Fin n) : Int :=
  let t := tokenAt seed row i
  if t.1.val<a then testActual P lo (residueAt lo B digit (c i) (phaseAt seed i) t.2) else 0

def slotIdeal {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B digit : ℕ) (c : Fin n→Fin P) (lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R) (i : Fin n) : ℝ :=
  let t := tokenAt seed row i
  if t.1.val<a then testIdeal P lo (residueAt lo B digit (c i) (phaseAt seed i) t.2) else 0

def passing {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B digit : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) (lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R) : Prop :=
  ∀ b, let z := ∑ i∈univ.filter (fun i=>block i=b), slotActual a B digit c lo seed row i
       z*10000000000*D*2^28≥(2^40:Int)*blockSize block b*
        (10000000000*a*blockScore pat lo b-300*D*2^28)

def passThreshold {n g : ℕ} (D a : ℕ) (block : Fin n→Fin g) (pat : PatternMenu g) (lo : Bool) : ℝ :=
  ∑ b, (blockSize block b:ℝ)*(((a:ℝ)/D)*((blockScore pat lo b:ℝ)/2^28)-4/100000000)

theorem slot_accuracy {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B digit : ℕ) (c : Fin n→Fin P) (lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R) (i : Fin n) :
    |(slotActual a B digit c lo seed row i:ℝ)/2^40-slotIdeal a B digit c lo seed row i|≤1/2^40 := by
  by_cases h : (tokenAt seed row i).1.val<a
  · simpa only [slotActual,slotIdeal,h,if_true] using
      testActual_accuracy P (NeZero.pos P) lo (residueAt lo B digit (c i) (phaseAt seed i) (tokenAt seed row i).2)
  · simp [slotActual,slotIdeal,h]

/-- The actual full block sums, not block averages conditioned on
passing, imply a global true-score lower bound. -/
theorem passing_lower {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hD : 0<D) (a B digit : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) (lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R)
    (h : passing a B digit c pat lo seed row) :
    passThreshold D a block pat lo≤∑ i,slotIdeal a B digit c lo seed row i := by
  unfold passThreshold
  rw [←sum_fiberwise univ block (fun i=>slotIdeal a B digit c lo seed row i)]
  apply sum_le_sum
  intro b _
  let I := univ.filter (fun i=>block i=b)
  have e := (pass_integer_iff _ _ (blockSize block b) a D hD).mp (h b)
  push_cast at e
  rw [sum_div] at e
  have acc : ∑ i∈I, (slotActual a B digit c lo seed row i:ℝ)/2^40 ≤
    ∑ i∈I, (slotIdeal a B digit c lo seed row i+1/2^40) := by
    apply sum_le_sum
    intro i _
    have h := (abs_le.mp (slot_accuracy a B digit c lo seed row i)).2
    linarith
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at acc
  have nn : 0≤(I.card:ℝ) := by positivity
  change (blockSize block b:ℝ)*(((a:ℝ)/D)*((blockScore pat lo b:ℝ)/2^28)-4/100000000)≤_
  change (I.card:ℝ)*(((a:ℝ)/D)*((blockScore pat lo b:ℝ)/2^28)-3/100000000)≤
    ∑ i∈I, (slotActual a B digit c lo seed row i:ℝ)/2^40 at e
  change (I.card:ℝ)*(((a:ℝ)/D)*((blockScore pat lo b:ℝ)/2^28)-4/100000000)≤
    ∑ i∈I,slotIdeal a B digit c lo seed row i
  norm_num at acc
  linarith

/-- Direct finite representation of all uncapped entry and joined-rank
counts. The common row tuple is retained as a multiplicity key. -/
def highCount {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) (seed : WholeSeed P D R block) : ℕ :=
  ∑ v : Fin H×RowTuple R, if passing a B v.1.val c pat false seed v.2 then 1 else 0
def lowCount {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) (seed : WholeSeed P D R block) : ℕ :=
  ∑ v : Fin B×RowTuple R, if passing a B v.1.val c pat true seed v.2 then 1 else 0
def matchCount {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) (seed : WholeSeed P D R block) : ℕ :=
  ∑ v : Fin H×Fin B×RowTuple R,
    if passing a B v.1.val c pat false seed v.2.2 ∧
      passing a B v.2.1.val c pat true seed v.2.2 then 1 else 0

/-- Exact cardinalities of the index menus, including invalid hB+l.
There is no collapse by frequency or deletion of zero payments. -/
theorem match_menu_card {g : ℕ} (R : Fin g→ℕ) (H B : ℕ) :
    Fintype.card (Fin H×Fin B×RowTuple R)=H*B*(∏ b,R b) := by
  simp [RowTuple,Fintype.card_pi,mul_assoc]

/-- The chosen row is read from the complete, unconditional bank. -/
theorem coord_read {P D R : ℕ} [NeZero P] [NeZero D]
    (r : Fin R) (f : Fin P → TableToken D P → ℝ) :
    finiteMean (fun z : CoordSeed P D R => f z.1 (z.2 r)) =
      finiteMean (fun x : Fin P => finiteMean (f x)) := by
  letI : Nonempty (Fin D) := ⟨⟨0,NeZero.pos D⟩⟩
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  rw [finiteMean_pair]
  congr 1
  funext x
  exact (mean_instance (fun z : Fin R→TableToken D P=>f x (z r)) _ _).trans (finiteMean_read r (f x))

def enabledFactor (P : ℕ) (lo enabled : Bool) (z : Fin P) : ℝ :=
  if enabled then bitsWeight (testIdeal P lo z) else 1

theorem enabled_mean (P : ℕ) [NeZero P] (lo enabled : Bool) :
    finiteMean (enabledFactor P lo enabled)=1 := by
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  cases enabled
  · change finiteMean (fun _ : Fin P=> (1:ℝ))=1
    exact finiteMean_const 1
  · change finiteMean (fun z : Fin P=>bitsWeight (testIdeal P lo z))=1
    exact testIdeal_mean P lo

theorem coord_joint_mean {P D R : ℕ} [NeZero P] [NeZero D]
    (a : ℕ) (u v : Fin P) (r : Fin R) (hi lo : Bool) :
    finiteMean (fun z : CoordSeed P D R =>
      let t := z.2 r
      if t.1.val<a then enabledFactor P false hi (z.1+u-t.2) *
        enabledFactor P true lo (v-t.2) else 1)=1 := by
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  let F := enabledFactor P false hi
  let L := enabledFactor P true lo
  let f := fun (x : Fin P) (t : TableToken D P) =>
    if t.1.val<a then F (x+u-t.2)*L (v-t.2) else 1
  change finiteMean (fun z : CoordSeed P D R => f z.1 (z.2 r))=1
  rw [coord_read,finiteMean_swap,finiteMean_pair]
  change finiteMean (fun j : Fin D=>finiteMean (fun theta : Fin P=>finiteMean (fun x : Fin P=>f x (j,theta))))=1
  exact activation_joint_mean D a (NeZero.pos D) F L u v
    (enabled_mean P false hi) (enabled_mean P true lo)

def totalScore {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B h l : ℕ) (c : Fin n→Fin P) (hi lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R) : ℝ :=
  ∑ i : Fin n, ((if hi then slotIdeal a B h c false seed row i else 0) +
       (if lo then slotIdeal a B l c true seed row i else 0))

/-- The first moment is one without conditioning on passing, prime
acceptance, coverage or a valid frequency. -/
theorem totalScore_mean {P D n g : ℕ} [NeZero P] [NeZero D]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B h l : ℕ) (c : Fin n→Fin P) (hi lo : Bool) (row : RowTuple R) :
    finiteMean (fun seed : WholeSeed P D R block =>
      bitsWeight (totalScore a B h l c hi lo seed row))=1 := by
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  letI : Nonempty (Fin D) := ⟨⟨0,NeZero.pos D⟩⟩
  let w := fun (i : Fin n) (z : CoordSeed P D (R (block i))) =>
    let t := z.2 (row (block i))
    if t.1.val<a then enabledFactor P false hi (z.1+(residueNat P (h*B))*c i-t.2) *
      enabledFactor P true lo (-(residueNat P l)*c i-t.2) else 1
  have hm : ∀ i, finiteMean (w i)=1 := fun i =>
    coord_joint_mean a _ _ (row (block i)) hi lo
  have he : ∀ seed : WholeSeed P D R block,
      bitsWeight (totalScore a B h l c hi lo seed row)=∏ i,w i (seed i) := by
    intro seed
    unfold totalScore bitsWeight
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    unfold w slotIdeal tokenAt phaseAt residueAt enabledFactor bitsWeight
    by_cases ht : ((seed i).2 (row (block i))).1.val<a <;>
      cases hi <;> cases lo <;> simp [ht,mul_add,Real.exp_add]
  simp_rw [he]
  exact (mean_instance (fun seed : WholeSeed P D R block=>∏ i,w i (seed i)) _ _).trans (product_seed_mean w hm)

def passBoth {P D n g : ℕ} [NeZero P] {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B h l : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) (hi lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R) : Prop :=
  (hi=true → passing a B h c pat false seed row) ∧
  (lo=true → passing a B l c pat true seed row)

def thresholdBoth {n g : ℕ} (D a : ℕ) (block : Fin n→Fin g)
    (pat : PatternMenu g) (hi lo : Bool) :=
  (if hi then passThreshold D a block pat false else 0) +
  (if lo then passThreshold D a block pat true else 0)

theorem actual_row_bound {P D n g : ℕ} [NeZero P] [NeZero D]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B h l : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (hi lo : Bool) (row : RowTuple R) :
    finiteMean (fun seed : WholeSeed P D R block =>
      if passBoth a B h l c pat hi lo seed row then (1:ℝ) else 0) ≤
      1/bitsWeight (thresholdBoth D a block pat hi lo) := by
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  letI : Nonempty (Fin D) := ⟨⟨0,NeZero.pos D⟩⟩
  apply finite_pass_bound (fun seed => bitsWeight (totalScore a B h l c hi lo seed row))
  · unfold bitsWeight; positivity
  · intro seed; unfold bitsWeight; positivity
  · exact totalScore_mean a B h l c hi lo row
  · intro seed hp
    have hh : (if hi then passThreshold D a block pat false else 0) ≤
        ∑ i, if hi then slotIdeal a B h c false seed row i else 0 := by
      cases hi
      · simp
      · simpa using passing_lower (NeZero.pos D) a B h c pat false seed row (hp.1 rfl)
    have hl : (if lo then passThreshold D a block pat true else 0) ≤
        ∑ i, if lo then slotIdeal a B l c true seed row i else 0 := by
      cases lo
      · simp
      · simpa using passing_lower (NeZero.pos D) a B l c pat true seed row (hp.2 rfl)
    unfold bitsWeight thresholdBoth totalScore
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add hh hl) (Real.log_nonneg (by norm_num))

/-- Multiplicity-bearing joined counts over the complete seed space,
with the same row tuple used on both sides. -/
theorem actual_match_mean {P D n g : ℕ} [NeZero P] [NeZero D]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) :
    finiteMean (fun seed : WholeSeed P D R block => (matchCount a H B c pat seed:ℝ)) ≤
      (H*B*(∏ b,R b):ℕ)/(bitsWeight (thresholdBoth D a block pat true true)) := by
  letI : Nonempty (Fin P) := ⟨⟨0,NeZero.pos P⟩⟩
  letI : Nonempty (Fin D) := ⟨⟨0,NeZero.pos D⟩⟩
  have he := finite_count_bound (G:=WholeSeed P D R block)
    (I:=Fin H × Fin B × RowTuple R)
    (fun v seed => passBoth a B v.1.val v.2.1.val c pat true true seed v.2.2)
    (1/bitsWeight (thresholdBoth D a block pat true true))
    (fun v => actual_row_bound a B v.1.val v.2.1.val c pat true true v.2.2)
  rw [match_menu_card] at he
  unfold matchCount
  push_cast
  simpa [passBoth,div_eq_mul_inv] using he

#print axioms coord_read
#print axioms enabled_mean
#print axioms coord_joint_mean
#print axioms totalScore_mean
#print axioms actual_row_bound
#print axioms actual_match_mean

#print axioms finiteMean_pair
#print axioms finiteMean_swap
#print axioms finiteMean_equiv
#print axioms finiteMean_read
#print axioms testActual_accuracy
#print axioms residue_angle
#print axioms marginal_fin_mean
#print axioms testIdeal_factor
#print axioms testIdeal_mean
#print axioms pass_integer_iff
#print axioms slot_accuracy
#print axioms passing_lower
#print axioms match_menu_card
end
end GateB.Numerics
