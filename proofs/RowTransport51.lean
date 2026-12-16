import BankTransport51
import PhaseValues51

/-! The remaining probability-side projection of the actual row.
The table integrand is supplied by the certified numerical evaluator;
the cost/acceptance callbacks are supplied by the fixed RAM refinement.
No conditioning on a useful bank, separation, or nonoverflow is used
in the marginal estimates. -/
namespace Stage51.Probability.RowTransport
open Stage51.Probability Stage51.Probability.BankTransport
open Stage49.Randomness Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem phase_values_cons {P n : Nat} (a : Fin P) (u : Fin n → Fin P) :
    phaseValues (Fin.cons a u) = a.val::phaseValues u := by
  rw [phaseValues,List.ofFn_succ]
  simp [phaseValues]

/-- The list phase sampled by the physical residue plan is exactly the
finite product mean of indexed residues used by the historical analysis
and Agent2 TableMoments51. It is only ONE base phase. -/
theorem phase_cube {P : Nat} (hp : 0<P) (n : Nat) (f : List Nat → ℝ) :
    phaseMean P n f = (∑ u : Fin n → Fin P, f (phaseValues u))/(P:ℝ)^n := by
  induction n generalizing f with
  | zero => simp [phaseMean,phaseValues]
  | succ n ih =>
    rw [phaseMean,meanRange]
    simp_rw [ih,←sum_div]
    have hr : (∑ i∈range P,∑ u : Fin n → Fin P, f (i::phaseValues u)) =
        ∑ a : Fin P,∑ u : Fin n → Fin P, f (a.val::phaseValues u) := by
      symm
      apply sum_bij (fun i _ => i.val)
      · intro i _; exact mem_range.mpr i.isLt
      · intro i _ j _ h; exact Fin.ext h
      · intro i hi; exact ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
      · intro i _; rfl
    rw [hr,←Fintype.sum_prod_type',div_div, pow_succ]
    congr 1
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin P))
    intro p
    exact congrArg f (phase_values_cons p.1 p.2).symm

/-- Exact probability kernel of one activation/residue coordinate.
Inactive is the sentinel P; the residue draw remains present. -/
def labelMean (P : Nat) (a : Odds) (f : Nat → ℝ) : ℝ :=
  meanRange a.den (fun i => meanRange P (fun y => f (if i<a.num then y else P)))

theorem label_split {P : Nat} (hp : 0<P) (a : Odds) (ha : a.num≤a.den)
    (f : Nat → ℝ) :
    labelMean P a f =
      ((a.num:ℝ)*meanRange P f+(a.den-a.num:Nat)*(f P))/a.den := by
  unfold labelMean
  have he (i : Nat) : (meanRange P (fun y => f (if i<a.num then y else P))) =
      if i<a.num then meanRange P f else f P := by
    by_cases h : i<a.num
    · simp [h]
    · simp only [h,if_false]
      simpa [phaseMean] using phase_const hp 1 (f P)
  simp_rw [he]
  unfold meanRange
  -- Do not evaluate the potentially enormous alphabet: sum the two
  -- exact fibers of the deterministic activation map.
  rw [sum_ite]
  have hA : (range a.den).filter (fun i => i<a.num)=range a.num := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have hB : (range a.den).filter (fun i => ¬i<a.num)=range a.den \ range a.num := by
    ext i; simp
  rw [hA,hB,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range,
    card_sdiff,inter_eq_left.mpr (range_mono ha),card_range,card_range]

def labelListMean (P : Nat) : List Odds → (List Nat → ℝ) → ℝ
  | [],f => f []
  | a::as,f => labelMean P a (fun z => labelListMean P as (fun zs => f (z::zs)))

theorem labels_real (P : Nat) (as : List Odds) (K : List Nat → FinitePlan) :
    (labelsPlan P as K).idealReal=labelListMean P as (fun zs => (K zs).idealReal) := by
  induction as generalizing K with
  | nil => rfl
  | cons a as ih =>
    simp only [labelsPlan,FinitePlan.idealReal,labelListMean,labelMean,meanRange,ih]


/-- The physical sentinel remains inactive; a valid drawn residue is
translated by the actual low-digit offset. This is the finite projection
used in Labels50.token, with no dependence on whether a row passes. -/
def projectLabel {P : Nat} [NeZero P] (z : Fin P) (y : Nat) : Option (Fin P) :=
  if h : y < P then some (z-⟨y,h⟩) else none

theorem range_fin_mean (P : Nat) (f : Nat → ℝ) :
    meanRange P f = (∑ y : Fin P, f y.val)/P := by
  unfold meanRange
  congr 1
  symm
  apply sum_bij (fun i _ => i.val)
  · intro i _; exact mem_range.mpr i.isLt
  · intro i _ j _ h; exact Fin.ext h
  · intro i hi; exact ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
  · intro i _; rfl

/-- Exact law for one physical activation/residue coordinate pushed
through the low-digit projection. Inactive residue draws are counted
with their entire multiplicity. -/
theorem projected_label_mean {P : Nat} [NeZero P] (a : Odds)
    (ha : a.num ≤ a.den) (z : Fin P) (f : Option (Fin P) → ℝ) :
    labelMean P a (fun y => f (projectLabel z y)) =
      ((a.num:ℝ)*((∑ y : Fin P, f (some y))/P) +
        (a.den-a.num:Nat)*f none)/a.den := by
  rw [label_split (NeZero.pos P) a ha,range_fin_mean]
  have e : (∑ y : Fin P, f (projectLabel z y.val)) =
      ∑ y : Fin P, f (some y) := by
    simp only [projectLabel,dif_pos (Fin.isLt _)]
    exact Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun _ => rfl)
  rw [e]
  simp [projectLabel]

/-- The ordered projection of actual labels, with offsets fixed
before the label draws. This is the row order used for each block. -/
def projectLabels {P : Nat} [NeZero P] :
    List (Odds × Fin P) → List Nat → List (Option (Fin P))
  | [],_ => []
  | _,[] => []
  | a::as,y::ys => projectLabel a.2 y :: projectLabels as ys

def projectedListMean {P : Nat} [NeZero P] :
    List (Odds × Fin P) → (List (Option (Fin P)) → ℝ) → ℝ
  | [],f => f []
  | a::as,f =>
      ((a.1.num:ℝ)*((∑ y : Fin P,
        projectedListMean as (fun ys => f (some y::ys)))/P) +
        (a.1.den-a.1.num:Nat)*projectedListMean as (fun ys => f (none::ys)))/a.1.den

/-- Exact full block pushforward. This applies to arbitrary payoffs on
the ordered block, including the joint pass event. It is not a claim
that the numerical score or the physical table realization is proved. -/
theorem projected_labels_mean {P : Nat} [NeZero P] (as : List (Odds × Fin P))
    (ha : ∀ a ∈ as, a.1.num≤a.1.den) (f : List (Option (Fin P)) → ℝ) :
    labelListMean P (as.map Prod.fst) (fun ys => f (projectLabels as ys)) =
      projectedListMean as f := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,labelListMean,projectedListMean,projectLabels]
    have h : ∀ y : Nat,
        labelListMean P (as.map Prod.fst)
          (fun ys => f (projectLabel a.2 y::projectLabels as ys)) =
        projectedListMean as (fun ys => f (projectLabel a.2 y::ys)) :=
      fun y => ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (fun ys => f (projectLabel a.2 y::ys))
    simp_rw [h]
    exact projected_label_mean a.1 (ha a (by simp)) a.2
      (fun z => projectedListMean as (fun ys => f (z::ys)))

/-- Sampled ranks retain invalid positions, even those paid zero by the
numerical payoff. No resampling on a failed rank is represented here. -/
theorem ranks_real (P N : Nat) (direct : Bool) (K : List Nat → FinitePlan) :
    (ranksPlan P N direct K).idealReal =
      if P=0 then (K []).idealReal
      else if direct then (K (List.range P)).idealReal
      else phaseMean P N (fun zs => (K zs).idealReal) := by
  unfold ranksPlan
  split
  · rfl
  · split
    · rfl
    · exact residue_real _ _ _


/-- The historical bank is the full product of the accepted prime
alphabet and the full dyadic shift alphabet. No clipped shift is
removed from this index type. -/
abbrev DrawIndex (L : Nat) := (↑(Stage48.highPrimes (2^L))) × Fin (2*2^L)

def indexedDraw {L : Nat} (a : DrawIndex L) : Draw := (a.1.val,a.2.val)

theorem draw_mean_cube (L : Nat) (f : Draw → ℝ) :
    drawMean L f =
      (∑ a : DrawIndex L, f (indexedDraw a)) /
        ((primeCount L:ℝ)*(2*2^L:Nat)) := by
  unfold drawMean
  congr 1
  rw [Fintype.sum_prod_type (fun a : DrawIndex L => f (indexedDraw a))]
  simp only [indexedDraw]
  symm
  apply sum_bij (fun i _ => i.val)
  · intro i _; exact i.property
  · intro i _ j _ h; exact Subtype.ext h
  · intro i hi; exact ⟨⟨i,hi⟩,mem_univ _,rfl⟩
  · intro i _
    symm
    apply sum_bij (fun j _ => j.val)
    · intro j _; exact mem_range.mpr j.isLt
    · intro j _ k _ h; exact Fin.ext h
    · intro j hj; exact ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩
    · intro j _; rfl

def bankValues {L q : Nat} (v : Fin q → DrawIndex L) : List Draw :=
  List.ofFn (fun i => indexedDraw (v i))

theorem bank_values_cons {L q : Nat} (a : DrawIndex L) (v : Fin q → DrawIndex L) :
    bankValues (Fin.cons a v) = indexedDraw a :: bankValues v := by
  rw [bankValues,List.ofFn_succ]
  simp [bankValues]

/-- Exact uniform bank product, not just the individual marginal
used in the workload bound. Applies to the entire lost-alias event. -/
theorem bank_cube (L q : Nat) (f : List Draw → ℝ) :
    bankMean L q f =
      (∑ a : Fin q → DrawIndex L, f (bankValues a)) /
        (((primeCount L:ℝ)*(2*2^L:Nat))^q) := by
  induction q generalizing f with
  | zero => simp [bankMean,bankValues]
  | succ q ih =>
    rw [bankMean,draw_mean_cube]
    simp_rw [ih,←sum_div]
    rw [←Fintype.sum_prod_type',div_div,pow_succ]
    congr 1
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (q+1) => DrawIndex L))
    intro p
    exact congrArg f (bank_values_cons p.1 p.2).symm

theorem bank_values_get {L q : Nat} (v : Fin q → DrawIndex L) (i : Fin q) :
    (bankValues v).getD i.val (0,0)=indexedDraw (v i) := by
  rw [bankValues,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]

/-- The exact target/carry/trial projection of the physical list.
Unlike a distributional marginal this is pointwise on every bank. -/
theorem bank_slot {L T C Q : Nat} (v : Fin (T*C*Q) → DrawIndex L)
    (t : Fin T) (c : Fin C) (j : Fin Q) :
    (bankValues v).getD ((t.val*C+c.val)*Q+j.val) (0,0) =
      indexedDraw (v (flatIndex T C Q ((t,c),j))) := by
  rw [←flat_index_val t c j]
  exact bank_values_get v _

def rowTail (P : Nat) (spec : List Draw → Option (List PatternSpec))
    (safe : RowHistory → Bool) (b : List Draw) : FinitePlan :=
  match spec b with
  | none => .leaf false
  | some ss => patternSequence P ss (fun hs => .leaf (safe (b,hs)))

theorem row_real (n L q P : Nat) (spec : List Draw → Option (List PatternSpec))
    (safe : RowHistory → Bool) :
    (rowPlan n L q P spec (fun b hs => .leaf (safe (b,hs)))).idealReal =
      bankMean L q (fun b => (rowTail P spec safe b).idealReal) := by
  unfold rowPlan
  exact bank_real _ _ _ _

theorem bank_sub (L q : Nat) (f g : List Draw → ℝ) :
    bankMean L q (fun b => f b-g b)=bankMean L q f-bankMean L q g := by
  have he : (fun b => f b-g b) = fun b => f b+(-1:ℝ)*g b := by funext b; ring
  rw [he,bank_add,bank_scale]
  ring

def indicator (b : Bool) : ℝ := if b then 1 else 0

/-- Pointwise abort domination followed by an UNCONDITIONAL bank mean.
The table bound must be for the entire continuation, including empty
menus, bad counts, rank/payoff errors and every early rejection. -/
theorem row_risk_bank {n L q P : Nat} (hL : 20≤L)
    (spec : List Draw → Option (List PatternSpec)) (safe : RowHistory → Bool)
    (timeout aliasBad : List Draw → Bool) (tableLoss : ℝ) (ht : 0≤tableLoss)
    (h : ∀ b, timeout b=false → aliasBad b=false →
        1-(rowTail P spec safe b).idealReal≤tableLoss) :
    1-(rowPlan n L q P spec (fun b hs => .leaf (safe (b,hs)))).idealReal≤
      bankMean L q (fun b => indicator (timeout b))+
      bankMean L q (fun b => indicator (aliasBad b))+tableLoss := by
  rw [row_real]
  have hp : ∀ b, 1-(rowTail P spec safe b).idealReal≤
      indicator (timeout b)+indicator (aliasBad b)+tableLoss := by
    intro b
    cases ht' : timeout b <;> cases ha : aliasBad b
    · simpa [indicator,ht',ha] using h b ht' ha
    all_goals
      simp [indicator,ht',ha]
      have h0 := (ideal_unit (rowTail P spec safe b)).1
      linarith
  have hh := bank_mono L q _ _ hp
  rw [bank_sub,bank_const hL q 1,bank_add,bank_add,bank_const hL q tableLoss] at hh
  exact hh

/-- Integrate each row's alias and table risks against the SAME uniform
base phase, before taking the shared-probe union. The fixed timeout
event is independent of the phase only because the charged cost is the
unconditional bank cost, not a score-dependent work estimate. -/
theorem row_risk_phase {n L q P cut : Nat} (hL : 20≤L) (hp : 0<P)
    (cost : Nat → Fin q → Draw → Nat)
    (spec : List Nat → List Draw → Option (List PatternSpec))
    (safe : List Nat → RowHistory → Bool)
    (aliasBad : List Nat → List Draw → Bool) (tableLoss : List Nat → ℝ)
    (ht : ∀ x, 0≤tableLoss x)
    (h : ∀ x b, overflow cost cut P b=false → aliasBad x b=false →
      1-(rowTail P (spec x) (safe x) b).idealReal≤tableLoss x) :
    phaseMean P n (rowRisk (fun x K => rowPlan n L q P (spec x) (fun b hs => K (b,hs))) safe)≤
      workAt n L cut cost P/((n:ℝ)+1)+
      phaseMean P n (fun x => bankMean L q (fun b => indicator (aliasBad x b)))+
      phaseMean P n tableLoss := by
  have hh := phase_mono P n
    (rowRisk (fun x K => rowPlan n L q P (spec x) (fun b hs => K (b,hs))) safe)
    (fun x => bankMean L q (fun b => indicator (overflow cost cut P b)) +
      bankMean L q (fun b => indicator (aliasBad x b)) + tableLoss x)
    (fun x => row_risk_bank (n:=n) (q:=q) hL (spec x) (safe x)
      (overflow cost cut P) (aliasBad x) (tableLoss x) (ht x) (h x))
  rw [phase_add,phase_add,phase_const hp] at hh
  unfold workAt
  have e : ((n:ℝ)+1)*bankMean L q (fun ds => if overflow cost cut P ds then 1 else 0)/
      ((n:ℝ)+1) = bankMean L q (fun ds => if overflow cost cut P ds then 1 else 0) := by
    field_simp
  rw [e]
  exact hh

#print axioms phase_cube
#print axioms label_split
#print axioms labels_real
#print axioms projected_label_mean
#print axioms projected_labels_mean
#print axioms ranks_real
#print axioms draw_mean_cube
#print axioms bank_cube
#print axioms bank_slot
#print axioms row_real
#print axioms row_risk_bank
#print axioms row_risk_phase
end
end Stage51.Probability.RowTransport
