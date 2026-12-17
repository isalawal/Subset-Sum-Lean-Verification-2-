import FinalConcrete51
import Stage49.reduction.Frozen

/-! The exact four-map dictionary event on the actual flat alias bank.
The missed-name predicate is a proof-side restriction of the successful
histories, not a proposed RAM test for completeness. Its probability
is taken before any conditioning on overflow or successful shifts.
The same dictionary supplies the numerical packet's selected names. -/
namespace Stage51.Probability.FinalAlias
open BigOSpeedrun.SubsetSum Stage49.Randomness
open Stage51.Probability.BankTransport Stage51.Probability.RowTransport
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- The physical list really has target-major, carry-major, trial-major
order; no fresh randomness is introduced by this projection. -/
def bankFromList (T C Q : Nat) (b : List Draw) : Stage49.Physical.Bank T C Q :=
  fun ij j => b.getD (flatIndex T C Q (ij,j)).val (0,0)

def indexedBank {L T C Q : Nat} (v : Fin (T*C*Q) → DrawIndex L) :
    Stage49.Physical.Bank T C Q :=
  fun ij j => indexedDraw (v (flatIndex T C Q (ij,j)))

theorem bankFromList_indexed {L T C Q : Nat} (v : Fin (T*C*Q) → DrawIndex L) :
    bankFromList T C Q (bankValues v) = indexedBank v := by
  funext ij j
  exact bank_values_get v (flatIndex T C Q (ij,j))

theorem indexedBank_mem {L T C Q : Nat} (v : Fin (T*C*Q) → DrawIndex L) :
    indexedBank v ∈ Stage49.Physical.banks T C L Q := by
  unfold Stage49.Physical.banks
  apply Fintype.mem_piFinset.mpr
  intro ij
  unfold Stage49.Physical.tapes
  apply Fintype.mem_piFinset.mpr
  intro j
  let d := v (flatIndex T C Q (ij,j))
  exact mem_product.mpr ⟨d.1.property,mem_range.mpr d.2.isLt⟩

private theorem indexedDraw_inj {L : Nat} : Function.Injective (@indexedDraw L) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem indexedBank_inj {L T C Q : Nat} :
    Function.Injective (@indexedBank L T C Q) := by
  intro v w he
  funext i
  let s := (flatIndex T C Q).symm i
  have e := congrFun (congrFun he s.1) s.2
  change indexedDraw (v (flatIndex T C Q s)) =
    indexedDraw (w (flatIndex T C Q s)) at e
  have hs : flatIndex T C Q s=i := (flatIndex T C Q).apply_symm_apply i
  rw [hs] at e
  exact indexedDraw_inj e

theorem indexedBank_surj {L T C Q : Nat} (b : Stage49.Physical.Bank T C Q)
    (hb : b ∈ Stage49.Physical.banks T C L Q) :
    ∃ v : Fin (T*C*Q) → DrawIndex L, indexedBank v=b := by
  let e := flatIndex T C Q
  let d (i : Fin (T*C*Q)) := b (e.symm i).1 (e.symm i).2
  have hd (i : Fin (T*C*Q)) : d i ∈ Stage49.Physical.menu L := by
    have h1 := Fintype.mem_piFinset.mp hb (e.symm i).1
    exact Fintype.mem_piFinset.mp h1 (e.symm i).2
  let v : Fin (T*C*Q) → DrawIndex L := fun i =>
    (⟨(d i).1,(mem_product.mp (hd i)).1⟩,
      ⟨(d i).2,mem_range.mp (mem_product.mp (hd i)).2⟩)
  refine ⟨v,?_⟩
  funext ij j
  change d (e (ij,j))=b ij j
  simp only [d,Equiv.symm_apply_apply]

theorem bank_sum_reindex (L T C Q : Nat) (f : Stage49.Physical.Bank T C Q → ℝ) :
    (∑ v : Fin (T*C*Q) → DrawIndex L, f (indexedBank v)) =
      ∑ b ∈ Stage49.Physical.banks T C L Q, f b := by
  apply sum_bij (fun v _ => indexedBank v)
  · intro v _
    exact indexedBank_mem v
  · intro v _ w _ h
    exact indexedBank_inj h
  · intro b hb
    obtain ⟨v,hv⟩ := indexedBank_surj b hb
    exact ⟨v,mem_univ _,hv⟩
  · intro v _
    rfl

/-- The two finite laws agree on *every* function of the entire bank,
including joint miss events. In particular this is more than a marginal
law for an individual slot. -/
theorem bank_mean_reindex (L T C Q : Nat) (f : Stage49.Physical.Bank T C Q → ℝ) :
    bankMean L (T*C*Q) (fun b => f (bankFromList T C Q b)) =
      (∑ b ∈ Stage49.Physical.banks T C L Q, f b) /
        (Stage49.Physical.banks T C L Q).card := by
  rw [bank_cube]
  simp only [bankFromList_indexed]
  rw [bank_sum_reindex L T C Q f]
  have hc := bank_sum_reindex L T C Q (fun _ => (1:ℝ))
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  have he : (((primeCount L:ℝ)*(2*2^L:Nat))^(T*C*Q)) =
      ((Stage49.Physical.banks T C L Q).card:ℝ) := by
    rw [←hc]
    simp [DrawIndex,Fintype.card_fun,Fintype.card_prod,exact_prime_count]
  rw [he]

/-- For arbitrary lists, reject invalid banks as well as incomplete
dictionaries. On the supported random alphabet this is exactly lost. -/
def badBank {T C Q : Nat} (z : Stage49.Physical.Problem) (t : Fin T → Int)
    (L : Nat) (b : Stage49.Physical.Bank T C Q) : Bool :=
  decide (b ∉ Stage49.Physical.banks T C L Q ∨
    b ∈ Stage49.Physical.lost z t C L Q)

theorem badBank_false {T C Q L : Nat} (z : Stage49.Physical.Problem)
    (t : Fin T → Int) (b : Stage49.Physical.Bank T C Q)
    (h : badBank z t L b=false) :
    b ∈ Stage49.Physical.banks T C L Q ∧
      b ∉ Stage49.Physical.lost z t C L Q := by
  constructor
  · by_contra hb
    have ht : badBank z t L b=true := decide_eq_true (Or.inl hb)
    simp [ht] at h
  · intro hb
    have ht : badBank z t L b=true := decide_eq_true (Or.inr hb)
    simp [ht] at h

theorem badBank_mean {n T C L r : Nat}
    (z : Stage49.Physical.Problem)
    (e : Stage49.Physical.Prepared z n L r) (hw : Stage49.Physical.Width z n)
    (hc : n≤C) (t : Fin T → Nat) :
    bankMean L (T*C*(n^12*r)) (fun b =>
      indicator (badBank z (fun i => (t i:Int)) L (bankFromList T C (n^12*r) b))) ≤
        (T:ℝ)*2^n/2^(n^6) := by
  rw [bank_mean_reindex L T C (n^12*r)
    (fun b => indicator (badBank z (fun i => (t i:Int)) L b))]
  have h := Stage49.Sampling.bank_loss e hw hc t
  change (∑ b ∈ Stage49.Physical.banks T C L (n^12*r),
      Stage49.Sampling.Law.indicator
        (b ∈ Stage49.Physical.lost z (fun i => (t i:Int)) C L (n^12*r))) /
      (Stage49.Physical.banks T C L (n^12*r)).card ≤ _ at h
  apply le_trans (le_of_eq ?_) h
  congr 1
  apply sum_congr rfl
  intro b hb
  by_cases he : b ∈ Stage49.Physical.lost z (fun i => (t i:Int)) C L (n^12*r) <;>
    simp [badBank,indicator,Stage49.Sampling.Law.indicator,hb,he]

def problem {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) (P : Nat) :
    Stage49.Physical.Problem :=
  Stage49.Physical.instanceOf (ConcretePrefix.tied x u) P (Stage49.RAM.middle n)
    (5981*Stage49.RAM.middle n/2000000) (MaskTransport.maskOf a)

def target {n : Nat} (x : Instance n) (i : Fin (targets n)) : Nat :=
  targets n*x.t+i.val

def repetitions {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) :=
  n^12*ConcretePrefix.reps x u a

def physicalBank {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (b : List Draw) : Stage49.Physical.Bank (targets n) (n+1) (repetitions x u a) :=
  bankFromList (targets n) (n+1) (repetitions x u a) b

theorem cut_layer {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (ha : ConcretePrefix.cutGood x u a=true) :
    MaskTransport.maskOf a ∈ SmallLayer.Cube.exactLayer (2*Stage49.RAM.middle n)
      (Stage49.RAM.middle n) := by
  obtain ⟨hl,hc,_⟩ := of_decide_eq_true ha
  exact mem_powersetCard.mpr ⟨by simpa only [hl] using MaskTransport.mask_range a,
    (MaskTransport.mask_card a).trans hc⟩

theorem canonical_prepared {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (a : List Bool) (ha : ConcretePrefix.cutGood x u a=true)
    (P : Nat) (hp : P∈Stage48.highPrimes (2^primary n))
    (hsep : ¬ConcretePrefix.primeBad x u a P) :
    Stage49.Physical.Prepared (problem x u a P) n (secondary n)
      (ConcretePrefix.reps x u a) := by
  have hs : MaskTransport.maskOf a ∉ MaskTransport.badCut n
      (Stage49.RAM.middle n) (ConcretePrefix.weights x u) := (of_decide_eq_true ha).2.2
  have hd : SeparationTransport.separate (Stage49.RAM.middle n)
      (5981*Stage49.RAM.middle n/2000000) (ConcretePrefix.weights x u) P := by
    by_contra h
    exact hsep h
  exact Stage49.Frozen.ready (z:=problem x u a P) hn rfl rfl
    (cut_layer x u a ha) hp hs hd

theorem canonical_width {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (ha : ConcretePrefix.cutGood x u a=true) (P : Nat) :
    Stage49.Physical.Width (problem x u a P) n := by
  exact Stage49.Physical.sizes (ConcretePrefix.tied x u) P _
    (by unfold Stage49.RAM.middle; omega) (cut_layer x u a ha)

def aliasBad {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) (P : Nat)
    (_phase : List Nat) (b : List Draw) : Bool :=
  badBank (problem x u a P) (fun i => (target x i:Int)) (secondary n)
    (physicalBank x u a b)

/-- All targets and all carries, on the *same* flat bank. This is the
aliasMean field required by canonical_localEvidence51. -/
theorem alias_mean {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (a : List Bool) (q P : Nat)
    (_hu : ConcretePrefix.tieGood x u=true) (ha : ConcretePrefix.cutGood x u a=true)
    (hr : ConcretePrefix.actualRoute x (FinalConcrete.directEval x) u a=.inr q)
    (hp : P∈Stage48.highPrimes (2^primary n)) (hsep : ¬ConcretePrefix.primeBad x u a P) :
    phaseMean P n (fun phase => bankMean (secondary n) q
      (fun b => indicator (aliasBad x u a P phase b)))≤aliasAllowance n := by
  have hq : q=rowTrials n (ConcretePrefix.reps x u a) := by
    unfold ConcretePrefix.actualRoute at hr
    split at hr
    · contradiction
    · exact (Sum.inr.inj hr).symm
  subst q
  have hp0 : 0<P := (Stage48.mem_high.mp hp).1.pos
  letI : NeZero P := ⟨hp0.ne'⟩
  simp only [aliasBad,phase_const hp0]
  exact badBank_mean (problem x u a P) (canonical_prepared x hn u a ha P hp hsep)
    (canonical_width x u a ha P) (Nat.le_succ n) (target x)

def covered {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) (P : Nat)
    (b : List Draw) (i : Fin (targets n)) : Finset Stage49.Physical.Name :=
  Stage49.Physical.result (problem x u a P) (fun j => (target x j:Int))
    (physicalBank x u a b) i

theorem covered_exact {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (P : Nat) (phase : List Nat) (b : List Draw)
    (h : aliasBad x u a P phase b=false) (i : Fin (targets n)) :
    covered x u a P b i = (Stage49.Physical.classes (problem x u a P)).filter
      (Stage49.Physical.AliasAt (problem x u a P) (target x i:Int)) := by
  have e := badBank_false (problem x u a P) (fun j => (target x j:Int))
    (physicalBank x u a b) h
  exact Stage49.Physical.complete _ _ _ e.1 e.2 i

/-- This is the *existing exact* complex packet evaluation on the names
selected by the actual bank, for every phase, not an assumed packet oracle. -/
theorem covered_packet_exact {n P : Nat} [NeZero P] (x : Instance n)
    (u : List Nat) (a : List Bool) (ha : ConcretePrefix.cutGood x u a=true)
    (phase : List Nat) (b : List Draw) (h : aliasBad x u a P phase b=false)
    (v : Stage48.Reduction.Phase P n) (i : Fin (targets n)) :
    Stage49.Physical.evaluate (problem x u a P) (ConcretePrefix.tied x u) v
      (covered x u a P b i) = Stage48.Reduction.aliases (ConcretePrefix.tied x u) v (target x i) := by
  have e := badBank_false (problem x u a P) (fun j => (target x j:Int))
    (physicalBank x u a b) h
  exact Stage49.Physical.exact_packets (ConcretePrefix.tied x u) v
    (Stage49.RAM.middle n) (5981*Stage49.RAM.middle n/2000000) (MaskTransport.maskOf a)
    (target x) (by unfold Stage49.RAM.middle; omega) (cut_layer x u a ha)
    (physicalBank x u a b) e.1 e.2 i

/-- Same selected four-key names in the numerical evaluator's tuple
representation. No duplicates are introduced by changing representation. -/
def nameTuple (d : Stage49.Physical.Name) : GateB.Numerics.AliasName :=
  (d.a,d.b,d.l,d.r)

theorem nameTuple_injective : Function.Injective nameTuple := by
  intro d e h
  cases d
  cases e
  simp only [nameTuple,Prod.mk.injEq] at h
  rcases h with ⟨h1,h2,h3,h4⟩
  subst_vars
  rfl

def coveredNames {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (P : Nat) (b : List Draw) (i : Fin (targets n)) : Finset GateB.Numerics.AliasName :=
  (covered x u a P b i).image nameTuple

theorem coveredNames_card {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (P : Nat) (b : List Draw) (i : Fin (targets n)) :
    (coveredNames x u a P b i).card=(covered x u a P b i).card :=
  card_image_of_injective _ nameTuple_injective

#print axioms bank_mean_reindex
#print axioms canonical_prepared
#print axioms alias_mean
#print axioms covered_exact
#print axioms covered_packet_exact
#print axioms coveredNames_card
end
end Stage51.Probability.FinalAlias
