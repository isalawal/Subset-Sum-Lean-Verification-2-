import SequentialHistory51
import FinalConcrete51
import CanonicalLocal51

/-! Candidate exact row callback plus the support-aware recovery repair.
The old contracts are not modified: a new supported contract is needed
because recovery for arbitrarily malformed phase lists is too strong. -/
namespace Stage51.Probability.FinalRow
open BigOSpeedrun.SubsetSum GateB.Numerics GateB.Numerics.Statistical.Sequential
open Stage49.Randomness Stage51.Probability BankTransport RowTransport
open Stage51.Probability.RecoveryTransport
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def phaseFromList (P n : ℕ) [NeZero P] (ps : List ℕ) : Phase P n :=
  fun i=>residueNat P (ps.getD i.val 0)

def good {n : ℕ} (hn : 2^256≤n) (z : Instance n)
    (u : List ℕ) (a : List Bool) (P : ℕ) (ps : List ℕ) (h : RowHistory) : Bool :=
  if hp : 0<P then
    letI : NeZero P := ⟨hp.ne'⟩
    !FinalAlias.aliasBad z u a P ps h.1 &&
      checksumGood hn (ConcretePrefix.tied z u) (phaseFromList P n ps)
        (FinalAlias.target z) h.2
  else false

/-- The real rowTail uses FinalConcrete.patterns and the same alias bank.
This is the exact LocalEvidence.row inequality, without inventing a
new acceptance callback or assuming malformed phase lists unreachable. -/
theorem row_bound {n : ℕ} (hn : 2^256≤n) (z : Instance n)
    (u : List ℕ) (a : List Bool) (q P : ℕ) (hp : 0<P)
    (hr : ConcretePrefix.actualRoute z (FinalConcrete.directEval z) u a=.inr q)
    (ps : List ℕ) (b : List Draw)
    (ho : overflow (ConcreteCell.rowCost z u a q) (workCut n) P b=false)
    (ha : FinalAlias.aliasBad z u a P ps b=false) :
    1-(rowTail P (FinalConcrete.patterns z hn (FinalAlias.aliasBad z) u a P ps)
      (good hn z u a P ps) b).idealReal ≤ physicalTableLoss z u a P ps := by
  letI : NeZero P := ⟨hp.ne'⟩
  unfold rowTail FinalConcrete.patterns
  simp only [hr,dif_pos hp,ho,ha,Bool.false_or,if_false]
  change 1-(patternSequence P
    (physicalPatternSpecs hn (ConcretePrefix.tied z u) (phaseFromList P n ps))
    (fun hs=>.leaf (good hn z u a P ps (b,hs)))).idealReal≤_
  have he (hs : List PatternHistory) : good hn z u a P ps (b,hs)=
      checksumGood hn (ConcretePrefix.tied z u) (phaseFromList P n ps)
        (FinalAlias.target z) hs := by simp [good,hp,ha]
  simp_rw [he]
  unfold physicalTableLoss
  simp only [dif_pos hn,dif_pos hp]
  exact frozen_row_loss hn (ConcretePrefix.tied z u) (phaseFromList P n ps)
    (FinalAlias.target z)

/-- Runtime acceptance is always a concrete weight check, even on
malformed/unreachable histories. No Fourier test is executed and no
unreachable-history branch returns unconditional true. -/
def accept {n : ℕ} (hn : 2^256≤n) (z : Instance n)
    (u : List ℕ) (a : List Bool) (P : ℕ) (phases : List (List ℕ))
    (hs : List RowHistory) : Bool :=
  if hp : 0<P then
    letI : NeZero P := ⟨hp.ne'⟩
    let v := phaseFromList P n (phases.getD 0 [])
    let k := fun i : Option (Fin n)=>i.elim 0 (fun j=>j.val+1)
    let banks := fun i=> (hs.getD (k i) ([],[])).1
    let histories := fun i=>historyByMenu n (hs.getD (k i) ([],[])).2
    decide (Stage50.Wire.hit z.a z.t
      (Stage50.Wire.wrap (FinalNumericalRecovery.physicalSignal hn z u a v banks histories)))
  else false

def candidate {n : ℕ} (hn : 2^256≤n) (z : Instance n) : CandidateSpec :=
  FinalConcrete.candidate z hn (FinalAlias.aliasBad z) (accept hn z)

/-- Support of physical residuePlan. This lemma repairs the quantifier
in the old recovery contract, which required recovery even from lists
with absent coordinates. -/
def Supported (P n : ℕ) (ps : List ℕ) : Prop :=
  ps.length=n ∧ ∀ r∈ps,r<P

theorem phase_mono_supported (P n : ℕ) (f g : List ℕ→ℝ)
    (h : ∀ ps, Supported P n ps → f ps≤g ps) :
    phaseMean P n f≤phaseMean P n g := by
  induction n generalizing f g with
  | zero => exact h [] ⟨rfl,by simp⟩
  | succ n ih =>
    rw [phaseMean,phaseMean,meanRange,meanRange]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    apply ih
    intro ps hs
    apply h (i::ps)
    refine ⟨by simp [hs.1],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with h0|h0
    · subst r
      exact mem_range.mp hi
    · exact hs.2 r h0

/-- Same shared-probe risk bound, with recovery required only on the
support of the actual base phase draw. All arithmetic/loss terms and the
actual candidatePlan are unchanged. -/
theorem shared_phase_risk_supported {α : Type} {P n : ℕ} (hp : 0<P)
    (row : List ℕ→(α→FinitePlan)→FinitePlan)
    (hr : ∀ x, Respects (row x))
    (safe : List ℕ→α→Bool) (accept : List ℕ→List α→Bool)
    (hgood : ∀ x zs, Supported P n x →
      List.Forall₂ (fun p z=>safe p z=true) (probePhases P n x) zs →
      accept x zs=true) :
    1-(residuePlan P n (fun x=>probeSequence row (probePhases P n x)
        (fun zs=>.leaf (accept x zs)))).idealReal ≤
      ((n:ℝ)+1)*phaseMean P n (rowRisk row safe) := by
  rw [residue_real]
  conv_lhs => rw [←phase_const hp n 1,←phase_sub]
  rw [←phase_probe_sum hp]
  exact phase_mono_supported P n _ _ (fun x hx=>sequential_risk row hr safe
    (probePhases P n x) (accept x) (fun zs hzs=>hgood x zs hx hzs))

#print axioms row_bound
#print axioms phase_mono_supported
#print axioms shared_phase_risk_supported
end
end Stage51.Probability.FinalRow
