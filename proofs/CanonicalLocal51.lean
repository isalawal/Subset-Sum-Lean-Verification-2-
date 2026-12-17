import TableRealization51
import ConcreteCell51

/-! Assemble the existing concrete numerical and cost fields of LocalEvidence.
The remaining direct, alias, row and recovery premises are deliberately
explicit. This is not yet a PhysicalInstance or a success theorem. -/
namespace Stage51.Probability
open BigOSpeedrun.SubsetSum Stage49.Machine Stage49.Bounds Stage49.Lock
open Stage49.Randomness BankTransport RowTransport Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def canonicalRowInputs51 {n : Nat} (x : Instance n)
    (aliasBad : List Nat → List Bool → Nat → List Nat → List Draw → Bool)
    (good : List Nat → List Bool → Nat → List Nat → RowHistory → Bool) :
    RowInputs n :=
  ⟨ConcreteCell.rowCost x, FrozenCharge.canonicalFactor x, aliasBad,
    GateB.Numerics.physicalTableLoss x, good⟩

theorem canonical_localEvidence51 {n : Nat} (x : Instance n)
    (s : CandidateSpec) (direct : List Nat → List Bool → Bool)
    (routeEq : s.route = ConcretePrefix.actualRoute x direct)
    (hg : guarded n x.bits)
    (aliasBad : List Nat → List Bool → Nat → List Nat → List Draw → Bool)
    (good : List Nat → List Bool → Nat → List Nat → RowHistory → Bool)
    (hDirect : ∀ u a b, ConcretePrefix.tieGood x u = true →
      ConcretePrefix.cutGood x u a = true → s.route u a = .inl b → b = true)
    (hAlias : ∀ u a q P, ConcretePrefix.tieGood x u = true →
      ConcretePrefix.cutGood x u a = true → s.route u a = .inr q →
      P∈Stage48.highPrimes (2^primary n) → ¬ConcretePrefix.primeBad x u a P →
      phaseMean P n (fun phase => bankMean (secondary n) q
        (fun b => indicator (aliasBad u a P phase b)))≤aliasAllowance n)
    (hRow : ∀ u a q P, ConcretePrefix.tieGood x u = true →
      ConcretePrefix.cutGood x u a = true → s.route u a = .inr q →
      P∈Stage48.highPrimes (2^primary n) → ¬ConcretePrefix.primeBad x u a P →
      ∀ phase b, overflow (ConcreteCell.rowCost x u a q) (workCut n) P b=false →
        aliasBad u a P phase b=false →
        1-(rowTail P (s.patterns u a P phase) (good u a P phase) b).idealReal≤
          GateB.Numerics.physicalTableLoss x u a P phase)
    (hRecover : ∀ u a q P phase zs, ConcretePrefix.tieGood x u = true →
      ConcretePrefix.cutGood x u a = true → s.route u a = .inr q →
      P∈Stage48.highPrimes (2^primary n) → ¬ConcretePrefix.primeBad x u a P →
      List.Forall₂ (fun p z => good u a P p z = true) (probePhases P n phase) zs →
      s.accept u a P (probePhases P n phase) zs = true) :
    LocalEvidence x s (canonicalRowInputs51 x aliasBad good)
      (GateB.Numerics.frozenJ n) (GateB.Numerics.frozenG n) (GateB.Numerics.frozenL n) := by
  refine ⟨hDirect, ?_, ?_, hAlias, ?_, ?_, hRow, hRecover⟩
  · intro u a q hu ha hq i
    rw [routeEq] at hq
    exact ConcreteCell.row_cost_cell x hg.1 u hu a ha direct q hq i
  · intro u a q _ ha hq
    rw [routeEq] at hq
    exact FrozenCharge.canonical_charge x hg.1 hg.2 u a ha direct q hq
  · intro u a q P _ _ _ hp _
    exact GateB.Numerics.physicalTableMean x hg.1 u a P hp
  · intro u a P phase
    exact GateB.Numerics.physicalTableNonneg x u a P phase

#print axioms canonical_localEvidence51
end
end Stage51.Probability
