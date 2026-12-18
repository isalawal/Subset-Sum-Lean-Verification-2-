import SupportedContracts51

/-! Close the mathematical probability assembly for one fully specified
candidate. The remaining antecedent is the actual same-program RAM trace,
not any unspecified mathematical recovery/row/cost/alias assumption.
Pending kernel verification together with the preceding candidates. -/
namespace Stage51.Probability.FinalRow
open BigOSpeedrun.SubsetSum Stage49.Machine Stage49.Bounds Stage49.Lock
open Stage49.Randomness GateB.Numerics
open Stage51.Probability BankTransport RowTransport Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def data {n : ℕ} (hn : 2^256≤n) (z : Instance n) : RowInputs n :=
  canonicalRowInputs51 z (FinalAlias.aliasBad z) (good hn z)

/-- Every local analytic field, for the actual candidate and data. -/
theorem local_evidence {n : ℕ} (z : Instance n) (hg : guarded n z.bits) :
    LocalEvidenceSupported z (candidate hg.1 z) (data hg.1 z)
      (frozenJ n) (frozenG n) (frozenL n) := by
  apply canonical_localEvidence_supported51 z (candidate hg.1 z)
    (FinalConcrete.directEval z) rfl hg (FinalAlias.aliasBad z) (good hg.1 z)
  · intro u a b hu ha hr
    exact FinalConcrete.direct_route_true z u a b hu ha hr
  · intro u a q P hu ha hr hp hsep
    exact FinalAlias.alias_mean z hg.1 u a q P hu ha hr hp hsep
  · intro u a q P _ _ hr hp _ phase b hover halias
    exact row_bound hg.1 z u a q P (Stage48.mem_high.mp hp).1.pos
      hr phase b hover halias
  · intro u a q P phase hs hu ha _ hp _ hphase hgood
    have hprime := (Stage48.mem_high.mp hp).1
    letI : NeZero P := ⟨hprime.pos.ne'⟩
    exact accept_recover_supported hg.1 z u a hu ha hprime.two_le
      phase hs hphase hgood

/-- Ideal-law error for the single concrete candidate scheme. No
assumed local evidence or mathematical loss callbacks remain. -/
theorem ideal_risk {n : ℕ} (z : Instance n) (hg : guarded n z.bits)
    (hy : z.yes) :
    1-(candidatePlan n (2^tieLog n) (candidate hg.1 z)).idealReal ≤
      1/12+7/1024 := by
  obtain ⟨hupper,hlower,hmin,_⟩ := frozen_geometry n hg.1
  have h := actual_contracts_supported z (candidate hg.1 z) (data hg.1 z)
    (frozenJ n) (frozenG n) (frozenL n) hg hy (local_evidence z hg)
  exact candidate_risk_supported hg.1 hupper hlower hmin (frozenJ_bound n)
    (candidate hg.1 z) _ _ _ _ _ h

/-- Original resource and retry theorem applied to the supported
concrete candidate. The same-tape Found trace is the sole remaining
external premise of this conditional machine success statement. -/
theorem success_of_found {n : ℕ} (P : List Instr) (z : Instance n)
    (m : Memory z) (hg : guarded n z.bits) (hy : z.yes)
    (found : ∀ ρ, (candidatePlan n (2^tieLog n) (candidate hg.1 z)).tape.read ρ=true →
      Found P z m ρ) : Success P z m := by
  exact candidate_success P m (candidate hg.1 z) hg
    (frozen_geometry n hg.1).2.1 (Nat.le_refl _)
    (frozenJ_bound n) (by exact le_rfl)
    (FinalConcrete.menus z hg.1 (FinalAlias.aliasBad z) (accept hg.1 z))
    (ideal_risk z hg hy) found

/-- The complete target, reduced to one fixed actual instruction
list and same-tape true-leaf trace. This is still CONDITIONAL; the
antecedent cannot be supplied by a noncomputable ideal evaluator. -/
theorem fixed_program_trace_bound (P : List Instr)
    (found : ∀ (n : ℕ) (z : Instance n) (hg : guarded n z.bits), z.yes →
      ∀ m : Memory z, Seal z m (ticks n) → Copied z m →
      ∀ ρ, (candidatePlan n (2^tieLog n) (candidate hg.1 z)).tape.read ρ=true →
        Found P z m ρ) :
    SolvedInTime ((76147:Rat)/156250) := by
  refine ⟨program P,?_,official_time P⟩
  intro n z hn
  apply Stage49.Machine.correct P z hn
  intro hg hy m hs hc
  exact success_of_found P z m hg hy (found n z hg hy m hs hc)

#print axioms local_evidence
#print axioms ideal_risk
#print axioms success_of_found
#print axioms fixed_program_trace_bound
end
end Stage51.Probability.FinalRow
