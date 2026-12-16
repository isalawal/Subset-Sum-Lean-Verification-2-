import RowTransport51

/-! Build the frozen historical risk contracts on the actual reference
prefix, using the original variable-charge cutoff and separate row
losses. The two external implementation obligations are explicit:
Agent2's table/score/first-moment realization and Agent1's trace on the
same fixed P. No assumed aggregate success probability. -/
namespace Stage51.Probability
open BigOSpeedrun.SubsetSum Stage49.Machine Stage49.Bounds Stage49.Lock
open Stage49.Randomness BankTransport RowTransport Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def workCut (n : Nat) := 2^(digits n-n/2000000)
def aliasAllowance (n : Nat) : ℝ := (targets n:ℝ)*2^n/2^(n^6)
def tableAllowance (n P J g l : Nat) : ℝ :=
  256*(targets n:ℝ)*(J:ℝ)^3*LossBudget.unitWeight (2-19/2000000*n) +
  (P:ℝ)*g*Real.exp (-LossBudget.unitWeight (3*(l:ℝ)/100000000)/2) +
  3*(J:ℝ)*LossBudget.unitWeight (-6*(n:ℝ)/100000000+g+3)

/-- Data for the exact physical history. Factor is the historical
Overflow50.factor at the encoded split; cost is emitted records plus
pre-correction visits, not accepted aliases or deduplicated witnesses.
Their concrete equality to these costs must come from the RAM proof. -/
structure RowInputs (n : Nat) where
  cost : List Nat → List Bool → (q : Nat) → Nat → Fin q → Draw → Nat
  factor : List Nat → List Bool → Nat
  aliasBad : List Nat → List Bool → Nat → List Nat → List Draw → Bool
  tableLoss : List Nat → List Bool → Nat → List Nat → ℝ
  good : List Nat → List Bool → Nat → List Nat → RowHistory → Bool

def actualWork {n : Nat} (s : CandidateSpec) (D : RowInputs n) (u : List Nat) (a : List Bool) (P : Nat) :=
  match s.route u a with
  | .inl _ => (0:ℝ)
  | .inr q => workAt n (secondary n) (workCut n) (D.cost u a q) P

/-- Every analytical premise is local to the same concrete history.
The work premises are unconditional over all accepted primaries.
The alias and table means are taken before any conditioning. A
conditional continuation bound is required for *all* nonoverflow
alias-good banks, not just a representative or a favorable one. -/
structure LocalEvidence {n : Nat} (x : Instance n) (s : CandidateSpec)
    (D : RowInputs n) (J g l : Nat) : Prop where
  direct : ∀ u a b, ConcretePrefix.tieGood x u = true → ConcretePrefix.cutGood x u a = true →
    s.route u a = .inl b → b = true
  cell : ∀ u a q, ConcretePrefix.tieGood x u = true → ConcretePrefix.cutGood x u a = true →
    s.route u a = .inr q → ∀ i : Fin q,
    2^primary n*(∑ P∈Stage48.highPrimes (2^primary n),
      ∑ p∈Stage48.highPrimes (2^secondary n),∑ y∈range (2*2^secondary n),
      D.cost u a q P i (p,y)) ≤
      (Stage48.highPrimes (2^secondary n)).card*
        ((Stage48.highPrimes (2^primary n)).card*D.factor u a)
  charge : ∀ u a q, ConcretePrefix.tieGood x u = true → ConcretePrefix.cutGood x u a = true →
    s.route u a = .inr q → 1024*(n+1)*q*D.factor u a≤2^primary n*(2*2^secondary n)*workCut n
  aliasMean : ∀ u a q P, ConcretePrefix.tieGood x u = true → ConcretePrefix.cutGood x u a = true →
    s.route u a = .inr q → P∈Stage48.highPrimes (2^primary n) →
    ¬ConcretePrefix.primeBad x u a P →
    phaseMean P n (fun phase => bankMean (secondary n) q
      (fun b => indicator (D.aliasBad u a P phase b)))≤aliasAllowance n
  tableMean : ∀ u a q P, ConcretePrefix.tieGood x u = true → ConcretePrefix.cutGood x u a = true →
    s.route u a = .inr q → P∈Stage48.highPrimes (2^primary n) →
    ¬ConcretePrefix.primeBad x u a P →
    phaseMean P n (D.tableLoss u a P)≤tableAllowance n P J g l
  tableNonneg : ∀ u a P phase, 0≤D.tableLoss u a P phase
  row : ∀ u a q P, ConcretePrefix.tieGood x u = true → ConcretePrefix.cutGood x u a = true →
    s.route u a = .inr q → P∈Stage48.highPrimes (2^primary n) →
    ¬ConcretePrefix.primeBad x u a P →
    ∀ phase b, overflow (D.cost u a q) (workCut n) P b=false →
      D.aliasBad u a P phase b=false →
      1-(rowTail P (s.patterns u a P phase) (D.good u a P phase) b).idealReal≤D.tableLoss u a P phase
  recover : ∀ u a q P phase zs, ConcretePrefix.tieGood x u = true → ConcretePrefix.cutGood x u a = true →
    s.route u a = .inr q → P∈Stage48.highPrimes (2^primary n) →
    ¬ConcretePrefix.primeBad x u a P →
    List.Forall₂ (fun p z => D.good u a P p z = true) (probePhases P n phase) zs →
    s.accept u a P (probePhases P n phase) zs = true

theorem actual_contracts {n : Nat} (x : Instance n) (s : CandidateSpec) (D : RowInputs n)
    (J g l : Nat) (hg : guarded n x.bits) (hy : x.yes)
    (h : LocalEvidence x s D J g l) :
    HistoricalRiskContracts n (2^tieLog n) J g l s
      (ConcretePrefix.tieGood x) (ConcretePrefix.cutGood x) (ConcretePrefix.primeBad x)
      (actualWork s D) D.good := by
  have hl := frozen_primes (by have := hg.1; omega : 1024≤n)
  have hcut : 0<workCut n := Nat.pow_pos (by decide)
  refine ⟨ConcretePrefix.tie_contract x hg.1 hy,
    fun u _ => ConcretePrefix.cut_contract x hg.1 u,
    h.direct,fun u a _ hu _ _ => ConcretePrefix.primary_contract x hg.1 hg.2 u hu a,
    ?_,?_,?_,h.recover⟩
  · intro u a P
    unfold actualWork
    split
    · exact le_rfl
    · exact work_nonneg hl.2.2.1 _ _
  · intro u a q hu ha he
    simp only [actualWork,he]
    exact unconditioned_work hl.1 hl.2.2.1 hcut (D.cost u a q)
      (h.cell u a q hu ha he) (h.charge u a q hu ha he)
  · intro u a q P hu ha he hp hsep
    have hp0 := (Stage48.mem_high.mp hp).1.pos
    have hr := row_risk_phase (n:=n) (cut:=workCut n) hl.2.2.1 hp0
      (D.cost u a q) (s.patterns u a P) (D.good u a P)
      (D.aliasBad u a P) (D.tableLoss u a P) (h.tableNonneg u a P)
      (h.row u a q P hu ha he hp hsep)
    have hA := h.aliasMean u a q P hu ha he hp hsep
    have hT := h.tableMean u a q P hu ha he hp hsep
    change phaseMean P n (rowRisk (rowFor n s u a q P) (D.good u a P)) ≤ _ at hr
    simp only [actualWork,he]
    unfold localLoss aliasAllowance tableAllowance at *
    linarith only [hr,hA,hT]

/-- Full conditional integration at the exact frozen target. P is fixed
BEFORE n,x,m or tape. This is not Race.bound: the concrete realization
must still be supplied for the SAME P by the other certified modules. -/
structure PhysicalInstance {n : Nat} (P : List Instr) (x : Instance n) (m : Memory x) where
  s : CandidateSpec
  data : RowInputs n
  directEval : List Nat → List Bool → Bool
  routeEq : s.route = ConcretePrefix.actualRoute x directEval
  J : Nat
  Z : Nat
  g : Nat
  l : Nat
  sqrtUpper : n≤g^2
  sqrtLower : (g-1)^2<n
  blockMin : g-1≤2*l
  Jbound : J≤2^(102*g)
  Zbound : Z≤2^(17*g)
  menus : MenuBounds n (2^tieLog n) (wordLength n x.bits) (2^(2*(n+x.bits)))
    (rowTrials n (2^((n+1)/2-digits n))) J (n*Z) (2^digits n) s
  localEvidence : LocalEvidence x s data J g l
  found : ∀ ρ, (candidatePlan n (2^tieLog n) s).tape.read ρ = true → Found P x m ρ

theorem physical_success {n : Nat} (P : List Instr) (x : Instance n) (m : Memory x)
    (hg : guarded n x.bits) (hy : x.yes) (D : PhysicalInstance P x m) :
    Success P x m := by
  have h := actual_contracts x D.s D.data D.J D.g D.l hg hy D.localEvidence
  have hr := candidate_risk hg.1 D.sqrtUpper D.sqrtLower D.blockMin D.Jbound
    D.s _ _ _ _ _ h
  exact candidate_success P m D.s hg D.sqrtLower (Nat.le_refl _) D.Jbound D.Zbound D.menus hr D.found

/-- The exact official theorem shape, with the unresolved implementation
input visible as an antecedent, and with no input-specific program
selection or changed clock. Outside the guard the original exact
fallback is used by Machine.correct. -/
theorem fixed_program_bound (P : List Instr)
    (h : ∀ (n : Nat) (x : Instance n), guarded n x.bits → x.yes →
      ∀ m : Memory x, Seal x m (ticks n) → Copied x m → Nonempty (PhysicalInstance P x m)) :
    SolvedInTime ((76147:Rat)/156250) := by
  refine ⟨program P,?_,official_time P⟩
  intro n x hn
  apply Stage49.Machine.correct P x hn
  intro hg hy m hs hc
  obtain ⟨D⟩ := h n x hg hy m hs hc
  exact physical_success P x m hg hy D

#print axioms actual_contracts
#print axioms physical_success
#print axioms fixed_program_bound
end
end Stage51.Probability
