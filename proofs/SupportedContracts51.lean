import RecoveryCallbacks51

/-! Support-specialized risk contracts: unchanged verified prefix,
work, table and probability arithmetic. The only altered premise is
recovery on the exact support of the physical base phase draw.
The original structures/theorems are preserved in their original files. -/
namespace Stage51.Probability
open BigOSpeedrun.SubsetSum Stage49.Machine Stage49.Bounds Stage49.Lock
open Stage48.Randomness Stage49.Randomness BankTransport RowTransport Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 6000000

structure HistoricalRiskContractsSupported (n B J g l : Nat) (s : CandidateSpec)
    (tieGood : List Nat → Bool) (cutGood : List Nat → List Bool → Bool)
    (primeBad : List Nat → List Bool → Nat → Prop)
    (work : List Nat → List Bool → Nat → ℝ)
    (rowGood : List Nat → List Bool → Nat → List Nat → RowHistory → Bool) : Prop where
  isolation : 1-(tiePlan B n (fun u => .leaf (tieGood u))).idealReal ≤ 1/12
  split : ∀ u, tieGood u = true →
    1-(cutPlan (2*Stage49.RAM.middle n) (Stage49.RAM.middle n)
      (fun a => .leaf (cutGood u a))).idealReal ≤ 1/1024
  direct : ∀ u a b, tieGood u = true → cutGood u a = true →
    s.route u a = .inl b → b = true
  separation : ∀ u a q, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    (∑ p ∈ Stage48.highPrimes (2^primary n), (if primeBad u a p then (1:ℝ) else 0)) /
      primeCount (primary n) ≤ 1/1024
  workNonneg : ∀ u a p, 0 ≤ work u a p
  workMean : ∀ u a q, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    (∑ p ∈ Stage48.highPrimes (2^primary n), work u a p)/primeCount (primary n) ≤ 1/1024
  rows : ∀ u a q p, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    p ∈ Stage48.highPrimes (2^primary n) → ¬primeBad u a p →
    phaseMean p n (rowRisk (rowFor n s u a q p) (rowGood u a p)) ≤
      localLoss n p (targets n) J g l + work u a p/((n:ℝ)+1)
  recover : ∀ u a q p x zs, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    p ∈ Stage48.highPrimes (2^primary n) → ¬primeBad u a p →
    FinalRow.Supported p n x →
    List.Forall₂ (fun phase z => rowGood u a p phase z = true) (probePhases p n x) zs →
    s.accept u a p (probePhases p n x) zs = true

/-- Same-plan port of the outer Coupled.charged risk composition.
Uses exact prefix, unconditioned primary work, shared-phase marginal,
and four raw loss bounds. The contracts are still separate obligations;
this theorem does not assert that a concrete Tables instance exists. -/
theorem candidate_risk_supported {n B J g l : Nat} (hn : 2^256 ≤ n)
    (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l) (hJ : J ≤ 2^(102*g))
    (s : CandidateSpec)
    (tieGood : List Nat → Bool) (cutGood : List Nat → List Bool → Bool)
    (primeBad : List Nat → List Bool → Nat → Prop) (work : List Nat → List Bool → Nat → ℝ)
    (rowGood : List Nat → List Bool → Nat → List Nat → RowHistory → Bool)
    (h : HistoricalRiskContractsSupported n B J g l s tieGood cutGood primeBad work rowGood) :
    1-(candidatePlan n B s).idealReal ≤ 1/12+7/1024 := by
  have hn' : 1024 ≤ n := by omega
  have hL := frozen_primes hn'
  have hT := (tie_range (by omega : 1 ≤ n)).2.2
  have localRisk (u : List Nat) (a : List Bool) (hu : tieGood u = true) (ha : cutGood u a = true) :
      1-(routeSuffix n s u a).idealReal ≤ 6/1024 := by
    unfold routeSuffix
    cases e : s.route u a with
    | inl b =>
      simp only [h.direct u a b hu ha e,FinitePlan.idealReal,if_true]
      norm_num
    | inr q =>
      have bound (p : Nat) (hp : p ∈ Stage48.highPrimes (2^primary n))
          (hgood : ¬primeBad u a p) :
          1-(primeSuffix n s u a q p).idealReal ≤ 4/1024+work u a p := by
        have hh := Stage48.mem_high.mp hp
        have hp0 := hh.1.pos
        have hpN : p ≤ 2^n := by
          apply hh.2.2.trans
          rw [Nat.mul_comm 2,←Nat.pow_succ]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hh' := FinalRow.shared_phase_risk_supported hp0 (rowFor n s u a q p)
          (fun phase => row_respects n (secondary n) q p (s.patterns u a p phase))
          (rowGood u a p) (fun x zs => s.accept u a p (probePhases p n x) zs)
          (fun x zs hx hzs => h.recover u a q p x zs hu ha e hp hgood hx hzs)
        have hm := mul_le_mul_of_nonneg_left (h.rows u a q p hu ha e hp hgood)
          (show 0 ≤ (n:ℝ)+1 by positivity)
        have he : ((n:ℝ)+1)*(work u a p/((n:ℝ)+1)) = work u a p := by
          field_simp
        rw [mul_add,he] at hm
        unfold primeSuffix
        linarith only [hh',hm,four_losses hn hg hg' hl hpN hT hJ]
      have main := primary_exception n (primary n) hL.1 (primeSuffix n s u a q)
        (primeBad u a) (work u a) (4/1024) (by norm_num) (fun p _ => h.workNonneg u a p) bound
      linarith only [main,h.separation u a q hu ha e,h.workMean u a q hu ha e]
  rw [candidate_suffix_eq,openPlan]
  exact prefix_exception (tie_respects B n) tieGood _ (1/12) (7/1024)
    (by norm_num) (by norm_num) h.isolation (fun u hu => by
      have ht := prefix_exception (cut_respects (2*Stage49.RAM.middle n) (Stage49.RAM.middle n))
        (cutGood u) (routeSuffix n s u) (1/1024) (6/1024)
        (by norm_num) (by norm_num) (h.split u hu) (fun a ha => localRisk u a hu ha)
      linarith only [ht])

structure LocalEvidenceSupported {n : Nat} (x : Instance n) (s : CandidateSpec)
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
    FinalRow.Supported P n phase →
    List.Forall₂ (fun p z => D.good u a P p z = true) (probePhases P n phase) zs →
    s.accept u a P (probePhases P n phase) zs = true

theorem actual_contracts_supported {n : Nat} (x : Instance n) (s : CandidateSpec) (D : RowInputs n)
    (J g l : Nat) (hg : guarded n x.bits) (hy : x.yes)
    (h : LocalEvidenceSupported x s D J g l) :
    HistoricalRiskContractsSupported n (2^tieLog n) J g l s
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

theorem canonical_localEvidence_supported51 {n : Nat} (x : Instance n)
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
      FinalRow.Supported P n phase →
      List.Forall₂ (fun p z => good u a P p z = true) (probePhases P n phase) zs →
      s.accept u a P (probePhases P n phase) zs = true) :
    LocalEvidenceSupported x s (canonicalRowInputs51 x aliasBad good)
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


#print axioms candidate_risk_supported
#print axioms actual_contracts_supported
#print axioms canonical_localEvidence_supported51
end
end Stage51.Probability
