import FinalNumericalRecovery51
import Batteries.Tactic.OpenPrivate

/-! Concrete core of the statistical transport. The frozen numerical
module is imported unchanged: the private namespace below names the
actual declarations, not a copy or a substitute algorithm. -/
namespace GateB.Numerics.Statistical
open scoped Fin.NatCast Fin.CommRing Classical BigOperators
open GateB.Numerics Stage46 Stage47 Stage48.Reduction Stage49.Sampling Stage50.Shared Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

-- Resolve the actual frozen declarations by their module, not by a guessed
-- internal numeric name. No changes to TableRealization51 are required.
open private projectToken combineSeed physicalPatternBank physicalDirect
  aggregate_rate bankPass bankPass_lt passing_iff_pi emitted_card joined_card
  bankEnumeration matchRows physicalMatchRows paymentMultiplicity
  physicalPatternCounts rows_positive from TableRealization51

variable {P n g : ℕ} [NeZero P]

/-- Slot values are functions of the projected label only. The offset
is different for the two digits, but the representative works for both. -/
theorem slot_transport {D : ℕ} {R : Fin g → ℕ} {block : Fin n → Fin g}
    (a B digit : ℕ) (c : Fin n → Fin P) (lo : Bool)
    (s t : WholeSeed P D R block) (row : RowTuple R) (i : Fin n)
    (hx : phaseAt s i = phaseAt t i)
    (ht : ∀ z : Fin P, projectToken a z (tokenAt s row i) =
      projectToken a z (tokenAt t row i)) :
    slotActual a B digit c lo s row i = slotActual a B digit c lo t row i := by
  let z : Fin P := if lo then -(residueNat P digit) * c i
    else phaseAt t i + residueNat P (digit*B) * c i
  have eq (v : TableToken D P) :
      (if v.1.val<a then testActual P lo (z-v.2) else 0) =
      (projectToken a z v).elim 0 (testActual P lo) := by
    by_cases ha : v.1.val < a <;> simp [projectToken, ha]
  have e (x : Fin P) (h : x=phaseAt t i) (v : TableToken D P) :
      residueAt lo B digit (c i) x v.2 = z-v.2 := by
    subst x
    cases lo <;> rfl
  calc
    slotActual a B digit c lo s row i =
        (projectToken a z (tokenAt s row i)).elim 0 (testActual P lo) := by
      unfold slotActual
      dsimp only
      rw [e _ hx]
      exact eq _
    _ = (projectToken a z (tokenAt t row i)).elim 0 (testActual P lo) := by
      rw [ht z]
    _ = slotActual a B digit c lo t row i := by
      unfold slotActual
      dsimp only
      rw [e _ rfl]
      exact (eq _).symm

theorem physical_slot_transport (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat)
    (x c : Phase P n) (lo : Bool) (B digit : ℕ)
    (row : RowTuple (exactRows (frozenBlock (by omega : 0<n)) pat))
    (i : Fin n) :
    slotActual (activationNum (frozenBlock (by omega : 0<n)) pat) B digit c lo
      (combineSeed (frozenBlock (by omega : 0<n)) pat x
        (physicalPatternBank hn pat (physicalLabelHistory hn pat bank))) row i =
    slotActual (activationNum (frozenBlock (by omega : 0<n)) pat) B digit c lo
      (combineSeed (frozenBlock (by omega : 0<n)) pat x bank) row i := by
  apply slot_transport
  · rfl
  · intro z
    exact physicalPatternBank_slot hn pat bank i
      (row (frozenBlock (by omega : 0<n) i)) z

theorem physical_pass_transport (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat)
    (x c : Phase P n) (lo : Bool) (B digit : ℕ)
    (row : RowTuple (exactRows (frozenBlock (by omega : 0<n)) pat)) :
    passing (activationNum (frozenBlock (by omega : 0<n)) pat) B digit c pat lo
      (combineSeed (frozenBlock (by omega : 0<n)) pat x
        (physicalPatternBank hn pat (physicalLabelHistory hn pat bank))) row ↔
    passing (activationNum (frozenBlock (by omega : 0<n)) pat) B digit c pat lo
      (combineSeed (frozenBlock (by omega : 0<n)) pat x bank) row := by
  unfold passing
  simp_rw [physical_slot_transport hn pat bank x c lo B digit row]

/-- The real high/low emission cap is bounded by the literal integer cap. -/
theorem real_cap_le (n : ℕ) : Stage50.Shared.cap n ≤ (frozenEntryCap n : ℝ) := by
  calc
    Stage50.Shared.cap n = bitsWeight (((4871482000*(n:Int):Int):ℝ)/10000000000) := by
      unfold Stage50.Shared.cap Stage48.Retune.time Stage47.unitWeight Stage47.lambda₂
        Stage47.eps bitsWeight
      simp only [ite_true]
      push_cast
      congr 1 <;> ring
    _ ≤ (frozenEntryCap n : ℝ) := by
      unfold frozenEntryCap
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.cast_ofNat] using
        (ceil_power_bounds (4871482000*(n:Int)) 10000000000
          (by positivity) (by norm_num)).1

/-- Comparison of the literal integer direct test with the mathematical
strict sampled test. Equality must enter the direct branch. -/
theorem physical_direct_iff (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) :
    physicalDirect hn pat = true ↔
      ¬ Stage48.Retune.sampled true
        (aggregatePattern (frozenBlock (by omega : 0<n)) pat) := by
  let block := frozenBlock (by omega : 0<n)
  let nd := rawActivation block pat
  let a : ℝ := nd.1
  let d : ℝ := nd.2
  let q : ℝ := 2^28 * n
  let w : ℝ := (totalA block pat:ℝ)+(totalE block pat:ℝ)-(totalD block pat:ℝ)
  have hpos := rawActivation_pos (by omega : 0<n) block pat
  have hd : 0<d := by
    dsimp [d,nd]
    exact_mod_cast (hpos.1.trans_le hpos.2)
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn0
  have hq : 0<q := mul_pos (by norm_num) hnR
  have hu : (aggregatePattern block pat).U = w/q := by
    unfold aggregatePattern Pattern.U
    dsimp [w,q]
    ring
  have hi :
      ((286180000:Int)*nd.2*2^28*(n:Int) ≤
        10000000000*nd.1*(totalA block pat+totalE block pat-totalD block pat)) ↔
      (286180000:ℝ)*d*q≤10000000000*a*w := by
    dsimp [a,d,q,w]
    constructor <;> intro h
    · have h' : (286180000:ℝ)*(nd.2:ℝ)*2^28*(n:ℝ) ≤
          10000000000*(nd.1:ℝ)*((totalA block pat:ℝ)+(totalE block pat:ℝ)-(totalD block pat:ℝ)) := by
          exact_mod_cast h
      nlinarith only [h']
    · have h' : (286180000:ℝ)*(nd.2:ℝ)*2^28*(n:ℝ) ≤
          10000000000*(nd.1:ℝ)*((totalA block pat:ℝ)+(totalE block pat:ℝ)-(totalD block pat:ℝ)) := by
          nlinarith only [h]
      exact_mod_cast h'
  have hr : Stage48.Retune.rate true (aggregatePattern block pat) = a/d :=
    aggregate_rate (by omega : 0<n) block pat
  unfold physicalDirect Stage48.Retune.sampled
  rw [decide_eq_true_eq, not_lt]
  change (_ : Prop) ↔ Stage48.Retune.gap true≤
    Stage48.Retune.rate true (aggregatePattern block pat)*(aggregatePattern block pat).U
  rw [hi,hr,hu,div_mul_div_comm,le_div_iff₀ (mul_pos hd hq)]
  norm_num [Stage48.Retune.gap,Stage48.Retune.time,Stage48.Retune.size] <;>
    (constructor <;> intro h <;> nlinarith only [h])

theorem direct_ceiling_le (n : ℕ) (s : Pattern)
    (h : ¬Stage48.Retune.sampled true s) :
    Stage48.Retune.ceiling true s n ≤ Stage50.Shared.cap n := by
  unfold Stage48.Retune.sampled at h
  have h' := le_of_not_gt h
  unfold Stage48.Retune.ceiling Stage50.Shared.cap Stage47.unitWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by
    unfold Stage47.lambda₂
    exact Real.log_nonneg (by norm_num))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : (0:ℝ)≤Stage47.eps := by norm_num [Stage47.eps]
  unfold Stage48.Retune.gap at h'
  linarith only [h',he]

/-- Each sorted physical match is an actual historical joined index.
The explicit map is the one in the verified joined_card proof. -/
def rankToJoined {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) :
    ↑(matchRows a H B c pat seed) ≃
      ↑(joined P H B (bankPass hR a B c pat false seed)
        (bankPass hR a B c pat true seed)).indices :=
  Equiv.ofBijective
    (fun v => ⟨((v.val.1.val,v.val.2.1.val),fun b=>(v.val.2.2 b).val),by
      have hv := v.property
      unfold matchRows at hv
      have h := (mem_filter.mp hv).2
      have hh := Fintype.mem_piFinset.mp
        ((passing_iff_pi hR a B v.val.1.val c pat false seed v.val.2.2).mpr h.1)
      have hl := Fintype.mem_piFinset.mp
        ((passing_iff_pi hR a B v.val.2.1.val c pat true seed v.val.2.2).mpr h.2)
      apply (mem_joined _ _ _ _ _ _).mpr
      exact ⟨⟨v.val.1.isLt,v.val.2.1.isLt⟩,
        Fintype.mem_piFinset.mpr (fun b=>mem_inter.mpr ⟨hh b,hl b⟩)⟩⟩)
    (by
      constructor
      · intro v w he
        have e := congrArg Subtype.val he
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext (congrArg (fun z : MatchIndex g=>z.1.1) e)
        · apply Prod.ext
          · exact Fin.ext (congrArg (fun z : MatchIndex g=>z.1.2) e)
          · funext b
            exact Fin.ext (congrArg (fun z : MatchIndex g=>z.2 b) e)
      · intro v
        obtain ⟨hd,ht⟩ := (mem_joined _ _ _ _ _ _).mp v.property
        have hm (b : Fin g) := mem_inter.mp (Fintype.mem_piFinset.mp ht b)
        let row : RowTuple R := fun b=>⟨v.val.2 b,bankPass_lt hR a B v.val.1.1 c pat false seed b (hm b).1⟩
        let z : Fin H×Fin B×RowTuple R := (⟨v.val.1.1,hd.1⟩,⟨v.val.1.2,hd.2⟩,row)
        have hz : z∈matchRows a H B c pat seed := by
          unfold matchRows
          apply mem_filter.mpr
          exact ⟨mem_univ _,(passing_iff_pi hR a B v.val.1.1 c pat false seed row).mp
            (Fintype.mem_piFinset.mpr (fun b=>(hm b).1)),
            (passing_iff_pi hR a B v.val.1.2 c pat true seed row).mp
            (Fintype.mem_piFinset.mpr (fun b=>(hm b).2))⟩
        exact ⟨⟨z,hz⟩,Subtype.ext (by cases v; rfl)⟩)

/-- The sorted list, including all zero-pay entries, names the joined
index set exactly. This map is by list position, not a new arbitrary
enumeration that could change the concrete payoff. -/
def sortedRankEquiv {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) :
    Fin (physicalMatchRows a H B c pat seed).length ≃
      ↑(joined P H B (bankPass hR a B c pat false seed)
        (bankPass hR a B c pat true seed)).indices := by
  let L := physicalMatchRows a H B c pat seed
  let S := matchRows a H B c pat seed
  have hp : L.Perm S.toList := by
    unfold L physicalMatchRows S
    exact List.mergeSort_perm _ _
  have hn : L.Nodup := hp.symm.nodup (Finset.nodup_toList S)
  let e : Fin L.length ≃ ↑S :=
    Equiv.ofBijective (fun j=>⟨L.get j,mem_toList.mp (hp.mem_iff.mp (List.get_mem _ _))⟩) (by
      constructor
      · intro i j h
        exact hn.get_inj_iff.mp (congrArg Subtype.val h)
      · intro v
        obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp
          (hp.mem_iff.mpr (mem_toList.mpr v.property))
        refine ⟨⟨j,hj⟩,Subtype.ext ?_⟩
        change L[j]'hj = v.val
        exact he)
  exact e.trans (rankToJoined hR a H B c pat seed)

/-- The concrete reconstructed bank has exactly the historical emitted
and joined counts, simultaneously; this comparison is on every raw
bank, not conditioned on a successful count guard. -/
theorem physical_counts_transport (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (u : Fin (Fintype.card (FullBank P (frozenBlock (by omega : 0<n)) (frozenMenu n))))
    (j : Fin (frozenJ n)) :
    let r := actualFrozenGrid (P:=P) hn c
    let pat := frozenMenu n j
    let bank := bankEnumeration (frozenBlock (by omega : 0<n)) (frozenMenu n) u j
    physicalPatternCounts hn c x pat (physicalLabelHistory hn pat bank) =
      (emitted (r.H j) (r.hi u x j),
       emitted (r.B j) (r.lo u x j),
       ((trials (r.plans u) x) j).labels.indices.card) := by
  let block := frozenBlock (by omega : 0<n)
  let pat := frozenMenu n j
  let bank := bankEnumeration (P:=P) block (frozenMenu n) u j
  let a := activationNum block pat
  let B := digitWidth block pat
  let H := exactHeight P B
  let v : Fin n → Fin P := fun i => (c i : Fin P)
  let seed := combineSeed block pat x bank
  let physicalSeed := combineSeed block pat x
    (physicalPatternBank hn pat (physicalLabelHistory hn pat bank))
  have hp (lo : Bool) (digit : ℕ) (row : RowTuple (exactRows block pat)) :
      passing a B digit v pat lo physicalSeed row ↔
        passing a B digit v pat lo seed row :=
    physical_pass_transport hn pat bank x v lo B digit row
  have hhi : highCount a H B v pat physicalSeed = highCount a H B v pat seed := by
    unfold highCount
    simp_rw [hp]
  have hlo : lowCount a B v pat physicalSeed = lowCount a B v pat seed := by
    unfold lowCount
    simp_rw [hp]
  have hm : matchCount a H B v pat physicalSeed = matchCount a H B v pat seed := by
    unfold matchCount
    simp_rw [hp]
  change (highCount a H B v pat physicalSeed,
      lowCount a B v pat physicalSeed, matchCount a H B v pat physicalSeed) =
    (emitted H (bankPass (rows_positive block pat) a B v pat false seed),
      emitted B (bankPass (rows_positive block pat) a B v pat true seed),
      (joined P H B (bankPass (rows_positive block pat) a B v pat false seed)
        (bankPass (rows_positive block pat) a B v pat true seed)).indices.card)
  rw [hhi, hlo, hm] <;>
    simp only [emitted_card, joined_card, highCount, lowCount]

/-- Honest full banks necessarily survive every integer match menu
guard, even for empty menus. -/
theorem honest_menu (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (u : Fin (Fintype.card (FullBank P (frozenBlock (by omega : 0<n)) (frozenMenu n))))
    (h : Honest c x
      (fun j=>aggregatePattern (frozenBlock (by omega : 0<n)) (frozenMenu n j))
      (trials ((actualFrozenGrid (P:=P) hn c).plans u) x))
    (j : Fin (frozenJ n)) :
    let r := actualFrozenGrid (P:=P) hn c
    let pat := frozenMenu n j
    let bank := bankEnumeration (frozenBlock (by omega : 0<n)) (frozenMenu n) u j
    (physicalPatternSpec hn c x pat).matchMenu (physicalLabelHistory hn pat bank) =
      some (((trials (r.plans u) x) j).labels.indices.card,physicalDirect hn pat) := by
  dsimp only
  let r := actualFrozenGrid (P:=P) hn c
  let pat := frozenMenu n j
  have ha : r.allowed u x := by
    by_contra hn'
    exact (r.reject u x hn') h
  have hhigh := (ha j).1.trans (real_cap_le n)
  have hlow := (ha j).2.trans (real_cap_le n)
  have hm : physicalDirect hn pat=true →
      ((trials (r.plans u) x) j).labels.indices.card≤frozenEntryCap n := by
    intro hd
    have hce := direct_ceiling_le n
      (aggregatePattern (frozenBlock (by omega : 0<n)) pat) ((physical_direct_iff hn pat).mp hd)
    have hv := (h.good j).1.trans (hce.trans (real_cap_le n))
    exact_mod_cast hv
  have hh : emitted (r.H j) (r.hi u x j)≤frozenEntryCap n := by exact_mod_cast hhigh
  have hl : emitted (r.B j) (r.lo u x j)≤frozenEntryCap n := by exact_mod_cast hlow
  unfold physicalPatternSpec
  dsimp only
  rw [physical_counts_transport hn c x u j]
  change (if frozenEntryCap n<emitted (r.H j) (r.hi u x j) ∨
      frozenEntryCap n<emitted (r.B j) (r.lo u x j) ∨
      (physicalDirect hn pat=true ∧ frozenEntryCap n<((trials (r.plans u) x) j).labels.indices.card)
      then none else some (((trials (r.plans u) x) j).labels.indices.card,physicalDirect hn pat)) = _
  have hguard : ¬ (frozenEntryCap n<emitted (r.H j) (r.hi u x j) ∨
      frozenEntryCap n<emitted (r.B j) (r.lo u x j) ∨
      (physicalDirect hn pat=true ∧ frozenEntryCap n<((trials (r.plans u) x) j).labels.indices.card)) := by
    rintro (h' | h' | ⟨hd,h'⟩)
    · exact (not_lt_of_ge hh) h'
    · exact (not_lt_of_ge hl) h'
    · exact (not_lt_of_ge (hm hd)) h'
  rw [if_neg hguard]

/-- Exact multiplicity of the entire frequency fibre. Duplicate
occurrences in the sorted list must each retain their own rank. -/
theorem physical_multiplicity {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a H B : ℕ) (c : Fin n→Fin P)
    (pat : PatternMenu g) (seed : WholeSeed P D R block)
    (h : Fin H) (l : Fin B) (k : Fin P)
    (hB : 0<B) (hP : P≤H*B)
    (hk : keyAt P B (h.val,l.val)=some k) :
    paymentMultiplicity a B h.val l.val c pat seed =
      (joined P H B (bankPass hR a B c pat false seed)
        (bankPass hR a B c pat true seed)).mu k := by
  rw [multiplicity _ _ k hB hP,← digits_key k (h.val,l.val) l.isLt hk,
    ← Fintype.card_piFinset]
  unfold paymentMultiplicity
  apply card_bij (fun row _=>fun b=>(row b).val)
  · intro row hr
    have hpass := (mem_filter.mp hr).2
    have hh := Fintype.mem_piFinset.mp
      ((passing_iff_pi hR a B h.val c pat false seed row).mpr hpass.1)
    have hl := Fintype.mem_piFinset.mp
      ((passing_iff_pi hR a B l.val c pat true seed row).mpr hpass.2)
    exact Fintype.mem_piFinset.mpr (fun b => mem_inter.mpr ⟨hh b,hl b⟩)
  · intro r _ s _ he
    funext b
    exact Fin.ext (congrFun he b)
  · intro v hv
    have hm (b : Fin g) := mem_inter.mp (Fintype.mem_piFinset.mp hv b)
    let row : RowTuple R := fun b=>⟨v b,bankPass_lt hR a B h.val c pat false seed b (hm b).1⟩
    refine ⟨row,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact ⟨(passing_iff_pi hR a B h.val c pat false seed row).mp
        (Fintype.mem_piFinset.mpr (fun b=>(hm b).1)),
      (passing_iff_pi hR a B l.val c pat true seed row).mp
        (Fintype.mem_piFinset.mpr (fun b=>(hm b).2))⟩

#print axioms slot_transport
#print axioms physical_slot_transport
#print axioms physical_pass_transport
#print axioms real_cap_le
#print axioms physical_direct_iff
#print axioms direct_ceiling_le
#print axioms rankToJoined
#print axioms sortedRankEquiv
#print axioms physical_counts_transport
#print axioms honest_menu
#print axioms physical_multiplicity
end
end GateB.Numerics.Statistical
