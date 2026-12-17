import FinalAliasLaw51
import RecoveryTransport51

/-! Consolidated numerical dictionary denotation and signed witness recovery.
The checksum statistical transport and literal fixed-program realization
are separate obligations; neither is asserted by these theorems. -/
namespace GateB.Numerics.FinalIntegration
open Finset Stage48
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- Arbitrary test of the selected key, retaining every indexed mask.
def testSum {K : Type*} [AddCommGroup K] (q : Nat) (p : Int)
    (L : List (K × Int)) (F : K → ℂ) : ℂ :=
  ((aliasTerms q p L).map (fun t => t.ideal * F t.key)).sum

private theorem testAdvance {K : Type*} [AddCommGroup K] (w : K) (a : IPair)
    (b : ℂ) (T : List (AliasTerm K)) (F : K → ℂ) :
    ((T.map (advanceTerm w a b)).map (fun t => t.ideal * F t.key)).sum =
      b * (T.map (fun t => t.ideal * F (t.key+w))).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,mul_add]
    change (b*t.ideal)*F (t.key+w)+_ = b*(t.ideal*F (t.key+w))+_
    rw [mul_assoc]

theorem testSum_cons {K : Type*} [AddCommGroup K] (q : Nat) (p : Int)
    (a : K × Int) (L : List (K × Int)) (F : K → ℂ) :
    testSum q p (a::L) F = testSum q p L F +
      unitChar a.2 p * testSum q p L (fun k => F (k+a.1)) := by
  unfold testSum
  simp only [aliasTerms,List.map_append,List.sum_append,testAdvance,one_mul,add_zero]

theorem selected_test {K : Type*} [AddCommGroup K] [DecidableEq K]
    (q : Nat) (p : Int) (L : List (K × Int)) (D : Finset K) :
    idealSelected D (aliasTerms q p L) =
    testSum q p L (fun k => if k∈D then 1 else 0) := by
  unfold idealSelected testSum
  congr 1
  apply List.map_congr_left
  intro t _
  by_cases h : t.key∈D <;> simp [h]

theorem unit_char {P : Nat} [NeZero P] (x : Fin P) :
    unitChar (x.val:Int) (P:Int) = Reduction.char x := by
  rw [unitChar_eq_phaseRoot,residue_angle]
  unfold phaseRoot Reduction.char Stage47.angleAt Stage46.node
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- Denotation of a prefix over indexed items with an arbitrary suffix.
Induction uses a disjoint singleton split, so coincident weights do not
collapse masks. This enumeration is proof-only. -/
theorem test_prefix {K : Type*} [AddCommGroup K] {n P : Nat} [NeZero P]
    (q : Nat) (L : List (Fin n)) (hL : L.Nodup)
    (w : Fin n → K) (v : Reduction.Phase P n)
    (R : List (K × Int)) (F : K → ℂ) :
    testSum q P (L.map (fun i => (w i,((v i).val:Int))) ++ R) F =
    ∑ S∈L.toFinset.powerset, Reduction.phase v S *
      testSum q P R (fun k => F (k+∑ i∈S,w i)) := by
  induction L generalizing F with
  | nil =>
    simp [Reduction.phase,Reduction.char_zero]
  | cons i L ih =>
    have hi : i ∉ L := (List.nodup_cons.mp hL).1
    have hn : L.Nodup := (List.nodup_cons.mp hL).2
    have hf : i∉L.toFinset := by simpa using hi
    have hd : Disjoint ({i}:Finset (Fin n)) L.toFinset := by simpa using hf
    simp only [List.map_cons,List.cons_append,testSum_cons,unit_char]
    have e : (i::L).toFinset = {i} ∪ L.toFinset := by
      ext j; simp
    rw [e,Reduction.separate hd,ih (hL:=hn) (F:=F),ih (hL:=hn) (F:=fun k=>F (k+w i))]
    have hp : ({i}:Finset (Fin n)).powerset = {∅,{i}} := by
      ext S
      simp only [mem_powerset,mem_insert,mem_singleton]
      constructor
      · intro hs
        by_cases hh : i∈S
        · right
          ext j
          constructor
          · exact fun hj=>hs hj
          · intro hj; rw [mem_singleton.mp hj]; exact hh
        · left
          ext j
          have hj' : ¬j∈S := fun hj => hh ((mem_singleton.mp (hs hj)) ▸ hj)
          simp [hj']
      · rintro (rfl|rfl) <;> simp
    rw [hp,sum_insert (show (∅ : Finset (Fin n)) ∉ ({({i}:Finset (Fin n))}:Finset (Finset (Fin n))) by simp),sum_singleton,mul_sum]
    congr 1
    · simp [Reduction.phase,Reduction.char_zero]
    · apply sum_congr rfl
      intro S hS
      have hdi : Disjoint ({i}:Finset (Fin n)) S :=
        Disjoint.mono_right (mem_powerset.mp hS) hd
      rw [Reduction.phase_union v hdi,sum_union hdi]
      simp only [sum_singleton,Reduction.phase]
      rw [mul_assoc]
      have he : (fun k=>F (k+(w i+∑ j∈S,w j))) =
          (fun k=>F ((k+∑ j∈S,w j)+w i)) := by
        funext k
        congr 1
        ac_rfl
      rw [he]

/-- A prefix may be compressed by the exact historical key support.
The map is additive, including the UNREDUCED residue sum. -/
theorem test_group {K : Type*} [AddCommGroup K] {n P : Nat} [NeZero P]
    (q : Nat) (A : Finset (Fin n)) (c : Fin n→Nat) (v : Reduction.Phase P n)
    (f : Reduction.Key →+ K) (R : List (K×Int)) (F : K→ℂ) :
    testSum q P ((A.sort (·≤·)).map (fun i=> (f (c i,c i%P),((v i).val:Int))) ++ R) F =
    ∑ j∈Reduction.support P c A, Reduction.packet c v A j *
      testSum q P R (fun k=>F (k+f j)) := by
  have hs : (A.sort (·≤·)).Nodup := Finset.sort_nodup _ _
  rw [test_prefix q _ hs]
  have e : (A.sort (·≤·)).toFinset=A := by ext i; simp
  rw [e,Reduction.compress]
  apply sum_congr rfl
  intro S _
  have keySum (U : Finset (Fin n)) :
      (∑ i∈U, (c i,c i%P)) = Reduction.key P c U := by
    induction U using Finset.induction_on with
    | empty => simp [Reduction.key,Reduction.weight] <;> rfl
    | @insert i U hi ih =>
      rw [sum_insert hi,ih]
      simp [Reduction.key,Reduction.weight,sum_insert hi,Prod.mk_add_mk]
  have hk : (∑ i∈S, f (c i,c i%P)) = f (Reduction.key P c S) := by
    rw [←map_sum,keySum]
  rw [hk]

def injectA : Reduction.Key →+ AliasName where
  toFun a := (((a.1:Int),(a.2:Int)),0,0,0)
  map_zero' := rfl
  map_add' := by intro a b; apply Prod.ext <;> simp <;> rfl

def injectB : Reduction.Key →+ AliasName where
  toFun a := (0,((a.1:Int),(a.2:Int)),0,0)
  map_zero' := rfl
  map_add' := by intro a b; ext <;> simp

def injectL : Reduction.Key →+ AliasName where
  toFun a := (0,0,((a.1:Int),(a.2:Int)),0)
  map_zero' := rfl
  map_add' := by intro a b; ext <;> simp

def injectR : Reduction.Key →+ AliasName where
  toFun a := (0,0,0,((a.1:Int),(a.2:Int)))
  map_zero' := rfl
  map_add' := by intro a b; ext <;> simp

private def groupOf {n : Nat} (cut : List Bool) (i : Fin n) : Fin 4 :=
  if i.val<2*Stage49.RAM.middle n then
    if cut.getD i.val false then 0 else 1
  else if i.val<n/2+Stage49.RAM.middle n then 2 else 3

private def group {n : Nat} (cut : List Bool) (b : Fin 4) : Finset (Fin n) :=
  univ.filter (fun i => groupOf cut i=b)

/-- The actual numerical groups are the exact historical index sets. -/
theorem groups_eq {n : Nat} (c : Fin n→Nat) (P k : Nat) (cut : List Bool)
    (hcut : Stage51.Probability.MaskTransport.maskOf cut ∈
      SmallLayer.Cube.exactLayer (2*Stage49.RAM.middle n) (Stage49.RAM.middle n)) :
    let z := Stage49.Physical.instanceOf c P (Stage49.RAM.middle n) k
      (Stage51.Probability.MaskTransport.maskOf cut)
    group (n:=n) cut 0=Stage49.Physical.finite n z.A ∧
    group (n:=n) cut 1=Stage49.Physical.finite n z.coreB ∧
    group (n:=n) cut 2=Stage49.Physical.finite n z.left ∧
    group (n:=n) cut 3=Stage49.Physical.finite n z.right := by
  dsimp only
  have hmem (i : Fin n) (h : i.val ∈ Stage51.Probability.MaskTransport.maskOf cut) :
      i.val<2*Stage49.RAM.middle n := mem_range.mp ((mem_powersetCard.mp hcut).1 h)
  have hmid : 2*Stage49.RAM.middle n ≤ n := by
    unfold Stage49.RAM.middle
    omega
  -- First prove the four scalar classification equivalences. No rewriting
  -- under Finset membership, no speculative tactics or cascading cases.
  have classify (i : Fin n) :
      (groupOf cut i=0 ↔ cut.getD i.val false=true) ∧
      (groupOf cut i=1 ↔ i.val<2*Stage49.RAM.middle n ∧
        ¬ (cut.getD i.val false = true)) ∧
      (groupOf cut i=2 ↔ 2*Stage49.RAM.middle n ≤ i.val ∧
        i.val<n/2+Stage49.RAM.middle n) ∧
      (groupOf cut i=3 ↔ n/2+Stage49.RAM.middle n ≤ i.val ∧ i.val<n) := by
    have hm (h : cut.getD i.val false=true) : i.val<2*Stage49.RAM.middle n :=
      hmem i ((Stage51.Probability.DirectRouteBridge.mask_getD51 cut i.val).mpr h)
    have hn := i.isLt
    by_cases hc : i.val<2*Stage49.RAM.middle n
    · have hnl : ¬ (2 * Stage49.RAM.middle n ≤ i.val) := by omega
      have ht : i.val<n/2+Stage49.RAM.middle n := by omega
      have hnr : ¬ (n / 2 + Stage49.RAM.middle n ≤ i.val) := by omega
      by_cases hb : cut.getD i.val false=true
      · have hg : groupOf cut i=0 := by
          unfold groupOf
          rw [if_pos hc,if_pos hb]
        simp only [hg,hb,hc,hnl,ht,hnr,hn] <;> decide
      · have hg : groupOf cut i=1 := by
          unfold groupOf
          rw [if_pos hc,if_neg hb]
        simp only [hg,hb,hc,hnl,ht,hnr,hn] <;> decide
    · have hb : ¬ (cut.getD i.val false = true) := fun h => hc (hm h)
      have hl : 2*Stage49.RAM.middle n ≤ i.val := by omega
      by_cases ht : i.val<n/2+Stage49.RAM.middle n
      · have hnr : ¬ (n / 2 + Stage49.RAM.middle n ≤ i.val) := by omega
        have hg : groupOf cut i=2 := by
          unfold groupOf
          rw [if_neg hc,if_pos ht]
        simp only [hg,hb,hc,hl,ht,hnr,hn] <;> decide
      · have hr : n/2+Stage49.RAM.middle n ≤ i.val := by omega
        have hg : groupOf cut i=3 := by
          unfold groupOf
          rw [if_neg hc,if_neg ht]
        simp only [hg,hb,hc,hl,ht,hr,hn] <;> decide
  -- Then transport each scalar classification to its exact index set.
  refine ⟨?_,?_,?_,?_⟩
  · apply Finset.ext
    intro i
    unfold group Stage49.Physical.finite
    simp only [mem_filter,mem_univ,true_and]
    change groupOf cut i=0 ↔ i.val ∈ Stage51.Probability.MaskTransport.maskOf cut
    exact (classify i).1.trans (Stage51.Probability.DirectRouteBridge.mask_getD51 cut i.val).symm
  · apply Finset.ext
    intro i
    unfold group Stage49.Physical.finite
    simp only [mem_filter,mem_univ,true_and]
    change groupOf cut i=1 ↔ i.val ∈
      range (2*Stage49.RAM.middle n) \ Stage51.Probability.MaskTransport.maskOf cut
    rw [mem_sdiff,mem_range,Stage51.Probability.DirectRouteBridge.mask_getD51]
    exact (classify i).2.1
  · apply Finset.ext
    intro i
    unfold group Stage49.Physical.finite
    simp only [mem_filter,mem_univ,true_and]
    change groupOf cut i=2 ↔ i.val ∈
      Ico (2*Stage49.RAM.middle n) (n/2+Stage49.RAM.middle n)
    rw [mem_Ico]
    exact (classify i).2.2.1
  · apply Finset.ext
    intro i
    unfold group Stage49.Physical.finite
    simp only [mem_filter,mem_univ,true_and]
    change groupOf cut i=3 ↔ i.val ∈
      Ico (n/2+Stage49.RAM.middle n) n
    rw [mem_Ico]
    exact (classify i).2.2.2


/-- Expand the physical four-map ideal and re-compress it by the
historical four keys. The arbitrary selected set is exactly the one
consumed by the numerical packet. -/
theorem physical_ideal_evaluate {n P : Nat} [NeZero P]
    (c : Fin n→Nat) (v : Reduction.Phase P n) (k : Nat) (cut : List Bool)
    (hcut : Stage51.Probability.MaskTransport.maskOf cut ∈
      SmallLayer.Cube.exactLayer (2*Stage49.RAM.middle n) (Stage49.RAM.middle n))
    (D : Finset Stage49.Physical.Name) :
    physicalAliasIdeal c v cut (D.image Stage51.Probability.FinalAlias.nameTuple) =
      Stage49.Physical.evaluate
        (Stage49.Physical.instanceOf c P (Stage49.RAM.middle n) k
          (Stage51.Probability.MaskTransport.maskOf cut)) c v D := by
  let A := group (n:=n) cut 0
  let B := group (n:=n) cut 1
  let L := group (n:=n) cut 2
  let R := group (n:=n) cut 3
  let items (S : Finset (Fin n)) := (S.sort (·≤·)).map
    (fun i => (((c i:Int),((c i%P:Nat):Int)),((v i).val:Int)))
  let F : AliasName→ℂ := fun j => if j∈D.image Stage51.Probability.FinalAlias.nameTuple then 1 else 0
  change idealSelected (D.image Stage51.Probability.FinalAlias.nameTuple)
    (aliasTerms (8*n+32) P (fourItems (items A) (items B) (items L) (items R))) = _
  rw [selected_test]
  change testSum (8*n+32) P (fourItems (items A) (items B) (items L) (items R)) F=_
  have hlist :
      fourItems (items A) (items B) (items L) (items R) =
        (A.sort (·≤·)).map (fun i=>(injectA (c i,c i%P),((v i).val:Int))) ++
        ((B.sort (·≤·)).map (fun i=>(injectB (c i,c i%P),((v i).val:Int))) ++
        ((L.sort (·≤·)).map (fun i=>(injectL (c i,c i%P),((v i).val:Int))) ++
        (R.sort (·≤·)).map (fun i=>(injectR (c i,c i%P),((v i).val:Int))))) := by
    -- Unfold the existing (private) concatenation using definitional equality.
    let J (X Y : Type) [Zero X] [Zero Y] (l : List (X×Int)) (r : List (Y×Int)) :=
      l.map (fun x=>((x.1,(0:Y)),x.2)) ++ r.map (fun x=>(((0:X),x.1),x.2))
    change J _ _ (items A) (J _ _ (items B) (J _ _ (items L) (items R))) = _
    simp [J,items,List.map_append,List.map_map,Function.comp_def,injectA,injectB,injectL,injectR] <;> rfl
  rw [hlist,test_group (8*n+32) A c v injectA]
  simp_rw [test_group (8*n+32) B c v injectB,test_group (8*n+32) L c v injectL]
  -- The terminal group has an empty suffix.
  have hlast (G : AliasName→ℂ) :
      testSum (8*n+32) P ((R.sort (·≤·)).map
        (fun i=>(injectR (c i,c i%P),((v i).val:Int)))) G =
      ∑ r∈Reduction.support P c R, Reduction.packet c v R r * G (injectR r) := by
    have h := test_group (8*n+32) R c v injectR [] G
    simpa [testSum,aliasTerms] using h
  simp_rw [hlast]
  obtain ⟨hA,hB,hL,hR⟩ := groups_eq c P k cut hcut
  unfold Stage49.Physical.evaluate
  rw [←hA,←hB,←hL,←hR]
  apply sum_congr rfl
  intro a _
  congr 1
  apply sum_congr rfl
  intro b _
  congr 1
  apply sum_congr rfl
  intro l _
  congr 1
  apply sum_congr rfl
  intro r _
  congr 1
  have hkey : injectR r+injectL l+injectB b+injectA a =
      Stage51.Probability.FinalAlias.nameTuple (Stage49.Physical.classKey a b l r) := by
    ext <;> simp [injectA,injectB,injectL,injectR,Stage51.Probability.FinalAlias.nameTuple,
      Stage49.Physical.classKey,Stage49.Physical.liftKey]
  rw [hkey]
  unfold F
  have he : Stage51.Probability.FinalAlias.nameTuple (Stage49.Physical.classKey a b l r) ∈
      D.image Stage51.Probability.FinalAlias.nameTuple ↔ Stage49.Physical.classKey a b l r ∈ D := by
    constructor
    · intro h
      obtain ⟨d,hd,hh⟩ := mem_image.mp h
      exact Stage51.Probability.FinalAlias.nameTuple_injective hh ▸ hd
    · intro h; exact mem_image.mpr ⟨_,h,rfl⟩
  by_cases hd : Stage49.Physical.classKey a b l r ∈ D
  · rw [if_pos (he.mpr hd),if_pos hd]
  · have hn : ¬ Stage51.Probability.FinalAlias.nameTuple
        (Stage49.Physical.classKey a b l r) ∈ D.image Stage51.Probability.FinalAlias.nameTuple :=
      fun h => hd (he.mp h)
    rw [if_neg hn,if_neg hd]

#print axioms test_prefix
#print axioms test_group
#print axioms physical_ideal_evaluate
end
end GateB.Numerics.FinalIntegration

namespace Stage51.Probability.FinalNumericalRecovery
open BigOSpeedrun.SubsetSum Stage49.Randomness Finset
open GateB.Numerics GateB.Numerics.FinalIntegration
open Stage51.Probability.RecoveryTransport
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem alias_ideal_exact {n P : Nat} [NeZero P] (x : Instance n)
    (u : List Nat) (a : List Bool) (ha : ConcretePrefix.cutGood x u a=true)
    (ps : List Nat) (b : List BankTransport.Draw)
    (hb : FinalAlias.aliasBad x u a P ps b=false)
    (v : Phase P n) (j : Fin (targets n)) :
    physicalAliasIdeal (ConcretePrefix.tied x u) v a
      (FinalAlias.coveredNames x u a P b j) =
    Stage48.Reduction.aliases (ConcretePrefix.tied x u) v (FinalAlias.target x j) := by
  unfold FinalAlias.coveredNames
  rw [physical_ideal_evaluate _ _ (5981*Stage49.RAM.middle n/2000000) _ (FinalAlias.cut_layer x u a ha)]
  exact FinalAlias.covered_packet_exact x u a ha ps b hb v j

/-- Numerical residual really has alias minus Fourier orientation.
This guarantee uses the actual dyadic bound and exact Fourier
cancellation. The independent statistical checksum premise is explicit. -/
theorem residual_accuracy {n P : Nat} [NeZero P] (hn : 2^256≤n)
    (x : Instance n) (u : List Nat) (a : List Bool)
    (ha : ConcretePrefix.cutGood x u a=true) (ps : List Nat) (b : List BankTransport.Draw)
    (hb : FinalAlias.aliasBad x u a P ps b=false)
    (v : Phase P n) (history : PatternMenu (frozenG n)→PatternHistory)
    (j : Fin (targets n))
    (hstat : ‖physicalChecksumIdeal hn (ConcretePrefix.tied x u) v history
        (FinalAlias.target x j) -
      Stage48.Reduction.fourier (ConcretePrefix.tied x u) v (FinalAlias.target x j)‖≤1/16) :
    ‖decodeQ (8*n+32) (physicalResidualPacket hn (ConcretePrefix.tied x u) v a
      (FinalAlias.coveredNames x u a P b j) history (FinalAlias.target x j)) +
      truth (ConcretePrefix.tied x u) v (FinalAlias.target x j)‖≤3/16 := by
  let c := ConcretePrefix.tied x u
  let t := FinalAlias.target x j
  let D := FinalAlias.coveredNames x u a P b j
  let z := decodeQ (8*n+32) (physicalResidualPacket hn c v a D history t)
  let I := physicalResidualIdeal hn c v a D history t
  have hnum : ‖z-I‖≤1/(2:ℝ)^30 := physicalResidualPacket_accuracy hn c v a D history t
  have hc : Stage48.Reduction.fourier c v t-Stage48.Reduction.aliases c v t=truth c v t := by
    exact Stage48.Reduction.cancel c v t
  have hI : I+truth c v t=Stage48.Reduction.fourier c v t-
      physicalChecksumIdeal hn c v history t := by
    dsimp only [I]
    rw [physicalResidualIdeal,alias_ideal_exact x u a ha ps b hb v j,←hc]
    ring
  change ‖z+truth c v t‖≤3/16
  rw [show z+truth c v t=(z-I)+(I+truth c v t) by ring,hI]
  refine (norm_add_le _ _).trans ?_
  have hstat' : ‖Stage48.Reduction.fourier c v t-
      physicalChecksumIdeal hn c v history t‖≤1/16 := by
    rw [←norm_neg (Stage48.Reduction.fourier c v t-physicalChecksumIdeal hn c v history t),neg_sub]
    exact hstat
  norm_num at hnum
  linarith only [hnum,hstat']

theorem bit_neg (z : ℂ) : bit (-z) ↔ bit z := by
  simp [bit,Complex.neg_re,Complex.neg_im,abs_neg]

/-- The wrapped integer threshold is sign-invariant. No sign reversal
instruction or new RAM operation is introduced by the proof. -/
theorem signed_recover {n P : Nat} [NeZero P] (x : Instance n)
    (u : List Nat) (hu : ConcretePrefix.tieGood x u=true) (hP : 2≤P)
    (v : Phase P n) (d : Stage50.Wire.Signal n (targets n))
    (ok : ∀ j i, ‖evaluate d j i+truth (ConcretePrefix.tied x u) (probe v i)
      (targets n*x.t+j.val)‖≤3/16) :
    Stage50.Wire.hit x.a x.t (Stage50.Wire.wrap d) := by
  obtain ⟨S,hs,j,he⟩ := isolated_signal x u hu v
  have h (i : Option (Fin n)) : ‖evaluate d j i+phase (probe v i) S‖≤3/16 := by
    rw [←he i]
    exact ok j i
  have hw (i : Option (Fin n)) :
      evaluate (Stage50.Wire.wrap d) j i=evaluate d j i := by
    apply wrap_same
    have hp : ‖phase (probe v i) S‖=1 := by rw [phase,norm_character]
    have hh := norm_sub_le (evaluate d j i+phase (probe v i) S) (phase (probe v i) S)
    rw [add_sub_cancel_right] at hh
    linarith only [hh,hp,h i]
  let f (i : Option (Fin n)) := -evaluate (Stage50.Wire.wrap d) j i
  have hf (i : Option (Fin n)) : ‖f i-phase (probe v i) S‖≤3/16 := by
    rw [show f i-phase (probe v i) S=-(evaluate (Stage50.Wire.wrap d) j i+
      phase (probe v i) S) by dsimp [f]; ring,norm_neg,hw]
    exact h i
  have hm : univ.filter (fun i => bit (evaluate (Stage50.Wire.wrap d) j (some i)-
      evaluate (Stage50.Wire.wrap d) j none))=S := by
    ext i
    rw [mem_filter,and_iff_right (mem_univ _)]
    have hbit := decode_bits hP v S f hf i
    rw [show f (some i)-f none=-(evaluate (Stage50.Wire.wrap d) j (some i)-
      evaluate (Stage50.Wire.wrap d) j none) by dsimp [f]; ring,bit_neg] at hbit
    exact hbit
  exact ⟨j,by rw [value_mask,hm,hs]⟩

/-- Signal assembled from each actual bank and numerical history, with
the same base phase and its n coordinate half-turns. -/
def physicalSignal {n P : Nat} [NeZero P] (hn : 2^256≤n) (x : Instance n)
    (u : List Nat) (a : List Bool) (v : Phase P n)
    (banks : Option (Fin n)→List BankTransport.Draw)
    (histories : Option (Fin n)→PatternMenu (frozenG n)→PatternHistory) :
      Stage50.Wire.Signal n (targets n) :=
  fun j i => physicalResidualPacket hn (ConcretePrefix.tied x u) (probe v i) a
    (FinalAlias.coveredNames x u a P (banks i) j) (histories i) (FinalAlias.target x j)

/-- Actual residual packets suffice for witness recovery on the
statistically good histories. The same-tape law and actual RAM emission
are not assumed or concluded by this deterministic theorem. -/
theorem physical_recover {n P : Nat} [NeZero P] (hn : 2^256≤n)
    (x : Instance n) (u : List Nat) (hu : ConcretePrefix.tieGood x u=true)
    (a : List Bool) (ha : ConcretePrefix.cutGood x u a=true) (hP : 2≤P)
    (v : Phase P n) (banks : Option (Fin n)→List BankTransport.Draw)
    (histories : Option (Fin n)→PatternMenu (frozenG n)→PatternHistory)
    (hb : ∀ i, FinalAlias.aliasBad x u a P [] (banks i)=false)
    (hstat : ∀ i j, ‖physicalChecksumIdeal hn (ConcretePrefix.tied x u) (probe v i)
        (histories i) (FinalAlias.target x j) -
      Stage48.Reduction.fourier (ConcretePrefix.tied x u) (probe v i)
        (FinalAlias.target x j)‖≤1/16) :
    Stage50.Wire.hit x.a x.t (Stage50.Wire.wrap (physicalSignal hn x u a v banks histories)) := by
  apply signed_recover x u hu hP v
  intro j i
  have he (z : IPair) : point n z=decodeQ (8*n+32) z := by
    unfold point Stage50.Wire.scale decodeQ
    push_cast
    rfl
  unfold evaluate physicalSignal
  rw [he]
  exact residual_accuracy hn x u a ha [] (banks i) (hb i) (probe v i) (histories i) j (hstat i j)

#print axioms alias_ideal_exact
#print axioms residual_accuracy
#print axioms signed_recover
#print axioms physical_recover
end
end Stage51.Probability.FinalNumericalRecovery
