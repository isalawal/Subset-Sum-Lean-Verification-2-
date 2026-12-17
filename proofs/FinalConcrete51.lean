import CanonicalLocal51
import DirectInterval51
import DirectRouteBridge51
import PrefixMenuFields51

/-! Close the direct and menu obligations of the frozen candidate using
the existing direct executor and concrete pattern menus. The list test
below denotes the result of the sorted direct scan, not a proposed
quadratic-time implementation. The actual execution is direct_found51.
Alias-bad and acceptance remain input callbacks until their physical
packet and recovery correspondences have been established. -/
namespace Stage51.Probability.FinalConcrete
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Lock
open Stage49.Randomness Stage51.Composition
open Stage51.Probability BankTransport RowTransport Finset
open GateB.Numerics
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def directWeight {n : Nat} (x : Instance n) (u : List Nat) (i : Nat) : Nat :=
  if h : i<n then ConcretePrefix.tied x u ⟨i,h⟩ else 0

def flags (a : List Bool) (i : Nat) : Nat := (a.getD i false).toNat

def directSupport {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (side : Nat) : List Nat :=
  Stage48.supp (directWeights51 n (Stage49.RAM.middle n) side
    (directWeight x u) (flags a) n)

def directEval {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) : Bool :=
  (directSupport x u a 0).any (fun v =>
    (directSupport x u a 1).any (fun z =>
      decide (targets n*x.t ≤ v+z ∧ v+z < targets n*(x.t+1))))

private theorem any_true_of_member {α : Type} (p : α → Bool) (L : List α)
    (z : α) (hz : z∈L) (hp : p z=true) : L.any p=true := by
  induction L with
  | nil => simp at hz
  | cons y ys ih =>
    rcases List.mem_cons.mp hz with rfl|h
    · simp [List.any,hp]
    · have e := ih h
      simp [List.any,e]

/-- Each subset of chosen original indices is represented by the support
actually built by the direct loop. Repeated weights cause no difficulty. -/
private theorem subset_in_direct_support (n d side : Nat) (a flag : Nat → Nat)
    (k : Nat) (S : Finset (Fin n))
    (h : ∀ i∈S, i.val<k ∧ directPick51 n d side flag i.val) :
    (∑ i∈S, a i.val)∈Stage48.supp (directWeights51 n d side a flag k) := by
  induction k generalizing S with
  | zero =>
    have he : S=∅ := by
      ext i
      constructor
      · intro hi
        have hh := (h i hi).1
        omega
      · intro hi
        simp at hi
    subst S
    simp [directWeights51,Stage48.supp]
  | succ k ih =>
    by_cases hk : (∃ i : Fin n, i.val=k ∧ i∈S)
    · obtain ⟨i,hi,hiS⟩ := hk
      have hp : directPick51 n d side flag k := by
        rw [←hi]
        exact (h i hiS).2
      have ht : ∀ j∈S.erase i, j.val<k ∧ directPick51 n d side flag j.val := by
        intro j hj
        obtain ⟨hne,hjS⟩ := mem_erase.mp hj
        obtain ⟨hlt,hpick⟩ := h j hjS
        have hjne : j.val≠k := by
          intro he
          apply hne
          exact Fin.ext (he.trans hi.symm)
        exact ⟨by omega,hpick⟩
      have hm := ih (S.erase i) ht
      rw [directWeights51,if_pos hp,Stage48.step]
      refine Or.inr ⟨_,hm,?_⟩
      rw [←hi,add_comm,sum_erase_add _ _ hiS]
    · have ht : ∀ i∈S, i.val<k ∧ directPick51 n d side flag i.val := by
        intro i hi
        obtain ⟨hlt,hpick⟩ := h i hi
        have hne : i.val≠k := fun he => hk ⟨i,he,hi⟩
        exact ⟨by omega,hpick⟩
      have hm := ih S ht
      rw [directWeights51]
      split
      · exact (Stage48.step _ _ _).mpr (Or.inl hm)
      · exact hm

private theorem left_pick {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (ha : ConcretePrefix.cutGood x u a=true) (i : Fin n)
    (hi : i∈DirectInterval.leftIndices n a) :
    directPick51 n (Stage49.RAM.middle n) 0 (flags a) i.val := by
  obtain ⟨hlen,_,_⟩ := of_decide_eq_true ha
  have hA : MaskTransport.maskOf a⊆range (2*Stage49.RAM.middle n) := by
    simpa only [hlen] using MaskTransport.mask_range a
  change i∈univ.filter (fun j : Fin n =>
    j.val∈MaskTransport.maskOf a ∪ FrozenCharge.leftTail n) at hi
  have hm := (mem_filter.mp hi).2
  rcases mem_union.mp hm with h|h
  · have hsmall := mem_range.mp (hA h)
    have hf := (DirectRouteBridge.mask_getD51 a i.val).mp h
    simp only [directPick51,if_pos hsmall,flags,hf] <;> decide
  · change i.val∈Ico (2*Stage49.RAM.middle n) (n/2+Stage49.RAM.middle n) at h
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp h
    have hsmall : ¬ (i.val<2*Stage49.RAM.middle n) := by omega
    simp [directPick51,hsmall,hhi]

private theorem right_pick {n : Nat} (a : List Bool) (i : Fin n)
    (hi : i∈DirectInterval.rightIndices n a) :
    directPick51 n (Stage49.RAM.middle n) 1 (flags a) i.val := by
  change i∈univ.filter (fun j : Fin n =>
    j.val∈MaskTransport.opposite (Stage49.RAM.middle n) (MaskTransport.maskOf a) ∪
      FrozenCharge.rightTail n) at hi
  have hm := (mem_filter.mp hi).2
  rcases mem_union.mp hm with h|h
  · change i.val∈range (2*Stage49.RAM.middle n) \ MaskTransport.maskOf a at h
    obtain ⟨hr,hn⟩ := mem_sdiff.mp h
    have hsmall := mem_range.mp hr
    have hfalse : a.getD i.val false=false :=
      Bool.eq_false_iff.mpr (fun e=>hn ((DirectRouteBridge.mask_getD51 a i.val).mpr e))
    simp only [directPick51,if_pos hsmall,flags,hfalse] <;> decide
  · change i.val∈Ico (n/2+Stage49.RAM.middle n) n at h
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp h
    have hd : Stage49.RAM.middle n≤n/2 := by unfold Stage49.RAM.middle; omega
    have hsmall : ¬ (i.val<2*Stage49.RAM.middle n) := by omega
    have htail : ¬ (i.val<n/2+Stage49.RAM.middle n) := by omega
    simp [directPick51,hsmall,htail]

/-- Close the true direct leaf on every tie-good, cut-good history by a
witness in the actual two support lists. This is a semantic result; the
RAM time and Found certificate use the already verified direct scan. -/
theorem direct_eval_true {n : Nat} (x : Instance n) (u : List Nat)
    (hu : ConcretePrefix.tieGood x u=true) (a : List Bool)
    (ha : ConcretePrefix.cutGood x u a=true) : directEval x u a=true := by
  obtain ⟨S,hS,T,hT,lo,hi⟩ := DirectInterval.direct_interval_pair x u hu a ha
  let v := PrefixTransport.weight (ConcretePrefix.tied x u) S
  let z := PrefixTransport.weight (ConcretePrefix.tied x u) T
  have e (U : Finset (Fin n)) : (∑ i∈U, directWeight x u i.val)=
      PrefixTransport.weight (ConcretePrefix.tied x u) U := by
    unfold PrefixTransport.weight
    apply sum_congr rfl
    intro i _
    simp [directWeight,i.isLt]
  have hv : v∈directSupport x u a 0 := by
    unfold v directSupport
    rw [←e S]
    exact subset_in_direct_support n (Stage49.RAM.middle n) 0 (directWeight x u)
      (flags a) n S (fun i hi=>⟨i.isLt,left_pick x u a ha i (hS hi)⟩)
  have hz : z∈directSupport x u a 1 := by
    unfold z directSupport
    rw [←e T]
    exact subset_in_direct_support n (Stage49.RAM.middle n) 1 (directWeight x u)
      (flags a) n T (fun i hi=>⟨i.isLt,right_pick a i (hT hi)⟩)
  unfold directEval
  apply any_true_of_member _ _ v hv
  exact any_true_of_member _ _ z hz (decide_eq_true ⟨lo,hi⟩)

theorem direct_route_true {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (b : Bool) (hu : ConcretePrefix.tieGood x u=true)
    (ha : ConcretePrefix.cutGood x u a=true)
    (h : ConcretePrefix.actualRoute x (directEval x) u a=.inl b) : b=true := by
  unfold ConcretePrefix.actualRoute at h
  split at h
  · exact (Sum.inl.inj h).symm.trans (direct_eval_true x u hu a ha)
  · contradiction

/-- Physical Found on the same original tape when the concrete route
takes the direct arm. No hypothesis about alias success occurs here. -/
theorem direct_route_found {n : Nat} (x : Instance n) (aliasCode : List Instr)
    (m ρ : Memory x) (hg : Stage49.Bounds.guarded n x.bits) (hy : x.yes)
    (hs : Seal x m (Stage49.Bounds.ticks n)) (hc : Copied x m)
    (b : Bool)
    (h : ConcretePrefix.actualRoute x (directEval x)
      (tieList ρ (2^tieLog n) n 0)
      (splitMask ρ (2*Stage49.RAM.middle n) (Stage49.RAM.middle n) n)=.inl b) :
    Found (Stage50.Path.source (directRoutedMiddle aliasCode)) x m ρ := by
  have hd : ConcretePrefix.isDirect x (tieList ρ (2^tieLog n) n 0)
      (splitMask ρ (2*Stage49.RAM.middle n) (Stage49.RAM.middle n) n) := by
    unfold ConcretePrefix.actualRoute at h
    split at h
    · assumption
    · contradiction
  exact direct_found51 aliasCode ρ m hg hy hs hc (2^tieLog n)
    (DirectRouteBridge.canonical_ceiling51 (by have := hg.1; omega))
    ((DirectRouteBridge.direct_event51 x ρ).mp hd)

/-- Frozen pattern menus, in the existing ordered numerical history.
The unresolved alias failure and acceptance functions are not given
any correctness or probability assumptions for the resource proof. -/
def patterns {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (aliasBad : List Nat → List Bool → Nat → List Nat → List Draw → Bool)
    (u : List Nat) (a : List Bool) (P : Nat) (phase : List Nat)
    (bank : List Draw) : Option (List PatternSpec) :=
  match ConcretePrefix.actualRoute x (directEval x) u a with
  | .inl _ => none
  | .inr q => if hp : 0<P then
      if overflow (ConcreteCell.rowCost x u a q) (workCut n) P bank ||
          aliasBad u a P phase bank then none
      else
        letI : NeZero P := ⟨hp.ne'⟩
        some (physicalPatternSpecs hn (ConcretePrefix.tied x u)
          (fun i=>residueNat P (phase.getD i.val 0)))
    else none

def candidate {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (aliasBad : List Nat → List Bool → Nat → List Nat → List Draw → Bool)
    (accept : List Nat → List Bool → Nat → List (List Nat) → List RowHistory → Bool) :
    CandidateSpec :=
  ⟨ConcretePrefix.actualRoute x (directEval x),patterns x hn aliasBad,accept⟩

/-- All seven fields of MenuBounds for the concrete menu generator.
The bound includes rejected, empty and zero-cardinality menus. -/
theorem menus {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (aliasBad : List Nat → List Bool → Nat → List Nat → List Draw → Bool)
    (accept : List Nat → List Bool → Nat → List (List Nat) → List RowHistory → Bool) :
    MenuBounds n (2^tieLog n) (wordLength n x.bits) (2^(2*(n+x.bits)))
      (rowTrials n (2^((n+1)/2-digits n))) (frozenJ n) (n*frozenZ n)
      (2^digits n) (candidate x hn aliasBad accept) := by
  obtain ⟨hB,hBR,hC⟩ := ConcretePrefix.tie_cut_menu_room51 (b:=x.bits) hn
  obtain ⟨hP,hPR⟩ := ConcretePrefix.prime_phase_menu_room51 (b:=x.bits) hn
  refine ⟨hB,hBR,hC,hP,hPR,?_,?_⟩
  · intro u a q h
    exact ConcretePrefix.route_trials x hn (directEval x) u a q h
  · intro u a P phase bank ss h
    change patterns x hn aliasBad u a P phase bank=some ss at h
    unfold patterns at h
    cases hr : ConcretePrefix.actualRoute x (directEval x) u a with
    | inl b => simp only [hr] at h; contradiction
    | inr q =>
      simp only [hr] at h
      by_cases hp : 0<P
      · simp only [dif_pos hp] at h
        by_cases hb : (overflow (ConcreteCell.rowCost x u a q) (workCut n) P bank ||
            aliasBad u a P phase bank)=true
        · simp only [hb,if_true] at h
          contradiction
        · simp only [if_neg hb] at h
          letI : NeZero P := ⟨hp.ne'⟩
          have he : physicalPatternSpecs hn (ConcretePrefix.tied x u)
              (fun i=>residueNat P (phase.getD i.val 0))=ss := Option.some.inj h
          subst ss
          obtain ⟨hl,hm⟩ := physicalPatternMenus_bound hn (ConcretePrefix.tied x u)
            (fun i=>residueNat P (phase.getD i.val 0)) (wordLength n x.bits) x.bits
          refine ⟨hl,?_⟩
          intro p hmem
          obtain ⟨ho,hs,hd,hrank⟩ := hm p hmem
          refine ⟨ho,hs,hd,?_⟩
          intro xs d direct hmenu hdpos
          exact (hrank xs d direct hmenu).resolve_left (ne_of_gt hdpos)
      · simp only [dif_neg hp] at h
        contradiction

#print axioms direct_eval_true
#print axioms direct_route_true
#print axioms direct_route_found
#print axioms menus
end
end Stage51.Probability.FinalConcrete
