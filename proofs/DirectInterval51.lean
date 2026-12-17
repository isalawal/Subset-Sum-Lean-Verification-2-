import FrozenCharge51

/-! Direct branch: interval existence and soundness for the actual
original-index cut and one-based tie weights. This feeds the already
audited DirectScan51.direct_scan_trace; no assumption of a YES oracle.
Candidate source; needs official-pin replay and the physical mask trace. -/
namespace Stage51.Probability.DirectInterval
open BigOSpeedrun.SubsetSum Stage49.Randomness ConcretePrefix PrefixTransport Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def leftIndices (n : Nat) (a : List Bool) : Finset (Fin n) :=
  univ.filter (fun i => i.val∈MaskTransport.maskOf a ∪ FrozenCharge.leftTail n)
def rightIndices (n : Nat) (a : List Bool) : Finset (Fin n) :=
  univ.filter (fun i => i.val∈MaskTransport.opposite (Stage49.RAM.middle n)
      (MaskTransport.maskOf a) ∪ FrozenCharge.rightTail n)

/-- The actual cut flags and the two contiguous tails partition every
original index exactly once. -/
theorem partition {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool)
    (ha : cutGood x u a=true) :
    rightIndices n a=univ\leftIndices n a := by
  obtain ⟨hl,_,_⟩ := of_decide_eq_true ha
  have hm : Stage49.RAM.middle n≤n/2 := by unfold Stage49.RAM.middle; omega
  have hA : MaskTransport.maskOf a⊆range (2*Stage49.RAM.middle n) := by
    simpa only [hl] using MaskTransport.mask_range a
  ext i
  have hi := i.isLt
  have h := fun hmem : i.val∈MaskTransport.maskOf a => mem_range.mp (hA hmem)
  simp only [rightIndices,leftIndices,mem_filter,mem_univ,true_and,mem_sdiff,
    MaskTransport.opposite,mem_union,mem_range,FrozenCharge.leftTail,
    FrozenCharge.rightTail,Finset.mem_Ico]
  by_cases hiA : i.val∈MaskTransport.maskOf a
  · have hsmall := h hiA
    simp [hiA] <;> omega
  · simp [hiA] <;> omega

theorem tie_total_lt {n : Nat} (v : TieVector n (2^tieLog n)) (S : Finset (Fin n)) :
    cost v S<targets n := by
  have h : cost v S≤S.card*2^tieLog n := by
    unfold cost
    calc
      _≤∑ _i∈S,2^tieLog n := sum_le_sum fun i _ => (v i).isLt
      _=_ := by simp
  have hc : S.card≤n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  unfold targets
  exact (Nat.lt_succ_of_le (h.trans (Nat.mul_le_mul_right _ hc))).trans_eq (by omega)

theorem encode_sum {n : Nat} (x : Instance n) (v : TieVector n (2^tieLog n))
    (S : Finset (Fin n)) :
    weight (tied x (tieValues v)) S=targets n*weight x.a S+cost v S := by
  unfold weight cost tied
  simp only [tie_get,sum_add_distrib,←mul_sum]

/-- An interval hit is always an original-index witness, including
repeated original values and arbitrary tie collisions. -/
theorem encoded_interval_iff {n : Nat} (x : Instance n)
    (v : TieVector n (2^tieLog n)) (S : Finset (Fin n)) :
    (targets n*x.t≤weight (tied x (tieValues v)) S ∧
      weight (tied x (tieValues v)) S<targets n*(x.t+1)) ↔ weight x.a S=x.t := by
  rw [encode_sum]
  have hc := tie_total_lt v S
  constructor
  · rintro ⟨lo,hi⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hmul := Nat.mul_le_mul_left (targets n) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hmul
      omega
    · have hmul := Nat.mul_le_mul_left (targets n) (Nat.succ_le_of_lt h)
      change targets n*(x.t+1)≤targets n*weight x.a S at hmul
      omega
  · intro he
    rw [he,Nat.mul_add,Nat.mul_one]
    omega

/-- Existence of a hit in the full direct scan rectangle, using the
same transformed weights and the actual disjoint original-index halves. -/
theorem direct_interval_pair {n : Nat} (x : Instance n) (u : List Nat)
    (hu : tieGood x u=true) (a : List Bool) (ha : cutGood x u a=true) :
    ∃ S ⊆ leftIndices n a, ∃ T ⊆ rightIndices n a,
      targets n*x.t≤weight (tied x u) S+weight (tied x u) T ∧
      weight (tied x u) S+weight (tied x u) T<targets n*(x.t+1) := by
  obtain ⟨v,rfl,hs⟩ := of_decide_eq_true hu
  obtain ⟨U,hU,_⟩ := hs
  let S := U ∩ leftIndices n a
  let T := U \ S
  have hS : S⊆U := inter_subset_left
  have hT : T⊆rightIndices n a := by
    rw [partition x (tieValues v) a ha]
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hn (mem_inter.mpr ⟨hi,h⟩)⟩
  have hsum : weight (tied x (tieValues v)) S+weight (tied x (tieValues v)) T =
      weight (tied x (tieValues v)) U := by
    unfold weight T
    rw [add_comm]
    exact sum_sdiff hS
  refine ⟨S,inter_subset_right,T,hT,?_⟩
  rw [hsum]
  exact (encoded_interval_iff x v U).mpr hU

/-- Every representative pair selected by the direct scan can be
combined by disjoint union of its original masks. -/
theorem direct_pair_sound {n : Nat} (x : Instance n) (u : List Nat)
    (hu : tieGood x u=true) (a : List Bool) (ha : cutGood x u a=true)
    (S T : Finset (Fin n)) (hS : S⊆leftIndices n a) (hT : T⊆rightIndices n a)
    (lo : targets n*x.t≤weight (tied x u) S+weight (tied x u) T)
    (hi : weight (tied x u) S+weight (tied x u) T<targets n*(x.t+1)) :
    Disjoint S T ∧ weight x.a (S∪T)=x.t := by
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro i hi hj
    have h := hT hj
    rw [partition x u a ha] at h
    exact (mem_sdiff.mp h).2 (hS hi)
  obtain ⟨v,rfl,_⟩ := of_decide_eq_true hu
  refine ⟨hd,(encoded_interval_iff x v (S∪T)).mp ?_⟩
  unfold weight at lo hi ⊢
  rw [sum_union hd]
  exact ⟨lo,hi⟩

#print axioms partition
#print axioms encoded_interval_iff
#print axioms direct_interval_pair
#print axioms direct_pair_sound
end
end Stage51.Probability.DirectInterval
