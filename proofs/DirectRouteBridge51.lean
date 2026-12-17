import ConcretePrefix51
import DirectBoundary51

/-! Prove the canonical ordinary support count agrees with the actual
Agent1 direct route predicate, for the exact Boolean cut and tied tape.
No acceptance or probability hypothesis. Uncompiled source candidate. -/
namespace Stage51.Probability.DirectRouteBridge
open BigOSpeedrun.SubsetSum Stage51.Composition Stage49.Randomness Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def selected (flag : Nat → Nat) (side k : Nat) :=
  (range k).filter (fun i => flag i≠side)

private theorem selected_succ (flag : Nat → Nat) (side k : Nat) :
    selected flag side (k+1) =
      if flag k≠side then insert k (selected flag side k) else selected flag side k := by
  classical
  ext i
  by_cases h : flag k≠side
  · by_cases e : i=k
    · subst i; simp [selected,h]
    · simp [selected,h,e,show i<k+1 ↔ i<k by omega]
  · by_cases e : i=k
    · subst i; simp [selected,h]
    · simp [selected,h,e,show i<k+1 ↔ i<k by omega]

private theorem sum_selected_insert (a : Nat → Nat) (S : Finset Nat)
    (k : Nat) (hk : k∉S) (v : Int) :
    (∃ T ⊆ insert k S, ∑ i∈T, (a i:Int)=v) ↔
      (∃ T ⊆ S, ∑ i∈T, (a i:Int)=v) ∨
      (∃ T ⊆ S, (a k:Int)+(∑ i∈T, (a i:Int))=v) := by
  constructor
  · rintro ⟨T,ht,hv⟩
    by_cases h : k∈T
    · right
      refine ⟨T.erase k,?_,?_⟩
      · intro i hi
        obtain ⟨hne,hit⟩ := mem_erase.mp hi
        exact (mem_insert.mp (ht hit)).resolve_left hne
      · rw [add_comm,sum_erase_add _ h]; exact hv
    · left
      exact ⟨T,fun i hi => (mem_insert.mp (ht hi)).resolve_left (fun e => h (e ▸ hi)),hv⟩
  · rintro (⟨T,ht,hv⟩|⟨T,ht,hv⟩)
    · exact ⟨T,fun i hi => mem_insert_of_mem (ht hi),hv⟩
    · refine ⟨insert k T,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (ht hi)
      · rw [sum_insert (fun h => hk (ht h))]; exact hv

/-- List-support semantics versus the index-subset semantics. This
preserves collisions and repeated weight values, without matching by
value or counting subsets instead of distinct sums. -/
theorem selected_support {n d side : Nat} (a flag : Nat → Nat) (k : Nat)
    (hk : k≤2*d) (v : Int) :
    (∃ t∈Stage48.supp (directWeights51 n d side a flag k), (t:Int)=v) ↔
      ∃ T ⊆ selected flag side k, ∑ i∈T, (a i:Int)=v := by
  induction k generalizing v with
  | zero => simp [directWeights51,Stage48.supp,selected]
  | succ k ih =>
    have hsmall : k<2*d := by omega
    have old := ih (by omega)
    have hk0 : k∉selected flag side k := by simp [selected]
    rw [directWeights51,selected_succ]
    by_cases h : flag k≠side
    · have hp : directPick51 n d side flag k := by simp [directPick51,hsmall,h]
      rw [if_pos hp,if_pos h,sum_selected_insert a _ k hk0 v]
      constructor
      · rintro ⟨t,ht,rfl⟩
        rcases (Stage48.step _ _ _).mp ht with ht|⟨z,hz,he⟩
        · exact Or.inl ((old _).mp ⟨t,ht,rfl⟩)
        · obtain ⟨T,hT,hzT⟩ := (old (z:Int)).mp ⟨z,hz,rfl⟩
          refine Or.inr ⟨T,hT,?_⟩
          rw [hzT,←Nat.cast_add,he]
      · rintro (h0|⟨T,hT,hv⟩)
        · obtain ⟨z,hz,he⟩ := (old v).mpr h0
          exact ⟨z,(Stage48.step _ _ _).mpr (Or.inl hz),he⟩
        · obtain ⟨z,hz,he⟩ := (old _).mpr ⟨T,hT,rfl⟩
          exact ⟨a k+z,(Stage48.step _ _ _).mpr (Or.inr ⟨z,hz,rfl⟩),by push_cast; rw [he,hv]⟩
    · have hp : ¬directPick51 n d side flag k := by simp [directPick51,hsmall,h]
      rw [if_neg hp,if_neg h]
      exact old v

/-- Membership in the certified cut-mask set is indexed, not based on
weight equality. -/
theorem mask_getD51 (bs : List Bool) (i : Nat) :
    i∈MaskTransport.maskOf bs ↔ bs.getD i false=true := by
  induction bs generalizing i with
  | nil => simp [MaskTransport.maskOf]
  | cons b bs ih =>
    cases i with
    | zero => simpa using MaskTransport.mask_zero b bs
    | succ i => rw [Nat.succ_eq_add_one,MaskTransport.mask_succ,List.getD_cons_succ]; exact ih i

private theorem selected_true51 (bs : List Bool) (d : Nat) (h : bs.length=2*d) :
    selected (fun i => (bs.getD i false).toNat) 0 (2*d)=MaskTransport.maskOf bs := by
  ext i
  have hs := MaskTransport.mask_range bs
  rw [mask_getD51]
  simp only [selected,mem_filter,mem_range]
  cases e : bs.getD i false with
  | false => simp
  | true =>
    have hm := (mask_getD51 bs i).mpr e
    have hl := mem_range.mp (hs hm)
    simp [h] at hl
    simp [hl]

private theorem selected_false51 (bs : List Bool) (d : Nat) :
    selected (fun i => (bs.getD i false).toNat) 1 (2*d)=
      MaskTransport.opposite d (MaskTransport.maskOf bs) := by
  ext i
  simp only [selected,mem_filter,MaskTransport.opposite,mem_sdiff,mem_range,mask_getD51]
  cases bs.getD i false <;> simp

/-- Exact cardinality comparison on either core side. Cast of a natural
sum into Int is injective; both representations remove duplicate sums. -/
theorem selected_width51 {n d side : Nat} (a flag : Nat → Nat) :
    Stage48.width (directWeights51 n d side a flag (2*d)) =
      MaskTransport.support (fun i => (a i:Int)) (selected flag side (2*d)) := by
  let L := Stage48.supp (directWeights51 n d side a flag (2*d))
  let A := selected flag side (2*d)
  have e : L.toFinset.image (fun t : Nat => (t:Int)) =
      A.powerset.image (MaskTransport.sumWeight (fun i => (a i:Int))) := by
    ext v
    simp only [mem_image,List.mem_toFinset,mem_powerset,MaskTransport.sumWeight]
    exact selected_support a flag (2*d) (le_refl _) v
  have ec := congrArg Finset.card e
  rw [card_image_of_injective _ (fun x y h => by exact_mod_cast h),
    List.toFinset_card_of_nodup (Stage48.unique _)] at ec
  exact ec

/-- The actual physical tie modulus satisfies the least-dyadic-ceiling
    predicate required by direct_found51, with no new witness assumption. -/
theorem canonical_ceiling51 {n : Nat} (hn : 1≤n) :
    Stage49.Ties.Ceiling n (2^tieLog n) := by
  obtain ⟨lo,hi,_⟩ := tie_range hn
  refine ⟨lo,hi.le,tieLog n,rfl,?_⟩
  intro i hi
  have h : i≤Nat.log2 (12*n-1) := by unfold tieLog at hi; omega
  have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) h
  have hl := Nat.log2_self_le (n:=12*n-1) (by omega)
  omega

/-- Exact bridge for the same opening tape, from ConcretePrefix's route
predicate to the actual direct_found51 event. No extra random draw. -/
theorem direct_event51 {n : Nat} (x : Instance n) (ρ : Stage49.Machine.Memory x) :
    let B := 2^tieLog n
    let d := Stage49.RAM.middle n
    let bs := splitMask ρ (2*d) d n
    let u := tieList ρ B n 0
    let a := Stage49.Ties.transformed x ρ 0 B
    let flag := fun i => (bs.getD i false).toNat
    ConcretePrefix.isDirect x u bs ↔ directCriterion n d
      (max (Stage48.width (directWeights51 n d 0 a flag (2*d)))
        (Stage48.width (directWeights51 n d 1 a flag (2*d)))) := by
  dsimp only
  let B := 2^tieLog n
  let d := Stage49.RAM.middle n
  let bs := splitMask ρ (2*d) d n
  let u := tieList ρ B n 0
  let a := Stage49.Ties.transformed x ρ 0 B
  let flag := fun i => (bs.getD i false).toNat
  have hlen : bs.length=2*d := (split_counts ρ n (by omega : d≤2*d)).1
  have hd : 2*d≤n := Stage49.RAM.middle_le
  have hweight (i : Nat) (hi : i<n) : ConcretePrefix.weights x u i=(a i:Int) := by
    unfold ConcretePrefix.weights
    rw [dif_pos hi]
    unfold ConcretePrefix.tied a Stage49.Ties.transformed Stage49.Ties.scale SpeedrunDraft.weight
    rw [dif_pos hi,tieList_get ρ B n 0 i hi]
    simp [targets,B,Nat.add_comm,Nat.mul_comm]
  have equal (R : Finset Nat) (hR : R⊆range (2*d)) :
      MaskTransport.support (ConcretePrefix.weights x u) R=
        MaskTransport.support (fun i => (a i:Int)) R := by
    unfold MaskTransport.support
    congr 1
    apply Finset.image_congr
    intro S hS
    apply Finset.sum_congr rfl
    intro i hi
    exact hweight i (by have := mem_range.mp (hR ((mem_powerset.mp hS) hi)); omega)
  have left := selected_width51 (n:=n) (d:=d) (side:=0) a flag
  have right := selected_width51 (n:=n) (d:=d) (side:=1) a flag
  rw [show selected flag 0 (2*d)=MaskTransport.maskOf bs from selected_true51 bs d hlen] at left
  rw [show selected flag 1 (2*d)=MaskTransport.opposite d (MaskTransport.maskOf bs) from selected_false51 bs d] at right
  have hA : MaskTransport.maskOf bs⊆range (2*d) := by simpa only [hlen] using MaskTransport.mask_range bs
  rw [←equal _ hA] at left
  rw [←equal _ (by unfold MaskTransport.opposite; exact sdiff_subset)] at right
  change ConcretePrefix.isDirect x u bs ↔ directCriterion n d
    (max (Stage48.width (directWeights51 n d 0 a flag (2*d)))
      (Stage48.width (directWeights51 n d 1 a flag (2*d))))
  rw [left,right]
  rfl

#print axioms selected_support
#print axioms mask_getD51
#print axioms selected_width51
#print axioms canonical_ceiling51
#print axioms direct_event51
end
end Stage51.Probability.DirectRouteBridge
