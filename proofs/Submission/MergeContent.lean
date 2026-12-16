import Submission.MergePaths
import Submission.MergeMath
namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- Memory outside the active destination and scratch set stays unchanged. -/
def MergeOutside {w : Nat} (m m' : Nat → BitVec w) (B s : Nat) : Prop :=
  ∀ q, q ≠ 14 ∧ q ≠ 15 ∧ q ≠ 17 ∧ q ≠ 18 ∧ q ≠ 19 ∧
    q ≠ 20 ∧ q ≠ 21 ∧ q ≠ 29 ∧ (q < B ∨ B+2*s ≤ q) → m' q = m q

/-- A nonterminal iteration advances exactly one pointer and preserves all content. -/
theorem merge_ram_step {w : Nat} (ρ : Nat → BitVec w) (r : Nat) (right : Bool)
    {m : Nat → BitVec w} {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k)
    (hcontent : MergeContent (fun i => (m (B+i)).toNat) a s d j k)
    (ha : MergeSorted a s) (hmore : j+k < 2*s) :
    ∃ c j' k' m', c ≤ 16 ∧ j'+k' = j+k+1 ∧
      drive fallback ρ c ⟨mergePC right,r,m⟩ = .running ⟨mergePC right,r,m'⟩ ∧
      MergeRep m' a A B s d j' k' ∧
      MergeContent (fun i => (m' (B+i)).toNat) a s d j' k' ∧
      MergeFrame m m' (B+j+k) := by
  have hj := h.left_bound
  have hk := h.right_bound
  by_cases hlt : j < s
  · by_cases hrt : k < s
    · by_cases hcmp : a j ≤ a k+d
      · let m' := prefixWork92 (prefixWork82 (prefixWork75 m))
        obtain ⟨hd, hr, hv, hf⟩ := merge_path_both_left ρ r right h hlt hrt hcmp
        refine ⟨16,j+1,k,m',by decide,by omega,hd,hr,?_,hf⟩
        exact merge_content_left hcontent ha hlt hk (Or.inr hcmp) (merge_frame_prefix hf h.new_min) (by simpa only [Nat.add_assoc] using hv)
      · let m' := prefixWork92 (prefixWork87 (prefixWork75 m))
        obtain ⟨hd, hr, hv, hf⟩ := merge_path_both_right ρ r right h hlt hrt (by omega)
        refine ⟨15,j,k+1,m',by decide,by omega,hd,hr,?_,hf⟩
        exact merge_content_right hcontent ha hj hrt (Or.inr (by omega)) (merge_frame_prefix hf h.new_min) (by simpa only [Nat.add_assoc] using hv)
    · have he : k = s := by omega
      let m' := prefixWork92 (prefixWork82 m)
      obtain ⟨hd, hr, hv, hf⟩ := merge_path_left_only ρ r right h hlt he
      refine ⟨10,j+1,k,m',by decide,by omega,hd,hr,?_,hf⟩
      exact merge_content_left hcontent ha hlt hk (Or.inl he) (merge_frame_prefix hf h.new_min) (by simpa only [Nat.add_assoc] using hv)
  · have he : j = s := by omega
    have hrt : k < s := by omega
    let m' := prefixWork92 (prefixWork87 m)
    obtain ⟨hd, hr, hv, hf⟩ := merge_path_right_only ρ r right h he hrt
    refine ⟨9,j,k+1,m',by decide,by omega,hd,hr,?_,hf⟩
    exact merge_content_right hcontent ha hj hrt (Or.inl he) (merge_frame_prefix hf h.new_min) (by simpa only [Nat.add_assoc] using hv)

/-- Shared rank induction for both actual merge loops, with exact finite fuel
    (not padding with unexecuted running steps). -/
theorem merge_ram_rank {w : Nat} (ρ : Nat → BitVec w) (r : Nat) (right : Bool)
    (a : Nat → Nat) (A B s d q j k : Nat) (m : Nat → BitVec w)
    (h : MergeRep m a A B s d j k)
    (hcontent : MergeContent (fun i => (m (B+i)).toNat) a s d j k)
    (ha : MergeSorted a s) (hq : j+k+q = 2*s) :
    ∃ c m', c ≤ 16*q+3 ∧
      drive fallback ρ c ⟨mergePC right,r,m⟩ = .running ⟨mergeExit right,r,m'⟩ ∧
      MergeRep m' a A B s d s s ∧
      MergeContent (fun i => (m' (B+i)).toNat) a s d s s ∧ MergeOutside m m' B s := by
  induction q generalizing j k m with
  | zero =>
    have hj := h.left_bound
    have hk := h.right_bound
    have he1 : j = s := by omega
    have he2 : k = s := by omega
    subst j; subst k
    exact ⟨3,m,by omega,merge_path_exit ρ r right h rfl rfl,h,hcontent,fun _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨c,j',k',m',hc,hinc,hd,hr,hm,hf⟩ := merge_ram_step ρ r right h hcontent ha (by omega)
    obtain ⟨c',m'',hc',hd',hr',hm',hf'⟩ := ih j' k' m' hr hm (by omega)
    refine ⟨c+c',m'',by omega,?_,hr',hm',?_⟩
    · calc
        drive fallback ρ (c+c') ⟨mergePC right,r,m⟩ =
            drive fallback ρ c' ⟨mergePC right,r,m'⟩ := by
          rw [drive_add, hd] <;> rfl
        _ = .running ⟨mergeExit right,r,m''⟩ := hd' 
    · intro z hz
      have hj := h.left_bound
      have hk := h.right_bound
      have hneq : z ≠ B+j+k := by
        rcases hz with ⟨_,_,_,_,_,_,_,_,hout⟩
        omega
      have hframe : z ≠ 14 ∧ z ≠ 15 ∧ z ≠ 17 ∧ z ≠ 18 ∧ z ≠ 19 ∧
          z ≠ 20 ∧ z ≠ 21 ∧ z ≠ 29 ∧ z ≠ B+j+k := by
        rcases hz with ⟨h14,h15,h17,h18,h19,h20,h21,h29,_⟩
        exact ⟨h14,h15,h17,h18,h19,h20,h21,h29,hneq⟩
      exact (hf' z hz).trans (hf z hframe)

/-- Full merge from empty output. The count equality is multiset equality. -/
theorem merge_ram_full {w : Nat} (ρ : Nat → BitVec w) (r : Nat) (right : Bool)
    {a : Nat → Nat} {A B s d : Nat} {m : Nat → BitVec w}
    (h : MergeRep m a A B s d 0 0) (ha : MergeSorted a s) :
    ∃ c m', c ≤ 32*s+3 ∧
      drive fallback ρ c ⟨mergePC right,r,m⟩ = .running ⟨mergeExit right,r,m'⟩ ∧
      MergeRep m' a A B s d s s ∧
      MergeSorted (fun i => (m' (B+i)).toNat) (2*s) ∧
      (∀ v, mergeCount (fun i => (m' (B+i)).toNat) v (2*s) = mergeCount a v s + mergeCount (fun u => a u+d) v s) ∧
      MergeOutside m m' B s := by
  obtain ⟨c,m',hc,hd,hr,hm,hf⟩ := merge_ram_rank ρ r right a A B s d (2*s) 0 0 m h (merge_content_zero _ _ _ _) ha (by omega)
  refine ⟨c,m',by omega,hd,hr,?_,?_,hf⟩
  · rw [show 2*s = s+s by omega]; exact hm.ordered
  · intro v; rw [show 2*s = s+s by omega]; exact hm.counts v

#print axioms merge_ram_step
#print axioms merge_ram_rank
#print axioms merge_ram_full
end SpeedrunDraft
