import Lean
import Submission.Statement
namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- Count all occurrences, not just distinct values. -/
def mergeCount (f : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mergeCount f v k + if f k = v then 1 else 0

def MergeSorted (f : Nat → Nat) (s : Nat) : Prop :=
  ∀ u v, u ≤ v → v < s → f u ≤ f v

structure MergeContent (out a : Nat → Nat) (s d j k : Nat) : Prop where
  ordered : MergeSorted out (j+k)
  counts : ∀ v, mergeCount out v (j+k) = mergeCount a v j + mergeCount (fun u => a u+d) v k
  left_frontier : ∀ i, i < j+k → ∀ u, j ≤ u → u < s → out i ≤ a u
  right_frontier : ∀ i, i < j+k → ∀ u, k ≤ u → u < s → out i ≤ a u+d

theorem merge_count_congr {f g : Nat → Nat} (v n : Nat)
    (h : ∀ i, i < n → f i = g i) : mergeCount f v n = mergeCount g v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mergeCount]
    rw [h n (by omega), ih (fun i hi => h i (by omega))]

theorem merge_content_zero (out a : Nat → Nat) (s d : Nat) : MergeContent out a s d 0 0 := by
  constructor
  · intro u v huv hv; omega
  · intro v; rfl
  · intro i hi; omega
  · intro i hi; omega

/-- Appending one minimum preserves sortedness, including ties. -/
theorem merge_order_append {out out' : Nat → Nat} {n v : Nat}
    (hs : MergeSorted out n) (hp : ∀ i, i < n → out' i = out i)
    (he : out' n = v) (hv : ∀ i, i < n → out i ≤ v) : MergeSorted out' (n+1) := by
  intro i k hik hk
  by_cases hkn : k = n
  · subst k
    by_cases hin : i = n
    · subst i; exact Nat.le_refl _
    · rw [hp i (by omega), he]; exact hv i (by omega)
  · rw [hp i (by omega), hp k (by omega)]
    exact hs i k hik (by omega)

theorem merge_content_left {out out' a : Nat → Nat} {s d j k : Nat}
    (h : MergeContent out a s d j k) (ha : MergeSorted a s)
    (hj : j < s) (hk : k ≤ s) (hc : k = s ∨ a j ≤ a k+d)
    (hp : ∀ i, i < j+k → out' i = out i) (he : out' (j+k) = a j) :
    MergeContent out' a s d (j+1) k := by
  have hs : ∀ i, i < j+k → out i ≤ a j := fun i hi => h.left_frontier i hi j (by omega) hj
  have hn : j+1+k = (j+k)+1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hn]; exact merge_order_append h.ordered hp he hs
  · intro v
    rw [hn]
    simp only [mergeCount]
    rw [merge_count_congr v (j+k) hp, he, h.counts v] <;> omega
  · intro i hi u hu hus
    by_cases hlt : i < j+k
    · rw [hp i hlt]; exact h.left_frontier i hlt u (by omega) hus
    · have hi' : i = j+k := by omega
      rw [hi', he]
      exact ha j u (by omega) hus
  · intro i hi u hu hus
    by_cases hlt : i < j+k
    · rw [hp i hlt]; exact h.right_frontier i hlt u hu hus
    · have hi' : i = j+k := by omega
      rw [hi', he]
      rcases hc with hdone | hcmp
      · omega
      · have hle := ha k u hu hus
        omega

theorem merge_content_right {out out' a : Nat → Nat} {s d j k : Nat}
    (h : MergeContent out a s d j k) (ha : MergeSorted a s)
    (hj : j ≤ s) (hk : k < s) (hc : j = s ∨ a k+d ≤ a j)
    (hp : ∀ i, i < j+k → out' i = out i) (he : out' (j+k) = a k+d) :
    MergeContent out' a s d j (k+1) := by
  have hs : ∀ i, i < j+k → out i ≤ a k+d := fun i hi => h.right_frontier i hi k (by omega) hk
  have hn : j+(k+1) = (j+k)+1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hn]; exact merge_order_append h.ordered hp he hs
  · intro v
    rw [hn]
    simp only [mergeCount]
    rw [merge_count_congr v (j+k) hp, he, h.counts v] <;> omega
  · intro i hi u hu hus
    by_cases hlt : i < j+k
    · rw [hp i hlt]; exact h.left_frontier i hlt u hu hus
    · have hi' : i = j+k := by omega
      rw [hi', he]
      rcases hc with hdone | hcmp
      · omega
      · have hle := ha j u hu hus
        omega
  · intro i hi u hu hus
    by_cases hlt : i < j+k
    · rw [hp i hlt]; exact h.right_frontier i hlt u (by omega) hus
    · have hi' : i = j+k := by omega
      rw [hi', he]
      have hle := ha k u (by omega) hus
      omega

/-- Count positivity is exactly support membership, with repetitions allowed. -/
theorem merge_count_pos_iff (f : Nat → Nat) (v n : Nat) :
    0 < mergeCount f v n ↔ ∃ i, i < n ∧ f i = v := by
  induction n with
  | zero =>
    constructor
    · intro h; change 0 < 0 at h; omega
    · rintro ⟨i,hi,_⟩; omega
  | succ n ih =>
    by_cases h : f n = v
    · constructor
      · intro _; exact ⟨n,by omega,h⟩
      · intro _; simp only [mergeCount, if_pos h]; omega
    · simp only [mergeCount, if_neg h, Nat.add_zero, ih]
      constructor
      · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,he⟩
      · rintro ⟨i,hi,he⟩
        have hne : i ≠ n := by intro hh; subst i; exact h he
        exact ⟨i,by omega,he⟩

theorem merge_support {out a : Nat → Nat} {s d : Nat}
    (h : ∀ v, mergeCount out v (2*s) = mergeCount a v s + mergeCount (fun u => a u+d) v s)
    (v : Nat) :
    (∃ i, i < 2*s ∧ out i = v) ↔
      (∃ i, i < s ∧ a i = v) ∨ (∃ i, i < s ∧ a i+d = v) := by
  rw [← merge_count_pos_iff out v (2*s), ← merge_count_pos_iff a v s,
    ← merge_count_pos_iff (fun u => a u+d) v s, h v]
  omega

#print axioms merge_count_congr
#print axioms merge_content_zero
#print axioms merge_order_append
#print axioms merge_content_left
#print axioms merge_content_right
#print axioms merge_count_pos_iff
#print axioms merge_support
end SpeedrunDraft
