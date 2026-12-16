import Submission.BootstrapSimulation

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- One translated merge, shared by the loops at pc 70 and pc 116. The
    source is immutable; the destination has capacity 2*s, including a
    strictly representable one-past pointer. -/
structure MergeRep {w : Nat} (m : Nat → BitVec w) (a : Nat → Nat)
    (A B s d j k : Nat) : Prop where
  old_min : 30 ≤ A
  new_min : 30 ≤ B
  old_end : A+s ≤ 2^w
  new_end : B+2*s < 2^w
  separated : A+s ≤ B ∨ B+2*s ≤ A
  shifted_safe : ∀ i, i < s → a i+d < 2^w
  left_bound : j ≤ s
  right_bound : k ≤ s
  zero_cell : (m 1).toNat = 0
  one_cell : (m 2).toNat = 1
  old_cell : (m 9).toNat = A
  new_cell : (m 10).toNat = B
  size_cell : (m 11).toNat = s
  left_cell : (m 14).toNat = j
  right_cell : (m 15).toNat = k
  out_cell : (m 21).toNat = B+j+k
  delta_cell : (m 23).toNat = d
  source : ∀ i, i < s → (m (A+i)).toNat = a i

/-- Frame excludes exactly the union of possible merge-loop scratch writes
    and the one newly emitted destination word. -/
def MergeFrame {w : Nat} (m m' : Nat → BitVec w) (p : Nat) : Prop :=
  ∀ q, q ≠ 14 ∧ q ≠ 15 ∧ q ≠ 17 ∧ q ≠ 18 ∧ q ≠ 19 ∧
    q ≠ 20 ∧ q ≠ 21 ∧ q ≠ 29 ∧ q ≠ p → m' q = m q

theorem merge_frame_trans {w : Nat} {m m' m'' : Nat → BitVec w} {p : Nat}
    (h : MergeFrame m m' p) (h' : MergeFrame m' m'' p) : MergeFrame m m'' p := by
  intro q hq
  exact (h' q hq).trans (h q hq)

/-- Earlier output is unchanged by one emission. -/
theorem merge_frame_prefix {w : Nat} {m m' : Nat → BitVec w} {B j k : Nat}
    (h : MergeFrame m m' (B+j+k)) (hB : 30 ≤ B) :
    ∀ i, i < j+k → (m' (B+i)).toNat = (m (B+i)).toNat := by
  intro i hi
  rw [h (B+i) (by omega)]

#print axioms merge_frame_trans
#print axioms merge_frame_prefix
end SpeedrunDraft
