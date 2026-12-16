import Submission.ExecutionBridge
import Submission.FallbackProgram

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum

-- Exact program decoding. These lemmas concern the unmodified list.
@[simp] theorem scan_at_151 : fallback.getD 151 .reject = .blt 27 25 153 := rfl
@[simp] theorem scan_at_152 : fallback.getD 152 .reject = .reject := rfl
@[simp] theorem scan_at_153 : fallback.getD 153 .reject = .blt 1 28 155 := rfl
@[simp] theorem scan_at_154 : fallback.getD 154 .reject = .reject := rfl
@[simp] theorem scan_at_155 : fallback.getD 155 .reject = .add 19 7 27 := rfl
@[simp] theorem scan_at_156 : fallback.getD 156 .reject = .load 17 19 := rfl
@[simp] theorem scan_at_157 : fallback.getD 157 .reject = .sub 20 28 2 := rfl
@[simp] theorem scan_at_158 : fallback.getD 158 .reject = .add 20 8 20 := rfl
@[simp] theorem scan_at_159 : fallback.getD 159 .reject = .load 18 20 := rfl
@[simp] theorem scan_at_160 : fallback.getD 160 .reject = .add 29 17 18 := rfl
@[simp] theorem scan_at_161 : fallback.getD 161 .reject = .blt 29 24 164 := rfl
@[simp] theorem scan_at_162 : fallback.getD 162 .reject = .blt 24 29 166 := rfl
@[simp] theorem scan_at_163 : fallback.getD 163 .reject = .accept := rfl
@[simp] theorem scan_at_164 : fallback.getD 164 .reject = .add 27 27 2 := rfl
@[simp] theorem scan_at_165 : fallback.getD 165 .reject = .blt 1 2 151 := rfl
@[simp] theorem scan_at_166 : fallback.getD 166 .reject = .sub 28 28 2 := rfl
@[simp] theorem scan_at_167 : fallback.getD 167 .reject = .blt 1 2 151 := rfl

/-- This definition deliberately preserves the precise order of scratch writes.
    In particular it does NOT assume indirect addresses avoid those writes. -/
def scanWrite {w : Nat} (m : Nat → BitVec w) (i : Nat) (v : BitVec w) : Nat → BitVec w :=
  fun x => if x = i then v else m x

def scanWork {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 7 + m 27)
  let m := scanWrite m 17 (m (m 19).toNat)
  let m := scanWrite m 20 (m 28 - m 2)
  let m := scanWrite m 20 (m 8 + m 20)
  let m := scanWrite m 18 (m (m 20).toNat)
  scanWrite m 29 (m 17 + m 18)

theorem drive_add {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (k t : Nat) (s : Config w) :
    drive P ρ (k + t) s =
      match drive P ρ k s with
      | .running s' => drive P ρ t s'
      | .halted b => .halted b := by
  induction k generalizing s with
  | zero => simp [drive]
  | succ k ih =>
    rw [Nat.succ_add]
    cases h : tick P ρ s with
    | halted b => simp [drive, h]
    | running s' => simpa only [drive, h] using ih s'

-- The next five theorems are exact BitVec execution claims, independent of
-- the natural-number scan correctness theorem.
set_option maxHeartbeats 1000000 in
theorem scan_left_empty {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (h : ¬ m 27 < m 25) :
    drive fallback ρ 2 ⟨151, r, m⟩ = .halted false := by
  simp only [drive, tick, scan_at_151, scan_at_152, h, if_false, Nat.reduceAdd]

set_option maxHeartbeats 1000000 in
theorem scan_right_empty {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (hleft : m 27 < m 25) (hright : ¬ m 1 < m 28) :
    drive fallback ρ 3 ⟨151, r, m⟩ = .halted false := by
  simp only [drive, tick, scan_at_151, scan_at_153, scan_at_154,
    hleft, hright, if_true, if_false, Nat.reduceAdd]

set_option maxHeartbeats 2000000 in
theorem scan_to_compare {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (hleft : m 27 < m 25) (hright : m 1 < m 28) :
    drive fallback ρ 8 ⟨151, r, m⟩ = .running ⟨161, r, scanWork m⟩ := by
  simp only [drive, tick, scan_at_151, scan_at_153, scan_at_155, scan_at_156,
    scan_at_157, scan_at_158, scan_at_159, scan_at_160, scanWork, scanWrite,
    hleft, hright, if_true, if_false, Nat.reduceAdd, eq_self,
    (show (2 : Nat) ≠ 17 from by decide), (show (2 : Nat) ≠ 18 from by decide),
    (show (2 : Nat) ≠ 19 from by decide), (show (2 : Nat) ≠ 20 from by decide),
    (show (2 : Nat) ≠ 29 from by decide), (show (8 : Nat) ≠ 17 from by decide),
    (show (8 : Nat) ≠ 18 from by decide), (show (8 : Nat) ≠ 19 from by decide),
    (show (8 : Nat) ≠ 20 from by decide), (show (8 : Nat) ≠ 29 from by decide),
    (show (17 : Nat) ≠ 18 from by decide), (show (17 : Nat) ≠ 19 from by decide),
    (show (17 : Nat) ≠ 20 from by decide), (show (17 : Nat) ≠ 29 from by decide),
    (show (18 : Nat) ≠ 17 from by decide), (show (18 : Nat) ≠ 19 from by decide),
    (show (18 : Nat) ≠ 20 from by decide), (show (18 : Nat) ≠ 29 from by decide),
    (show (19 : Nat) ≠ 17 from by decide), (show (19 : Nat) ≠ 18 from by decide),
    (show (19 : Nat) ≠ 20 from by decide), (show (19 : Nat) ≠ 29 from by decide),
    (show (20 : Nat) ≠ 17 from by decide), (show (20 : Nat) ≠ 18 from by decide),
    (show (20 : Nat) ≠ 19 from by decide), (show (20 : Nat) ≠ 29 from by decide),
    (show (28 : Nat) ≠ 17 from by decide), (show (28 : Nat) ≠ 18 from by decide),
    (show (28 : Nat) ≠ 19 from by decide), (show (28 : Nat) ≠ 20 from by decide),
    (show (28 : Nat) ≠ 29 from by decide)]
  all_goals first
    | rfl
    | (simp only [scanWrite] <;> rfl)

set_option maxHeartbeats 1000000 in
theorem scan_advance_left {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (h : m 29 < m 24) (hc : m 1 < m 2) :
    drive fallback ρ 3 ⟨161, r, m⟩ = .running ⟨151, r, scanWrite m 27 (m 27 + m 2)⟩ := by
  simp only [drive, tick, scan_at_161, scan_at_164, scan_at_165, scanWrite,
    h, hc, if_true, if_false, Nat.reduceAdd,
    (show (1 : Nat) ≠ 27 from by decide), (show (2 : Nat) ≠ 27 from by decide)]
  all_goals first
    | rfl
    | (simp only [scanWrite] <;> rfl)

set_option maxHeartbeats 1000000 in
theorem scan_advance_right {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (h : ¬ m 29 < m 24) (h' : m 24 < m 29) (hc : m 1 < m 2) :
    drive fallback ρ 4 ⟨161, r, m⟩ = .running ⟨151, r, scanWrite m 28 (m 28 - m 2)⟩ := by
  simp only [drive, tick, scan_at_161, scan_at_162, scan_at_166, scan_at_167,
    scanWrite, h, h', hc, if_true, if_false, Nat.reduceAdd,
    (show (1 : Nat) ≠ 28 from by decide), (show (2 : Nat) ≠ 28 from by decide)]
  all_goals first
    | rfl
    | (simp only [scanWrite] <;> rfl)

set_option maxHeartbeats 1000000 in
theorem scan_equal {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (h : ¬ m 29 < m 24) (h' : ¬ m 24 < m 29) :
    drive fallback ρ 3 ⟨161, r, m⟩ = .halted true := by
  simp only [drive, tick, scan_at_161, scan_at_162, scan_at_163,
    h, h', if_false, Nat.reduceAdd]

/-- Whole scan turn with exact charged instruction count. -/
theorem scan_turn_left {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (hl : m 27 < m 25) (hr : m 1 < m 28)
    (hs : (scanWork m) 29 < (scanWork m) 24) (hc : (scanWork m) 1 < (scanWork m) 2) :
    drive fallback ρ 11 ⟨151, r, m⟩ =
      .running ⟨151, r, scanWrite (scanWork m) 27 ((scanWork m) 27 + (scanWork m) 2)⟩ := by
  change drive fallback ρ (8 + 3) ⟨151, r, m⟩ = _
  rw [drive_add, scan_to_compare ρ r m hl hr]
  exact scan_advance_left ρ r (scanWork m) hs hc

theorem scan_turn_right {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (hl : m 27 < m 25) (hr : m 1 < m 28)
    (hs : ¬ (scanWork m) 29 < (scanWork m) 24) (hs' : (scanWork m) 24 < (scanWork m) 29)
    (hc : (scanWork m) 1 < (scanWork m) 2) :
    drive fallback ρ 12 ⟨151, r, m⟩ =
      .running ⟨151, r, scanWrite (scanWork m) 28 ((scanWork m) 28 - (scanWork m) 2)⟩ := by
  change drive fallback ρ (8 + 4) ⟨151, r, m⟩ = _
  rw [drive_add, scan_to_compare ρ r m hl hr]
  exact scan_advance_right ρ r (scanWork m) hs hs' hc

theorem scan_turn_equal {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (hl : m 27 < m 25) (hr : m 1 < m 28)
    (hs : ¬ (scanWork m) 29 < (scanWork m) 24) (hs' : ¬ (scanWork m) 24 < (scanWork m) 29) :
    drive fallback ρ 11 ⟨151, r, m⟩ = .halted true := by
  change drive fallback ρ (8 + 3) ⟨151, r, m⟩ = _
  rw [drive_add, scan_to_compare ρ r m hl hr]
  exact scan_equal ρ r (scanWork m) hs hs'

/-- All non-scratch cells are preserved, even when an indirect read aliases scratch. -/
theorem scan_work_frame {w : Nat} (m : Nat → BitVec w) (i : Nat)
    (h19 : i ≠ 19) (h17 : i ≠ 17) (h20 : i ≠ 20) (h18 : i ≠ 18) (h29 : i ≠ 29) :
    scanWork m i = m i := by
  simp [scanWork, scanWrite, h19, h17, h20, h18, h29]

/-- Disjoint buffer addresses recover the intended sum from the sequential
    machine calculation. Arithmetic here is still BitVec arithmetic. -/
theorem scan_work_value {w : Nat} (m : Nat → BitVec w)
    (hL : 30 ≤ (m 7 + m 27).toNat)
    (hR : 30 ≤ (m 8 + (m 28 - m 2)).toNat) :
    scanWork m 29 = m ((m 7 + m 27).toNat) + m ((m 8 + (m 28 - m 2)).toNat) := by
  have hl19 : (m 7 + m 27).toNat ≠ 19 := by omega
  have hr19 : (m 8 + (m 28 - m 2)).toNat ≠ 19 := by omega
  have hr17 : (m 8 + (m 28 - m 2)).toNat ≠ 17 := by omega
  have hr20 : (m 8 + (m 28 - m 2)).toNat ≠ 20 := by omega
  simp only [scanWork, scanWrite, eq_self, if_true, if_false,
    hl19, hr19, hr17, hr20,
    (show (2 : Nat) ≠ 17 from by decide), (show (2 : Nat) ≠ 18 from by decide),
    (show (2 : Nat) ≠ 19 from by decide), (show (2 : Nat) ≠ 20 from by decide),
    (show (2 : Nat) ≠ 29 from by decide), (show (8 : Nat) ≠ 17 from by decide),
    (show (8 : Nat) ≠ 18 from by decide), (show (8 : Nat) ≠ 19 from by decide),
    (show (8 : Nat) ≠ 20 from by decide), (show (8 : Nat) ≠ 29 from by decide),
    (show (17 : Nat) ≠ 18 from by decide), (show (17 : Nat) ≠ 19 from by decide),
    (show (17 : Nat) ≠ 20 from by decide), (show (17 : Nat) ≠ 29 from by decide),
    (show (18 : Nat) ≠ 17 from by decide), (show (18 : Nat) ≠ 19 from by decide),
    (show (18 : Nat) ≠ 20 from by decide), (show (18 : Nat) ≠ 29 from by decide),
    (show (19 : Nat) ≠ 17 from by decide), (show (19 : Nat) ≠ 18 from by decide),
    (show (19 : Nat) ≠ 20 from by decide), (show (19 : Nat) ≠ 29 from by decide),
    (show (20 : Nat) ≠ 17 from by decide), (show (20 : Nat) ≠ 18 from by decide),
    (show (20 : Nat) ≠ 19 from by decide), (show (20 : Nat) ≠ 29 from by decide),
    (show (28 : Nat) ≠ 17 from by decide), (show (28 : Nat) ≠ 18 from by decide),
    (show (28 : Nat) ≠ 19 from by decide), (show (28 : Nat) ≠ 20 from by decide),
    (show (28 : Nat) ≠ 29 from by decide)]

#print axioms scan_work_frame
#print axioms scan_work_value
#print axioms scan_at_151
#print axioms scan_at_152
#print axioms scan_at_153
#print axioms scan_at_154
#print axioms scan_at_155
#print axioms scan_at_156
#print axioms scan_at_157
#print axioms scan_at_158
#print axioms scan_at_159
#print axioms scan_at_160
#print axioms scan_at_161
#print axioms scan_at_162
#print axioms scan_at_163
#print axioms scan_at_164
#print axioms scan_at_165
#print axioms scan_at_166
#print axioms scan_at_167
#print axioms drive_add
#print axioms scan_left_empty
#print axioms scan_right_empty
#print axioms scan_to_compare
#print axioms scan_advance_left
#print axioms scan_advance_right
#print axioms scan_equal
#print axioms scan_turn_left
#print axioms scan_turn_right
#print axioms scan_turn_equal
end SpeedrunDraft
