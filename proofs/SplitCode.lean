import Shuffle
import Submission.ExecutionBridge
namespace Stage49.Randomness
open Stage48.Randomness BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def splice (pre : List Instr) (code : Nat → List Instr) (tail : List Instr) :=
  pre ++ (code pre.length ++ tail)

theorem at_pc (pre tail : List Instr) (code : Nat → List Instr) (i : Nat)
    (hi : i < (code pre.length).length) :
    (splice pre code tail).getD (pre.length+i) .reject =
      (code pre.length).getD i .reject := by
  simp [splice,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

theorem chain {w : Nat} {P : List Instr} {ρ : Nat → BitVec w}
    {s t u : Config w} {a b : Nat} (h : drive P ρ a s = .running t)
    (h' : drive P ρ b t = .running u) : drive P ρ (a+b) s = .running u := by
  induction a generalizing s with
  | zero => rw [drive] at h; cases h; rw [Nat.zero_add]; exact h'
  | succ a ih =>
    rw [Nat.succ_add,drive]
    rw [drive] at h
    cases he : tick P ρ s <;> rw [he] at h
    · exact ih h
    · contradiction

def splitCode (p : Nat) : List Instr :=
  [.blt 3 1 (p+2),.blt 3 4 (p+13),
   .rand 5,.rem 5 5 1,.sub 6 4 4,.blt 5 0 (p+7),.blt 3 4 (p+8),.one 6,
   .store 2 6,.sub 0 0 6,.sub 1 1 4,.add 2 2 4,.blt 3 4 p]

variable {w d s a : Nat} {m : Nat → BitVec w}
variable (pre tail : List Instr) (ρ : Nat → BitVec w)

private theorem pcs :
    let P := splice pre splitCode tail
    P.getD pre.length .reject = .blt 3 1 (pre.length+2) ∧
    P.getD (pre.length+1) .reject = .blt 3 4 (pre.length+13) ∧
    P.getD (pre.length+2) .reject = .rand 5 ∧
    P.getD (pre.length+3) .reject = .rem 5 5 1 ∧
    P.getD (pre.length+4) .reject = .sub 6 4 4 ∧
    P.getD (pre.length+5) .reject = .blt 5 0 (pre.length+7) ∧
    P.getD (pre.length+6) .reject = .blt 3 4 (pre.length+8) ∧
    P.getD (pre.length+7) .reject = .one 6 ∧
    P.getD (pre.length+8) .reject = .store 2 6 ∧
    P.getD (pre.length+9) .reject = .sub 0 0 6 ∧
    P.getD (pre.length+10) .reject = .sub 1 1 4 ∧
    P.getD (pre.length+11) .reject = .add 2 2 4 ∧
    P.getD (pre.length+12) .reject = .blt 3 4 pre.length := by
  let h := at_pc pre tail splitCode
  exact ⟨h 0 (by simp [splitCode]),h 1 (by simp [splitCode]),h 2 (by simp [splitCode]),
    h 3 (by simp [splitCode]),h 4 (by simp [splitCode]),h 5 (by simp [splitCode]),
    h 6 (by simp [splitCode]),h 7 (by simp [splitCode]),h 8 (by simp [splitCode]),
    h 9 (by simp [splitCode]),h 10 (by simp [splitCode]),h 11 (by simp [splitCode]),
    h 12 (by simp [splitCode])⟩

structure Slots (m : Nat → BitVec w) (a d s : Nat) : Prop where
  left : (m 0).toNat = s
  rem : (m 1).toNat = d
  ptr : (m 2).toNat = a
  zero : (m 3).toNat = 0
  one : (m 4).toNat = 1
  low : 16 ≤ a
  room : a+d < 2^w
  size : s ≤ d

def afterItem (m : Nat → BitVec w) (a : Nat) (j b : BitVec w) : Nat → BitVec w :=
  fun x => if x = 2 then m 2 + m 4 else if x = 1 then m 1 - m 4
    else if x = 0 then m 0 - b else if x = a then b else if x = 6 then b
    else if x = 5 then j else m x

private theorem advance (h : Slots m a (d+1) s) (r : Nat) :
    drive (splice pre splitCode tail) ρ 11 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length,r+1,afterItem m a (ρ r % m 1)
        (if (ρ r).toNat % (d+1) < s then 1 else 0)⟩ := by
  obtain ⟨p0,_,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ := pcs pre tail
  have h0 : (m 3).toNat < d + 1 := by rw [h.zero]; omega
  have h1 : (m 3).toNat < (m 4).toNat := by rw [h.zero,h.one]; omega
  have low := h.low
  have hA (i : Nat) (hi : i < 16) : i ≠ a := by omega
  by_cases e : (ρ r).toNat % (d+1) < s
  all_goals
    simp +decide only [drive,tick,p0,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,
      Nat.add_assoc,Nat.reduceAdd,BitVec.lt_def,BitVec.toNat_umod,
      h0,h1,h.ptr,h.rem,h.left,e,BitVec.sub_self,↓reduceIte,
      hA 0 (by decide),hA 1 (by decide),hA 2 (by decide),hA 3 (by decide),
      hA 4 (by decide),hA 6 (by decide)]
    congr 2
    funext x
    by_cases h5 : x = 5 <;> by_cases h6 : x = 6 <;> simp [afterItem,h5,h6]

private theorem end_step (h : Slots m a 0 s) (r : Nat) :
    drive (splice pre splitCode tail) ρ 2 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+13,r,m⟩ := by
  obtain ⟨p0,p1,_⟩ := pcs pre tail
  simp +decide only [drive,tick,p0,p1,BitVec.lt_def,h.zero,h.one,h.rem,↓reduceIte]

private theorem next_slots (h : Slots m a (d+1) s) (j b : BitVec w)
    (hs : b.toNat ≤ s) (hs' : s-b.toNat ≤ d) :
    Slots (afterItem m a j b) (a+1) d (s-b.toNat) := by
  have hi := h.low
  have hr := h.room
  refine ⟨?_,?_,?_,?_,?_,by omega,by omega,hs'⟩
  · change (m 0 - b).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h.left]; exact hs), h.left]
  · change (m 1 - m 4).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h.rem,h.one]; omega),h.rem,h.one]
    omega
  · change (m 2 + m 4).toNat = _
    rw [BitVec.toNat_add,h.ptr,h.one,Nat.mod_eq_of_lt (by omega)]
  · simp [afterItem,show 3 ≠ a by omega,h.zero]
  · simp [afterItem,show 4 ≠ a by omega,h.one]

def holds (m : Nat → BitVec w) (a : Nat) : List Bool → Prop
  | [] => True
  | b::u => (m a).toNat = b.toNat ∧ holds m (a+1) u

/-- The physical loop consumes exactly d words and writes only the output mask
    and registers 0..6. The statement permits arbitrary prefix, tail and cursor. -/
theorem split_drive (h : Slots m a d s) (r : Nat) :
    ∃ m', drive (splice pre splitCode tail) ρ (11*d+2) ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+13,r+d,m'⟩ ∧ Slots m' (a+d) 0 0 ∧
      holds m' a (splitMask ρ d s r) ∧
      ∀ x, 7 ≤ x → (x < a ∨ a+d ≤ x) → m' x = m x := by
  induction d generalizing m a s r with
  | zero =>
    have : s=0 := by have := h.size; omega
    subst s
    exact ⟨m,end_step pre tail ρ h r,h,True.intro,fun _ _ _ => rfl⟩
  | succ d ih =>
    let b : BitVec w := if (ρ r).toNat % (d+1) < s then 1 else 0
    let m1 := afterItem m a (ρ r % m 1) b
    have hb : b.toNat = if (ρ r).toNat % (d+1) < s then 1 else 0 := by
      have := h.room
      have ha := h.low
      have hw : 0 < w := by cases w <;> simp at * <;> omega
      unfold b
      split
      · exact BitVec.toNat_one hw
      · rfl
    have hs : b.toNat ≤ s ∧ s-b.toNat ≤ d := by
      have ha := h.size
      have hj : (ρ r).toNat % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos _)
      rw [hb]
      split <;> omega
    have h1 : Slots m1 (a+1) d (s-b.toNat) := next_slots h _ _ hs.1 hs.2
    obtain ⟨m',run,post,write,frame⟩ := ih h1 (r+1)
    rw [show a+1+d = a+(d+1) by omega] at post
    have hh := chain (advance pre tail ρ h r) run
    rw [show 11+(11*d+2) = 11*(d+1)+2 by omega,show r+1+d=r+(d+1) by omega] at hh
    refine ⟨m',hh,post,?_,?_⟩
    · have lo := h.low
      have hw : (m' a).toNat = b.toNat := by
        rw [frame _ (by omega) (.inl (by omega))]
        simp [m1,afterItem,show a ≠ 2 by omega,show a ≠ 1 by omega,show a ≠ 0 by omega]
      rw [hb] at hw write
      rw [splitMask]
      split <;> simp_all only [holds,↓reduceIte,Bool.toNat_true,Bool.toNat_false,
        Nat.sub_zero, true_and]
    · intro x hx hy
      rw [frame x hx (by omega)]
      simp [m1,afterItem,show x ≠ a by omega,show x ≠ 2 by omega,show x ≠ 1 by omega,
        show x ≠ 0 by omega,show x ≠ 6 by omega,show x ≠ 5 by omega]

#print axioms split_drive
end Stage49.Randomness
