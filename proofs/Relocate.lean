import Submission.ExecutionBridge
namespace Stage49.Link
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 2500000

def rel (a size : Nat) : Instr → Instr
  | .blt i j pc => .blt i j (a + min pc size)
  | x => x

/-- Explicit guard cell in the instruction stream. Direct and indirect
    memory, input, clock and tape are unchanged. -/
def unit (a : Nat) (body : List Instr) :=
  body.map (rel a body.length) ++ [.reject]

def place (pre body tail : List Instr) :=
  pre ++ (unit pre.length body ++ tail)

theorem size (a : Nat) (body : List Instr) : (unit a body).length = body.length + 1 := by
  simp [unit]

variable (pre body tail : List Instr)
def loc (pre body : List Instr) (pc : Nat) := pre.length + min pc body.length

theorem fetch (pc : Nat) :
    (place pre body tail).getD (loc pre body pc) .reject =
      rel pre.length body.length (body.getD pc .reject) := by
  unfold place loc unit
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  by_cases h : pc < body.length
  · rw [Nat.min_eq_left (by omega),List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp [h]),List.getElem?_map]
    rw [List.getElem?_eq_getElem h]
    rfl
  rw [Nat.min_eq_right (by omega),List.getElem?_append_left (by simp),
      List.getElem?_append_right (by simp),List.length_map,Nat.sub_self,
      List.getElem?_eq_none (by omega : body.length ≤ pc)]
  rfl

/-- Fuel-exact even on a jump arbitrarily far past the end. -/
theorem exec_place {w : Nat} (ρ : Nat → BitVec w) (t pc r : Nat) (m : Nat → BitVec w) :
    exec (place pre body tail) ρ t (loc pre body pc) r m = exec body ρ t pc r m := by
  induction t generalizing pc r m with
  | zero => rfl
  | succ t ih =>
    rw [exec]
    conv => rhs; rw [exec]
    rw [fetch]
    by_cases h : pc < body.length
    · have step : loc pre body pc + 1 = loc pre body (pc+1) := by unfold loc; omega
      cases e : body.getD pc .reject <;> simp only [rel,step,ih]
      split
      · exact ih _ _ _
      · exact ih _ _ _
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : body.length ≤ pc)]
      rfl

#print axioms fetch
#print axioms exec_place
end Stage49.Link
