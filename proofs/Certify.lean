import Protected
import Resume

namespace Stage49.Lock
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage48.RAM Stage49.Link
open Stage48.Watchdog (Live patch slot)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {n : Nat} {x : Instance n}

def initV : List Instr := [.mul 0 126 9, .sub 1 127 126, .sub 1 1 9]
def checkCode := withVerify initV
def reserve (n : Nat) := 9*n + 11

def verdict (x : Instance n) : Option Nat → Bool
  | none => false
  | some z => decide (total x z n = x.t)

theorem accepted {z : Option Nat} (h : verdict x z = true) : x.yes := by
  cases z with
  | none => contradiction
  | some z =>
    rw [verdict,decide_eq_true_eq,total_sum] at h
    exact ⟨_,h⟩

def reset {w : Nat} (m : Nat → BitVec w) :=
  let m := put m 0 (m 126 * m 9)
  let m := put m 1 (m 127 - m 126)
  put m 1 (m 1 - m 9)

theorem check_run (ρ : Nat → BitVec (wordLength n x.bits))
    (r : Nat) (m : Nat → BitVec (wordLength n x.bits)) {B : Nat} (h : Seal x m B) :
    exec checkCode ρ (reserve n) 0 r m =
      some (verdict x (some (m 2).toNat)) := by
  have him : Image x (128*n) (reset m) := by
    have frame (a : Nat) (ha : 8 ≤ a) : reset m a = m a := by
      simp only [reset,put,ite_eq_right (show a ≠ 1 by omega),ite_eq_right (show a ≠ 0 by omega)]
    have hlo := h.image.low
    refine ⟨hlo,h.image.high,?_,?_⟩
    · intro i hi
      rw [frame _ (by omega),h.image.items i hi]
    · rw [frame _ (by omega),h.image.goal]
  have one := h.live.2.1
  have len := h.len
  have last := h.boundary
  have h₀ : (reset m 0).toNat = n := by
    change (m 126 * m 9).toNat = n
    rw [BitVec.toNat_mul,one,Nat.mul_one,Nat.mod_eq_of_lt (m 126).isLt,len]
  have h₁ : (reset m 1).toNat = 128*n := by
    change (m 127 - m 126 - m 9).toNat = 128*n
    have e : (m 127 - m 126).toNat = 128*n+1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have first : drive checkCode ρ 3 ⟨0,r,m⟩ = .running ⟨initV.length,r,reset m⟩ := rfl
  rw [show reserve n = 3+(9*n+8) by unfold reserve; omega,
    exec_split _ _ _ _ ⟨0,r,m⟩,first]
  exact verify_exec initV r x (128*n) ρ (reset m) him h₀ h₁

def Exit (Q : List Instr) (x : Instance n) (ρ : Nat → BitVec (wordLength n x.bits)) : Prop :=
  ∀ (r t B : Nat) m, Seal x m B →
    exec Q ρ (t+reserve n) 61 r m = some (verdict x (some (m 2).toNat))

theorem exit_place (ρ : Nat → BitVec (wordLength n x.bits))
    (pre tail : List Instr) (hp : pre.length = 61) :
    Exit (place pre checkCode tail) x ρ := by
  intro r t B m h
  have l : loc pre checkCode 0 = 61 := by simp [loc,hp]
  rw [←l,exec_place,Nat.add_comm t]
  exact exec_more_fuel _ _ _ _ ⟨0,r,m⟩ _ (check_run ρ r m h)

theorem checked_exec (pre P : List Instr) (ρ : Nat → BitVec (wordLength n x.bits))
    (finish : Exit (compile pre P) x ρ)
    (B : Nat) (s : Config (wordLength n x.bits)) (hl : Seal x s.mem B) :
    exec (compile pre P) ρ (4*B+2+reserve n) (slot pre s.pc) s.r s.mem =
      some (verdict x (search P ρ B s)) := by
  induction B generalizing s with
  | zero =>
    rw [show 4*0+2+reserve n = reserve n+1+1 by omega]
    by_cases hp : s.pc < P.length
    · have hf : (compile pre P).getD (slot pre s.pc) .reject =
          .blt 8 9 (slot pre P.length) := fetch pre P hp 0 (by decide)
      have hj : s.mem 8 < s.mem 9 := by
        rw [BitVec.lt_def, hl.live.1, hl.live.2.1]
        decide
      rw [exec, hf]
      simp only [hj, ite_true]
      exact stop_exec pre P ρ _ P.length s.r s.mem (Nat.le_refl _)
    · exact stop_exec pre P ρ _ s.pc s.r s.mem (by omega)
  | succ B ih =>
    by_cases hp : s.pc < P.length
    · have hf : (compile pre P).getD (slot pre s.pc) .reject =
          .blt 8 9 (slot pre P.length) := fetch pre P hp 0 (by decide)
      have hs : (compile pre P).getD (slot pre s.pc+1) .reject =
          .sub 8 8 9 := fetch pre P hp 1 (by decide)
      have hj : ¬ s.mem 8 < s.mem 9 := by
        rw [BitVec.lt_def, hl.live.1, hl.live.2.1]
        omega
      obtain ⟨hl', hd⟩ := decrement hl
      have hg : patch s.mem B 9 < patch s.mem B 10 := by
        rw [BitVec.lt_def,hl'.live.2.1,hl'.live.2.2]; decide
      rw [show 4*(B+1)+2+reserve n = (4*B+2+reserve n)+2+1+1 by omega, exec, hf]
      simp only [ite_eq_right hj]
      rw [exec, hs]
      simp only [hd]
      change exec (compile pre P) ρ (4*B+2+reserve n+2) (slot pre s.pc+2) s.r (patch s.mem B) = _
      rw [gate_exec pre P ρ _ s.pc s.r (patch s.mem B) hp hg, search]
      by_cases ha : allowed (patch s.mem B) (P.getD s.pc .reject) = true
      · simp only [ha, ite_true]
        cases ht : tick P ρ ⟨s.pc, s.r, patch s.mem B⟩ with
        | halted v =>
          cases v
          · rfl
          · exact finish s.r (4*B+2) B _ hl'
        | running s' =>
          exact ih s' (next P ρ s.pc s.r _ _ hl' ha s' ht)
      · simp only [ite_eq_right ha]; rfl
    · have hi : P.getD s.pc .reject = .reject := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [show 4*(B+1)+2+reserve n = 4*(B+1)+1+reserve n+1 by omega,
        stop_exec pre P ρ _ s.pc s.r s.mem (by omega)]
      simp only [search, tick, hi, allowed, addrOK, blocked]; rfl

#print axioms accepted
#print axioms check_run
#print axioms exit_place
#print axioms checked_exec
end Stage49.Lock
