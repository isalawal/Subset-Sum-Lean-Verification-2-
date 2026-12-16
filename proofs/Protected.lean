import Stage49.bounds.proof.Timer
import Verifier
/-! This strengthening adapts the four-instruction compiler from
Stage48/bounds/proof/Watchdog.lean. Two read-only registers bind the
original input. Stores cannot reach it. A putative acceptance transfers
control to PC 61 with a mask in register 2. Even malicious payloads are
subject to these restrictions. -/
namespace Stage49.Lock
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage48.RAM
open Stage48.Watchdog (Live patch slot)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def bad (i : Nat) : Bool := Stage48.Watchdog.bad i || decide (126 ≤ i)

/-- Test direct writes at compile time, including rand. -/
def blocked : Instr → Bool
  | .one i | .add i .. | .sub i .. | .mul i .. | .div i .. | .rem i ..
  | .and i .. | .or i .. | .xor i .. | .shl i .. | .shr i .. | .load i .. | .rand i => bad i
  | _ => false

def payload (pre : List Instr) (i : Instr) : Instr :=
  if blocked i then .reject else
    match i with
    | .blt a b j => .blt a b (slot pre j)
    | .accept => .blt 9 10 61
    | i => i

/-- A store to an address below the first free word terminates with rejection.
All other opcodes have a branch that always falls through. -/
def gate (stop : Nat) : Instr → Instr
  | .store a _ => .blt a 127 stop
  | _ => .blt 9 9 stop

def fragment (pre : List Instr) (stop : Nat) (i : Instr) : List Instr :=
  [.blt 8 9 stop, .sub 8 8 9, gate stop i, payload pre i]

def body (pre : List Instr) (stop : Nat) : List Instr → List Instr
  | [] => []
  | i :: is => fragment pre stop i ++ body pre stop is

/-- Stop is one past the end, where the unmodified machine rejects. -/
def compile (pre P : List Instr) := pre ++ body pre (slot pre P.length) P

private theorem body_length (pre : List Instr) (stop : Nat) (P : List Instr) :
    (body pre stop P).length = 4*P.length := by
  induction P with
  | nil => rfl
  | cons i is ih =>
    simp only [body, List.length_append, ih, List.length_cons]
    have h : (fragment pre stop i).length = 4 := rfl
    omega

private theorem body_fetch (pre : List Instr) (stop : Nat) (P : List Instr)
    (pc k : Nat) (hp : pc < P.length) (hk : k < 4) :
    (body pre stop P).getD (4*pc+k) .reject =
      (fragment pre stop (P.getD pc .reject)).getD k .reject := by
  induction P generalizing pc with
  | nil => simp at hp
  | cons i is ih =>
    cases pc with
    | zero =>
      simp only [body, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some]
      rw [List.getElem?_append_left (by exact hk : k < (fragment pre stop i).length)]
    | succ pc =>
      have he := ih pc (by simpa using hp)
      simp only [body, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at he ⊢
      have hl : (fragment pre stop i).length = 4 := rfl
      rw [List.getElem?_append_right (by omega), hl, show 4*(pc+1)+k-4 = 4*pc+k by omega]
      exact he

theorem fetch (pre P : List Instr) {pc : Nat} (hp : pc < P.length)
    (k : Nat) (hk : k < 4) :
    (compile pre P).getD (slot pre pc+k) .reject =
      (fragment pre (slot pre P.length) (P.getD pc .reject)).getD k .reject := by
  have h := body_fetch pre (slot pre P.length) P pc k hp hk
  simp only [compile, slot, List.getD_eq_getElem?_getD] at h ⊢
  rw [List.getElem?_append_right (by omega), show pre.length+4*pc+k-pre.length = 4*pc+k by omega]
  exact h

theorem stop_exec {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (t pc r : Nat) (m : Nat → BitVec w) (hp : P.length ≤ pc) :
    exec (compile pre P) ρ (t+1) (slot pre pc) r m = some false := by
  have hl : (compile pre P).length ≤ slot pre pc := by
    rw [compile, List.length_append, body_length, slot]
    omega
  rw [exec, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
  rfl

def addrOK {w : Nat} (m : Nat → BitVec w) : Instr → Bool
  | .store a _ => decide ((m 127).toNat ≤ (m a).toNat)
  | _ => true

def allowed {w : Nat} (m : Nat → BitVec w) (i : Instr) := addrOK m i && !blocked i


/-- Returns the submitted mask or a failed search. -/
def search {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) : Nat → Config w → Option Nat
  | 0, _ => none
  | B+1, s =>
    let m := patch s.mem B
    if allowed m (P.getD s.pc .reject) then
      match tick P ρ ⟨s.pc, s.r, m⟩ with
      | .running s' => search P ρ B s'
      | .halted v => if v then some (m 2).toNat else none
    else none


variable {n : Nat} {x : Instance n}

structure Seal (x : Instance n) (m : Nat → BitVec (wordLength n x.bits)) (B : Nat) : Prop where
  hn : 2 ≤ n
  live : Live m B
  len : (m 126).toNat = n
  boundary : (m 127).toNat = 128*n+n+1
  image : Image x (128*n) m

theorem Seal.write {m : Nat → BitVec (wordLength n x.bits)} {B : Nat} (h : Seal x m B)
    (a : Nat) (v : BitVec (wordLength n x.bits))
    (ok : bad a = false ∨ (m 127).toNat ≤ a) :
    Seal x (fun j => if j = a then v else m j) B := by
  have ha := h.hn
  have hb := h.boundary
  simp only [bad,Stage48.Watchdog.bad,Bool.or_eq_false_iff,beq_eq_false_iff_ne,
    decide_eq_false_iff_not] at ok
  have sep : a ≠ 8 ∧ a ≠ 9 ∧ a ≠ 10 ∧ a ≠ 126 ∧ a ≠ 127 ∧
      (a < 128*n ∨ 128*n+n < a) := by omega
  obtain ⟨e,f,g,i,j,k⟩ := sep
  refine ⟨ha,?_,?_,?_,h.image.low,h.image.high,?_,?_⟩
  · simpa only [Live,ite_eq_right e.symm,ite_eq_right f.symm,ite_eq_right g.symm] using h.live
  · simpa only [ite_eq_right i.symm] using h.len
  · simpa only [ite_eq_right j.symm] using hb
  · intro l hl
    simpa only [ite_eq_right (show 128*n+l ≠ a by omega)] using h.image.items l hl
  · simpa only [ite_eq_right (show 128*n+n ≠ a by omega)] using h.image.goal

theorem next (P : List Instr) (ρ : Nat → BitVec (wordLength n x.bits))
    (pc r : Nat) (m : Nat → BitVec (wordLength n x.bits)) (B : Nat) (h : Seal x m B)
    (ha : allowed m (P.getD pc .reject) = true) (s' : Config (wordLength n x.bits))
    (ht : tick P ρ ⟨pc, r, m⟩ = .running s') : Seal x s'.mem B := by
  cases hi : P.getD pc .reject <;>
    simp only [tick,hi,allowed,blocked,addrOK,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true'] at ht ha
  all_goals try contradiction
  all_goals cases ht
  all_goals first
    | exact h
    | (apply h.write; first | exact Or.inl ha.2 | exact Or.inr ha.1)

theorem decrement {m : Nat → BitVec (wordLength n x.bits)} {B : Nat}
    (h : Seal x m (B+1)) : Seal x (patch m B) B ∧
      m 8 - m 9 = BitVec.ofNat (wordLength n x.bits) B := by
  obtain ⟨hc,hu,hg⟩ := h.live
  have hn : B < 2^wordLength n x.bits := by have := (m 8).isLt; omega
  constructor
  · refine ⟨h.hn,?_,h.len,h.boundary,h.image.low,h.image.high,?_,?_⟩
    · simp [Live,patch,hu,hg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
    · intro l hl
      have := h.hn
      simpa only [patch,ite_eq_right (show 128*n+l ≠ 8 by omega)] using h.image.items l hl
    · have := h.hn
      simpa only [patch,ite_eq_right (show 128*n+n ≠ 8 by omega)] using h.image.goal
  · rw [BitVec.toNat_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    omega

/-- Relocated last operation, with its true instruction cost and tape index. -/
private theorem last_exec {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (t pc r : Nat) (m : Nat → BitVec w) (hp : pc < P.length) (hg : m 9 < m 10) :
    exec (compile pre P) ρ (t+1) (slot pre pc+3) r m =
      if blocked (P.getD pc .reject) then some false else
        match tick P ρ ⟨pc, r, m⟩ with
        | .running s' => exec (compile pre P) ρ t (slot pre s'.pc) s'.r s'.mem
        | .halted v => if v then exec (compile pre P) ρ t 61 r m else some false := by
  have hf : (compile pre P).getD (slot pre pc+3) .reject = payload pre (P.getD pc .reject) :=
    fetch pre P hp 3 (by decide)
  have he : slot pre pc+3+1 = slot pre (pc+1) := by unfold slot; omega
  rw [exec, hf]
  by_cases hb : blocked (P.getD pc .reject) = true
  · simp only [payload, hb, ite_true]
  · simp only [payload, ite_eq_right hb]
    cases hi : P.getD pc .reject <;> simp only [tick, hi, he, hg, ite_true, Bool.false_eq_true, ite_false]
    split <;> rfl

theorem gate_exec {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (t pc r : Nat) (m : Nat → BitVec w) (hp : pc < P.length) (hg : m 9 < m 10) :
    exec (compile pre P) ρ (t+2) (slot pre pc+2) r m =
      if allowed m (P.getD pc .reject) then
        match tick P ρ ⟨pc, r, m⟩ with
        | .running s' => exec (compile pre P) ρ t (slot pre s'.pc) s'.r s'.mem
        | .halted v => if v then exec (compile pre P) ρ t 61 r m else some false
      else some false := by
  have hf : (compile pre P).getD (slot pre pc+2) .reject =
      gate (slot pre P.length) (P.getD pc .reject) := fetch pre P hp 2 (by decide)
  have he : exec (compile pre P) ρ (t+2) (slot pre pc+2) r m =
      if addrOK m (P.getD pc .reject)
      then exec (compile pre P) ρ (t+1) (slot pre pc+3) r m else some false := by
    rw [exec, hf]
    cases hi : P.getD pc .reject <;> simp only [gate, addrOK, BitVec.lt_def, Nat.lt_irrefl,
      ite_false, ite_true]
    split
    · rename_i h
      simp only [decide_eq_true_eq, Nat.not_le_of_lt h, ite_false]
      exact stop_exec pre P ρ t P.length r m (Nat.le_refl _)
    · rename_i h
      simp only [decide_eq_true_eq, Nat.le_of_not_lt h, ite_true]
  rw [he, last_exec pre P ρ t pc r m hp hg, allowed]
  cases addrOK m (P.getD pc .reject) <;> cases blocked (P.getD pc .reject) <;> rfl


#print axioms Seal.write
#print axioms next
#print axioms decrement
#print axioms gate_exec
end Stage49.Lock
