import Submission.ExecutionBridge
/-!
A finite instruction transformer for a capped fast path. The prefix is arbitrary,
including a dispatcher and initialization of cells 8,9,10. Its correctness and
cost must be proved separately. Terminal paths are genuine official exec runs.
-/
namespace Stage48.Watchdog
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Fixed cells 8,9,10 hold countdown, one, and sixteen. -/
def Live {w : Nat} (m : Nat → BitVec w) (B : Nat) : Prop :=
  (m 8).toNat = B ∧ (m 9).toNat = 1 ∧ (m 10).toNat = 16

def patch {w : Nat} (m : Nat → BitVec w) (B : Nat) : Nat → BitVec w :=
  fun a => if a = 8 then BitVec.ofNat w B else m a

def bad (i : Nat) : Bool := i == 8 || i == 9 || i == 10

/-- Test direct writes at compile time, including rand. -/
def blocked : Instr → Bool
  | .one i | .add i .. | .sub i .. | .mul i .. | .div i .. | .rem i ..
  | .and i .. | .or i .. | .xor i .. | .shl i .. | .shr i .. | .load i .. | .rand i => bad i
  | _ => false

def slot (pre : List Instr) (j : Nat) := pre.length + 4*j

def payload (pre : List Instr) (i : Instr) : Instr :=
  if blocked i then .reject else
    match i with
    | .blt a b j => .blt a b (slot pre j)
    | i => i

/-- A store to an address below 16 terminates with rejection.
All other opcodes have a branch that always falls through. -/
def gate (stop : Nat) : Instr → Instr
  | .store a _ => .blt a 10 stop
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

private theorem fetch (pre P : List Instr) {pc : Nat} (hp : pc < P.length)
    (k : Nat) (hk : k < 4) :
    (compile pre P).getD (slot pre pc+k) .reject =
      (fragment pre (slot pre P.length) (P.getD pc .reject)).getD k .reject := by
  have h := body_fetch pre (slot pre P.length) P pc k hp hk
  simp only [compile, slot, List.getD_eq_getElem?_getD] at h ⊢
  rw [List.getElem?_append_right (by omega), show pre.length+4*pc+k-pre.length = 4*pc+k by omega]
  exact h

private theorem stop_exec {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (t pc r : Nat) (m : Nat → BitVec w) (hp : P.length ≤ pc) :
    exec (compile pre P) ρ (t+1) (slot pre pc) r m = some false := by
  have hl : (compile pre P).length ≤ slot pre pc := by
    rw [compile, List.length_append, body_length, slot]
    omega
  rw [exec, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
  rfl

def addrOK {w : Nat} (m : Nat → BitVec w) : Instr → Bool
  | .store a _ => decide (16 ≤ (m a).toNat)
  | _ => true

def allowed {w : Nat} (m : Nat → BitVec w) (i : Instr) := addrOK m i && !blocked i

/-- Semantics with an explicit timeout and a fresh countdown value before every step. -/
def capped {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) : Nat → Config w → Bool
  | 0, _ => false
  | B+1, s =>
    let m := patch s.mem B
    if allowed m (P.getD s.pc .reject) then
      match tick P ρ ⟨s.pc, s.r, m⟩ with
      | .running s' => capped P ρ B s'
      | .halted v => v
    else false

private theorem live_write {w : Nat} {m : Nat → BitVec w} {B : Nat}
    (h : Live m B) (a : Nat) (v : BitVec w) (ha : bad a = false) :
    Live (fun j => if j = a then v else m j) B := by
  simp [bad] at ha
  unfold Live
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact h

private theorem live_tick {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (pc r : Nat) (m : Nat → BitVec w) (B : Nat) (h : Live m B)
    (ha : allowed m (P.getD pc .reject) = true) (s' : Config w)
    (ht : tick P ρ ⟨pc, r, m⟩ = .running s') : Live s'.mem B := by
  cases hi : P.getD pc .reject <;>
    simp only [tick, hi, allowed, blocked, addrOK] at ht ha
  all_goals try contradiction
  all_goals cases ht
  all_goals first
    | exact h
    | (apply live_write h; simp_all [bad]; try omega)

private theorem dec_live {w : Nat} (m : Nat → BitVec w) (B : Nat) (h : Live m (B+1)) :
    Live (patch m B) B ∧ m 8 - m 9 = BitVec.ofNat w B := by
  obtain ⟨hc,hu,hg⟩ := h
  have hn : B < 2^w := by have := (m 8).isLt; omega
  constructor
  · simp [Live, patch, hu, hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · rw [BitVec.toNat_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    omega

/-- Relocated last operation, with its true instruction cost and tape index. -/
private theorem last_exec {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (t pc r : Nat) (m : Nat → BitVec w) (hp : pc < P.length) :
    exec (compile pre P) ρ (t+1) (slot pre pc+3) r m =
      if blocked (P.getD pc .reject) then some false else
        match tick P ρ ⟨pc, r, m⟩ with
        | .running s' => exec (compile pre P) ρ t (slot pre s'.pc) s'.r s'.mem
        | .halted v => some v := by
  have hf : (compile pre P).getD (slot pre pc+3) .reject = payload pre (P.getD pc .reject) :=
    fetch pre P hp 3 (by decide)
  have he : slot pre pc+3+1 = slot pre (pc+1) := by unfold slot; omega
  rw [exec, hf]
  by_cases hb : blocked (P.getD pc .reject) = true
  · simp only [payload, hb, ite_true]
  · simp only [payload, ite_eq_right hb]
    cases hi : P.getD pc .reject <;> simp only [tick, hi, he]
    split <;> rfl

private theorem gate_exec {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (t pc r : Nat) (m : Nat → BitVec w) (hp : pc < P.length) (hg : (m 10).toNat = 16) :
    exec (compile pre P) ρ (t+2) (slot pre pc+2) r m =
      if allowed m (P.getD pc .reject) then
        match tick P ρ ⟨pc, r, m⟩ with
        | .running s' => exec (compile pre P) ρ t (slot pre s'.pc) s'.r s'.mem
        | .halted v => some v
      else some false := by
  have hf : (compile pre P).getD (slot pre pc+2) .reject =
      gate (slot pre P.length) (P.getD pc .reject) := fetch pre P hp 2 (by decide)
  have he : exec (compile pre P) ρ (t+2) (slot pre pc+2) r m =
      if addrOK m (P.getD pc .reject)
      then exec (compile pre P) ρ (t+1) (slot pre pc+3) r m else some false := by
    rw [exec, hf]
    cases hi : P.getD pc .reject <;> simp only [gate, addrOK, BitVec.lt_def, Nat.lt_irrefl,
      ite_false, ite_true]
    rw [hg]
    split
    · rename_i h
      simp only [decide_eq_true_eq, Nat.not_le_of_lt h, ite_false]
      exact stop_exec pre P ρ t P.length r m (Nat.le_refl _)
    · rename_i h
      simp only [decide_eq_true_eq, Nat.le_of_not_lt h, ite_true]
  rw [he, last_exec pre P ρ t pc r m hp, allowed]
  cases addrOK m (P.getD pc .reject) <;> cases blocked (P.getD pc .reject) <;> rfl

/-- Exact verdict, even on a looping, out-of-bounds, or unsafe body.
A budget of zero rejects before executing any body instruction. -/
theorem compiled_exec {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (B : Nat) (s : Config w) (hl : Live s.mem B) :
    exec (compile pre P) ρ (4*B+2) (slot pre s.pc) s.r s.mem =
      some (capped P ρ B s) := by
  induction B generalizing s with
  | zero =>
    by_cases hp : s.pc < P.length
    · have hf : (compile pre P).getD (slot pre s.pc) .reject =
          .blt 8 9 (slot pre P.length) := fetch pre P hp 0 (by decide)
      have hj : s.mem 8 < s.mem 9 := by
        rw [BitVec.lt_def, hl.1, hl.2.1]
        decide
      rw [exec, hf]
      simp only [hj, ite_true]
      exact stop_exec pre P ρ 0 P.length s.r s.mem (Nat.le_refl _)
    · exact stop_exec pre P ρ 1 s.pc s.r s.mem (by omega)
  | succ B ih =>
    by_cases hp : s.pc < P.length
    · have hf : (compile pre P).getD (slot pre s.pc) .reject =
          .blt 8 9 (slot pre P.length) := fetch pre P hp 0 (by decide)
      have hs : (compile pre P).getD (slot pre s.pc+1) .reject =
          .sub 8 8 9 := fetch pre P hp 1 (by decide)
      have hj : ¬ s.mem 8 < s.mem 9 := by
        rw [BitVec.lt_def, hl.1, hl.2.1]
        omega
      obtain ⟨hl', hd⟩ := dec_live s.mem B hl
      rw [show 4*(B+1)+2 = (4*B+2)+2+1+1 by omega, exec, hf]
      simp only [ite_eq_right hj]
      rw [exec, hs]
      simp only [hd]
      change exec (compile pre P) ρ (4*B+2+2) (slot pre s.pc+2) s.r (patch s.mem B) = _
      rw [gate_exec pre P ρ (4*B+2) s.pc s.r (patch s.mem B) hp hl'.2.2, capped]
      by_cases ha : allowed (patch s.mem B) (P.getD s.pc .reject) = true
      · simp only [ha, ite_true]
        cases ht : tick P ρ ⟨s.pc, s.r, patch s.mem B⟩ with
        | halted v => rfl
        | running s' =>
          exact ih s' (live_tick P ρ s.pc s.r _ _ hl' ha s' ht)
      · simp only [ite_eq_right ha]
    · have hi : P.getD s.pc .reject = .reject := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [stop_exec pre P ρ _ s.pc s.r s.mem (by omega)]
      simp only [capped, tick, hi, allowed, addrOK, blocked]; rfl

/-- The source may use the ordinary instruction set, provided a shadow
countdown in cell 8 cannot change its step, except cell 8 itself. -/
def patchState {w : Nat} (s : Config w) (B : Nat) : Config w :=
  ⟨s.pc, s.r, patch s.mem B⟩

def patchOutcome {w : Nat} (B : Nat) : Outcome w → Outcome w
  | .running s => .running (patchState s B)
  | .halted v => .halted v

def Safe {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) (s : Config w) : Prop :=
  ∀ B : Nat, allowed (patch s.mem B) (P.getD s.pc .reject) = true ∧
    tick P ρ (patchState s B) = patchOutcome B (tick P ρ s)

private theorem patch_patch {w : Nat} (m : Nat → BitVec w) (u v : Nat) :
    patch (patch m u) v = patch m v := by
  funext a
  unfold patch
  split <;> rfl

private theorem capped_patch {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (B u : Nat) (s : Config w) :
    capped P ρ B (patchState s u) = capped P ρ B s := by
  cases B with
  | zero => rfl
  | succ B => simp only [capped, patchState, patch_patch]

/-- No verdict change on a safe source trace that fits the budget. -/
theorem capped_agrees {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (B : Nat) (s : Config w) (v : Bool)
    (safe : ∀ j < B, ∀ s', drive P ρ j s = .running s' → Safe P ρ s')
    (hv : exec P ρ B s.pc s.r s.mem = some v) : capped P ρ B s = v := by
  induction B generalizing s with
  | zero => simp [exec] at hv
  | succ B ih =>
    have hs := safe 0 (by omega) s rfl B
    rw [capped]
    simp only [hs.1, ite_true]
    have hstep : tick P ρ ⟨s.pc, s.r, patch s.mem B⟩ = patchOutcome B (tick P ρ s) := hs.2
    rw [hstep]
    rw [exec_tick P ρ B s] at hv
    cases ht : tick P ρ s with
    | halted b => simpa only [ht, patchOutcome, Option.some.injEq] using hv
    | running s' =>
      simp only [patchOutcome, capped_patch]
      apply ih s'
      · intro j hj z hz
        exact safe (j+1) (by omega) z (by simpa only [drive, ht] using hz)
      · simpa only [ht] using hv

theorem compiled_agrees {w : Nat} (pre P : List Instr) (ρ : Nat → BitVec w)
    (B : Nat) (s : Config w) (v : Bool) (hl : Live s.mem B)
    (safe : ∀ j < B, ∀ s', drive P ρ j s = .running s' → Safe P ρ s')
    (hv : exec P ρ B s.pc s.r s.mem = some v) :
    exec (compile pre P) ρ (4*B+2) (slot pre s.pc) s.r s.mem = some v := by
  rw [compiled_exec pre P ρ B s hl, capped_agrees P ρ B s v safe hv]

/-- Includes all preceding instructions and permits a nonzero tape cursor. -/
theorem after_prefix {n : Nat} (pre P : List Instr) (x : Instance n)
    (ρ : Nat → BitVec (wordLength n x.bits)) (t B : Nat) (s : Config (wordLength n x.bits))
    (hl : Live s.mem B)
    (hd : drive (compile pre P) ρ t ⟨0,0,loadWords _ x.input⟩ =
      .running ⟨slot pre s.pc, s.r, s.mem⟩) :
    run (compile pre P) x ρ (t+(4*B+2)) = some (capped P ρ B s) := by
  exact (exec_split (compile pre P) ρ t (4*B+2) ⟨0,0,loadWords _ x.input⟩).trans
    (by rw [hd]; exact compiled_exec pre P ρ B s hl)

#print axioms compiled_exec
#print axioms capped_agrees
#print axioms compiled_agrees
#print axioms after_prefix
end Stage48.Watchdog
