import Lean
import Submission.Statement

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum

/-- Explicit intermediate configurations, without changing the trusted semantics. -/
structure Config (w : Nat) where
  pc : Nat
  r : Nat
  mem : Nat → BitVec w

inductive Outcome (w : Nat) where
  | running (s : Config w)
  | halted (b : Bool)

def tick {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (s : Config w) : Outcome w :=
  let m := s.mem
  let write (i : Nat) (v : BitVec w) :=
    Outcome.running ⟨s.pc + 1, s.r, fun x => if x = i then v else m x⟩
  match P.getD s.pc .reject with
  | .one i => write i 1
  | .add i j k => write i (m j + m k)
  | .sub i j k => write i (m j - m k)
  | .mul i j k => write i (m j * m k)
  | .div i j k => write i (m j / m k)
  | .rem i j k => write i (m j % m k)
  | .and i j k => write i (m j &&& m k)
  | .or i j k => write i (m j ||| m k)
  | .xor i j k => write i (m j ^^^ m k)
  | .shl i j k => write i (m j <<< m k)
  | .shr i j k => write i (m j >>> m k)
  | .load i j => write i (m (m j).toNat)
  | .store i j => write (m i).toNat (m j)
  | .rand i => .running ⟨s.pc + 1, s.r + 1, fun x => if x = i then ρ s.r else m x⟩
  | .blt i j l => .running ⟨if m i < m j then l else s.pc + 1, s.r, m⟩
  | .accept => .halted true
  | .reject => .halted false

def drive {w : Nat} (P : List Instr) (ρ : Nat → BitVec w) :
    Nat → Config w → Outcome w
  | 0, s => .running s
  | k + 1, s =>
    match tick P ρ s with
    | .running s' => drive P ρ k s'
    | .halted b => .halted b

theorem exec_tick {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (t : Nat) (s : Config w) :
    exec P ρ (t + 1) s.pc s.r s.mem =
      match tick P ρ s with
      | .running s' => exec P ρ t s'.pc s'.r s'.mem
      | .halted b => some b := by
  cases h : P.getD s.pc .reject <;> simp only [tick, exec, h]

/-- Exact additive fuel accounting: a segment is not an uncharged oracle. -/
theorem exec_split {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (k t : Nat) (s : Config w) :
    exec P ρ (k + t) s.pc s.r s.mem =
      match drive P ρ k s with
      | .running s' => exec P ρ t s'.pc s'.r s'.mem
      | .halted b => some b := by
  induction k generalizing s with
  | zero => simp [drive]
  | succ k ih =>
    rw [Nat.succ_add, exec_tick P ρ (k + t) s]
    cases h : tick P ρ s with
    | halted b => simp [drive, h]
    | running s' =>
      simp only [drive, h]
      exact ih s'

theorem exec_more_fuel {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (k t : Nat) (s : Config w) (b : Bool)
    (hv : exec P ρ k s.pc s.r s.mem = some b) :
    exec P ρ (k + t) s.pc s.r s.mem = some b := by
  have hz := exec_split P ρ k 0 s
  rw [Nat.add_zero, hv] at hz
  rw [exec_split P ρ k t s]
  cases h : drive P ρ k s with
  | running s' => simp [h, exec] at hz
  | halted b' =>
    simpa [h] using hz.symm

/-- A run of t steps can only inspect the next t random words. -/
theorem exec_tape_local {w : Nat} (P : List Instr) (ρ σ : Nat → BitVec w)
    (t pc r : Nat) (m : Nat → BitVec w)
    (hρ : ∀ j, r ≤ j → j < r + t → ρ j = σ j) :
    exec P ρ t pc r m = exec P σ t pc r m := by
  induction t generalizing pc r m with
  | zero => rfl
  | succ t ih =>
    cases h : P.getD pc .reject <;> simp only [exec, h]
    all_goals first
      | rfl
      | (apply ih; intro j hj hj'; apply hρ j <;> omega)
      | (rw [hρ r (Nat.le_refl _) (by omega)];
         apply ih; intro j hj hj'; apply hρ j <;> omega)

/-- No reachable or unreachable instruction in this program reads randomness. -/
def NoRandom (P : List Instr) : Prop :=
  ∀ pc, match P.getD pc .reject with
    | .rand _ => False
    | _ => True

theorem exec_no_random {w : Nat} (P : List Instr) (hP : NoRandom P)
    (ρ σ : Nat → BitVec w) (t pc r : Nat) (m : Nat → BitVec w) :
    exec P ρ t pc r m = exec P σ t pc r m := by
  induction t generalizing pc r m with
  | zero => rfl
  | succ t ih =>
    have hn := hP pc
    cases h : P.getD pc .reject <;> simp only [exec, h]
    all_goals first
      | rfl
      | exact False.elim (by simpa only [h] using hn)
      | apply ih

theorem count_all_prefixes (p : Nat → Prop) [DecidablePred p] (N : Nat)
    (hp : ∀ s, s < N → p s) : count p N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hn : p N := hp N (by omega)
    have hi : count p N = N := ih (fun s hs => hp s (by omega))
    simp only [count, if_pos hn, hi]

/-- Universal deterministic verdict implies the actual official finite-prefix condition. -/
theorem correct_of_all_tapes {n : Nat} (P : List Instr) (x : Instance n)
    (t : Nat) (b : Bool) (hb : b = true ↔ x.yes)
    (hv : ∀ ρ, run P x ρ t = some b) : Correct P x := by
  refine ⟨t, ?_, ?_⟩
  · intro ρ
    rw [hv ρ] <;> rfl
  · cases b with
    | false =>
      right
      have hn : ¬ x.yes := by
        intro hy
        have he := hb.mpr hy
        cases he
      refine ⟨hn, ?_⟩
      rw [count_all_prefixes _ _ (fun s _ => hv (tape _ s))]
      omega
    | true =>
      left
      refine ⟨hb.mp rfl, ?_⟩
      rw [count_all_prefixes _ _ (fun s _ => hv (tape _ s))]
      omega

theorem correct_of_deterministic_run {n : Nat} (P : List Instr) (hP : NoRandom P)
    (x : Instance n) (t : Nat) (b : Bool) (hb : b = true ↔ x.yes)
    (hv : run P x (fun _ => 0) t = some b) : Correct P x := by
  apply correct_of_all_tapes P x t b hb
  intro ρ
  unfold run at hv ⊢
  rw [exec_no_random P hP ρ (fun _ => 0) t 0 0 (loadWords _ x.input)]
  exact hv

#print axioms exec_tick
#print axioms exec_split
#print axioms exec_more_fuel
#print axioms exec_tape_local
#print axioms exec_no_random
#print axioms count_all_prefixes
#print axioms correct_of_all_tapes
#print axioms correct_of_deterministic_run

end SpeedrunDraft
