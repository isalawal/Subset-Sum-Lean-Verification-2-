import Submission.Statement
import Box

/-! Exact finite tape arithmetic, using the definitions in the official statement. -/
namespace Stage48.Randomness
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1000000

theorem total_succ (n : Nat) (f : Nat → Nat) : total (n+1) f = total n f + f n := rfl

theorem totals {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_mono {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem total_append (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun i => f (i+a)) := by
  induction b with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, total, ih, total_succ n, Nat.add_assoc, Nat.add_comm n a]

theorem total_const (n c : Nat) : total n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ n, total_succ n, total_succ n, ih]
    omega

theorem total_scale (n c : Nat) (f : Nat → Nat) :
    total n (fun i => c*f i) = c * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ n, total_succ n, ih, Nat.mul_add]

theorem total_swap (a b : Nat) (f : Nat → Nat → Nat) :
    total a (fun i => total b (f i)) =
    total b (fun j => total a (fun i => f i j)) := by
  induction a with
  | zero => simp only [total, total_const, Nat.mul_zero]
  | succ a ih =>
    rw [total_succ a, ih]
    simp only [total_succ,total_add]

theorem total_blocks (a b : Nat) (f : Nat → Nat) :
    total (a*b) f = total b (fun j => total a (fun i => f (i+a*j))) := by
  induction b with
  | zero => simp [total]
  | succ n ih => rw [Nat.mul_succ, total_append, ih, total_succ n]

/-- Exact mod law including the favored low residues, valid for arbitrary payoffs. -/
theorem total_mod {d : Nat} (B : Nat) (hd : 0 < d) (f : Nat → Nat) :
    total B (fun z => f (z%d)) = B/d * total d f + total (B%d) f := by
  conv => lhs; arg 1; rw [← Nat.div_add_mod B d]
  rw [total_append, total_blocks]
  have h (k j : Nat) (hk : k ≤ d) :
      total k (fun i => f ((i+d*j)%d)) = total k f := by
    exact totals fun i hi => by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i < d)]
  rw [h _ _ (Nat.le_of_lt (Nat.mod_lt B hd))]
  have hf : (fun j => total d (fun i => f ((i+d*j)%d))) = fun _ : Nat => total d f :=
    funext (fun j => h d j (Nat.le_refl _))
  rw [hf,total_const]

theorem official_count (p : Nat → Prop) [DecidablePred p] (N : Nat) :
    count p N = total N (fun i => if p i then 1 else 0) := by
  induction N with
  | zero => rfl
  | succ n ih => rw [count, total, ih]

/-- Reindexing an official seed by its first word and its entire suffix. -/
theorem tape_first {w i : Nat} (hi : i < 2^w) (j : Nat) :
    (tape w (i + 2^w*j) 0).toNat = i := by
  simp [tape, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem tape_rest {w i : Nat} (hi : i < 2^w) (j : Nat) :
    (fun k => tape w (i + 2^w*j) (k+1)) = tape w j := by
  funext k
  unfold tape
  rw [Nat.mul_succ, Nat.add_comm (w*k), Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hi,
    Nat.zero_add]

/-- A terminal Boolean or a state-dependent uniform menu. Only i<d is reachable
    when d>0. No continuation may inspect the discarded quotient of a random word. -/
inductive Tree
  | stop (b : Bool)
  | ask (d : Nat) (next : Nat → Tree)

/-- A menu consumes one word. The remaining words may be used adaptively. -/
def Tree.read {w : Nat} : Tree → (Nat → BitVec w) → Bool
  | .stop b, _ => b
  | .ask d next, ρ => (next ((ρ 0).toNat % d)).read (fun k => ρ (k+1))

/-- Exactly the official seed count for a tree, at any horizon, including padding. -/
def hits (w t : Nat) (v : Bool) (T : Tree) : Nat :=
  count (fun s => T.read (tape w s) = v) (2^(w*t))

theorem hits_stop (w t : Nat) (v b : Bool) :
    hits w t v (.stop b) = if b = v then (2^w)^t else 0 := by
  rw [hits,official_count,Nat.pow_mul]
  change total ((2^w)^t) (fun _ => if b = v then 1 else 0) = _
  rw [total_const]
  split <;> simp

/-- Product law: the first word ranges independently of the entire t-word suffix.
    The suffix is used with the selected subtree, not averaged across histories. -/
theorem hits_ask (w t d : Nat) (v : Bool) (next : Nat → Tree) :
    hits w (t+1) v (.ask d next) =
      total (2^w) (fun i => hits w t v (next (i%d))) := by
  rw [hits,official_count,Nat.mul_succ,Nat.add_comm (w*t),Nat.pow_add,total_blocks]
  rw [total_swap (2^(w*t)) (2^w) (fun j i =>
    if (Tree.ask d next).read (tape w (i+2^w*j)) = v then 1 else 0)]
  apply totals
  intro i hi
  rw [hits,official_count]
  apply totals
  intro j _
  rw [Tree.read, tape_first hi, tape_rest hi]

theorem hits_mod (w t : Nat) {d : Nat} (hd : 0 < d) (v : Bool) (next : Nat → Tree) :
    hits w (t+1) v (.ask d next) =
      2^w/d * total d (fun i => hits w t v (next i)) +
        total (2^w%d) (fun i => hits w t v (next i)) := by
  rw [hits_ask]
  exact total_mod (2^w) hd (fun i => hits w t v (next i))

/-- Two real instructions consume precisely the word modeled by Tree.read.
    Reuse the destination for the raw word and the residue to erase the quotient.
    The modulus register must differ from that destination. -/
theorem rand_rem {w : Nat} (P : List Instr) (ρ : Nat → BitVec w)
    (t pc r i j : Nat) (m : Nat → BitVec w)
    (h₁ : P.getD pc .reject = .rand i)
    (h₂ : P.getD (pc+1) .reject = .rem i i j) (hji : j ≠ i) :
    exec P ρ (t+2) pc r m =
      exec P ρ t (pc+2) (r+1) (fun x =>
        if x = i then BitVec.ofNat w ((ρ r).toNat % (m j).toNat) else m x) := by
  rw [exec, h₁]
  dsimp only
  rw [exec,h₂]
  dsimp only
  simp only [ite_eq_right hji]
  congr 1
  funext x
  by_cases h : x = i
  · simp [h, ← BitVec.toNat_umod]
  · simp [h]

#print axioms total_mod
#print axioms tape_first
#print axioms tape_rest
#print axioms hits_ask
#print axioms hits_mod
#print axioms rand_rem
end Stage48.Randomness
