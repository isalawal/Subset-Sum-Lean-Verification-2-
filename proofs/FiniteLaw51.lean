import Box

/-! Compiler-common integer semantics of the *ideal* finite experiment.
No RAM, word-size or real-analysis dependency. Capped choices condition only
on the local accepted symbol, never on later coverage/work/success.
The numerator and denominator are ghost values, not executable storage. -/
namespace Stage51.Probability
open Stage48.Randomness

inductive FinitePlan where
  | leaf (b : Bool)
  | menu (d : Nat) (next : Nat → FinitePlan)
  | capped (d : Nat) (g : Nat → Bool) (k : Nat) (next : Nat → FinitePlan)

def selected (d : Nat) (g : Nat → Bool) (f : Nat → Nat) :=
  total d (fun i => if g i then f i else 0)

def acceptedCount (d : Nat) (g : Nat → Bool) := selected d g (fun _ => 1)

/-- Independent definition of exact ideal mass. In a capped node, k has
no effect on ideal mass; finite proposal exhaustion is charged separately.
The child denominator can be scaled, but must be positive. -/
inductive ExactMass : FinitePlan → Nat → Nat → Prop
  | leaf (b : Bool) (D : Nat) (hD : 0 < D) :
      ExactMass (.leaf b) D (if b then D else 0)
  | menu {d C : Nat} {next : Nat → FinitePlan} {f : Nat → Nat}
      (hd : 0 < d) (hC : 0 < C)
      (kids : ∀ i, i < d → ExactMass (next i) C (f i)) :
      ExactMass (.menu d next) (d*C) (total d f)
  | capped {d k C : Nat} {g : Nat → Bool} {next : Nat → FinitePlan}
      {f : Nat → Nat} (hg : 0 < acceptedCount d g) (hC : 0 < C)
      (kids : ∀ i, i < d → g i = true → ExactMass (next i) C (f i)) :
      ExactMass (.capped d g k next) (acceptedCount d g*C) (selected d g f)
  | scale {P : FinitePlan} {D p : Nat}
      (h : ExactMass P D p) (c : Nat) (hc : 0 < c) :
      ExactMass P (c*D) (c*p)

theorem ExactMass.pos {P : FinitePlan} {D p : Nat}
    (h : ExactMass P D p) : 0 < D := by
  induction h with
  | leaf _ _ hD => exact hD
  | menu hd hC _ _ => exact Nat.mul_pos hd hC
  | capped hg hC _ _ => exact Nat.mul_pos hg hC
  | scale _ _ hc ih => exact Nat.mul_pos hc ih

#print axioms ExactMass.pos
end Stage51.Probability
