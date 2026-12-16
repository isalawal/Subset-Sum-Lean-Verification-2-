import Init

/-! Common source for Lean 4.19.0 and 4.34.1. The coordinates are signed
integer numerators with denominator scale n. No approximations in the
decoder. The target is the original input target. -/
namespace Stage50.Wire
variable {n T : Nat}

abbrev Signal (n T : Nat) := Fin T → Option (Fin n) → Int × Int

def scale (n : Nat) : Nat := 2^(8*n+32)
def clip (n : Nat) (u v : Int) : Nat := min 15 (32*(u-v).natAbs / scale n)

def pair (d : Signal n T) (j : Fin T) (i : Fin n) : Nat × Nat :=
  (clip n (d j none).1 (d j (some i)).1, clip n (d j none).2 (d j (some i)).2)

def value (c : Fin n → Nat) (d : Signal n T) (j : Fin T) :=
  (List.ofFn fun i => if 14 ≤ (pair d j i).1 ∨ 14 ≤ (pair d j i).2 then c i else 0).sum

def hit (c : Fin n → Nat) (t : Nat) (d : Signal n T) := ∃ j, value c d j = t

def matrix (d : Signal n T) :=
  List.ofFn fun j => List.ofFn fun i : Fin n =>
    (((d j none).1,(d j (some i)).1),((d j none).2,(d j (some i)).2))

theorem clips (n : Nat) (u v : Int) : clip n u v ≤ 15 := Nat.min_le_left _ _

#print axioms clips
end Stage50.Wire
