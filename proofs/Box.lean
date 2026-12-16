/-! Identical source compiles under the official and analytical toolchains. -/
namespace Stage48.Randomness

/-- A finite sum on [0,n). -/
def total (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => total k f + f k

def prepend {n P : Nat} (i : Fin P) (x : Fin n → Fin P) : Fin (n+1) → Fin P :=
  Fin.cases i x

def residue {P : Nat} (hP : 0 < P) (i : Nat) : Fin P :=
  ⟨i % P, Nat.mod_lt i hP⟩

/-- Unnormalized product counting measure on the entire phase space. -/
def box {P : Nat} (hP : 0 < P) : (n : Nat) → ((Fin n → Fin P) → Nat) → Nat
  | 0, f => f Fin.elim0
  | n+1, f => total P (fun i => box hP n (fun x => f (prepend (residue hP i) x)))

end Stage48.Randomness
