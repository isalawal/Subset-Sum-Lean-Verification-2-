import Official

namespace Stage48.Randomness
open BigOSpeedrun.SubsetSum
variable {B M D H p w t n P : Nat} {v : Bool} {T : Tree}

theorem Law.menu {d : Nat} {next : Nat → Tree} {q : Nat → Nat}
    (hd : 0 < d) (hM : B%d ≤ M)
    (kids : ∀ i, i < d → Law B M D v (next i) H (q i)) :
    Law B M (d*D) v (.ask d next) (H+1) (total d q) := by
  exact Law.ask hd hM (fun i hi => (kids i hi).scale d) (total_scale _ _ _).symm

/-- Generate n residues first, then run a continuation depending on all of them.
    The same interface applies to tie weights, phase coordinates, alias signs,
    or uniform match ranks after the table sizes and multiplicities are fixed. -/
def vector (hP : 0 < P) : (n : Nat) → ((Fin n → Fin P) → Tree) → Tree
  | 0, next => next Fin.elim0
  | n+1, next => .ask P (fun i => vector hP n
      (fun x => next (prepend (residue hP i) x)))

theorem vector_law (hP : 0 < P) (hM : B%P ≤ M)
    (next : (Fin n → Fin P) → Tree) (q : (Fin n → Fin P) → Nat)
    (kids : ∀ x, Law B M D v (next x) H (q x)) :
    Law B M (P^n*D) v (vector hP n next) (H+n) (box hP n q) := by
  induction n with
  | zero => rw [vector,box,Nat.pow_zero,Nat.one_mul]; exact kids _
  | succ n ih =>
    rw [vector,box,Nat.pow_succ,Nat.mul_comm (P^n),Nat.mul_assoc,← Nat.add_assoc]
    apply Law.menu hP hM
    intro i _
    exact ih _ _ (fun x => kids (prepend (residue hP i) x))

/-- True for the full event, including arbitrary adaptive continuation after
    the random phases. No conditioning on coverage or multiplicity is needed. -/
theorem vector_transfer (hP : 0 < P) (hM : 2^w%P ≤ M)
    (next : (Fin n → Fin P) → Tree) (q : (Fin n → Fin P) → Nat)
    (kids : ∀ x, Law (2^w) M D v (next x) H (q x)) (ht : H+n ≤ t) :
    let C := hits w t v (vector hP n next)
    let X := 2^w * (2^w)^t * box hP n q
    let Y := (P^n*D) * 2^w * C
    let E := (H+n)*M*(P^n*D)*(2^w)^t
    X ≤ Y+E ∧ Y ≤ X+E := by
  have h := vector_law hP hM next q kids
  exact ⟨h.lower ht, h.upper ht⟩

/-- Example with two labels, densities 3/2 and 1/2 on both sides.
    Numerators have common denominator 2. At fixed zero shift the product
    mean is 10/8, whereas including a fresh phase recovers 16/16. -/
def density (j : Nat) : Nat := if j%2 = 0 then 3 else 1

theorem fixed_phase_counterexample :
    total 2 (fun j => density j) = 4 ∧
    total 2 (fun j => density j * density j) = 10 ∧
    total 2 (fun x => total 2 (fun j => density (j+x) * density j)) = 16 ∧
    10 > 2*2*2 := by decide

#print axioms Law.menu
#print axioms vector_law
#print axioms vector_transfer
#print axioms fixed_phase_counterexample
end Stage48.Randomness
