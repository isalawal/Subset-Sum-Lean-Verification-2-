import Packed50
namespace Stage50.Lifted

abbrev Key := Int × Int
def plus (x y : Key) : Key := (x.1+y.1,x.2+y.2)
def fits (H : Nat) (x : Key) : Prop :=
  -(H:Int) ≤ x.1 ∧ x.1 < (H:Int) ∧ -(H:Int) ≤ x.2 ∧ x.2 < (H:Int)
def digit (H : Nat) (u : Int) := (u+H).toNat
def word (H : Nat) (x : Key) := digit H x.2 * (2*H) + digit H x.1
def bias (H : Nat) := H*(2*H)+H
variable {H : Nat} {x y : Key}

theorem small (h : fits H x) : digit H x.1 < 2*H ∧ digit H x.2 < 2*H := by
  unfold fits at h
  unfold digit
  omega

theorem bound (h : fits H x) : word H x < (2*H)*(2*H) :=
  Index.digit_bound (small h).2 (small h).1

theorem injective (hx : fits H x) (hy : fits H y) (e : word H x = word H y) : x = y := by
  obtain ⟨e₁,e₂⟩ := Index.pair (small hx).1 (small hy).1 e
  unfold digit at e₁ e₂
  unfold fits at hx hy
  exact Prod.ext (by omega) (by omega)

theorem sum (hx : fits H x) (hy : fits H y) (hz : fits H (plus x y)) :
    word H x + word H y = word H (plus x y) + bias H := by
  have e : digit H x.1 + digit H y.1 = digit H (plus x y).1 + H ∧
      digit H x.2 + digit H y.2 = digit H (plus x y).2 + H := by
    simp only [fits,plus,digit] at *
    omega
  unfold word bias
  rw [Nat.add_add_add_comm,← Nat.add_mul,e.2,e.1,Nat.add_mul]
  ac_rfl

#print axioms small
#print axioms bound
#print axioms injective
#print axioms sum
end Stage50.Lifted
