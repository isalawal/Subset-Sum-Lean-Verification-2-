import Init

namespace Stage50.Index

def pack (R x y z t : Nat) : Nat := ((x*R+y)*R+z)*R+t

variable {R x y z t a b c d : Nat}
theorem digit_bound {M : Nat} (hx : x < M) (hy : y < R) :
    x*R+y < M*R := by
  have h := Nat.mul_le_mul_right R hx
  rw [Nat.succ_mul] at h
  omega

theorem pair (hy : y < R) (hb : b < R) (he : x*R+y = a*R+b) :
    x = a ∧ y = b := by
  have hx : x = a := by
    rcases Nat.lt_trichotomy x a with h|h|h
    · have := digit_bound h hy
      omega
    · exact h
    · have := digit_bound h hb
      omega
  subst x
  exact ⟨rfl,by omega⟩

theorem bound (hx : x < R) (hy : y < R) (hz : z < R) (ht : t < R) :
    pack R x y z t < R^4 := by
  have h := digit_bound (digit_bound (digit_bound hx hy) hz) ht
  simpa only [pack,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using h

theorem inj (hy : y < R) (hz : z < R) (ht : t < R)
    (hb : b < R) (hc : c < R) (hd : d < R)
    (he : pack R x y z t = pack R a b c d) :
    x = a ∧ y = b ∧ z = c ∧ t = d := by
  obtain ⟨he,ht⟩ := pair ht hd he
  obtain ⟨he,hz⟩ := pair hz hc he
  obtain ⟨hx,hy⟩ := pair hy hb he
  exact ⟨hx,hy,hz,ht⟩

#print axioms digit_bound
#print axioms pair
#print axioms bound
#print axioms inj
end Stage50.Index
