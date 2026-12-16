import Wire50

namespace Stage50.Wire

/-- Final checksum residuals only. Sign represented by excess 2D. -/
def center (D : Nat) (v : Int) : Int :=
  (v + 2*(D:Int)) % (4*(D:Int)) - 2*(D:Int)

theorem id_center {D : Nat} {v : Int}
    (lo : -2*(D:Int) ≤ v) (hi : v < 2*(D:Int)) : center D v = v := by
  unfold center
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem bound_center {D : Nat} (hd : 0 < D) (v : Int) :
    -2*(D:Int) ≤ center D v ∧ center D v < 2*(D:Int) := by
  have h : 0 < 4*(D:Int) := by omega
  have lo := Int.emod_nonneg (v + 2*(D:Int)) (show 4*(D:Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (v + 2*(D:Int)) h
  unfold center
  omega

theorem sum_mod {D : Nat} (a b : Int) :
    center D (center D a + center D b) = center D (a+b) := by
  let m := 4*(D:Int)
  let k := 2*(D:Int)
  change ((a+k)%m-k+((b+k)%m-k)+k)%m-k = (a+b+k)%m-k
  have h (u v : Int) : u-k+(v-k)+k = u+v-k := by omega
  rw [h,Int.sub_emod,← Int.add_emod,← Int.sub_emod]
  rw [show a+k+(b+k)-k = a+b+k by omega]

def wrap {n T : Nat} (d : Signal n T) : Signal n T := fun j i =>
  (center (scale n) (d j i).1, center (scale n) (d j i).2)

#print axioms id_center
#print axioms bound_center
#print axioms sum_mod
end Stage50.Wire
