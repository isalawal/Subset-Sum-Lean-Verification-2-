import Shared50
import Wire50

namespace Stage50.Wire
open Stage48.Reduction Stage49.Probe Stage50.Shared Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {n T : ℕ}

/-- Signed integer numerators, in original index order. -/
def point (n : ℕ) (p : ℤ × ℤ) : ℂ := ⟨(p.1:ℝ)/scale n,(p.2:ℝ)/scale n⟩
def evaluate (d : Signal n T) (j : Fin T) (i : Option (Fin n)) : ℂ := point n (d j i)

theorem test (u v : ℤ) (D : ℕ) (hs : 0 < D) :
    14 ≤ min 15 (32*(u-v).natAbs / D) ↔ 14 ≤ nibble ((v:ℝ)/D - (u:ℝ)/D) := by
  have h : (0:ℝ) < D := by exact_mod_cast hs
  have e : ((u-v).natAbs : ℝ) = |(u:ℝ)-v| := by
    have ee := congrArg (fun z : ℤ => (z:ℝ)) (Int.abs_eq_natAbs (u-v)).symm
    simpa only [Int.cast_natCast,Int.cast_abs,Int.cast_sub] using ee
  rw [le_min_iff,and_iff_right (by decide),Nat.le_div_iff_mul_le hs,
    significant,←sub_div,abs_div,abs_of_pos h,←mul_div_assoc,le_div_iff₀ h,abs_sub_comm,←e]
  norm_cast

theorem clipped (u v : ℤ) :
    14 ≤ clip n u v ↔ 14 ≤ nibble ((v:ℝ)/scale n - (u:ℝ)/scale n) :=
  test u v (scale n) (Nat.pow_pos (by decide))

theorem signal_value (c : Fin n → ℕ) (d : Signal n T) (j : Fin T) :
    value c d j = weight c (mask (evaluate d j)) := by
  rw [value,List.sum_ofFn,weight,mask,sum_filter]
  apply sum_congr rfl
  intro i _
  have hc : (14 ≤ (pair d j i).1 ∨ 14 ≤ (pair d j i).2) ↔
      bit (evaluate d j (some i) - evaluate d j none) := by
    exact or_congr (clipped (n:=n) (d j none).1 (d j (some i)).1)
      (clipped (n:=n) (d j none).2 (d j (some i)).2)
  by_cases h : 14 ≤ (pair d j i).1 ∨ 14 ≤ (pair d j i).2
  · simp only [if_pos h,if_pos (hc.mp h)]
  · have h' : ¬bit (evaluate d j (some i) - evaluate d j none) := fun hb => h (hc.mpr hb)
    simp only [if_neg h,if_neg h']

theorem recovered (c : Fin n → ℕ) (t : ℕ) (y : Output n T)
    (h : ¬missed c t y) (d : Signal n T) (hd : admissible y (evaluate d)) :
    hit c t d := by
  by_contra bad
  apply h
  refine Or.inr ⟨_,hd,?_⟩
  rintro ⟨j,hj⟩
  exact bad ⟨j,(signal_value c d j).trans hj⟩

#print axioms clipped
#print axioms signal_value
#print axioms recovered
end
end Stage50.Wire
