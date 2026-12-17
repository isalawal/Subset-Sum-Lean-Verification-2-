import Support
namespace Stage49.Word
open Stage48
variable {w : Nat}

/-- Bit k represents reachability of the nonnegative integer k. Discarding
overflow is exact for these bits even if individual weights exceed w. -/
def reach (w : Nat) : List Nat → BitVec w
  | [] => 1
  | a::l => reach w l ||| (reach w l <<< a)

theorem exact_bit (l : List Nat) (k : Nat) (hk : k < w) :
    (reach w l).getLsbD k = true ↔ k ∈ supp l := by
  induction l generalizing k with
  | nil =>
    change (1#w).getLsbD k = true ↔ k ∈ ([0] : List Nat)
    simp [show 0 < w by omega]
  | cons a l ih =>
    rw [reach,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,step]
    simp only [hk,decide_true,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not,ih k hk,ih (k-a) (by omega)]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨h,e⟩
      exact ⟨k-a,e,by omega⟩
    · rintro ⟨b,e,rfl⟩
      simpa using e

theorem read_bit (l : List Nat) (u v : BitVec w) (h : u.toNat < w) (hv : v.toNat = 1) :
    ((reach w l >>> u) &&& v).toNat = if u.toNat ∈ supp l then 1 else 0 := by
  rw [BitVec.toNat_and,hv,Nat.and_one_is_mod]
  change (reach w l >>> u.toNat).toNat % 2 = _
  have key : (reach w l >>> u.toNat).toNat % 2 = 1 ↔ u.toNat ∈ supp l := by
    rw [Nat.mod_two_eq_one_iff_testBit_zero,BitVec.testBit_toNat,
        BitVec.getLsbD_ushiftRight,Nat.add_zero,exact_bit _ _ h]
  split
  · exact key.mpr ‹_›
  · have := mt key.mp ‹_›; omega

#print axioms exact_bit
#print axioms read_bit
end Stage49.Word
