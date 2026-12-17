import Mask50
import Stage49.bounds.proof.Capacity
namespace Stage50.Mask
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Bounds
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {n b T : Nat}

theorem bit_ofFn (p : Fin n → Nat × Nat) (i : Fin n) :
    (mask (List.ofFn p)).testBit i = true ↔ 14 ≤ (p i).1 ∨ 14 ≤ (p i).2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,mask]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.val_zero,Nat.testBit_zero]
      unfold digit
      split <;> simp_all
    · rw [Fin.val_succ,Nat.testBit_succ]
      have h : digit (p 0) ≤ 1 := by unfold digit; split <;> decide
      rw [show (digit (p 0)+2*mask (List.ofFn (fun i => p i.succ)))/2 =
        mask (List.ofFn (fun i => p i.succ)) by omega]
      exact ih (fun i => p i.succ) j

theorem total (x : Instance n) (p : Fin n → Nat × Nat) :
    Stage48.RAM.total x (mask (List.ofFn p)) n =
      (List.ofFn fun i => if 14 ≤ (p i).1 ∨ 14 ≤ (p i).2 then x.a i else 0).sum := by
  rw [Stage48.RAM.total_sum]
  simp only [bit_ofFn]

theorem cubic (hg : guarded n b) : 2^19 * n^3 ≤ ticks n := by
  have hn := hg.1
  have hp : n^3 ≤ n^1000 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw : 1 ≤ (n+b+2)^39 := Nat.pow_pos (by omega)
  have ho : 2^19 ≤ 2^(symmetric n + 1000*Stage48.Bounds.overhead n + 1000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hp
    (Nat.le_mul_of_pos_right _ hw)) ho) (clock_capacity hg)

theorem allowance (hg : guarded n b) (ht : T ≤ 25*n^2) :
    2 * (T*(256*n+128)+1024) < ticks n := by
  have hn := hg.1
  have h := cubic hg
  have p : 1 ≤ n^3 := Nat.pow_pos (by omega)
  have h₁ : T * (256*n+128) ≤ (25*n^2) * (384*n) :=
    Nat.mul_le_mul ht (by omega)
  have eq : (25*n^2) * (384*n) = 9600 * n^3 := by
    rw [show n^3 = n^2*n from Nat.pow_succ _ 2,show 9600 = 25*384 from rfl]
    ac_rfl
  rw [eq] at h₁
  omega

theorem fit (hg : guarded n b) (ht : T ≤ 25*n^2) :
    T * (18*n+4+(9*n+20))+1 < ticks n := by
  have hn := hg.1
  have h := allowance hg ht
  have e := Nat.mul_le_mul_left T (by omega : 18*n+4+(9*n+20) ≤ 256*n+128)
  omega

/-- The exclusive end of a dense layout starting after the protected input:
    18n words for each of two signed streams plus 2n for the output pairs
    per row. The linear overhead also leaves space for 256 guard words. -/
theorem address (hg : guarded n b) (ht : T ≤ 25*n^2) :
    129*n+1 + 256 + T*(18*n+18*n+2*n) < 2^wordLength n b := by
  have hn := hg.1
  have h := cubic hg
  have p : n ≤ n^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=n) (by omega) (by decide : 1 ≤ 3)
  have e := Nat.mul_le_mul_right (18*n+18*n+2*n) ht
  have eq : 25*n^2*(18*n+18*n+2*n) = 950*n^3 := by
    rw [show 18*n+18*n+2*n=38*n by omega,show n^3=n^2*n from Nat.pow_succ _ 2,
      show 950=25*38 from rfl]
    ac_rfl
  rw [eq] at e
  have := ticks_room n b
  omega

#print axioms bit_ofFn
#print axioms total
#print axioms cubic
#print axioms allowance
#print axioms fit
#print axioms address
end Stage50.Mask
