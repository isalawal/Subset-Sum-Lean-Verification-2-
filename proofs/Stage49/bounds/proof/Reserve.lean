import Stage49.bounds.proof.Charged

/-! A disjoint address reservation after the protected copy. The last
address plus one is representable, even if an additional bank as large
as the square of the signed-key radix is reserved at the end. -/
namespace Stage49.Bounds
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Randomness
open Stage48.Bounds (overhead)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def firstFree (n : Nat) := 129*n+1
def stride (n b : Nat) := n^1000 * (n+b+2)^39
def cell (n b i j : Nat) := firstFree n + stride n b*i + j

theorem reserve_room {n b : Nat} (hn : 3 ≤ n) :
    firstFree n + ticks n + 2^(2*(n+b)) < 2^wordLength n b := by
  have h := stage_pow_mono (show n+8 ≤ 4*(n+b) by omega)
  rw [Nat.pow_add,show 2^8=256 by decide] at h
  have ht : ticks n ≤ 2^n := stage_pow_mono (by omega)
  have hk := stage_pow_mono (show 2*(n+b) ≤ 4*(n+b) by omega)
  have hw := stage_pow_mono (show 4*(n+b)+1 ≤ wordLength n b by unfold wordLength; omega)
  rw [Nat.pow_succ] at hw
  have := stage_n_le_pow n
  unfold firstFree
  omega

theorem cells_ordered {n b i j k : Nat} (hik : i < k) (hj : j < stride n b) (l : Nat) :
    cell n b i j < cell n b k l := by
  have h := Nat.mul_le_mul_left (stride n b) (show i+1 ≤ k from hik)
  rw [Nat.mul_succ] at h
  unfold cell
  omega

/-- One private interval per slot, followed by room for a key bank.
The end pointer in cell coordinates is the successor of the last address. -/
theorem reserve_slots {n b q J Z : Nat} (hg : guarded n b)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*overhead n)) (hZ : Z ≤ 2^(17*overhead n)) :
    cell n b (slots n q J Z) 0 + 2^(2*(n+b)) < 2^wordLength n b := by
  have h := schedule_charged hg hq hJ hZ
  have hn := hg.1
  have hw := reserve_room (n:=n) (b:=b) (by omega)
  change stride n b * slots n q J Z ≤ ticks n at h
  unfold cell
  omega

/-- The actual bit-vector arithmetic used to form the address. -/
def address {w : Nat} (base step i j : BitVec w) := base + step*i + j

theorem address_exact {w n b i j : Nat} {base step ix off : BitVec w}
    (hb : base.toNat = firstFree n) (hs : step.toNat = stride n b)
    (hi : ix.toNat = i) (hj : off.toNat = j) (h : cell n b i j < 2^w) :
    firstFree n ≤ (address base step ix off).toNat ∧
    (address base step ix off).toNat = cell n b i j := by
  unfold cell at *
  rw [address,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,hb,hs,hi,hj]
  rw [Nat.mod_eq_of_lt (show stride n b*i < 2^w by omega),
      Nat.mod_eq_of_lt (show firstFree n + stride n b*i < 2^w by omega),
      Nat.mod_eq_of_lt h]
  omega

#print axioms reserve_room
#print axioms cells_ordered
#print axioms reserve_slots
#print axioms address_exact
end Stage49.Bounds
