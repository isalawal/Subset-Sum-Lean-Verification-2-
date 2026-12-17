import PrepScalars51

/-! The mathematical bridge for nonnegative core coordinates. Signed
    displacements use Signed50 and require their own stream construction. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery
open Stage51.Enum
open Stage50.Lifted (word bias fits)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {w : Nat}

/-- The natural-number analogue of Enum51.ssum, with the identical mask
    recursion. It deliberately counts original indices, not distinct values. -/
def maskSum (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => maskSum f k (i % 2^k) + (if 2^k ≤ i then f k else 0)

theorem maskSum_packed (R q : Nat) (f : Nat → Nat) (k i : Nat) :
    maskSum (fun j => packedIncrement R q (f j)) k i =
      maskSum f k i + maskSum (fun j => f j % q) k i * R := by
  induction k generalizing i with
  | zero => simp [maskSum]
  | succ k ih =>
    simp only [maskSum, ih]
    by_cases h : 2^k ≤ i
    · simp only [if_pos h,packedIncrement,Nat.add_mul]
      ac_rfl
    · simp [h]

theorem ssum_ofNat (f : Nat → Nat) (k i : Nat) :
    ssum (fun j => BitVec.ofNat w (f j)) k i = BitVec.ofNat w (maskSum f k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [ssum,maskSum,ih,BitVec.ofNat_add]
    by_cases h : 2^k ≤ i
    · simp [h]
    · simp [h]

/-- Coordinate bounds imply that the affine word fits its universe. -/
theorem positive_key_word {H a b : Nat} (ha : a < H) (hb : b < H) :
    bias H + (a+b*(2*H)) = word H ((a:Int),(b:Int)) ∧
      word H ((a:Int),(b:Int)) < «universe» H := by
  have hfit : fits H ((a:Int),(b:Int)) := by
    unfold fits
    dsimp only
    omega
  refine ⟨?_,Stage50.Lifted.bound hfit⟩
  unfold bias word Stage50.Lifted.digit
  simp only [Prod.fst,Prod.snd,← Int.natCast_add,Int.toNat_natCast,Nat.add_mul]
  ac_rfl

/-- The actual enumerator word (with one bias) is exactly the intended
    signed-digit encoding of both lifted coordinates. No modular reduction
    of the final packed word occurs under these bounds. -/
theorem positive_mask_word (H q k i : Nat) (f : Nat → Nat)
    (ha : maskSum f k i < H) (hb : maskSum (fun j => f j % q) k i < H)
    (room : «universe» H ≤ 2^w) :
    ((BitVec.ofNat w (bias H)) +
      ssum (fun j => BitVec.ofNat w (packedIncrement (2*H) q (f j))) k i).toNat =
      word H ((maskSum f k i : Int),(maskSum (fun j => f j % q) k i : Int)) := by
  have h := positive_key_word ha hb
  rw [ssum_ofNat,← BitVec.ofNat_add,maskSum_packed,h.1,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h.2 room)]

/-- A physical plan populated with the packed increments and bias satisfies
    the allocator's key range requirement. The caller must establish the
    two coordinate bounds from the actual transformed instance. -/
theorem packed_plan_fits {m : Mem w} {a : BankPlan w} {H q : Nat} {f : Nat → Nat}
    (hu : a.U = «universe» H) (hb : a.b = BitVec.ofNat w (bias H))
    (hw : ∀ j, j < a.k → m (a.W+j) = BitVec.ofNat w (packedIncrement (2*H) q (f j)))
    (h1 : ∀ i, i < 2^a.k → maskSum f a.k i < H)
    (h2 : ∀ i, i < 2^a.k → maskSum (fun j => f j % q) a.k i < H)
    (room : «universe» H ≤ 2^w) : KeysFit a m := by
  intro i hi
  have hs := ssum_agree (f:=fun j => m (a.W+j))
    (g:=fun j => BitVec.ofNat w (packedIncrement (2*H) q (f j))) a.k i hw
  unfold key
  rw [hb,hs,positive_mask_word H q a.k i f (h1 i hi) (h2 i hi) room,hu]
  exact (positive_key_word (h1 i hi) (h2 i hi)).2

#print axioms maskSum_packed
#print axioms ssum_ofNat
#print axioms positive_key_word
#print axioms positive_mask_word
#print axioms packed_plan_fits
end Stage51.Composition
