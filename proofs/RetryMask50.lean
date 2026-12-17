import ProbeRAM
/-!
The terminal verifier cannot be used directly to try many masks, since the
first failed comparison would reject the entire experiment. This block
continues on a mismatch and restores register 2 on a match. Its induction
uses Stage48.RAM.Rep and iter, now inside Traced and with a saved mask.
-/
namespace Stage50.Check
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage48.RAM Stage49.Recovery Stage49.Machine Stage49.Lock
open Stage48.Watchdog (patch patchState)
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {w n r p i z B : Nat} {x : Instance n} {P : List Instr}

def block (p : Nat) : List Instr :=
  [.one 4, .mul 55 2 4, .mul 0 126 4, .sub 1 127 126, .sub 1 1 4,
   .sub 5 4 4, .sub 3 4 4,
   .blt 3 0 (p+13), .load 7 1, .blt 5 7 (p+21), .blt 7 5 (p+21),
   .mul 2 55 4, .accept,
   .load 7 1, .and 6 2 4, .mul 6 7 6, .add 5 5 6, .shr 2 2 4,
   .add 1 1 4, .sub 0 0 4, .blt 3 4 (p+7)]

def At (P : List Instr) (p : Nat) :=
  ∀ i, i < 21 → P.getD (p+i) .reject = (block p).getD i .reject

theorem locate (pre tail : List Instr) : At (pre ++ (block pre.length ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left (show i < (block pre.length).length from hi)]

def Frame (m u : Mem w) := ∀ k, 8 ≤ k → k ≠ 55 → u k = m k

theorem extend {m u v : Mem w} (a : Frame m u) (b : Frame u v) : Frame m v :=
  fun k hk h => (b k hk h).trans (a k hk h)

theorem init (h : At P p) (ρ m : Memory x) (r : Nat) (hs : Seal x m B) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 7 ⟨p+7,r,u⟩ ∧ Rep x (128*n) (m 2).toNat 0 u ∧
      u 55 = m 2 ∧ Frame m u := by
  have t := beginTrace P ρ p r m
  have a := one (i:=4) t (h 0 (by decide)) rfl
  have b := mul (i:=55) (a:=2) (b:=4) a (h 1 (by decide)) rfl (by decide) (by decide)
  have c := mul (i:=0) (a:=126) (b:=4) b (h 2 (by decide)) rfl (by decide) (by decide)
  have d := sub (i:=1) (a:=127) (b:=126) c (h 3 (by decide)) rfl (by decide) (by decide)
  have e := sub (i:=1) (a:=1) (b:=4) d (h 4 (by decide)) rfl (by decide) (by decide)
  have f := sub (i:=5) (a:=4) (b:=4) e (h 5 (by decide)) rfl (by decide) (by decide)
  have g := sub (i:=3) (a:=4) (b:=4) f (h 6 (by decide)) rfl (by decide) (by decide)
  let u := wr (wr (wr (wr (wr (wr (wr m 4 1) 55 (m 2*1)) 0 (m 126*1))
    1 (m 127-m 126)) 1 (m 127-m 126-1)) 5 (1-1)) 3 (1-1)
  have fr : Frame m u := by
    intro k hk he
    simp only [u,wr,ite_eq_right he,ite_eq_right (by omega : k ≠ 0),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 4),ite_eq_right (by omega : k ≠ 5)]
  have hn := hs.hn
  have len := hs.len
  have last := hs.boundary
  have ho : (1:BitVec (wordLength n x.bits)).toNat = 1 :=
    BitVec.toNat_one (by unfold wordLength; omega)
  refine ⟨u,g,⟨⟨hs.image.low,hs.image.high,?_,?_⟩,?_,?_,?_,?_,ho,?_⟩,?_,fr⟩
  · intro j hj
    rw [fr _ (by omega) (by omega),hs.image.items j hj]
  · rw [fr _ (by omega) (by omega),hs.image.goal]
  · change (m 126*1).toNat = _
    simp [len]
  · change (m 127-m 126-1).toNat = _
    have hq : (m 127-m 126).toNat = 128*n+1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · change (m 2).toNat = _
    simp
  · change ((1:BitVec (wordLength n x.bits))-1).toNat = 0
    simp
  · change ((1:BitVec (wordLength n x.bits))-1).toNat = total _ _ 0
    simp [total]
  · change m 2 * 1 = _
    simp

theorem advance (h : At P p) (ρ m : Memory x) (r : Nat)
    (hr : Rep x (128*n) z i m) (hi : i < n) (hn : 2 ≤ n) :
    Traced P ρ ⟨p+7,r,m⟩ 9 ⟨p+7,r,iter m⟩ := by
  have a := branch (i:=p+13) (a:=3) (b:=0) (beginTrace P ρ (p+7) r m) (h 7 (by decide)) (by decide) (by decide)
  have hb : m 3 < m 0 := by rw [BitVec.lt_def,hr.rem,hr.zero]; omega
  rw [ite_eq_left hb] at a
  have b := load (i:=7) (a:=1) a (h 13 (by decide)) rfl (by decide) (by rw [hr.ptr]; omega)
  have t (u : Memory x) : Traced P ρ ⟨p+14,r,u⟩ 1 ⟨p+15,r,wr u 6 (u 2 &&& u 4)⟩ := by
    apply traced
    · rw [tick,h 14 (by decide)]; rfl
    · rw [h 14 (by decide)]; rfl
    · intro; rw [h 14 (by decide)]; rfl
    · intro j
      rw [tick,h 14 (by decide)]
      simp only [patchState,← move _ _ _ _ (by decide : 6 ≠ 8)]
      rfl
  have c := b.join (t _)
  have d := mul (i:=6) (a:=7) (b:=6) c (h 15 (by decide)) rfl (by decide) (by decide)
  have e := add (i:=5) (a:=5) (b:=6) d (h 16 (by decide)) rfl (by decide) (by decide)
  have v (u : Memory x) : Traced P ρ ⟨p+17,r,u⟩ 1 ⟨p+18,r,wr u 2 (u 2 >>> u 4)⟩ := by
    apply traced
    · rw [tick,h 17 (by decide)]; rfl
    · rw [h 17 (by decide)]; rfl
    · intro; rw [h 17 (by decide)]; rfl
    · intro j
      rw [tick,h 17 (by decide)]
      simp only [patchState,← move _ _ _ _ (by decide : 2 ≠ 8)]
      rfl
  have f := e.join (v _)
  have g := add (i:=1) (a:=1) (b:=4) f (h 18 (by decide)) rfl (by decide) (by decide)
  have j := sub (i:=0) (a:=0) (b:=4) g (h 19 (by decide)) rfl (by decide) (by decide)
  have k := branch (i:=p+7) (a:=3) (b:=4) j (h 20 (by decide)) (by decide) (by decide)
  change Traced P ρ ⟨p+7,r,m⟩ 9 ⟨if m 3 < m 4 then p+7 else p+21,r,iter m⟩ at k
  rw [ite_eq_left (show m 3 < m 4 by rw [BitVec.lt_def,hr.zero,hr.one]; decide)] at k
  exact k
private theorem iter_frame (m : Nat → BitVec w) (a : Nat) (ha : 8 ≤ a) :
    iter m a = m a := by
  simp only [iter,put]
  split <;> first | omega | skip
  all_goals repeat' first | split | omega | rfl

theorem arithmetic {x : Instance n} {B z i : Nat}
    (m : Nat → BitVec (wordLength n x.bits)) (h : Rep x B z i m) (hi : i < n) :
    Rep x B z (i+1) (iter m) := by
  have hb := h.low
  have hr := h.high
  have hh : m 4 ≤ m 0 := by
    rw [BitVec.le_def,h.one,h.rem]; omega
  have hv : (m (m 1).toNat * (m 2 &&& m 4)).toNat =
      (if z.testBit i then item x i else 0) := by
    have he := BitVec.isLt (m (B+i))
    rw [BitVec.toNat_mul,h.ptr,h.items i hi,BitVec.toNat_and,h.one,
      Nat.and_one_is_mod,h.mask,Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    simp only [decide_eq_true_eq]
    rw [h.items i hi] at he
    have h2 := Nat.mod_lt (z/2^i) (by decide : 0 < 2)
    split
    next hbit => rw [hbit,Nat.mul_one,Nat.mod_eq_of_lt he]
    next hbit => rw [show z/2^i%2 = 0 by omega,Nat.mul_zero,Nat.zero_mod]
  refine ⟨⟨hb,hr,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [iter_frame m _ (by omega),h.items j hj]
  · rw [iter_frame m _ (by omega),h.goal]
  · change (m 0-m 4).toNat = _
    rw [BitVec.toNat_sub_of_le hh,h.rem,h.one]; omega
  · change (m 1+m 4).toNat = _
    rw [BitVec.toNat_add,h.ptr,h.one,Nat.mod_eq_of_lt (by omega)]; omega
  · change (m 2 >>> (m 4).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight,h.mask,h.one,Nat.shiftRight_add]
  · exact h.zero
  · exact h.one
  · change (m 5 + m (m 1).toNat * (m 2 &&& m 4)).toNat = _
    rw [BitVec.toNat_add,h.acc,hv]
    exact Nat.mod_eq_of_lt (total_room x z (i+1) hi)


#print axioms locate
#print axioms init
#print axioms advance
#print axioms arithmetic
end Stage50.Check
