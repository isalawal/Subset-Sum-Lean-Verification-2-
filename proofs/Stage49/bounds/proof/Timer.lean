import Stage49.bounds.proof.Dispatch
import Stage48.bounds.proof.Watchdog

/-! Clock setup for the symmetric search. The multiplier and denominator
1213 and 2490 are synthesized using only the constant one and word arithmetic. -/
namespace Stage49.Bounds
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage48.Watchdog
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def ticks (n : Nat) : Nat := 2^(1213*n/2490)

def timer : List Instr :=
  [ .one 9, .add 3 9 9, .sub 4 0 3, .add 5 3 9,
    .mul 6 3 3, .mul 10 6 6, .mul 6 6 10, .mul 7 6 10,
    .mul 8 6 5, .sub 8 8 5, .add 7 8 7, .add 8 7 7,
    .add 8 8 6, .mul 7 7 4, .div 7 7 8, .shl 8 9 7 ]

theorem timer_length : timer.length = 16 := rfl

def loaded {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 9 1
  let m := scanWrite m 3 (m 9 + m 9)
  let m := scanWrite m 4 (m 0 - m 3)
  let m := scanWrite m 5 (m 3 + m 9)
  let m := scanWrite m 6 (m 3 * m 3)
  let m := scanWrite m 10 (m 6 * m 6)
  let m := scanWrite m 6 (m 6 * m 10)
  let m := scanWrite m 7 (m 6 * m 10)
  let m := scanWrite m 8 (m 6 * m 5)
  let m := scanWrite m 8 (m 8 - m 5)
  let m := scanWrite m 7 (m 8 + m 7)
  let m := scanWrite m 8 (m 7 + m 7)
  let m := scanWrite m 8 (m 8 + m 6)
  let m := scanWrite m 7 (m 7 * m 4)
  let m := scanWrite m 7 (m 7 / m 8)
  scanWrite m 8 (m 9 <<< m 7)

theorem timer_trace (pre tail : List Instr) {w : Nat}
    (ρ : Nat → BitVec w) (r : Nat) (m : Nat → BitVec w) :
    drive (pre ++ timer ++ tail) ρ 16 ⟨pre.length,r,m⟩ =
      .running ⟨(pre ++ timer).length,r,loaded m⟩ := by
  have fetch (j : Nat) : (pre ++ timer ++ tail).getD (pre.length+j) .reject =
      (timer ++ tail).getD j .reject := by
    rw [List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD]
  have h0 : (pre ++ timer ++ tail).getD pre.length .reject = .one 9 := fetch 0
  have h1 : (pre ++ timer ++ tail).getD (pre.length+1) .reject = .add 3 9 9 := fetch 1
  have h2 : (pre ++ timer ++ tail).getD (pre.length+2) .reject = .sub 4 0 3 := fetch 2
  have h3 : (pre ++ timer ++ tail).getD (pre.length+3) .reject = .add 5 3 9 := fetch 3
  have h4 : (pre ++ timer ++ tail).getD (pre.length+4) .reject = .mul 6 3 3 := fetch 4
  have h5 : (pre ++ timer ++ tail).getD (pre.length+5) .reject = .mul 10 6 6 := fetch 5
  have h6 : (pre ++ timer ++ tail).getD (pre.length+6) .reject = .mul 6 6 10 := fetch 6
  have h7 : (pre ++ timer ++ tail).getD (pre.length+7) .reject = .mul 7 6 10 := fetch 7
  have h8 : (pre ++ timer ++ tail).getD (pre.length+8) .reject = .mul 8 6 5 := fetch 8
  have h9 : (pre ++ timer ++ tail).getD (pre.length+9) .reject = .sub 8 8 5 := fetch 9
  have h10 : (pre ++ timer ++ tail).getD (pre.length+10) .reject = .add 7 8 7 := fetch 10
  have h11 : (pre ++ timer ++ tail).getD (pre.length+11) .reject = .add 8 7 7 := fetch 11
  have h12 : (pre ++ timer ++ tail).getD (pre.length+12) .reject = .add 8 8 6 := fetch 12
  have h13 : (pre ++ timer ++ tail).getD (pre.length+13) .reject = .mul 7 7 4 := fetch 13
  have h14 : (pre ++ timer ++ tail).getD (pre.length+14) .reject = .div 7 7 8 := fetch 14
  have h15 : (pre ++ timer ++ tail).getD (pre.length+15) .reject = .shl 8 9 7 := fetch 15
  rw [List.length_append,timer_length]
  simp only [drive,tick,Nat.add_assoc,Nat.reduceAdd,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
             h11,h12,h13,h14,h15]
  rfl

private theorem shift_nat {w : Nat} (x y : BitVec w) (h : x.toNat * 2^y.toNat < 2^w) :
    (x <<< y).toNat = x.toNat * 2^y.toNat := by
  change (x <<< y.toNat).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt h]

theorem ticks_room (n b : Nat) : ticks n < 2^wordLength n b :=
  Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

theorem timer_live {n b : Nat} {m input : Nat → BitVec (wordLength n b)}
    (hg : guarded n b) (h : CopyRep m input n (128*n) (n+2)) :
    Live (loaded m) (ticks n) ∧ (loaded m 4).toNat = n := by

  let two : BitVec (wordLength n b) := 1+1
  let three := two+1
  let four := two*two
  let sixteen := four*four
  let step := four*sixteen
  let num := (step*three - three) + step*sixteen
  let den := num + num + step
  let size := m 0 - two
  have hh := h.safe
  have h0 := h.end_cell
  have h1 := h.one
  have hn := hg.1
  have hp : 1213*n < 2^(wordLength n b) := by
    have he := stage_pow_mono (show n+11 ≤ wordLength n b by unfold wordLength; omega)
    rw [Nat.pow_add,show 2^11=2048 by decide] at he
    have := stage_n_le_pow n
    omega
  have h2 : two.toNat = 2 := by unfold two; rw [scan_nat_add _ _ (by omega),h1]
  have h3 : three.toNat = 3 := by unfold three; rw [scan_nat_add _ _ (by omega),h1,h2]
  have h4 : four.toNat = 4 := by unfold four; rw [BitVec.toNat_mul,h2,Nat.mod_eq_of_lt (by omega)]
  have h16 : sixteen.toNat = 16 := by
    unfold sixteen
    rw [BitVec.toNat_mul,h4,Nat.mod_eq_of_lt (by omega)]
  have h64 : step.toNat = 64 := by
    unfold step
    rw [BitVec.toNat_mul,h4,h16,Nat.mod_eq_of_lt (by omega)]
  have h192 : (step*three).toNat = 192 := by
    rw [BitVec.toNat_mul,h64,h3,Nat.mod_eq_of_lt (by omega)]
  have h189 : (step*three - three).toNat = 189 := by
    rw [scan_nat_sub _ _ (by omega),h192,h3]
  have h1024 : (step*sixteen).toNat = 1024 := by
    rw [BitVec.toNat_mul,h64,h16,Nat.mod_eq_of_lt (by omega)]
  have hnum : num.toNat = 1213 := by
    unfold num
    rw [scan_nat_add _ _ (by omega),h189,h1024]
  have hden : den.toNat = 2490 := by
    have : (num + num).toNat = 2426 := by rw [scan_nat_add _ _ (by omega),hnum]
    unfold den
    rw [scan_nat_add _ _ (by omega),this,h64]
  have hsize : size.toNat = n := by
    unfold size
    rw [scan_nat_sub _ _ (by omega),h0,h2]; omega
  have hq : (num*size / den).toNat = 1213*n/2490 := by
    rw [BitVec.toNat_udiv,BitVec.toNat_mul,hnum,hden,hsize,Nat.mod_eq_of_lt hp]
  refine ⟨⟨?_,h1,h16⟩,hsize⟩
  change ((1 : BitVec (wordLength n b)) <<< (num*size / den)).toNat = ticks n
  have ht := ticks_room n b
  rw [shift_nat _ _ (by rw [h1,hq,Nat.one_mul]; exact ht),h1,hq,Nat.one_mul]
  rfl

theorem timer_frame {w : Nat} (m : Nat → BitVec w) :
    ∀ j, j ≤ 2 ∨ 11 ≤ j → loaded m j = m j := by
  intro j hj
  simp only [loaded,scanWrite]
  repeat rw [ite_eq_right (by omega)]

theorem timer_drive (pre tail : List Instr) {n : Nat} (x : Instance n)
    (hg : guarded n x.bits) (ρ : Nat → BitVec (wordLength n x.bits))
    (m : Nat → BitVec (wordLength n x.bits))
    (copy : CopyRep m (loadWords _ x.input) n (128*n) (n+2)) :
    ∃ m', drive (pre ++ timer ++ tail) ρ 16 ⟨pre.length,0,m⟩ =
        .running ⟨(pre ++ timer).length,0,m'⟩ ∧
      CopyRep m' (loadWords _ x.input) n (128*n) (n+2) ∧
      Live m' (ticks n) ∧ (m' 4).toNat = n ∧ ∀ j, j ≤ 2 ∨ 11 ≤ j → m' j = m j := by
  have hn := hg.1
  obtain ⟨hl,hs⟩ := timer_live hg copy
  refine ⟨loaded m,timer_trace pre tail ρ 0 m,?_,hl,hs,timer_frame m⟩
  refine ⟨copy.first,copy.last,copy.base,copy.safe,copy.one,?_,?_,?_,?_,?_⟩
  · rw [timer_frame m _ (by omega),copy.end_cell]
  · rw [timer_frame m _ (by omega),copy.source_cell]
  · rw [timer_frame m _ (by omega),copy.dest_cell]
  · intro j hj hv
    rw [timer_frame m _ (by omega)]
    exact copy.copied j hj hv
  · omega

#print axioms timer_trace
#print axioms timer_live
#print axioms timer_frame
#print axioms timer_drive
end Stage49.Bounds
