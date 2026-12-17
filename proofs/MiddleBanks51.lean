import Handoff51

/-! One concrete relocatable packed-core construction fragment.
    Runs after the ordinary support decision and primary prime draw.
    The actual caller supplies the gathered layout and selected parameters.
    There is no speculative lookup before a displacement is available. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage51.Enum
open Stage51.Lookup (Bank)
open Stage50.Lifted (bias)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
variable {w : Nat}

/-- All 150 instruction words in the physical order they execute.
    Internal branches are relocated from the actual entry pc. -/
def packedMiddle (p : Nat) : List Instr :=
  handoffCode ++ prepScalarCode ++ packLoop (p+21) ++ allocCode ++
  enumCode (p+52) ++ Stage50.Dictionary.pass (p+69) ++ resetSaveFirst ++
  prepareSecond ++ enumCode (p+106) ++ Stage50.Dictionary.pass (p+123) ++ resetSaveSecond

theorem packedMiddle_length (p : Nat) : (packedMiddle p).length = 150 := rfl

/-- Explicit placement proof for each reused component. The program prefix
    and suffix may be arbitrary; no code-placement assumptions remain. -/
theorem packedMiddle_at (pre tail : List Instr) :
    let p := pre.length
    let P := pre ++ (packedMiddle p ++ tail)
    HandoffAt P p ∧ PrepScalarAt P (p+6) ∧ PackAt P (p+21) ∧
      AllocAt P (p+29) ∧ EnumAt P (p+52) ∧
      Stage50.Dictionary.Code P (p+69) ∧
      (∀ i, i < 4 → P.getD (p+92+i) .reject = resetSaveFirst.getD i .reject) ∧
      (∀ i, i < 10 → P.getD (p+96+i) .reject = prepareSecond.getD i .reject) ∧
      EnumAt P (p+106) ∧ Stage50.Dictionary.Code P (p+123) ∧
      (∀ i, i < 4 → P.getD (p+146+i) .reject = resetSaveSecond.getD i .reject) := by
  dsimp only
  have loc (a b c : List Instr) (k i : Nat) (ha : a.length = k) (hi : i < b.length) :
      (a ++ (b ++ c)).getD (k+i) .reject = b.getD i .reject := by
    subst k
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  let p := pre.length
  let c1 := handoffCode
  let c2 := prepScalarCode
  let c3 := packLoop (p+21)
  let c4 := allocCode
  let c5 := enumCode (p+52)
  let c6 := Stage50.Dictionary.pass (p+69)
  let c7 := resetSaveFirst
  let c8 := prepareSecond
  let c9 := enumCode (p+106)
  let c10 := Stage50.Dictionary.pass (p+123)
  let c11 := resetSaveSecond
  let P := pre ++ (packedMiddle p ++ tail)
  have l1 : c1.length = 6 := rfl
  have l2 : c2.length = 15 := rfl
  have l3 : c3.length = 8 := rfl
  have l4 : c4.length = 23 := rfl
  have l5 : c5.length = 17 := rfl
  have l6 : c6.length = 23 := rfl
  have l7 : c7.length = 4 := rfl
  have l8 : c8.length = 10 := rfl
  have l9 : c9.length = 17 := rfl
  have l10 : c10.length = 23 := rfl
  have l11 : c11.length = 4 := rfl
  change HandoffAt P p ∧ PrepScalarAt P (p+6) ∧ PackAt P (p+21) ∧
      AllocAt P (p+29) ∧ EnumAt P (p+52) ∧ Stage50.Dictionary.Code P (p+69) ∧
      (∀ i, i < 4 → P.getD (p+92+i) .reject = c7.getD i .reject) ∧
      (∀ i, i < 10 → P.getD (p+96+i) .reject = c8.getD i .reject) ∧
      EnumAt P (p+106) ∧ Stage50.Dictionary.Code P (p+123) ∧
      (∀ i, i < 4 → P.getD (p+146+i) .reject = c11.getD i .reject)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hp : P = (pre) ++ (c1 ++ (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append, p] <;> omega) (by rw [l1]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1) ++ (c2 ++ (c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1, p] <;> omega) (by rw [l2]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2) ++ (c3 ++ (c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2, p] <;> omega) (by rw [l3]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3) ++ (c4 ++ (c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3, p] <;> omega) (by rw [l4]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3 ++ c4) ++ (c5 ++ (c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3,l4, p] <;> omega) (by rw [l5]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) ++ (c6 ++ (c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3,l4,l5, p] <;> omega) (by rw [l6]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6) ++ (c7 ++ (c8 ++ c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3,l4,l5,l6, p] <;> omega) (by rw [l7]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) ++ (c8 ++ (c9 ++ c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3,l4,l5,l6,l7, p] <;> omega) (by rw [l8]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8) ++ (c9 ++ (c10 ++ c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3,l4,l5,l6,l7,l8, p] <;> omega) (by rw [l9]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9) ++ (c10 ++ (c11 ++ tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3,l4,l5,l6,l7,l8,l9, p] <;> omega) (by rw [l10]; exact hi)
  · intro i hi
    have hp : P = (pre ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10) ++ (c11 ++ (tail)) := by
      simp only [P,packedMiddle,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,List.append_assoc]
    rw [hp]
    exact loc _ _ _ _ i (by simp only [List.length_append,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10, p] <;> omega) (by rw [l11]; exact hi)

/-- End-to-end packed-core fragment, not just separately placed routines.
    Its output is both actual sparse banks, including exact support counts.
    The two KeysFit premises refer only to the mathematical input arrays,
    not to a postulated intermediate RAM state. -/
theorem packedMiddle_trace {n B A d H q : Nat} {x : Instance n}
    {m ρ : Mem (wordLength n x.bits)} (pre tail : List Instr)
    (hs : Seal x m B)
    (a0 : (m 62).toNat = A+d) (b0 : (m 63).toNat = A+2*d)
    (d1 : (m 123).toNat = d) (d2 : (m 84).toNat = d)
    (h : (m 76).toNat = H) (qv : (m 77).toNat = q)
    (hA : 128 ≤ A) (hd : 0 < d) (hH : 0 < H)
    (fence : (m 127).toNat ≤ A)
    (room : allocEnd (A+4*d) d d («universe» H) («universe» H) < 2^wordLength n x.bits)
    (ha1 : ∀ i, i < 2^d → maskSum (fun j => (m (A+j)).toNat) d i < H)
    (ha2 : ∀ i, i < 2^d → maskSum (fun j => (m (A+j)).toNat % q) d i < H)
    (hb1 : ∀ i, i < 2^d → maskSum (fun j => (m (A+d+j)).toNat) d i < H)
    (hb2 : ∀ i, i < 2^d → maskSum (fun j => (m (A+d+j)).toNat % q) d i < H)
    (r : Nat) :
    let p := pre.length
    let P := pre ++ (packedMiddle p ++ tail)
    let U := «universe» H
    let a := segmentPlan (A+4*d) (A+2*d) d U (BitVec.ofNat (wordLength n x.bits) (bias H))
    let b := segmentPlan (A+4*d+2*2^d+2+U) (A+3*d) d U
      (BitVec.ofNat (wordLength n x.bits) (bias H))
    ∃ t ≤ 48*2^d+26*d+72, ∃ z l1 l2,
      Traced P ρ ⟨p,r,m⟩ t ⟨p+150,r,z⟩ ∧ Seal x z B ∧
      Bank z a.D a.S a.U l1 ∧ Bank z b.D b.S b.U l2 ∧
      l1.Nodup ∧ l2.Nodup ∧
      (∀ v, v ∈ l1 ↔ ∃ i, i < 2^d ∧
        Stage50.Lifted.word H ((maskSum (fun j => (m (A+j)).toNat) d i : Int),
          (maskSum (fun j => (m (A+j)).toNat % q) d i : Int)) = v) ∧
      (∀ v, v ∈ l2 ↔ ∃ i, i < 2^d ∧
        Stage50.Lifted.word H ((maskSum (fun j => (m (A+d+j)).toNat) d i : Int),
          (maskSum (fun j => (m (A+d+j)).toNat % q) d i : Int)) = v) ∧
      (z 97).toNat = a.D ∧ (z 98).toNat = a.S ∧ (z 99).toNat = l1.length ∧
      (z 100).toNat = b.D ∧ (z 101).toNat = b.S ∧ (z 102).toNat = l2.length := by
  dsimp only
  let p := pre.length
  let P := pre ++ (packedMiddle p ++ tail)
  let U := «universe» H
  let biasWord := BitVec.ofNat (wordLength n x.bits) (bias H)
  let a := segmentPlan (A+4*d) (A+2*d) d U biasWord
  let b := segmentPlan (A+4*d+2*2^d+2+U) (A+3*d) d U biasWord
  obtain ⟨e,sc,pa,al,e1,c1,s1,prep,e2,c2,s2⟩ := packedMiddle_at pre tail
  have cap : A+4*d < 2^wordLength n x.bits := by unfold allocEnd at room; omega
  have ur : U < 2^wordLength n x.bits := by unfold allocEnd at room; omega
  obtain ⟨u,t,ai,b86,b87,b94,r63,r62,words,factor,su,fr⟩ :=
    handoff_pack_trace hs a0 b0 d1 d2 h qv hA hd hH fence cap ur e sc pa r
  have bw : u 86 = biasWord := by
    apply BitVec.eq_of_toNat_eq
    have hb : bias H < U := Stage50.Index.digit_bound (show H < 2*H by omega) (show H < 2*H by omega)
    simpa [biasWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans hb ur)] using b86
  have bw2 : u 87 = biasWord := b87.trans bw
  have ar : AllocAt P (p+29) := al
  obtain ⟨v,ta,ra,rb,ve,af⟩ :=
    allocator_trace ai (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) room ar ρ r
  rw [bw] at ra
  rw [bw2] at rb
  have ra' : Ready a v := ra
  have rb' : Staged b v := rb
  have geo : Geometry a ∧ Geometry b ∧ b.W+b.k ≤ a.A ∧ a.S+a.U ≤ b.A :=
    adjacent_geometry (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) room
  have fw (j : Nat) (hj : j < 2*d) :
      v (A+2*d+j) = BitVec.ofNat (wordLength n x.bits)
        (packedIncrement (2*H) q (m (A+j)).toNat) := by
    rw [af.high _ (by omega),words j hj]
    unfold packedWord packedIncrement
    have of (z : BitVec (wordLength n x.bits)) : BitVec.ofNat (wordLength n x.bits) z.toNat = z := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt z.isLt]
    rw [BitVec.ofNat_add,BitVec.ofNat_mul,←r63,←r62]
    -- Modulo is exact because a remainder is at most the original word.
    have hr : BitVec.ofNat (wordLength n x.bits) ((m (A+j)).toNat % (u 62).toNat) =
        m (A+j) % u 62 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (m (A+j)).isLt)]
    rw [hr,of,of]
  have w1 (j : Nat) (hj : j < a.k) :
      v (a.W+j) = BitVec.ofNat (wordLength n x.bits)
        (packedIncrement (2*H) q (m (A+j)).toNat) := by
    exact fw j (by change j < d at hj; omega)
  have w2 (j : Nat) (hj : j < b.k) :
      v (b.W+j) = BitVec.ofNat (wordLength n x.bits)
        (packedIncrement (2*H) q (m (A+d+j)).toNat) := by
    change j < d at hj
    have hh := fw (d+j) (by omega)
    simpa only [b,segmentPlan,show A+2*d+(d+j)=A+3*d+j by omega,Nat.add_assoc] using hh
  have ka : KeysFit a v := packed_plan_fits rfl rfl w1 ha1 ha2 (Nat.le_of_lt ur)
  have kb : KeysFit b v := packed_plan_fits rfl rfl w2 hb1 hb2 (Nat.le_of_lt ur)
  have fv : (v 127).toNat ≤ a.A := by
    rw [af.high 127 (by decide),su.boundary,← hs.boundary]
    change (m 127).toNat ≤ A+4*d
    omega
  have fe1 : EnumAt P (p+29+23) := by simpa only [show p+29+23=p+52 by omega] using e1
  have fc1 : Stage50.Dictionary.Code P (p+29+23+17) := by simpa only [show p+29+23+17=p+69 by omega] using c1
  have fs1 : ∀ i, i < 4 → P.getD (p+29+23+40+i) .reject = resetSaveFirst.getD i .reject := by simpa only [show p+29+23+40=p+92 by omega] using s1
  have fp : ∀ i, i < 10 → P.getD (p+29+23+44+i) .reject = prepareSecond.getD i .reject := by simpa only [show p+29+23+44=p+96 by omega] using prep
  have fe2 : EnumAt P (p+29+23+54) := by simpa only [show p+29+23+54=p+106 by omega] using e2
  have fc2 : Stage50.Dictionary.Code P (p+29+23+71) := by simpa only [show p+29+23+71=p+123 by omega] using c2
  have fs2 : ∀ i, i < 4 → P.getD (p+29+23+94+i) .reject = resetSaveSecond.getD i .reject := by simpa only [show p+29+23+94=p+146 by omega] using s2
  obtain ⟨k,hk,z,l1,l2,tb,bk1,bk2,sp1,sp2,d97,d98,d99,d100,d101,d102,zz,ar1,ar2,wt1,wt2⟩ :=
    build_both_trace geo.1 geo.2.1 geo.2.2.1 geo.2.2.2 fv ka kb ra' rb'
      fe1 fc1 fs1 fp fe2 fc2 fs2 ρ r
  have total : Traced P ρ ⟨p,r,m⟩ (21+16*d+23+k) ⟨p+150,r,z⟩ := by
    simpa only [show p+29+23+98=p+150 by omega] using (t.join ta).join tb
  have ekey1 (i : Nat) (hi : i < 2^d) : (key a v i).toNat =
      Stage50.Lifted.word H ((maskSum (fun j => (m (A+j)).toNat) d i : Int),
        (maskSum (fun j => (m (A+j)).toNat % q) d i : Int)) := by
    unfold key
    rw [ssum_agree a.k i w1]
    exact positive_mask_word H q d i _ (ha1 i hi) (ha2 i hi) (Nat.le_of_lt ur)
  have ekey2 (i : Nat) (hi : i < 2^d) : (key b v i).toNat =
      Stage50.Lifted.word H ((maskSum (fun j => (m (A+d+j)).toNat) d i : Int),
        (maskSum (fun j => (m (A+d+j)).toNat % q) d i : Int)) := by
    unfold key
    rw [ssum_agree b.k i w2]
    exact positive_mask_word H q d i _ (hb1 i hi) (hb2 i hi) (Nat.le_of_lt ur)
  change k ≤ 24*(2^d+2^d)+5*(d+d)+28 at hk
  refine ⟨21+16*d+23+k,by omega,z,l1,l2,total,traced_keeps_seal total hs,
    bk1,bk2,sp1.1,sp2.1,?_,?_,d97,d98,d99,d100,d101,d102⟩
  · intro v'
    rw [sp1.2 v']
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,(ekey1 i hi).symm.trans he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,(ekey1 i hi).trans he⟩
  · intro v'
    rw [sp2.2 v']
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,(ekey2 i hi).symm.trans he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,(ekey2 i hi).trans he⟩

#print axioms packedMiddle_length
#print axioms packedMiddle_at
#print axioms packedMiddle_trace
end Stage51.Composition
