import Arena51

/-! Stronger companion trace contracts. Original audited declarations and
instruction lists are untouched. The low register frame and raw input frame
are needed by the direct and alias continuations. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage51.Enum
open Stage51.Lookup (Bank)
open Stage50.Lifted (bias word)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

theorem build_both_framed {a b : BankPlan w}
    (ga : Geometry a) (gb : Geometry b)
    (before : b.W+b.k ≤ a.A) (apart : a.S+a.U ≤ b.A)
    (fence : (m 127).toNat ≤ a.A)
    (ka : KeysFit a m) (kb : KeysFit b m)
    (ra : Ready a m) (rb : Staged b m)
    (e1 : EnumAt P p) (c1 : Stage50.Dictionary.Code P (p+17))
    (s1 : ∀ i, i < 4 → P.getD (p+40+i) .reject = resetSaveFirst.getD i .reject)
    (prep : ∀ i, i < 10 → P.getD (p+44+i) .reject = prepareSecond.getD i .reject)
    (e2 : EnumAt P (p+54)) (c2 : Stage50.Dictionary.Code P (p+71))
    (s2 : ∀ i, i < 4 → P.getD (p+94+i) .reject = resetSaveSecond.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 24*(2^a.k+2^b.k)+5*(a.k+b.k)+28, ∃ z l1 l2,
      Traced P ρ ⟨p,r,m⟩ t ⟨p+98,r,z⟩ ∧
      Bank z a.D a.S a.U l1 ∧ Bank z b.D b.S b.U l2 ∧
      SupportSpec a m l1 ∧ SupportSpec b m l2 ∧
      (z 97).toNat = a.D ∧ (z 98).toNat = a.S ∧ (z 99).toNat = l1.length ∧
      (z 100).toNat = b.D ∧ (z 101).toNat = b.S ∧ (z 102).toNat = l2.length ∧
      z 83 = 0 ∧
      (∀ i, i < 2^a.k → z (a.A+i) = key a m i) ∧
      (∀ i, i < 2^b.k → z (b.A+i) = key b m i) ∧
      (∀ j, j < a.k → z (a.W+j) = m (a.W+j)) ∧
      (∀ j, j < b.k → z (b.W+j) = m (b.W+j)) ∧
      (∀ i, (i < 70 ∨ i = 84 ∨ i = 123 ∨ (128 ≤ i ∧ i < a.A)) → z i = m i) := by
  have aA := ga.hA
  have aW := ga.hW
  have aWA := ga.hWA
  have aAD := ga.hAD
  have aDS := ga.hDS
  have bA := gb.hA
  have bW := gb.hW
  have bAD := gb.hAD
  have bDS := gb.hDS
  have hw : 0 < w := by
    apply Nat.lt_of_not_ge
    intro h
    have h0 : w = 0 := by omega
    have hword : (1 : Nat) < 2^w := ra.one ▸ (m 82).isLt
    have hp : 2^w = (1 : Nat) := by rw [h0, Nat.pow_zero]
    have hbad : (1 : Nat) < 1 := hp ▸ hword
    exact (Nat.lt_irrefl 1) hbad
  obtain ⟨t1,ht1,u,l1,tr1,d1,sp1,ar1,wt1,fr1⟩ :=
    build_one ga ra fence ka e1 c1 ρ r
  obtain ⟨v,tr2,zv,v97,v98,v99,fr2⟩ := resetSaveFirst_trace (m:=u) s1 ρ r
  have stage (i : Nat) (hi : 114 ≤ i) (hj : i ≤ 120) : v i = m i := by
    rw [fr2 i (by omega) (by omega) (by omega) (by omega),
      fr1 i (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨q,tr3,qone,qzero,q110,q111,q112,q113,q72,q73,q80,q81,fr3⟩ :=
    prepareSecond_trace (m:=v) hw prep ρ r
  have rq : Ready b q := by
    refine ⟨?_,?_,?_,?_,qone,qzero,?_,?_,?_,?_⟩
    · rw [q110,stage 114 (by omega) (by omega)]; exact rb.r114
    · rw [q111,stage 115 (by omega) (by omega)]; exact rb.r115
    · rw [q112,stage 116 (by omega) (by omega)]; exact rb.r116
    · rw [q113,stage 117 (by omega) (by omega)]; exact rb.r117
    · rw [q72,stage 118 (by omega) (by omega)]; exact rb.r118
    · rw [q73,stage 119 (by omega) (by omega)]; exact rb.r119
    · rw [q80,stage 114 (by omega) (by omega)]; exact rb.r114
    · rw [q81,stage 120 (by omega) (by omega)]; exact rb.r120
  have fq (i : Nat) (hi : 127 ≤ i) : q i = u i := by
    rw [fr3 i (by omega) (by omega) (by omega),
      fr2 i (by omega) (by omega) (by omega) (by omega)]
  have early (i : Nat) (hi : 127 ≤ i) (hj : i < a.A) : q i = m i := by
    rw [fq i hi,fr1 i (by omega) (by omega) (by omega) (by omega)]
  have fb : (q 127).toNat ≤ b.A := by
    rw [early 127 (by omega) (by omega)]
    omega
  have wtb (j : Nat) (hj : j < b.k) : q (b.W+j) = m (b.W+j) :=
    early _ (by omega) (by omega)
  have kbq : KeysFit b q := by
    intro i hi
    rw [key_agree wtb i]
    exact kb i hi
  have bkq : Bank q a.D a.S a.U l1 :=
    bank_preserve_high (bank_of_dict d1) fq
  obtain ⟨t2,ht2,x,l2,tr4,d2,sp2,ar2,wt2,fr4⟩ :=
    build_one gb rq fb kbq e2 c2 ρ r
  have bkx : Bank x a.D a.S a.U l1 :=
    preserve_earlier_bank (k:=b.k) (A:=b.A) (D:=b.D) (S:=b.S) (U:=b.U)
      bkq apart (by omega) fr4
  obtain ⟨z,tr5,z0,z100,z101,z102,fr5⟩ := resetSaveSecond_trace (m:=x) s2 ρ r
  have finalHigh (i : Nat) (hi : 127 ≤ i) : z i = x i :=
    fr5 i (by omega) (by omega) (by omega) (by omega)
  have last1 (i : Nat) (hi : 127 ≤ i) (hj : i < b.A) : z i = u i := by
    rw [finalHigh i hi, fr4 i (by omega) (by omega) (by omega) (by omega), fq i hi]
  have meta1 (i : Nat) (hi : 97 ≤ i) (hj : i ≤ 99) : z i = v i := by
    rw [fr5 i (by omega) (by omega) (by omega) (by omega),
      fr4 i (by omega) (by omega) (by omega) (by omega),
      fr3 i (by omega) (by omega) (by omega)]
  have sp2m : SupportSpec b m l2 := by
    refine ⟨sp2.1,?_⟩
    intro v'
    rw [sp2.2 v']
    constructor
    · rintro ⟨i,hi,hv⟩
      exact ⟨i,hi,by rw [← key_agree wtb i]; exact hv⟩
    · rintro ⟨i,hi,hv⟩
      exact ⟨i,hi,by rw [key_agree wtb i]; exact hv⟩
  refine ⟨t1+4+10+t2+4,by omega,z,l1,l2,
    (((tr1.join tr2).join tr3).join tr4).join tr5,
    bank_preserve_high bkx finalHigh,bank_preserve_high (bank_of_dict d2) finalHigh,
    sp1,sp2m,?_,?_,?_,?_,?_,?_,z0,?_,?_,?_,?_,?_⟩
  · rw [meta1 97 (by omega) (by omega),v97]; exact d1.db
  · rw [meta1 98 (by omega) (by omega),v98]; exact d1.sb
  · rw [meta1 99 (by omega) (by omega),v99]; exact d1.len
  · rw [z100]; exact d2.db
  · rw [z101]; exact d2.sb
  · rw [z102]; exact d2.len
  · intro i hi
    rw [last1 (a.A+i) (by omega) (by omega)]
    exact ar1 i hi
  · intro i hi
    rw [finalHigh (b.A+i) (by omega), ar2 i hi, key_agree wtb i]
  · intro j hj
    rw [last1 (a.W+j) (by omega) (by omega)]
    exact wt1 j hj
  · intro j hj
    rw [finalHigh (b.W+j) (by omega), wt2 j hj, wtb j hj]
  · intro i hi
    rw [fr5 i (by omega) (by omega) (by omega) (by omega),
      fr4 i (by omega) (by omega) (by omega) (by omega),
      fr3 i (by omega) (by omega) (by omega),
      fr2 i (by omega) (by omega) (by omega) (by omega),
      fr1 i (by omega) (by omega) (by omega) (by omega)]

theorem handoff_pack_framed {n B A d H q : Nat} {x : Instance n}
    {P : List Instr} {m ρ : Mem (wordLength n x.bits)} {p : Nat}
    (hs : Seal x m B)
    (a : (m 62).toNat = A+d) (b : (m 63).toNat = A+2*d)
    (d1 : (m 123).toNat = d) (d2 : (m 84).toNat = d)
    (h : (m 76).toNat = H) (qv : (m 77).toNat = q)
    (hA : 128 ≤ A) (hd : 0 < d) (hH : 0 < H)
    (fence : (m 127).toNat ≤ A)
    (room : A+4*d < 2^wordLength n x.bits)
    (ur : «universe» H < 2^wordLength n x.bits)
    (e : HandoffAt P p) (sc : PrepScalarAt P (p+6))
    (pa : PackAt P (p+21)) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (21+16*d) ⟨p+29,r,u⟩ ∧
      AllocInput u (A+4*d) (A+2*d) (A+3*d) d d («universe» H) («universe» H) ∧
      (u 86).toNat = bias H ∧ u 87 = u 86 ∧ u 94 = u 86 ∧
      (u 63).toNat = 2*H ∧ (u 62).toNat = q ∧
      (∀ j, j < 2*d → u (A+2*d+j) = packedWord (u 63) (u 62) (m (A+j))) ∧
      (u 7 = m 7) ∧ Seal x u B ∧
      (∀ i, 128 ≤ i → (i < A+2*d ∨ A+4*d ≤ i) → u i = m i) ∧
      (∀ i, i < 60 → u i = m i) := by
  obtain ⟨v,ta,req,fa⟩ := handoff_trace a b d1 d2 h qv e ρ r
  have fr (i : Nat) (hi : 128 ≤ i) : v i = m i :=
    fa i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have fv : (v 127).toNat ≤ A+2*d := by
    rw [fa 127 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    omega
  have disj : A+(d+d) ≤ A+2*d := by omega
  have cap : A+2*d+(d+d) < 2^wordLength n x.bits := by omega
  have pos : 0 < d+d := by omega
  have pl : PrepScalarAt P (p+6) := sc
  have pk : PackAt P (p+6+15) := by simpa only [show p+6+15=p+21 by omega] using pa
  obtain ⟨u,tb,ai,b86,b87,b94,r63,r62,words,fu,frame⟩ :=
    prepare_packed_trace req hH pos hA disj fv cap ur pl pk ρ r
  have whole : Traced P ρ ⟨p,r,m⟩ (21+16*d) ⟨p+29,r,u⟩ := by
    have tr := ta.join tb
    simpa only [show 6+(15+8*(d+d))=21+16*d by omega,
      show p+6+23=p+29 by omega] using tr
  have ai' : AllocInput u (A+4*d) (A+2*d) (A+3*d) d d («universe» H) («universe» H) := by
    have he : A+2*d+d = A+3*d := by omega
    rw [he] at ai
    have hf : A+3*d+d = A+4*d := by omega
    rw [hf] at ai
    exact ai
  -- Reuse the deterministic component traces to recover the factor frame,
  -- which the earlier existential composition did not expose.
  obtain ⟨y,ty,ay,by86,by87,by94,ry63,ry62,iv,fy⟩ :=
    prep_scalar_trace req hH hA disj fv cap ur pl ρ r
  obtain ⟨u',tz,iz,fz⟩ := pack_all iv pos pk ρ r
  have tz' : Traced P ρ ⟨p+6,r,v⟩ (15+8*(d+d)) ⟨p+6+23,r,u'⟩ := by
    simpa only [Nat.sub_zero,show p+6+15+8=p+6+23 by omega] using ty.join tz
  have eq : u' = u := congrArg Config.mem (Outcome.running.inj (tz'.1.symm.trans tb.1))
  have factor : u 7 = m 7 := by
    rw [← eq,fz 7 (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)),
      fy 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fa 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨u,whole,ai',b86,b87,b94,r63,r62,?_,factor,traced_keeps_seal whole hs,?_,?_⟩
  · intro j hj
    rw [← fr (A+j) (by omega)]
    exact words j (by omega)
  · intro i hi outside
    exact (frame i hi (by omega)).trans (fr i hi)
  · intro i hi
    rw [← eq,fz i (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
      fy i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact fa i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packedMiddle_framed {n B A d H q : Nat} {x : Instance n}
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
      (z 100).toNat = b.D ∧ (z 101).toNat = b.S ∧ (z 102).toNat = l2.length ∧
      (z 123).toNat = d ∧ (z 84).toNat = d ∧
      (z 63).toNat = 2*H ∧ (z 62).toNat = q ∧
      (∀ i, i < 60 ∨ (128 ≤ i ∧ i < A+2*d) → z i = m i) := by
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
  obtain ⟨u,t,ai,b86,b87,b94,r63,r62,words,factor,su,fr,low⟩ :=
    handoff_pack_framed hs a0 b0 d1 d2 h qv hA hd hH fence cap ur e sc pa r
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
  obtain ⟨k,hk,z,l1,l2,tb,bk1,bk2,sp1,sp2,d97,d98,d99,d100,d101,d102,zz,ar1,ar2,wt1,wt2,fb⟩ :=
    build_both_framed geo.1 geo.2.1 geo.2.2.1 geo.2.2.2 fv ka kb ra' rb'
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
    bk1,bk2,sp1.1,sp2.1,?_,?_,d97,d98,d99,d100,d101,d102,?_,?_,?_,?_,?_⟩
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
  · rw [fb 123 (by omega),af 123 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact ai.dim1
  · rw [fb 84 (by omega),af 84 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact ai.dim2
  · rw [fb 63 (by omega),af 63 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact r63
  · rw [fb 62 (by omega),af 62 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact r62
  · intro i hi
    have ha : i < 70 ∨ i = 84 ∨ i = 123 ∨ (128 ≤ i ∧ i < a.A) := by
      change i < 70 ∨ i = 84 ∨ i = 123 ∨ (128 ≤ i ∧ i < A+4*d)
      omega
    rw [fb i ha,af i (by omega) (by omega) (by omega) (by omega) (by omega)]
    rcases hi with h | h
    · exact low i h
    · exact fr i h.1 (Or.inl h.2)

theorem ordinary_middle_framed {n B A d : Nat} {x : Instance n}
    {m ρ : Mem (wordLength n x.bits)} (pre tail : List Instr)
    (hs : Seal x m B)
    (a0 : (m 62).toNat = A+d) (b0 : (m 63).toNat = A+2*d)
    (d1 : (m 123).toNat = d) (d2 : (m 84).toNat = d)
    (hA : 128 ≤ A) (hd : 0 < d) (fence : (m 127).toNat ≤ A)
    (room : let H := 1+rawTotal (fun j => (m (A+j)).toNat) (2*d)
      allocEnd (A+4*d) d d («universe» H) («universe» H) < 2^wordLength n x.bits)
    (r : Nat) :
    let p := pre.length
    let P := pre ++ (ordinaryMiddle p ++ tail)
    let H := 1+rawTotal (fun j => (m (A+j)).toNat) (2*d)
    let U := «universe» H
    let a := segmentPlan (A+4*d) (A+2*d) d U (BitVec.ofNat (wordLength n x.bits) (bias H))
    let b := segmentPlan (A+4*d+2*2^d+2+U) (A+3*d) d U
      (BitVec.ofNat (wordLength n x.bits) (bias H))
    ∃ t ≤ 48*2^d+34*d+78, ∃ z l1 l2,
      Traced P ρ ⟨p,r,m⟩ t ⟨p+160,r,z⟩ ∧ Seal x z B ∧
      Stage51.Lookup.Bank z a.D a.S a.U l1 ∧ Stage51.Lookup.Bank z b.D b.S b.U l2 ∧
      l1.Nodup ∧ l2.Nodup ∧
      (∀ v, v ∈ l1 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (m (A+j)).toNat) d i = v) ∧
      (∀ v, v ∈ l2 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (m (A+d+j)).toNat) d i = v) ∧
      (z 97).toNat = a.D ∧ (z 98).toNat = a.S ∧ (z 99).toNat = l1.length ∧
      (z 100).toNat = b.D ∧ (z 101).toNat = b.S ∧ (z 102).toNat = l2.length ∧
      (z 123).toNat = d ∧ (z 84).toNat = d ∧ (z 63).toNat = 2*H ∧
      (∀ i, i < 60 ∨ (128 ≤ i ∧ i < A+2*d) → z i = m i) := by
  dsimp only at room ⊢
  let p := pre.length
  let H := 1+rawTotal (fun j => (m (A+j)).toNat) (2*d)
  have hH : 0 < H := by unfold H; omega
  have rm : allocEnd (A+4*d) d d («universe» H) («universe» H) < 2^wordLength n x.bits := room
  have ur : «universe» H < 2^wordLength n x.bits := by unfold allocEnd at rm; omega
  have cap : H < 2^wordLength n x.bits := by
    have hu : 2*H ≤ «universe» H := by
      unfold «universe»
      have hh := Nat.mul_le_mul_left (2*H) (show 1 ≤ 2*H by omega)
      simpa using hh
    omega
  have ar : A+2*d < 2^wordLength n x.bits := by unfold allocEnd at rm; omega
  have split : rawTotal (fun j => (m (A+j)).toNat) (2*d) =
      rawTotal (fun j => (m (A+j)).toNat) d +
        rawTotal (fun j => (m (A+d+j)).toNat) d := by
    rw [show 2*d=d+d by omega,rawTotal_split]
    simp only [Nat.add_assoc]
  have left (i : Nat) : maskSum (fun j => (m (A+j)).toNat) d i < H := by
    have := maskSum_le_total (fun j => (m (A+j)).toNat) d i
    unfold H; omega
  have right (i : Nat) : maskSum (fun j => (m (A+d+j)).toNat) d i < H := by
    have := maskSum_le_total (fun j => (m (A+d+j)).toNat) d i
    unfold H; omega
  have zero (f : Nat → Nat) (k i : Nat) :
      maskSum (fun j => f j % 1) k i = 0 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
        simp only [maskSum, ih]
        simp [Nat.mod_one]
  let pre' := pre++ordinaryPrefix p
  have len : pre'.length = p+10 := by
    simp only [pre',List.length_append]
    rfl
  obtain ⟨u,t,hu,qu,fr⟩ :=
    ordinary_prefix_trace a0 b0 d1 hd hA ar cap pre
      (packedMiddle (p+10)++tail) ρ r
  have high (i : Nat) (hi : 128 ≤ i) : u i = m i :=
    fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq1 : (fun j => (u (A+j)).toNat) = (fun j => (m (A+j)).toNat) := by
    funext j; rw [high _ (by omega)]
  have eq2 : (fun j => (u (A+d+j)).toNat) = (fun j => (m (A+d+j)).toNat) := by
    funext j; rw [high _ (by omega)]
  have a' : (u 62).toNat = A+d := by
    rw [fr 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a0
  have b' : (u 63).toNat = A+2*d := by
    rw [fr 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b0
  have d1' : (u 123).toNat = d := by
    rw [fr 123 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d1
  have d2' : (u 84).toNat = d := by
    rw [fr 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d2
  have fu : (u 127).toNat ≤ A := by
    rw [fr 127 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact fence
  obtain ⟨k,hk,z,l1,l2,tz,sz,bk1,bk2,nd1,nd2,mem1,mem2,g97,g98,g99,g100,g101,g102,gd1,gd2,rad,gq,frame⟩ :=
    packedMiddle_framed pre' tail (traced_keeps_seal t hs) a' b' d1' d2' hu qu hA hd hH fu rm
      (by intro i _; rw [eq1]; exact left i)
      (by intro i _; rw [zero]; exact hH)
      (by intro i _; rw [eq2]; exact right i)
      (by intro i _; rw [zero]; exact hH) r
  have link : pre' ++ (packedMiddle pre'.length ++ tail) =
      pre ++ (ordinaryPrefix p ++ (packedMiddle (p+10)++tail)) := by
    rw [len]
    simp only [pre',List.append_assoc]
  rw [link,len] at tz
  have tr := t.join tz
  refine ⟨6+8*d+k,by omega,z,l1,l2,?_,sz,bk1,bk2,nd1,nd2,?_,?_,g97,g98,g99,g100,g101,g102,gd1,gd2,rad,?_⟩
  · simpa only [ordinaryMiddle,List.append_assoc,show p+10+150=p+160 by omega] using tr
  · intro v
    rw [mem1 v,eq1]
    apply exists_congr
    intro i
    simp only [zero]
    have he := ordinary_key H (fun j => (m (A+j)).toNat) d i (left i)
    rw [zero] at he
    rw [he]
  · intro v
    rw [mem2 v,eq2]
    apply exists_congr
    intro i
    simp only [zero]
    have he := ordinary_key H (fun j => (m (A+d+j)).toNat) d i (right i)
    rw [zero] at he
    rw [he]
  · intro i hi
    exact (frame i hi).trans (fr i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))

#print axioms build_both_framed
#print axioms handoff_pack_framed
#print axioms packedMiddle_framed
#print axioms ordinary_middle_framed
end Stage51.Composition
