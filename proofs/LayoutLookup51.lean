import BuildBoth51

/- Concrete address geometry and the source-preserving two-bank/lookup interface.
   This is a candidate until fresh Lean compilation and axiom audit pass.
   No prior theorem, machine semantics or official clock is changed. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery
open Stage51.Enum
open Stage51.Lookup (Bank)
open Stage50.Lifted (Key Source word plus)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {w p : Nat} {P : List Instr} {m : Mem w}

/-- One bank in a segment: two arrays of length 2^k followed by
    two padding words and the virtual inverse dictionary. -/
def segmentPlan (F W k U : Nat) (b : BitVec w) : BankPlan w :=
  ⟨k,F,W,F+2^k,F+2*2^k+2,U,b⟩

theorem segment_geometry {F W k U : Nat} {b : BitVec w}
    (hk : 1 ≤ k) (hW : 128 ≤ W) (hWA : W+k ≤ F)
    (room : F+2*2^k+2+U < 2^w) :
    Geometry (segmentPlan F W k U b) := by
  have hp : 2^(k+1) = 2^k*2 := Nat.pow_succ 2 k
  constructor
  · exact hk
  · change 128 ≤ F; omega
  · exact hW
  · exact hWA
  · change F+2^(k+1)+1 < 2^w
    rw [hp]
    omega
  · change F+2^k ≤ F+2^k; exact Nat.le_refl _
  · change F+2^k+2^k ≤ F+2*2^k+2; omega
  · exact room

/-- Two adjacent reserved regions. The fence and both weight arrays
    precede the first bank; unused inverse cells need not be initialized. -/
theorem adjacent_geometry {F W1 W2 k1 k2 U1 U2 : Nat}
    {b1 b2 : BitVec w}
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hW1 : 128 ≤ W1) (hW2 : 128 ≤ W2)
    (hWA1 : W1+k1 ≤ F) (hWA2 : W2+k2 ≤ F)
    (room : F+2*2^k1+2+U1+2*2^k2+2+U2 < 2^w) :
    let a := segmentPlan F W1 k1 U1 b1
    let b := segmentPlan (F+2*2^k1+2+U1) W2 k2 U2 b2
    Geometry a ∧ Geometry b ∧ b.W+b.k ≤ a.A ∧ a.S+a.U ≤ b.A := by
  dsimp only
  refine ⟨segment_geometry hk1 hW1 hWA1 (by omega),
    segment_geometry hk2 hW2 (by omega) room, hWA2, ?_⟩
  exact Nat.le_refl _

/-- A single explicit capacity estimate in the trusted official word width.
    F may be any free base below 2^(4(n+b)); U1,U2 are bounded separately.
    This theorem does not assert that the actual algorithm's keys fit. -/
theorem official_two_bank_room {n b F k1 k2 U1 U2 : Nat}
    (hn : 3 ≤ n) (hb : 1 ≤ b)
    (hF : F ≤ 2^(4*(n+b))) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n)
    (hU1 : U1 ≤ 2^(2*(n+b))) (hU2 : U2 ≤ 2^(2*(n+b))) :
    F+2*2^k1+2+U1+2*2^k2+2+U2 < 2^wordLength n b := by
  have h1 : 2^k1 ≤ 2^(n+b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^k2 ≤ 2^(n+b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^(n+b+3) ≤ 2^(4*(n+b)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add,show 2^3 = 8 by decide] at h3
  have h4 : 2^(2*(n+b)+2) ≤ 2^(4*(n+b)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add,show 2^2 = 4 by decide] at h4
  have h5 : 2^(4*(n+b)+1) ≤ 2^wordLength n b :=
    Nat.pow_le_pow_right (by decide) (by unfold wordLength; omega)
  rw [Nat.pow_add,show 2^1 = 2 by decide] at h5
  have hp : 1 ≤ 2^(n+b) := Nat.one_le_two_pow
  -- With n+b >= 4, the padding also fits in the remaining room.
  have h6 : 2^(n+b+4) ≤ 2^(4*(n+b)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add,show 2^4 = 16 by decide] at h6
  have h7 : 2^(2*(n+b)+3) ≤ 2^(4*(n+b)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add,show 2^3 = 8 by decide] at h7
  omega

/-- Source metadata occupies 90..94, disjoint from the active
    dictionary and enumeration scratch registers. -/
theorem source_preserved {u : Mem w} {H : Nat} {a b Y X : Key}
    (h : Source m H a b Y X)
    (fr : ∀ i, 90 ≤ i → i ≤ 94 → u i = m i) :
    Source u H a b Y X := by
  refine ⟨h.room,?_,?_,?_,?_,?_,h.ha,h.hb,h.hx,h.hy,h.hax,h.hby⟩
  · rw [fr 90 (by decide) (by decide)]; exact h.ca
  · rw [fr 91 (by decide) (by decide)]; exact h.cb
  · rw [fr 92 (by decide) (by decide)]; exact h.left
  · rw [fr 93 (by decide) (by decide)]; exact h.right
  · rw [fr 94 (by decide) (by decide)]; exact h.offset

theorem build_both_preserve_source {a b : BankPlan w}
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
      (∀ i, 90 ≤ i → i ≤ 94 → z i = m i) := by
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
  · intro i hi hj
    rw [fr5 i (by omega) (by omega) (by omega) (by omega),
      fr4 i (by omega) (by omega) (by omega) (by omega),
      fr3 i (by omega) (by omega) (by omega),
      fr2 i (by omega) (by omega) (by omega) (by omega),
      fr1 i (by omega) (by omega) (by omega) (by omega)]

/-- Build both support dictionaries and immediately test the two corrected
    queries. Success iff both exact mask-indexed key witnesses exist.
    This is not yet the whole middle search or a proof that keys correspond
    to the original integer subset-sum instance. -/
theorem build_lookup_trace {a b : BankPlan w} {H skip : Nat} {c d Y X : Key}
    (ga : Geometry a) (gb : Geometry b)
    (before : b.W+b.k ≤ a.A) (apart : a.S+a.U ≤ b.A)
    (fence : (m 127).toNat ≤ a.A)
    (ka : KeysFit a m) (kb : KeysFit b m)
    (ra : Ready a m) (rb : Staged b m)
    (src : Source m H c d Y X)
    (u1 : (2*H)*(2*H) ≤ a.U) (u2 : (2*H)*(2*H) ≤ b.U)
    (e1 : EnumAt P p) (c1 : Stage50.Dictionary.Code P (p+17))
    (s1 : ∀ i, i < 4 → P.getD (p+40+i) .reject = resetSaveFirst.getD i .reject)
    (prep : ∀ i, i < 10 → P.getD (p+44+i) .reject = prepareSecond.getD i .reject)
    (e2 : EnumAt P (p+54)) (c2 : Stage50.Dictionary.Code P (p+71))
    (s2 : ∀ i, i < 4 → P.getD (p+94+i) .reject = resetSaveSecond.getD i .reject)
    (look : Stage51.Lookup.Code2 P (p+98) skip)
    (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 24*(2^a.k+2^b.k)+5*(a.k+b.k)+61, ∃ z l1 l2,
      Traced P ρ ⟨p,r,m⟩ t
        ⟨if word H (plus c X) ∈ l1 ∧ word H (plus d Y) ∈ l2
          then p+134 else skip,r,z⟩ ∧
      Bank z a.D a.S a.U l1 ∧ Bank z b.D b.S b.U l2 ∧
      SupportSpec a m l1 ∧ SupportSpec b m l2 ∧
      (z 95).toNat = word H (plus c X) ∧
      (z 96).toNat = word H (plus d Y) ∧
      (∀ i, i < 2^a.k → z (a.A+i) = key a m i) ∧
      (∀ i, i < 2^b.k → z (b.A+i) = key b m i) ∧
      (∀ j, j < a.k → z (a.W+j) = m (a.W+j)) ∧
      (∀ j, j < b.k → z (b.W+j) = m (b.W+j)) := by
  obtain ⟨t,ht,u,l1,l2,tr,bk1,bk2,sp1,sp2,r97,r98,r99,r100,r101,r102,z0,ar1,ar2,wt1,wt2,fr⟩ :=
    build_both_preserve_source ga gb before apart fence ka kb ra rb e1 c1 s1 prep e2 c2 s2 ρ r
  have sr : Source u H c d Y X := source_preserved src fr
  obtain ⟨s,hs,z,tl,k95,k96,fl⟩ :=
    Stage51.Lookup.lookup2_trace sr z0 r97 r98 r99 r100 r101 r102 bk1 bk2 u1 u2 look ρ r
  rw [show p+98+36 = p+134 by omega] at tl
  have high (i : Nat) (hi : 127 ≤ i) : z i = u i :=
    fl i (by omega) (by omega) (by omega)
  have aA := ga.hA
  have bA := gb.hA
  have aW := ga.hW
  have bW := gb.hW
  refine ⟨t+s,by omega,z,l1,l2,tr.join tl,bank_preserve_high bk1 high,
    bank_preserve_high bk2 high,sp1,sp2,k95,k96,?_,?_,?_,?_⟩
  · intro i hi; rw [high (a.A+i) (by omega)]; exact ar1 i hi
  · intro i hi; rw [high (b.A+i) (by omega)]; exact ar2 i hi
  · intro j hj; rw [high (a.W+j) (by omega)]; exact wt1 j hj
  · intro j hj; rw [high (b.W+j) (by omega)]; exact wt2 j hj

#print axioms segment_geometry
#print axioms adjacent_geometry
#print axioms official_two_bank_room
#print axioms source_preserved
#print axioms build_both_preserve_source
#print axioms build_lookup_trace
end Stage51.Composition
