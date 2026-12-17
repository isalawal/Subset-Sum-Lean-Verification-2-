import ComposeBanks51

/- A concrete two-bank trace candidate. All scalar layout assumptions are
   explicit. The second setup uses preserved descriptor words 114..120.
   No change to the official RAM or the earlier checked theorems. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery
open Stage51.Enum
open Stage51.Lookup (Bank)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {w p : Nat} {P : List Instr} {m : Mem w}

theorem ssum_agree {f g : Nat → BitVec w} (k i : Nat)
    (h : ∀ j, j < k → f j = g j) : ssum f k i = ssum g k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [ssum]
    rw [ih (i % 2^k) (fun j hj => h j (by omega)), h k (by omega)]

theorem bank_preserve_high {u : Mem w} {D S U : Nat} {l : List Nat}
    (h : Bank m D S U l) (fr : ∀ i, 127 ≤ i → u i = m i) :
    Bank u D S U l := by
  have hs := h.safe
  have hp := h.space
  refine ⟨h.safe,?_,h.room,h.space,h.keys,?_,?_⟩
  · rw [fr 127 (by omega)]; exact h.fence
  · intro i v hv
    rw [fr (D+i) (by omega)]
    exact h.dense i v hv
  · intro i v hv
    rw [fr (S+v) (by omega)]
    exact h.index i v hv

def resetSaveFirst : List Instr := [.sub 83 82 82, .add 97 72 83, .add 98 73 83, .add 99 71 83]

theorem resetSaveFirst_trace
    (e : ∀ i, i < 4 → P.getD (p+i) .reject = resetSaveFirst.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r,u⟩ ∧
      u 83 = 0 ∧ u 97 = m 72 ∧ u 98 = m 73 ∧ u 99 = m 71 ∧
      ∀ i, i ≠ 83 → i ≠ 97 → i ≠ 98 → i ≠ 99 → u i = m i := by
  have t0 := beginTrace P ρ p r m
  have t1 := sub (i:=83) (a:=82) (b:=82) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := add (i:=97) (a:=72) (b:=83) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=98) (a:=73) (b:=83) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=99) (a:=71) (b:=83) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t4,?_,?_,?_,?_,?_⟩
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · intro i h0 h1 h2 h3
    simp [wr,h0,h1,h2,h3]

def resetSaveSecond : List Instr := [.sub 83 82 82, .add 100 72 83, .add 101 73 83, .add 102 71 83]

theorem resetSaveSecond_trace
    (e : ∀ i, i < 4 → P.getD (p+i) .reject = resetSaveSecond.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r,u⟩ ∧
      u 83 = 0 ∧ u 100 = m 72 ∧ u 101 = m 73 ∧ u 102 = m 71 ∧
      ∀ i, i ≠ 83 → i ≠ 100 → i ≠ 101 → i ≠ 102 → u i = m i := by
  have t0 := beginTrace P ρ p r m
  have t1 := sub (i:=83) (a:=82) (b:=82) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := add (i:=100) (a:=72) (b:=83) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=101) (a:=73) (b:=83) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=102) (a:=71) (b:=83) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t4,?_,?_,?_,?_,?_⟩
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · intro i h0 h1 h2 h3
    simp [wr,h0,h1,h2,h3]

def prepareSecond : List Instr :=
  [.one 82, .sub 83 82 82, .add 110 114 83, .add 111 115 83, .add 112 116 83, .add 113 117 83, .add 72 118 83, .add 73 119 83, .add 80 114 83, .add 81 120 83]

theorem prepareSecond_trace (hw : 0 < w)
    (e : ∀ i, i < 10 → P.getD (p+i) .reject = prepareSecond.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 10 ⟨p+10,r,u⟩ ∧
      (u 82).toNat = 1 ∧ u 83 = 0 ∧
      u 110 = m 114 ∧ u 111 = m 115 ∧ u 112 = m 116 ∧ u 113 = m 117 ∧ u 72 = m 118 ∧ u 73 = m 119 ∧ u 80 = m 114 ∧ u 81 = m 120 ∧
      ∀ i, (i < 72 ∨ 73 < i) → (i < 80 ∨ 83 < i) →
        (i < 110 ∨ 113 < i) → u i = m i := by
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=110) (a:=114) (b:=83) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=111) (a:=115) (b:=83) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=112) (a:=116) (b:=83) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=113) (a:=117) (b:=83) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=72) (a:=118) (b:=83) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=73) (a:=119) (b:=83) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=80) (a:=114) (b:=83) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=81) (a:=120) (b:=83) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t10,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [wr] using (BitVec.toNat_one (w:=w) hw)
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · simp [wr]
  · intro i h1 h2 h3
    have n72 : i ≠ 72 := by omega
    have n73 : i ≠ 73 := by omega
    have n80 : i ≠ 80 := by omega
    have n81 : i ≠ 81 := by omega
    have n82 : i ≠ 82 := by omega
    have n83 : i ≠ 83 := by omega
    have n110 : i ≠ 110 := by omega
    have n111 : i ≠ 111 := by omega
    have n112 : i ≠ 112 := by omega
    have n113 : i ≠ 113 := by omega
    simp [wr,n72,n73,n80,n81,n82,n83,n110,n111,n112,n113]

structure BankPlan (w : Nat) where
  k : Nat
  A : Nat
  W : Nat
  D : Nat
  S : Nat
  U : Nat
  b : BitVec w

structure Geometry (a : BankPlan w) : Prop where
  hk : 1 ≤ a.k
  hA : 128 ≤ a.A
  hW : 128 ≤ a.W
  hWA : a.W+a.k ≤ a.A
  hr : a.A+2^(a.k+1)+1 < 2^w
  hAD : a.A+2^a.k ≤ a.D
  hDS : a.D+2^a.k ≤ a.S
  hw : a.S+a.U < 2^w

def key (a : BankPlan w) (m : Mem w) (i : Nat) : BitVec w :=
  a.b + ssum (fun j => m (a.W+j)) a.k i

def KeysFit (a : BankPlan w) (m : Mem w) : Prop :=
  ∀ i, i < 2^a.k → (key a m i).toNat < a.U

def SupportSpec (a : BankPlan w) (m : Mem w) (l : List Nat) : Prop :=
  l.Nodup ∧ ∀ v, v ∈ l ↔ ∃ i, i < 2^a.k ∧ (key a m i).toNat = v

structure Ready (a : BankPlan w) (m : Mem w) : Prop where
  r110 : (m 110).toNat = a.A
  r111 : m 111 = a.b
  r112 : (m 112).toNat = a.W
  r113 : (m 113).toNat = a.W+a.k
  one : (m 82).toNat = 1
  zero : m 83 = 0
  r72 : (m 72).toNat = a.D
  r73 : (m 73).toNat = a.S
  r80 : (m 80).toNat = a.A
  r81 : (m 81).toNat = a.A+2^a.k

structure Staged (a : BankPlan w) (m : Mem w) : Prop where
  r114 : (m 114).toNat = a.A
  r115 : m 115 = a.b
  r116 : (m 116).toNat = a.W
  r117 : (m 117).toNat = a.W+a.k
  r118 : (m 118).toNat = a.D
  r119 : (m 119).toNat = a.S
  r120 : (m 120).toNat = a.A+2^a.k

theorem key_agree {a : BankPlan w} {u : Mem w}
    (h : ∀ j, j < a.k → u (a.W+j) = m (a.W+j)) (i : Nat) :
    key a u i = key a m i := by
  unfold key
  rw [ssum_agree a.k i h]

theorem build_one {a : BankPlan w} (g : Geometry a) (ready : Ready a m)
    (fence : (m 127).toNat ≤ a.A) (small : KeysFit a m)
    (e : EnumAt P p) (c : Stage50.Dictionary.Code P (p+17))
    (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 24*2^a.k+5*a.k+5, ∃ z l,
      Traced P ρ ⟨p,r,m⟩ t ⟨p+40,r,z⟩ ∧
      Stage50.Dictionary.Dict z a.D a.S a.U l ∧ SupportSpec a m l ∧
      (∀ i, i < 2^a.k → z (a.A+i) = key a m i) ∧
      (∀ j, j < a.k → z (a.W+j) = m (a.W+j)) ∧
      (∀ i, (i < 70 ∨ 83 < i) → (i < 103 ∨ 109 < i) →
        (i < a.A ∨ a.A+2^a.k ≤ i) → (i < a.D ∨ a.S+a.U ≤ i) → z i = m i) := by
  obtain ⟨t,ht,z,l,tr,d,nd,mem,arr,wt,fr⟩ :=
    enum_compact_framed g.hk g.hA g.hW g.hWA fence g.hr ready.r110 ready.r111
      ready.r112 ready.r113 ready.one ready.zero g.hAD g.hDS g.hw
      ready.r72 ready.r73 ready.r80 ready.r81 small e c ρ r
  exact ⟨t,ht,z,l,tr,d,⟨nd,mem⟩,arr,wt,fr⟩

/-- Both dictionaries and all six lookup metadata words are obtained by one
    concrete protected trace. The original weights are not modified. The
    descriptor words are input premises; a global allocator is still required. -/
theorem build_both_trace {a b : BankPlan w}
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
      (∀ j, j < b.k → z (b.W+j) = m (b.W+j)) := by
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
    sp1,sp2m,?_,?_,?_,?_,?_,?_,z0,?_,?_,?_,?_⟩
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

#print axioms ssum_agree
#print axioms bank_preserve_high
#print axioms resetSaveFirst_trace
#print axioms resetSaveSecond_trace
#print axioms prepareSecond_trace
#print axioms key_agree
#print axioms build_one
#print axioms build_both_trace
end Stage51.Composition
