import LayoutLookup51

/-! Fixed protected RAM allocator for two adjacent dictionary banks.
    Input registers carry scalar parameters only. No array addresses,
    descriptors or inverse cells are assumed preinitialized.
    All address additions and both shifts are checked against word capacity. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch patchState)
open Stage51.Enum
open Stage51.Lookup (Bank)
open Stage50.Lifted (Key Source word plus)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

variable {w p : Nat} {P : List Instr} {m : Mem w}

/-- Protected left shift, proved using the same one-step rule as Recovery.add. -/
theorem alloc_shl {s : Config w} {j pc r i a b : Nat} {ρ : Mem w}
    (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .shl i a b) (ok : Stage49.Lock.bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m a <<< m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply Stage49.Recovery.traced
  · rw [tick,e]; rfl
  · rw [e]; simp [Stage49.Lock.allowed,Stage49.Lock.blocked,Stage49.Lock.addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← Stage49.Recovery.move _ _ _ _ hi]; rfl

theorem alloc_add_exact {x y : BitVec w} {a b : Nat}
    (hx : x.toNat = a) (hy : y.toNat = b) (room : a+b < 2^w) :
    (x+y).toNat = a+b := by
  rw [BitVec.toNat_add,hx,hy,Nat.mod_eq_of_lt room]

/-- The only scalar input words: free base, weight pointers, dimensions,
    universe bounds and initial offsets (86,87). -/
structure AllocInput (m : Mem w) (F W1 W2 k1 k2 U1 U2 : Nat) : Prop where
  free : (m 121).toNat = F
  weight1 : (m 122).toNat = W1
  dim1 : (m 123).toNat = k1
  universe1 : (m 124).toNat = U1
  weight2 : (m 125).toNat = W2
  dim2 : (m 84).toNat = k2
  universe2 : (m 85).toNat = U2

def allocCode : List Instr := [.one 82, .sub 83 82 82, .shl 88 82 123, .shl 89 82 84, .add 103 82 82, .add 110 121 83, .add 111 86 83, .add 112 122 83, .add 113 122 123, .add 72 110 88, .add 80 110 83, .add 81 72 83, .add 73 72 88, .add 73 73 103, .add 114 73 124, .add 115 87 83, .add 116 125 83, .add 117 125 84, .add 118 114 89, .add 120 118 83, .add 119 118 89, .add 119 119 103, .add 104 119 85]

def AllocAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 23 → P.getD (p+i) .reject = allocCode.getD i .reject

theorem placed_alloc (pre tail : List Instr) :
    AllocAt (pre ++ (allocCode ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < allocCode.length from hi)]

/-- A conservative frame, including the protected fence, weights, input
    scalar registers and all five lookup source words 90..94. -/
def AllocFrame (m u : Mem w) : Prop :=
  ∀ i, (i < 72 ∨ 73 < i) → (i < 80 ∨ 83 < i) →
    (i < 88 ∨ 89 < i) → (i < 103 ∨ 104 < i) →
    (i < 110 ∨ 120 < i) → u i = m i

theorem AllocFrame.high {u : Mem w} (h : AllocFrame m u) :
    ∀ i, 127 ≤ i → u i = m i := by
  intro i hi
  exact h i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem AllocFrame.source {u : Mem w} (h : AllocFrame m u) :
    ∀ i, 90 ≤ i → i ≤ 94 → u i = m i := by
  intro i hi hj
  exact h i (by omega) (by omega) (by omega) (by omega) (by omega)

def allocEnd (F k1 k2 U1 U2 : Nat) :=
  F+2*2^k1+2+U1+2*2^k2+2+U2

/-- Physical descriptor initialization in exactly 23 protected steps.
    The weights, lookup inputs, and fence remain unchanged.
    The address 104 holds the first word after the reservation. -/
theorem allocator_trace {F W1 W2 k1 k2 U1 U2 : Nat}
    (h : AllocInput m F W1 W2 k1 k2 U1 U2)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hW1 : 128 ≤ W1) (hW2 : 128 ≤ W2)
    (hWA1 : W1+k1 ≤ F) (hWA2 : W2+k2 ≤ F)
    (room : allocEnd F k1 k2 U1 U2 < 2^w)
    (e : AllocAt P p) (ρ : Mem w) (r : Nat) :
    let a := segmentPlan F W1 k1 U1 (m 86)
    let b := segmentPlan (F+2*2^k1+2+U1) W2 k2 U2 (m 87)
    ∃ u, Traced P ρ ⟨p,r,m⟩ 23 ⟨p+23,r,u⟩ ∧
      Ready a u ∧ Staged b u ∧ (u 104).toNat = allocEnd F k1 k2 U1 U2 ∧
      AllocFrame m u := by
  dsimp only
  unfold allocEnd at room
  have hword : 2 < 2^w := by omega
  have hw : 0 < w := by
    apply Nat.lt_of_not_ge
    intro hbad
    have hz : w = 0 := by omega
    have hp : 2^w = (1 : Nat) := by rw [hz,Nat.pow_zero]
    rw [hp] at hword
    omega
  have hOne : (1 : BitVec w).toNat = 1 := BitVec.toNat_one hw
  have hTwo : ((1 : BitVec w)+1).toNat = 2 :=
    alloc_add_exact hOne hOne (by omega)
  let v1 : BitVec w := (1 : BitVec w) <<< m 123
  let v2 : BitVec w := (1 : BitVec w) <<< m 84
  have hv1 : v1.toNat = 2^k1 := by
    unfold v1
    rw [word_shl (1 : BitVec w) (m 123) (by rw [hOne,h.dim1,Nat.one_mul]; omega),hOne,h.dim1,Nat.one_mul]
  have hv2 : v2.toNat = 2^k2 := by
    unfold v2
    rw [word_shl (1 : BitVec w) (m 84) (by rw [hOne,h.dim2,Nat.one_mul]; omega),hOne,h.dim2,Nat.one_mul]
  have hE1 : (m 122+m 123).toNat = W1+k1 :=
    alloc_add_exact h.weight1 h.dim1 (by omega)
  have hE2 : (m 125+m 84).toNat = W2+k2 :=
    alloc_add_exact h.weight2 h.dim2 (by omega)
  have hD1 : (m 121+v1).toNat = F+2^k1 :=
    alloc_add_exact h.free hv1 (by omega)
  have hS1a : (m 121+v1+v1).toNat = F+2^k1+2^k1 :=
    alloc_add_exact hD1 hv1 (by omega)
  have hS1 : (m 121+v1+v1+((1:BitVec w)+1)).toNat = F+2*2^k1+2 := by
    rw [alloc_add_exact hS1a hTwo (by omega)]
    omega
  let f2 := m 121+v1+v1+((1:BitVec w)+1)+m 124
  have hf2 : f2.toNat = F+2*2^k1+2+U1 :=
    alloc_add_exact hS1 h.universe1 (by omega)
  have hD2 : (f2+v2).toNat = F+2*2^k1+2+U1+2^k2 :=
    alloc_add_exact hf2 hv2 (by omega)
  have hS2a : (f2+v2+v2).toNat = F+2*2^k1+2+U1+2^k2+2^k2 :=
    alloc_add_exact hD2 hv2 (by omega)
  have hS2 : (f2+v2+v2+((1:BitVec w)+1)).toNat = F+2*2^k1+2+U1+2*2^k2+2 := by
    rw [alloc_add_exact hS2a hTwo (by omega)]
    omega
  have hEnd : (f2+v2+v2+((1:BitVec w)+1)+m 85).toNat = allocEnd F k1 k2 U1 U2 :=
    alloc_add_exact hS2 h.universe2 (by omega)
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := alloc_shl (i:=88) (a:=82) (b:=123) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := alloc_shl (i:=89) (a:=82) (b:=84) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=103) (a:=82) (b:=82) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=110) (a:=121) (b:=83) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=111) (a:=86) (b:=83) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=112) (a:=122) (b:=83) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=113) (a:=122) (b:=123) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=72) (a:=110) (b:=88) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=80) (a:=110) (b:=83) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=81) (a:=72) (b:=83) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=73) (a:=72) (b:=88) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=73) (a:=73) (b:=103) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=114) (a:=73) (b:=124) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=115) (a:=87) (b:=83) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  have t17 := add (i:=116) (a:=125) (b:=83) t16 (e 16 (by decide)) rfl (by decide) (by decide)
  have t18 := add (i:=117) (a:=125) (b:=84) t17 (e 17 (by decide)) rfl (by decide) (by decide)
  have t19 := add (i:=118) (a:=114) (b:=89) t18 (e 18 (by decide)) rfl (by decide) (by decide)
  have t20 := add (i:=120) (a:=118) (b:=83) t19 (e 19 (by decide)) rfl (by decide) (by decide)
  have t21 := add (i:=119) (a:=118) (b:=89) t20 (e 20 (by decide)) rfl (by decide) (by decide)
  have t22 := add (i:=119) (a:=119) (b:=103) t21 (e 21 (by decide)) rfl (by decide) (by decide)
  have t23 := add (i:=104) (a:=119) (b:=85) t22 (e 22 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t23,?_,?_,?_,?_⟩
  · constructor
    · simpa [wr,segmentPlan] using h.free
    · simp [wr,segmentPlan]
    · simpa [wr,segmentPlan] using h.weight1
    · simpa [wr,segmentPlan] using hE1
    · simpa [wr] using hOne
    · simp [wr]
    · simpa [wr,segmentPlan,v1] using hD1
    · simpa [wr,segmentPlan,v1] using hS1
    · simpa [wr,segmentPlan] using h.free
    · simpa [wr,segmentPlan,v1] using hD1
  · constructor
    · simpa [wr,segmentPlan,f2,v1] using hf2
    · simp [wr,segmentPlan]
    · simpa [wr,segmentPlan] using h.weight2
    · simpa [wr,segmentPlan] using hE2
    · simpa [wr,segmentPlan,f2,v1,v2] using hD2
    · simpa [wr,segmentPlan,f2,v1,v2] using hS2
    · simpa [wr,segmentPlan,f2,v1,v2] using hD2
  · simpa [wr,f2,v1,v2] using hEnd
  · intro i h1 h2 h3 h4 h5
    simp [wr,show i ≠ 72 by omega,
      show i ≠ 73 by omega,
      show i ≠ 80 by omega,
      show i ≠ 81 by omega,
      show i ≠ 82 by omega,
      show i ≠ 83 by omega,
      show i ≠ 88 by omega,
      show i ≠ 89 by omega,
      show i ≠ 103 by omega,
      show i ≠ 104 by omega,
      show i ≠ 110 by omega,
      show i ≠ 111 by omega,
      show i ≠ 112 by omega,
      show i ≠ 113 by omega,
      show i ≠ 114 by omega,
      show i ≠ 115 by omega,
      show i ≠ 116 by omega,
      show i ≠ 117 by omega,
      show i ≠ 118 by omega,
      show i ≠ 119 by omega,
      show i ≠ 120 by omega]

/-- Allocate both dictionaries and execute the verified build/lookup fragment
    starting from scalar requests rather than preinitialized descriptors.
    The remaining hypotheses concern the free base, preexisting weights,
    packed-key semantics and the placement of the code blocks. -/
theorem allocate_build_lookup_trace {F W1 W2 k1 k2 U1 U2 H skip : Nat} {c d Y X : Key}
    (h : AllocInput m F W1 W2 k1 k2 U1 U2)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hW1 : 128 ≤ W1) (hW2 : 128 ≤ W2)
    (hWA1 : W1+k1 ≤ F) (hWA2 : W2+k2 ≤ F)
    (room : allocEnd F k1 k2 U1 U2 < 2^w)
    (fence : (m 127).toNat ≤ F)
    (ka : KeysFit (segmentPlan F W1 k1 U1 (m 86)) m)
    (kb : KeysFit (segmentPlan (F+2*2^k1+2+U1) W2 k2 U2 (m 87)) m)
    (src : Source m H c d Y X)
    (u1 : (2*H)*(2*H) ≤ U1) (u2 : (2*H)*(2*H) ≤ U2)
    (alloc : AllocAt P p)
    (e1 : EnumAt P (p+23)) (c1 : Stage50.Dictionary.Code P (p+40))
    (s1 : ∀ i, i < 4 → P.getD (p+63+i) .reject = resetSaveFirst.getD i .reject)
    (prep : ∀ i, i < 10 → P.getD (p+67+i) .reject = prepareSecond.getD i .reject)
    (e2 : EnumAt P (p+77)) (c2 : Stage50.Dictionary.Code P (p+94))
    (s2 : ∀ i, i < 4 → P.getD (p+117+i) .reject = resetSaveSecond.getD i .reject)
    (look : Stage51.Lookup.Code2 P (p+121) skip)
    (ρ : Mem w) (r : Nat) :
    let a := segmentPlan F W1 k1 U1 (m 86)
    let b := segmentPlan (F+2*2^k1+2+U1) W2 k2 U2 (m 87)
    ∃ t ≤ 24*(2^k1+2^k2)+5*(k1+k2)+84, ∃ z l1 l2,
      Traced P ρ ⟨p,r,m⟩ t
        ⟨if word H (plus c X) ∈ l1 ∧ word H (plus d Y) ∈ l2
          then p+157 else skip,r,z⟩ ∧
      Bank z a.D a.S a.U l1 ∧ Bank z b.D b.S b.U l2 ∧
      SupportSpec a m l1 ∧ SupportSpec b m l2 ∧
      (z 95).toNat = word H (plus c X) ∧
      (z 96).toNat = word H (plus d Y) ∧
      (∀ i, i < 2^a.k → z (a.A+i) = key a m i) ∧
      (∀ i, i < 2^b.k → z (b.A+i) = key b m i) ∧
      (∀ j, j < a.k → z (a.W+j) = m (a.W+j)) ∧
      (∀ j, j < b.k → z (b.W+j) = m (b.W+j)) := by
  dsimp only
  let a := segmentPlan F W1 k1 U1 (m 86)
  let b := segmentPlan (F+2*2^k1+2+U1) W2 k2 U2 (m 87)
  have geo : Geometry a ∧ Geometry b ∧ b.W+b.k ≤ a.A ∧ a.S+a.U ≤ b.A :=
    adjacent_geometry hk1 hk2 hW1 hW2 hWA1 hWA2 room
  obtain ⟨u,tr,ra,rb,he,fr⟩ := allocator_trace h hk1 hk2 hW1 hW2 hWA1 hWA2 room alloc ρ r
  have fa (j : Nat) (_hj : j < a.k) : u (a.W+j) = m (a.W+j) := by
    apply fr.high
    change 127 ≤ W1+j
    omega
  have fb (j : Nat) (_hj : j < b.k) : u (b.W+j) = m (b.W+j) := by
    apply fr.high
    change 127 ≤ W2+j
    omega
  have ea (i : Nat) : key a u i = key a m i := key_agree fa i
  have eb (i : Nat) : key b u i = key b m i := key_agree fb i
  have kau : KeysFit a u := by intro i hi; rw [ea i]; exact ka i hi
  have kbu : KeysFit b u := by intro i hi; rw [eb i]; exact kb i hi
  have fu : (u 127).toNat ≤ a.A := by rw [fr.high 127 (by decide)]; exact fence
  have su := source_preserved src fr.source
  obtain ⟨t,ht,z,l1,l2,tl,bk1,bk2,sp1,sp2,k95,k96,ar1,ar2,wt1,wt2⟩ :=
    build_lookup_trace geo.1 geo.2.1 geo.2.2.1 geo.2.2.2 fu kau kbu ra rb su u1 u2
      e1 c1 s1 prep e2 c2 s2 look ρ r
  have sm1 : SupportSpec a m l1 := by
    refine ⟨sp1.1,?_⟩
    intro v
    rw [sp1.2 v]
    constructor
    · rintro ⟨i,hi,hv⟩; exact ⟨i,hi,by rw [← ea i]; exact hv⟩
    · rintro ⟨i,hi,hv⟩; exact ⟨i,hi,by rw [ea i]; exact hv⟩
  have sm2 : SupportSpec b m l2 := by
    refine ⟨sp2.1,?_⟩
    intro v
    rw [sp2.2 v]
    constructor
    · rintro ⟨i,hi,hv⟩; exact ⟨i,hi,by rw [← eb i]; exact hv⟩
    · rintro ⟨i,hi,hv⟩; exact ⟨i,hi,by rw [eb i]; exact hv⟩
  change t ≤ 24*(2^k1+2^k2)+5*(k1+k2)+61 at ht
  refine ⟨23+t,by omega,z,l1,l2,tr.join tl,bk1,bk2,sm1,sm2,k95,k96,?_,?_,?_,?_⟩
  · intro i hi; rw [ar1 i hi,ea i]
  · intro i hi; rw [ar2 i hi,eb i]
  · intro j hj; rw [wt1 j hj,fa j hj]
  · intro j hj; rw [wt2 j hj,fb j hj]

#print axioms alloc_shl
#print axioms alloc_add_exact
#print axioms placed_alloc
#print axioms AllocFrame.high
#print axioms AllocFrame.source
#print axioms allocator_trace
#print axioms allocate_build_lookup_trace
end Stage51.Composition
