import PackWeights51

/-! Scalar preparation for the two contiguous packed core arrays.
    H and the primary modulus are chosen upstream; the code computes
    R=2H, U=R^2, bias, two weight pointers, the free base and loop end.
    The input interval contains the encoded weights after partitioning. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage51.Enum
open Stage50.Lifted (bias)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

def «universe» (H : Nat) := (2*H)*(2*H)
def prepScalarCode : List Instr := [.one 82,.sub 83 82 82,.add 63 67 67,.mul 124 63 63,.add 85 124 83,.mul 86 67 63,.add 86 86 67,.add 87 86 83,.add 94 86 83,.add 122 68 83,.add 125 122 123,.add 121 125 84,.add 64 60 123,.add 64 64 84,.add 61 68 83]
def PrepScalarAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 15 → P.getD (p+i) .reject = prepScalarCode.getD i .reject

structure PrepRequest (m : Mem w) (I O k1 k2 H q : Nat) : Prop where
  src : (m 60).toNat = I
  dest : (m 68).toNat = O
  first : (m 123).toNat = k1
  second : (m 84).toNat = k2
  bound : (m 67).toNat = H
  prime : (m 62).toNat = q

def PrepFrame (m u : Mem w) : Prop :=
  ∀ i, (i < 61 ∨ 64 < i) → (i < 82 ∨ 83 < i) →
    (i < 85 ∨ 87 < i) → i ≠ 94 → (i < 121 ∨ 122 < i) →
    i ≠ 124 → i ≠ 125 → u i = m i

theorem prep_scalar_placed (pre tail : List Instr) :
    PrepScalarAt (pre ++ (prepScalarCode ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i < prepScalarCode.length from hi)]

theorem prep_scalar_trace {I O k1 k2 H q : Nat}
    (h : PrepRequest m I O k1 k2 H q)
    (hH : 0 < H) (hI : 128 ≤ I) (disj : I+(k1+k2) ≤ O)
    (fence : (m 127).toNat ≤ O)
    (room : O+(k1+k2) < 2^w) (ur : «universe» H < 2^w)
    (e : PrepScalarAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 15 ⟨p+15,r,u⟩ ∧
      AllocInput u (O+k1+k2) O (O+k1) k1 k2 («universe» H) («universe» H) ∧
      (u 86).toNat = bias H ∧ u 87 = u 86 ∧ u 94 = u 86 ∧
      (u 63).toNat = 2*H ∧ (u 62).toNat = q ∧
      PackInv u I O (k1+k2) 0 (u 63) (u 62) (fun j => m (I+j)) ∧ PrepFrame m u := by
  have hword : 2 < 2^w := by omega
  have hw : 0 < w := by
    apply Nat.lt_of_not_ge
    intro hn
    have hz : w = 0 := by omega
    have hp : 2^w = (1 : Nat) := by rw [hz,Nat.pow_zero]
    rw [hp] at hword
    omega
  have hOne : (1:BitVec w).toNat = 1 := BitVec.toNat_one hw
  have hbR : 2*H ≤ «universe» H := by
    unfold «universe»
    have hh := Nat.mul_le_mul_left (2*H) (show 1 ≤ 2*H by omega)
    simpa using hh
  have hbBias : bias H < «universe» H := by
    unfold bias «universe»
    exact Stage50.Index.digit_bound (show H < 2*H by omega) (show H < 2*H by omega)
  let R : BitVec w := m 67+m 67
  have hR : R.toNat = 2*H := by
    unfold R
    rw [alloc_add_exact h.bound h.bound (by omega)]
    omega
  have hU : (R*R).toNat = «universe» H := by
    unfold «universe»
    rw [BitVec.toNat_mul,hR,Nat.mod_eq_of_lt (show (2*H)*(2*H) < 2^w from ur)]
  have hB1 : (m 67*R).toNat = H*(2*H) := by
    have hprod : H*(2*H) < 2^w := by
      have hh : H*(2*H) ≤ bias H := by unfold bias; omega
      omega
    rw [BitVec.toNat_mul,h.bound,hR,Nat.mod_eq_of_lt hprod]
  have hB : (m 67*R+m 67).toNat = bias H := by
    unfold bias
    exact alloc_add_exact hB1 h.bound (by unfold bias at hbBias; omega)
  have hW2 : (m 68+m 123).toNat = O+k1 :=
    alloc_add_exact h.dest h.first (by omega)
  have hF : (m 68+m 123+m 84).toNat = O+k1+k2 :=
    alloc_add_exact hW2 h.second (by omega)
  have hE1 : (m 60+m 123).toNat = I+k1 :=
    alloc_add_exact h.src h.first (by omega)
  have hE : (m 60+m 123+m 84).toNat = I+k1+k2 :=
    alloc_add_exact hE1 h.second (by omega)
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=63) (a:=67) (b:=67) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := mul (i:=124) (a:=63) (b:=63) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=85) (a:=124) (b:=83) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := mul (i:=86) (a:=67) (b:=63) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=86) (a:=86) (b:=67) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=87) (a:=86) (b:=83) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=94) (a:=86) (b:=83) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=122) (a:=68) (b:=83) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=125) (a:=122) (b:=123) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=121) (a:=125) (b:=84) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=64) (a:=60) (b:=123) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=64) (a:=64) (b:=84) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=61) (a:=68) (b:=83) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t15,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · simpa [wr] using hF
    · simpa [wr] using h.dest
    · simpa [wr] using h.first
    · simpa [wr,R] using hU
    · simpa [wr] using hW2
    · simpa [wr] using h.second
    · simpa [wr,R] using hU
  · simpa [wr,R] using hB
  · simp [wr]
  · simp [wr]
  · simpa [wr,R] using hR
  · simpa [wr] using h.prime
  · refine ⟨hI,disj,?_,room,?_,?_,rfl,rfl,?_,?_,?_,?_⟩
    · simpa [wr] using fence
    · simpa [wr] using h.src
    · simpa [wr] using h.dest
    · simpa [wr,Nat.add_assoc] using hE
    · simpa [wr] using hOne
    · intro i hi
      have hi' : 128 ≤ I+i := by omega
      simp [wr,show I+i ≠ 61 by omega,show I+i ≠ 63 by omega,show I+i ≠ 64 by omega,show I+i ≠ 82 by omega,show I+i ≠ 83 by omega,show I+i ≠ 85 by omega,show I+i ≠ 86 by omega,show I+i ≠ 87 by omega,show I+i ≠ 94 by omega,show I+i ≠ 121 by omega,show I+i ≠ 122 by omega,show I+i ≠ 124 by omega,show I+i ≠ 125 by omega]
    · intro i hi; omega
  · intro i a b c d e' f g
    simp [wr,show i ≠ 61 by omega,show i ≠ 63 by omega,show i ≠ 64 by omega,show i ≠ 82 by omega,show i ≠ 83 by omega,show i ≠ 85 by omega,show i ≠ 86 by omega,show i ≠ 87 by omega,show i ≠ 94 by omega,show i ≠ 121 by omega,show i ≠ 122 by omega,show i ≠ 124 by omega,show i ≠ 125 by omega]

/-- One physical scalar setup followed by a linear-time pack of both
    arrays; the allocator may now consume the computed scalar inputs. -/
theorem prepare_packed_trace {I O k1 k2 H q : Nat}
    (h : PrepRequest m I O k1 k2 H q)
    (hH : 0 < H) (hK : 0 < k1+k2) (hI : 128 ≤ I)
    (disj : I+(k1+k2) ≤ O) (fence : (m 127).toNat ≤ O)
    (room : O+(k1+k2) < 2^w) (ur : «universe» H < 2^w)
    (sc : PrepScalarAt P p) (pa : PackAt P (p+15))
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (15+8*(k1+k2)) ⟨p+23,r,u⟩ ∧
      AllocInput u (O+k1+k2) O (O+k1) k1 k2 («universe» H) («universe» H) ∧
      (u 86).toNat = bias H ∧ u 87 = u 86 ∧ u 94 = u 86 ∧
      (u 63).toNat = 2*H ∧ (u 62).toNat = q ∧
      (∀ j, j < k1+k2 → u (O+j) = packedWord (u 63) (u 62) (m (I+j))) ∧
      (u 127).toNat ≤ O ∧
      (∀ i, 128 ≤ i → (i < O ∨ O+(k1+k2) ≤ i) → u i = m i) := by
  obtain ⟨v,t1,ai,b86,b87,b94,r63,r62,inv,fs⟩ :=
    prep_scalar_trace h hH hI disj fence room ur sc ρ r
  obtain ⟨u,t2,iv,fp⟩ := pack_all inv hK pa ρ r
  have hlo : 128 ≤ O := by omega
  have f (i : Nat) (hi : i < 128) (a : i ≠ 60) (b : i ≠ 61) (c : i ≠ 65) (d : i ≠ 66) : u i = v i :=
    fp i a b c d (Or.inl (by omega))
  have a' : AllocInput u (O+k1+k2) O (O+k1) k1 k2 («universe» H) («universe» H) := by
    constructor
    · rw [f 121 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ai.free
    · rw [f 122 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ai.weight1
    · rw [f 123 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ai.dim1
    · rw [f 124 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ai.universe1
    · rw [f 125 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ai.weight2
    · rw [f 84 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ai.dim2
    · rw [f 85 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ai.universe2
  have r'63 : u 63 = v 63 := f 63 (by decide) (by decide) (by decide) (by decide) (by decide)
  have r'62 : u 62 = v 62 := f 62 (by decide) (by decide) (by decide) (by decide) (by decide)
  have tr : Traced P ρ ⟨p,r,m⟩ (15+8*(k1+k2)) ⟨p+23,r,u⟩ := by
    simpa only [Nat.sub_zero,show p+15+8=p+23 by omega] using (t1.join t2)
  refine ⟨u,tr,a',?_,?_,?_,?_,?_,?_,iv.fence,?_⟩
  · rw [f 86 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b86
  · rw [f 87 (by decide) (by decide) (by decide) (by decide) (by decide),
      f 86 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b87
  · rw [f 94 (by decide) (by decide) (by decide) (by decide) (by decide),
      f 86 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b94
  · rw [r'63]; exact r63
  · rw [r'62]; exact r62
  · intro j hj
    rw [r'63,r'62]
    exact iv.done j hj hj
  · intro i hi outside
    exact (fp i (by omega) (by omega) (by omega) (by omega) outside).trans
      (fs i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

#print axioms prep_scalar_placed
#print axioms prep_scalar_trace
#print axioms prepare_packed_trace
end Stage51.Composition
