import ResidualEmit51

/-! Exact magnitude product for the existing integer packet arithmetic.
    Input: 16=A,17=B,18=D (disjoint output),19=L,20=M,21=radix,
    82=one,83=zero. L,M positive; each input limb < radix; radix^2 fits
    in a word, addresses and counters fit; D is beyond write fence.
    Zeroes L+M output words before reading any accumulator. Row i leaves
    carry at D+i+M, untouched by previous rows. No random draw. This is
    a magnitude kernel, not yet signed complex packet composition. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxRecDepth 4096

def packetMagnitudeMul (p : Nat) : List Instr := [
  .add 22 19 20, .add 23 18 83, .add 24 18 22,
  .blt 23 24 (p+5), .blt 83 82 (p+8),
  .store 23 83, .add 23 23 82, .blt 83 82 (p+3),
  .add 25 83 83, .blt 25 19 (p+11), .blt 83 82 (p+33),
  .add 26 16 25, .load 27 26, .add 28 83 83,
  .add 29 83 83, .add 30 18 25,
  .blt 28 20 (p+18), .blt 83 82 (p+30),
  .add 31 17 28, .load 32 31, .load 33 30,
  .mul 34 27 32, .add 34 34 33, .add 34 34 29,
  .rem 35 34 21, .div 29 34 21, .store 30 35,
  .add 30 30 82, .add 28 28 82, .blt 83 82 (p+16),
  .store 30 29, .add 25 25 82, .blt 83 82 (p+9)
]

theorem packetMagnitudeMul_length (p : Nat) : (packetMagnitudeMul p).length = 33 := rfl

/-- The multiply-accumulate digit never reaches the square of the radix. -/
theorem packet_mul_digit_bound (B a b d c : Nat)
    (hB : 0 < B) (ha : a < B) (hb : b < B) (hd : d < B) (hc : c < B) :
    a*b+d+c < B^2 := by
  have h := Nat.mul_le_mul (show a≤B-1 by omega) (show b≤B-1 by omega)
  have h1 : (B-1)*(B-1)+(B-1)+(B-1)+1=B^2 := by
    have eq : B-1+1=B := by omega
    calc
      _ = (B-1+1)*(B-1+1) := by
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
        omega
      _ = B^2 := by rw [eq,Nat.pow_succ,Nat.pow_one]
  omega

#print axioms packetMagnitudeMul_length
#print axioms packet_mul_digit_bound

section MultiplyDigit
open Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

/-- The exact existing inner multiply-accumulate instruction sequence.
    The input limbs, accumulated digit and carry are all canonical.
    This proves the physical store, carry and loop edge, not a
    multiplication oracle. The surrounding row loop supplies the addresses. -/
theorem packet_mul_digit_trace51
    (e : ∀ i, i<33 → P.getD (p+i) .reject=(packetMagnitudeMul p).getD i .reject)
    (r J D B : Nat)
    (src : (m 17+m 28).toNat=J) (dst : (m 30).toNat=D)
    (js : 128≤J) (ds : 128≤D) (fence : (m 127).toNat≤D)
    (radix : (m 21).toNat=B) (hb : 0<B) (room : B^2≤2^w)
    (ha : (m 27).toNat<B) (hx : (m J).toNat<B)
    (hd : (m D).toNat<B) (hc : (m 29).toNat<B)
    (one : (m 82).toNat=1) (zero : m 83=0)
    (droom : D+1<2^w) (jroom : (m 28).toNat+1<2^w) :
    let N := (m 27).toNat*(m J).toNat+(m D).toNat+(m 29).toNat
    ∃ u, Traced P ρ ⟨p+18,r,m⟩ 12 ⟨p+16,r,u⟩ ∧
      (u D).toNat=N%B ∧ (u 29).toNat=N/B ∧
      (u 30).toNat=D+1 ∧ (u 28).toNat=(m 28).toNat+1 ∧
      (u D).toNat<B ∧ (u 29).toNat<B ∧
      (u D).toNat+B*(u 29).toNat=N ∧
      (∀ i, i≠28 → i≠29 → i≠30 → i≠31 → i≠32 → i≠33 →
        i≠34 → i≠35 → i≠D → u i=m i) := by
  dsimp only
  let a := wr m 31 (m 17+m 28)
  have t1 := add (i:=31) (a:=17) (b:=28) (beginTrace P ρ (p+18) r m)
    (e 18 (by decide)) rfl (by decide) (by decide)
  have t1' : Traced P ρ ⟨p+18,r,m⟩ 1 ⟨p+19,r,a⟩ := t1
  have aj : (a 31).toNat=J := by simpa [a,wr] using src
  have t2 := load (i:=32) (a:=31) t1' (e 19 (by decide))
    rfl (by decide) (by rw [aj]; omega)
  let b := wr a 32 (m J)
  have t2' : Traced P ρ ⟨p+18,r,m⟩ 2 ⟨p+20,r,b⟩ := by
    simpa only [aj,b,show a J=m J by simp [a,wr,show J≠31 by omega]] using t2
  have bd : (b 30).toNat=D := by simpa [a,b,wr] using dst
  have t3 := load (i:=33) (a:=30) t2' (e 20 (by decide))
    rfl (by decide) (by rw [bd]; omega)
  let c := wr b 33 (m D)
  have t3' : Traced P ρ ⟨p+18,r,m⟩ 3 ⟨p+21,r,c⟩ := by
    simpa only [bd,c,show b D=m D by simp [b,a,wr,show D≠31 by omega,show D≠32 by omega]] using t3
  let xy := m 27*m J
  let sum := xy+m D+m 29
  let v := wr (wr (wr (wr (wr c 34 xy) 34 (xy+m D)) 34 sum)
    35 (sum%m 21)) 29 (sum/m 21)
  have t4 := mul (i:=34) (a:=27) (b:=32) t3' (e 21 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=34) (a:=34) (b:=33) t4 (e 22 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=34) (a:=34) (b:=29) t5 (e 23 (by decide)) rfl (by decide) (by decide)
  have t7 := prep_rem (i:=35) (a:=34) (b:=21) t6 (e 24 (by decide)) rfl (by decide) (by decide)
  have t8 := prep_div (i:=29) (a:=34) (b:=21) t7 (e 25 (by decide)) rfl (by decide) (by decide)
  have t8' : Traced P ρ ⟨p+18,r,m⟩ 8 ⟨p+26,r,v⟩ := by
    simpa [v,xy,sum,c,b,a,wr] using t8
  have nlt := packet_mul_digit_bound B (m 27).toNat (m J).toNat (m D).toNat (m 29).toNat hb ha hx hd hc
  have nroom : (m 27).toNat*(m J).toNat+(m D).toNat+(m 29).toNat<2^w :=
    Nat.lt_of_lt_of_le nlt room
  have xyNat : xy.toNat=(m 27).toNat*(m J).toNat := route_mul_exact rfl rfl (by omega)
  have midNat : (xy+m D).toNat=(m 27).toNat*(m J).toNat+(m D).toNat :=
    alloc_add_exact xyNat rfl (by omega)
  have sumNat : sum.toNat=(m 27).toNat*(m J).toNat+(m D).toNat+(m 29).toNat :=
    alloc_add_exact midNat rfl nroom
  have vd : (v 30).toNat=D := by simpa [v,c,b,a,wr] using dst
  have vf : (v 127).toNat≤D := by simpa [v,c,b,a,wr] using fence
  have t9 := store (a:=30) (b:=35) t8' (e 26 (by decide)) (by decide) (by decide)
    (by rw [vd]; exact vf) (by rw [vd]; omega)
  let h := wr v D (sum%m 21)
  have t9' : Traced P ρ ⟨p+18,r,m⟩ 9 ⟨p+27,r,h⟩ := by
    simpa only [vd,h,show v 35=sum%m 21 by rfl] using t9
  let u := wr (wr h 30 (m 30+m 82)) 28 (m 28+m 82)
  have t10 := add (i:=30) (a:=30) (b:=82) t9' (e 27 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=28) (a:=28) (b:=82) t10 (e 28 (by decide)) rfl (by decide) (by decide)
  have t11' : Traced P ρ ⟨p+18,r,m⟩ 11 ⟨p+29,r,u⟩ := by
    simpa [u,h,v,c,b,a,wr,show 30≠D by omega,show 28≠D by omega,show 82≠D by omega] using t11
  have uz : u 83=0 := by simpa [u,h,v,c,b,a,wr,show 83≠D by omega] using zero
  have uo : (u 82).toNat=1 := by simpa [u,h,v,c,b,a,wr,show 82≠D by omega] using one
  have lt : u 83<u 82 := by simp [BitVec.lt_def,uz,uo]
  have t12 := branch (a:=83) (b:=82) (i:=p+16) t11' (e 29 (by decide)) (by decide) (by decide)
  rw [ite_eq_left lt] at t12
  have digit : (u D).toNat=sum.toNat%B := by
    simp only [u,h,wr,if_neg (show D≠28 by omega),if_neg (show D≠30 by omega),if_pos rfl,if_true]
    rw [BitVec.toNat_umod,radix]
  have carry : (u 29).toNat=sum.toNat/B := by
    simp only [u,h,wr,if_neg (by decide : (29:Nat)≠28),
      if_neg (by decide : (29:Nat)≠30),if_neg (show 29≠D by omega),v,if_pos rfl,if_true]
    rw [BitVec.toNat_udiv,radix]
  have pd : (u 30).toNat=D+1 := by simpa [u,wr] using alloc_add_exact dst one droom
  have pj : (u 28).toNat=(m 28).toNat+1 := by
    simpa [u,wr] using alloc_add_exact (x:=m 28) (y:=m 82) rfl one jroom
  have carrylt : sum.toNat/B<B := by
    apply Nat.div_lt_of_lt_mul
    rw [←Nat.pow_two]
    rw [sumNat]
    exact nlt
  refine ⟨u,t12,by rw [digit,sumNat],by rw [carry,sumNat],pd,pj,?_,?_,?_,?_⟩
  · rw [digit]; exact Nat.mod_lt _ hb
  · rw [carry]; exact carrylt
  · rw [digit,carry,←sumNat]; exact Nat.mod_add_div _ _
  · intro i h28 h29 h30 h31 h32 h33 h34 h35 hD
    simp [u,h,v,c,b,a,wr,h28,h29,h30,h31,h32,h33,h34,h35,hD]

#print axioms packet_mul_digit_trace51
end MultiplyDigit


/-- Uniform-radix addition of one pair of canonical residue digits,
    using the same pointer and carry registers as residualDigit. -/
def packetAddDigit51 : List Instr := [
  .load 42 30,.load 43 31,.add 44 42 43,.add 44 44 39,
  .rem 45 44 38,.div 39 44 38,.store 32 45,
  .add 30 30 82,.add 31 31 82,.add 32 32 82
]

/-- Uniform-radix residue addition and subtraction. Inputs 16,17,18
    are the two source bases and destination, 19=L>0,21=B>=2.
    Only the low L limbs are retained. No intermediate rounding.
    Subtraction reuses the existing physical residualDigit. -/
def packetResidueAdd51 (p : Nat) : List Instr :=
  [.add 30 16 83,.add 31 17 83,.add 32 18 83,
   .add 38 21 83,.add 39 83 83,.add 37 18 19] ++
  (packetAddDigit51 ++ [.blt 32 37 (p+6)])

def packetResidueSub51 (p : Nat) : List Instr :=
  [.add 30 16 83,.add 31 17 83,.add 32 18 83,
   .add 38 21 83,.add 39 82 83,.add 37 18 19] ++
  (residualDigit ++ [.blt 32 37 (p+6)])

theorem packetResidueAdd51_length (p : Nat) :
    (packetResidueAdd51 p).length=17 := rfl
theorem packetResidueSub51_length (p : Nat) :
    (packetResidueSub51 p).length=19 := rfl

/-- The 2L-limb scratch output is freshly zeroed by the existing
    magnitude multiplier, including on dirty memory. -/
def packetMulCall51 (p a b out : Nat) : List Instr :=
  [.add 16 a 83,.add 17 b 83,.add 18 out 83,
   .add 19 111 83,.add 20 111 83,.add 21 112 83] ++
  packetMagnitudeMul (p+6)

theorem packetMulCall51_length (p a b out : Nat) :
    (packetMulCall51 p a b out).length=39 := rfl

/-- Actual complex product in Z/(B^L). Each signed integer is stored as
    its canonical residue. Interpret the result as signed only after
    proving magnitude below B^L/2. Registers 104..107 hold A.re,A.im,
    B.re,B.im bases; 108..109 result bases;110 scratch base;111=L;
    112=B. The 4L scratch, four source arrays and two destination
    arrays are disjoint and outputs are beyond the fence. The caller
    must prove address, digit and signed-range bounds. Four magnitude
    products and two combines implement (ac-bd,ad+bc). No draws. -/
def packetComplexMul51 (p : Nat) : List Instr :=
  [.add 113 110 111,.add 113 113 111] ++
  (packetMulCall51 (p+2) 104 106 110 ++
  (packetMulCall51 (p+41) 105 107 113 ++
  ([.add 16 110 83,.add 17 113 83,.add 18 108 83,
    .add 19 111 83,.add 21 112 83] ++
  (packetResidueSub51 (p+85) ++
  (packetMulCall51 (p+104) 104 107 110 ++
  (packetMulCall51 (p+143) 105 106 113 ++
  ([.add 16 110 83,.add 17 113 83,.add 18 109 83,
    .add 19 111 83,.add 21 112 83] ++
  packetResidueAdd51 (p+187))))))))

theorem packetComplexMul51_length (p : Nat) :
    (packetComplexMul51 p).length=204 := by
  simp only [packetComplexMul51,List.length_append,packetMulCall51_length,
    packetResidueSub51_length,packetResidueAdd51_length]
  rfl

#print axioms packetResidueAdd51_length
#print axioms packetResidueSub51_length
#print axioms packetMulCall51_length
#print axioms packetComplexMul51_length


/-- Exact multiplication by 2^s modulo B^L, with B=2^e.
    Registers 16 source,17 destination,18 L>0,19 e>0,20 s,21 B,
    82 one,83 zero. Source/destination disjoint. Each output digit
    is written once. The low floor(s/e) digits are zero; the
    remaining digits use a carry from multiplication by 2^(s%e).
    This is the unshifted-arm scaling of the frozen packet map. -/
def packetShift51 (p : Nat) : List Instr := [
  .div 22 20 19,.rem 23 20 19,.shl 24 82 23,
  .add 25 83 83,.add 29 83 83,
  .blt 25 18 (p+7),.blt 83 82 (p+21),
  .blt 25 22 (p+16),.sub 26 25 22,.add 26 16 26,
  .load 27 26,.mul 28 27 24,.add 28 28 29,
  .rem 30 28 21,.div 29 28 21,.blt 83 82 (p+17),
  .add 30 83 83,.add 31 17 25,.store 31 30,
  .add 25 25 82,.blt 83 82 (p+5)
]

theorem packetShift51_length (p : Nat) :
    (packetShift51 p).length=21 := rfl

#print axioms packetShift51_length


/-- One complete frozen packet-map merge level. The source keys are
    strictly increasing, and every row has two canonical radix-complement
    packets of L limbs. Shifted keys add the same unbiased packed
    increment. No collision, zero packet or invalid frequency is dropped.
    Inputs: 50..52 source key/re/im bases;53..55 destination bases;
    56 source count;57 capacity;58 packed increment;59/60 root re/im;
    61 limb count;62 radix (also packed-key radix);63 radix bits;
    64 q (packet scaling);65 4L product scratch;66 2L temp packet;
    73 remaining alias fuel. Source, destination, scratch and roots are
    disjoint, except that the final addition may overwrite its own
    destination input. Output 69 row count,73 remaining fuel.
    The sentinel is radix^2 and must exceed every genuine key. Each
    emitted row pays one unit before any store, exactly as packet_map.
    The two sorted arms advance independently; equal keys consume
    both and add the two exact contributions. No random draws. -/
def packetMapLevel51 (p : Nat) : List Instr :=
  [
    .add 67 83 83,
    .add 68 83 83,
    .add 69 83 83,
    .mul 72 62 62,
    .add 70 72 83,
    .add 71 72 83,
    .blt 67 56 (p+8),
    .blt 83 82 (p+10),
    .add 80 50 67,
    .load 70 80,
    .blt 68 56 (p+12),
    .blt 83 82 (p+15),
    .add 80 50 68,
    .load 71 80,
    .add 71 71 58,
    .blt 70 71 (p+19),
    .blt 71 70 (p+23),
    .blt 70 72 (p+27),
    .blt 83 82 (p+374),
    .add 74 70 83,
    .add 75 82 83,
    .add 76 83 83,
    .blt 83 82 (p+30),
    .add 74 71 83,
    .add 75 83 83,
    .add 76 82 83,
    .blt 83 82 (p+30),
    .add 74 70 83,
    .add 75 82 83,
    .add 76 82 83,
    .blt 69 57 (p+32),
    .blt 83 82 (p+373),
    .blt 83 73 (p+34),
    .blt 83 82 (p+373),
    .sub 73 73 82,
    .add 80 53 69,
    .store 80 74,
    .mul 77 69 61,
    .add 78 54 77,
    .add 79 55 77,
    .blt 83 75 (p+42),
    .blt 83 82 (p+100),
    .mul 81 67 61,
    .add 84 51 81,
    .add 85 52 81,
    .add 16 84 83,
    .add 17 78 83,
    .add 18 61 83,
    .add 19 63 83,
    .add 20 64 83,
    .add 21 62 83
  ] ++
  packetShift51 (p+51) ++
  [
    .add 16 85 83,
    .add 17 79 83,
    .add 18 61 83,
    .add 19 63 83,
    .add 20 64 83,
    .add 21 62 83
  ] ++
  packetShift51 (p+78) ++
  [
    .add 67 67 82,
    .blt 83 76 (p+102),
    .blt 83 82 (p+371),
    .mul 81 68 61,
    .add 88 51 81,
    .add 89 52 81,
    .add 86 78 83,
    .add 87 79 83,
    .blt 83 75 (p+109),
    .blt 83 82 (p+111),
    .add 86 66 83,
    .add 87 66 61,
    .add 104 88 83,
    .add 105 89 83,
    .add 106 59 83,
    .add 107 60 83,
    .add 108 86 83,
    .add 109 87 83,
    .add 110 65 83,
    .add 111 61 83,
    .add 112 62 83
  ] ++
  packetComplexMul51 (p+120) ++
  [
    .add 68 68 82,
    .blt 83 75 (p+327),
    .blt 83 82 (p+371),
    .add 16 78 83,
    .add 17 86 83,
    .add 18 78 83,
    .add 19 61 83,
    .add 21 62 83
  ] ++
  packetResidueAdd51 (p+332) ++
  [
    .add 16 79 83,
    .add 17 87 83,
    .add 18 79 83,
    .add 19 61 83,
    .add 21 62 83
  ] ++
  packetResidueAdd51 (p+354) ++
  [
    .add 69 69 82,
    .blt 83 82 (p+4),
    .reject
  ]

theorem packetMapLevel51_length (p : Nat) :
    (packetMapLevel51 p).length=374 := by
  simp only [packetMapLevel51,List.length_append,packetShift51_length,
    packetComplexMul51_length,packetResidueAdd51_length]
  rfl

#print axioms packetMapLevel51_length


/-- Build one complete frozen packet map in two ping-pong arenas.
    The first occupied row is (bias,1,0); every limb is explicitly
    initialized, even on dirty memory, and this row costs one unit.
    Inputs 50..55,57,61..66,73 are the map-level arena descriptors;
    114 packed increments,115/116 root real/imag planes,117 group
    length,120 packed bias. Each root occupies L consecutive limbs.
    Empty groups produce precisely the seed row. The actual output
    bases are 50..52, count 56; 53..55 hold the other arena. All
    input arrays remain unchanged. No re-draw, no rounding, no
    dropping zero packets, and no post-hoc support reconstruction.
    Output fuel 73 includes all emitted rows of every level. -/
def packetMapBuild51 (p : Nat) : List Instr :=
  [
    .blt 83 57 (p+2),
    .blt 83 82 (p+413),
    .blt 83 73 (p+4),
    .blt 83 82 (p+413),
    .sub 73 73 82,
    .store 50 120,
    .add 16 51 83,
    .add 17 52 83,
    .add 25 83 83,
    .blt 25 61 (p+11),
    .blt 83 82 (p+17),
    .store 16 83,
    .store 17 83,
    .add 16 16 82,
    .add 17 17 82,
    .add 25 25 82,
    .blt 83 82 (p+9),
    .store 51 82,
    .add 56 82 83,
    .add 118 83 83,
    .blt 118 117 (p+22),
    .blt 83 82 (p+414),
    .add 80 114 118,
    .load 58 80,
    .mul 81 118 61,
    .add 59 115 81,
    .add 60 116 81
  ] ++
  packetMapLevel51 (p+27) ++
  [
    .add 80 50 83,
    .add 50 53 83,
    .add 53 80 83,
    .add 80 51 83,
    .add 51 54 83,
    .add 54 80 83,
    .add 80 52 83,
    .add 52 55 83,
    .add 55 80 83,
    .add 56 69 83,
    .add 118 118 82,
    .blt 83 82 (p+20),
    .reject
  ]

theorem packetMapBuild51_length (p : Nat) :
    (packetMapBuild51 p).length=414 := by
  simp only [packetMapBuild51,List.length_append,packetMapLevel51_length]
  rfl

#print axioms packetMapBuild51_length


/-- Index the actual occupied packet keys for the existing dirty-safe
    corrected lookup. Input 50 dense keys,56 live count,121 sparse
    base,122 universe. The dense array precedes the sparse array;
    no other live arena overlaps it. Unoccupied inverse cells are NOT
    cleared: the certified lookup checks the live dense key.
    No additional abstract row debit: this pass visits each already
    paid final row once. Its physical clock is 8*count+3. -/
def packetMapIndex51 (p : Nat) : List Instr := [
  .add 67 83 83,.blt 67 56 (p+3),.blt 83 82 (p+11),
  .add 80 50 67,.load 74 80,.blt 74 122 (p+7),.reject,
  .add 80 121 74,.store 80 67,.add 67 67 82,.blt 83 82 (p+1)
]

theorem packetMapIndex51_length (p : Nat) :
    (packetMapIndex51 p).length=11 := rfl

section PacketIndex
open Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

/-- One complete actual index insertion, preserving every other
    occupied key, packet word and inverse cell. -/
theorem packet_map_index_step51 {D S U K j v : Nat}
    (e : ∀ i, i<11 → P.getD (p+i) .reject=(packetMapIndex51 p).getD i .reject)
    (r : Nat) (hd : (m 50).toNat=D) (hk : (m 56).toNat=K)
    (hs : (m 121).toNat=S) (hu : (m 122).toNat=U)
    (cur : (m 67).toNat=j) (key : (m (D+j)).toNat=v)
    (hj : j<K) (hv : v<U)
    (safe : 128≤D) (space : D+K≤S) (room : S+U<2^w)
    (fence : (m 127).toNat≤D) (one : (m 82).toNat=1) (zero : m 83=0) :
    ∃ u, Traced P ρ ⟨p+1,r,m⟩ 8 ⟨p+1,r,u⟩ ∧
      (u (S+v)).toNat=j ∧ (u 67).toNat=j+1 ∧
      (∀ i, i≠67 → i≠74 → i≠80 → i≠S+v → u i=m i) := by
  have live : m 67<m 56 := by rw [BitVec.lt_def,cur,hk]; exact hj
  have t1 := branch (a:=67) (b:=56) (i:=p+3) (beginTrace P ρ (p+1) r m)
    (e 1 (by decide)) (by decide) (by decide)
  rw [ite_eq_left live] at t1
  let a := wr m 80 (m 50+m 67)
  have t2 := add (i:=80) (a:=50) (b:=67) t1 (e 3 (by decide)) rfl (by decide) (by decide)
  have t2' : Traced P ρ ⟨p+1,r,m⟩ 2 ⟨p+4,r,a⟩ := t2
  have adr : (a 80).toNat=D+j := by
    simpa [a,wr] using alloc_add_exact hd cur (by omega)
  have t3 := load (i:=74) (a:=80) t2' (e 4 (by decide)) rfl (by decide) (by rw [adr]; omega)
  let b := wr a 74 (m (D+j))
  have t3' : Traced P ρ ⟨p+1,r,m⟩ 3 ⟨p+5,r,b⟩ := by
    simpa only [adr,b,show a (D+j)=m (D+j) by simp [a,wr,show D+j≠80 by omega]] using t3
  have bv : (b 74).toNat=v := by simpa [b,wr] using key
  have bu : (b 122).toNat=U := by simpa [b,a,wr] using hu
  have lt : b 74<b 122 := by rw [BitVec.lt_def,bv,bu]; exact hv
  have t4 := branch (a:=74) (b:=122) (i:=p+7) t3' (e 5 (by decide)) (by decide) (by decide)
  rw [ite_eq_left lt] at t4
  let c := wr b 80 (m 121+m (D+j))
  have t5 := add (i:=80) (a:=121) (b:=74) t4 (e 7 (by decide)) rfl (by decide) (by decide)
  have t5' : Traced P ρ ⟨p+1,r,m⟩ 5 ⟨p+8,r,c⟩ := by
    simpa [c,b,a,wr] using t5
  have ca : (c 80).toNat=S+v := by
    simpa [c,wr] using alloc_add_exact hs key (by omega)
  have cf : (c 127).toNat≤D := by simpa [c,b,a,wr] using fence
  have t6 := store (a:=80) (b:=67) t5' (e 8 (by decide)) (by decide) (by decide)
    (by rw [ca]; omega) (by rw [ca]; omega)
  let d := wr c (S+v) (m 67)
  have t6' : Traced P ρ ⟨p+1,r,m⟩ 6 ⟨p+9,r,d⟩ := by
    simpa only [ca,d,show c 67=m 67 by rfl] using t6
  let u := wr d 67 (m 67+m 82)
  have t7 := add (i:=67) (a:=67) (b:=82) t6' (e 9 (by decide)) rfl (by decide) (by decide)
  have t7' : Traced P ρ ⟨p+1,r,m⟩ 7 ⟨p+10,r,u⟩ := by
    simpa [u,d,c,b,a,wr,show 67≠S+v by omega,show 82≠S+v by omega] using t7
  have fr (i : Nat) (h1:i≠67) (h2:i≠74) (h3:i≠80) (h4:i≠S+v) : u i=m i := by
    simp [u,d,c,b,a,wr,h1,h2,h3,h4]
  have un : u 83<u 82 := by
    rw [fr 83 (by decide) (by decide) (by decide) (by omega),
      fr 82 (by decide) (by decide) (by decide) (by omega)]
    simp [BitVec.lt_def,zero,one]
  have t8 := branch (a:=83) (b:=82) (i:=p+1) t7' (e 10 (by decide)) (by decide) (by decide)
  rw [ite_eq_left un] at t8
  refine ⟨u,t8,?_,?_,fr⟩
  · simpa [u,d,wr,show S+v≠67 by omega] using cur
  · simpa [u,wr] using alloc_add_exact cur one (by omega)

#print axioms packet_map_index_step51
end PacketIndex
#print axioms packetMapIndex51_length

end Stage51.Composition
