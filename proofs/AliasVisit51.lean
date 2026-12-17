import AliasPrimary51
import Stage49.ram.proof.Lookup
import Code50

/-! Frozen alias join at the prepared signed-map boundary. Four lower
    bounds exclude the exact matching packed key before visits. Existing
    corrected lookup, Horner encoding and dirty-safe insertion are reused.
    Full signed-map construction, outer schedule and limb payouts remain
    caller obligations. No additional random draw. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Inputs: 49 required packed key, 50 sorted right key base, 54 count,
    63 signed radix, 82 one, 83 zero. Outputs 16 lo,17 hi,18 j0,19 j1.
    The original factor in 7 is restored after the lower-bound calls. -/
def aliasLowerCall (p lo hi key out : Nat) : List Instr :=
  [.add 0 lo 83,.add 1 hi 83,.add 2 50 83,.add 3 key 83] ++
    (Stage49.Lookup.code (p+4) ++ [.add out 0 83])

def aliasBoundsCode (p : Nat) : List Instr :=
  [
  .add 60 7 83, .div 61 49 63, .mul 61 61 63,
  .add 62 61 63, .add 64 49 82
  ] ++
  (aliasLowerCall (p+5) 83 54 61 16 ++
   aliasLowerCall (p+23) 83 54 62 17 ++
   aliasLowerCall (p+41) 16 17 49 18 ++
   aliasLowerCall (p+59) 16 17 64 19 ++ [.add 7 60 83])

theorem aliasBoundsCode_length (p : Nat) : (aliasBoundsCode p).length = 78 := rfl

/-- Right record columns 50..53 (packed key, B dense index, R index,
    signed X), 54 rows; A,Y in90,92; bias94; A/B descriptors97..102;
    L index88; name radix85=2^n. Name bank55,56,57=(D,S,count).
    23 remaining variable visit allowance. Reserve count+allowance rows,
    universe 2^(4*n), disjoint maps. Each visit pays before correction.
    63/94 use the full alias radix/bias, not the old core radius. -/
def aliasVisitCode (p : Nat) : List Instr :=
  [
  .add 20 16 83, .add 21 18 83, .add 22 83 83,
  .blt 20 21 (p+10), .blt 22 82 (p+6), .blt 83 82 (p+88),
  .add 20 19 83, .add 21 17 83, .add 22 82 83,
  .blt 83 82 (p+3), .blt 83 23 (p+12), .reject,
  .sub 23 23 82, .add 91 51 20, .load 91 91,
  .add 91 100 91, .load 91 91, .add 89 52 20,
  .load 89 89, .add 93 53 20, .load 93 93
  ] ++
  (Stage51.Lookup.lookup2 (p+21) (p+86) ++
  ([
  .add 86 98 95, .load 86 86, .add 87 101 96,
  .load 87 87
   ] ++ (Stage50.Dictionary.encoder ++
   ([
  .add 72 55 83, .add 73 56 83, .add 71 57 83
    ] ++ (Stage50.Dictionary.step (p+70) ++
   [
  .add 57 71 83, .add 20 20 82, .blt 83 82 (p+3)
   ])))))

theorem aliasVisitCode_length (p : Nat) : (aliasVisitCode p).length = 88 := rfl

def aliasJoinCode (p : Nat) : List Instr :=
  aliasBoundsCode p ++ aliasVisitCode (p+78)

theorem aliasJoinCode_length (p : Nat) : (aliasJoinCode p).length = 166 := by
  rw [aliasJoinCode,List.length_append,aliasBoundsCode_length,aliasVisitCode_length]

#print axioms aliasBoundsCode_length
#print axioms aliasVisitCode_length
#print axioms aliasJoinCode_length

/-- Physical signed-offset enumeration in the frozen order:
    combinations of the core positions, then sign vectors with the
    last coordinate changing fastest. No duplicate elimination.
    Inputs: 16 raw core base,17 d,18 k,19 coordinate scratch,
    20 output base,21 capacity,23 remaining alias fuel,40 primary
    prime,63 packed radix,94 packed bias,82 one,83 zero.
    Output 27 count,23 remaining fuel. Each emitted offset is charged
    once, before the store. k=0 emits exactly the bias. A deficient
    capacity or fuel rejects. All arithmetic/address fit conditions
    must hold on the actual caller allocation. -/
def aliasOffsets51 (p : Nat) : List Instr := [
  .blt 17 18 (p+62), .add 27 83 83, .add 24 83 83,
  .shl 26 82 18, .blt 24 18 (p+6), .blt 83 82 (p+10),
  .add 29 19 24, .store 29 24, .add 24 24 82,
  .blt 83 82 (p+4), .add 25 83 83, .add 28 94 83,
  .add 24 83 83, .blt 24 18 (p+15), .blt 83 82 (p+32),
  .add 29 19 24, .load 30 29, .add 29 16 30,
  .load 31 29, .rem 32 31 40, .mul 33 32 63,
  .add 33 33 31, .sub 34 18 24, .sub 34 34 82,
  .shr 35 25 34, .and 35 35 82, .blt 83 35 (p+29),
  .sub 28 28 33, .blt 83 82 (p+30), .add 28 28 33,
  .add 24 24 82, .blt 83 82 (p+13), .blt 27 21 (p+34),
  .blt 83 82 (p+62), .blt 83 23 (p+36), .blt 83 82 (p+62),
  .sub 23 23 82, .add 29 20 27, .store 29 28,
  .add 27 27 82, .add 25 25 82, .blt 25 26 (p+11),
  .add 36 18 83, .sub 37 17 18, .blt 83 36 (p+46),
  .blt 83 82 (p+63), .sub 36 36 82, .add 29 19 36,
  .load 38 29, .add 39 37 36, .blt 38 39 (p+52),
  .blt 83 82 (p+44), .add 38 38 82, .store 29 38,
  .add 36 36 82, .blt 36 18 (p+57), .blt 83 82 (p+10),
  .add 38 38 82, .add 29 19 36, .store 29 38,
  .add 36 36 82, .blt 83 82 (p+55), .reject
]

theorem aliasOffsets51_length (p : Nat) : (aliasOffsets51 p).length=63 := rfl

section OffsetStore
open Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

/-- Exact eight-instruction paid emission on the literal offset code.
    This is the store boundary, not a claim about the unproved outer
    combination loop. No randomness or other high memory writes. -/
theorem alias_offset_emit51 {F c N fuel s S : Nat}
    (e : ∀ i, i<63 → P.getD (p+i) .reject=(aliasOffsets51 p).getD i .reject)
    (safe : 128≤F) (fence : (m 127).toNat≤F)
    (room : F+N<2^w) (hc : c<N) (hf : 0<fuel) (hs : s<S)
    (base : (m 20).toNat=F) (count : (m 27).toNat=c)
    (capacity : (m 21).toNat=N) (credit : (m 23).toNat=fuel)
    (sign : (m 25).toNat=s) (limit : (m 26).toNat=S)
    (oneNat : (m 82).toNat=1) (zero : m 83=0)
    (r : Nat) :
    ∃ u, Traced P ρ ⟨p+32,r,m⟩ 8
      ⟨if s+1<S then p+11 else p+42,r,u⟩ ∧
      (u 23).toNat=fuel-1 ∧ (u 27).toNat=c+1 ∧
      (u 25).toNat=s+1 ∧ u (F+c)=m 28 ∧
      (∀ i, i≠23 → i≠25 → i≠27 → i≠29 → i≠F+c → u i=m i) := by
  have cnd : m 27<m 21 := by rw [BitVec.lt_def,count,capacity]; exact hc
  have paid : m 83<m 23 := by rw [BitVec.lt_def,zero,credit]; exact hf
  have a := branch (a:=27) (b:=21) (i:=p+34) (beginTrace P ρ (p+32) r m)
    (e 32 (by decide)) (by decide) (by decide)
  rw [ite_eq_left cnd] at a
  have b := branch (a:=83) (b:=23) (i:=p+36) a (e 34 (by decide)) (by decide) (by decide)
  rw [ite_eq_left paid] at b
  have t3 := sub (i:=23) (a:=23) (b:=82) b (e 36 (by decide)) rfl (by decide) (by decide)
  let v := wr m 23 (m 23-m 82)
  have t3' : Traced P ρ ⟨p+32,r,m⟩ 3 ⟨p+37,r,v⟩ := t3
  have t4 := add (i:=29) (a:=20) (b:=27) t3' (e 37 (by decide)) rfl (by decide) (by decide)
  let z := wr v 29 (m 20+m 27)
  have t4' : Traced P ρ ⟨p+32,r,m⟩ 4 ⟨p+38,r,z⟩ := t4
  have addr : (z 29).toNat=F+c := by
    simpa [z,wr] using alloc_add_exact base count (by omega)
  have zf : (z 127).toNat≤F := by simpa [z,v,wr] using fence
  have t5 := store (a:=29) (b:=28) t4' (e 38 (by decide)) (by decide) (by decide)
    (by rw [addr]; omega) (by rw [addr]; omega)
  let q := wr z (F+c) (m 28)
  have t5' : Traced P ρ ⟨p+32,r,m⟩ 5 ⟨p+39,r,q⟩ := by
    simpa only [addr,q,show z 28=m 28 by rfl] using t5
  have t6 := add (i:=27) (a:=27) (b:=82) t5' (e 39 (by decide)) rfl (by decide) (by decide)
  let h := wr q 27 (m 27+m 82)
  have t6' : Traced P ρ ⟨p+32,r,m⟩ 6 ⟨p+40,r,h⟩ := by
    simpa only [h,show q 27=m 27 by simp [q,z,v,wr,show 27≠F+c by omega],
      show q 82=m 82 by simp [q,z,v,wr,show 82≠F+c by omega]] using t6
  have t7 := add (i:=25) (a:=25) (b:=82) t6' (e 40 (by decide)) rfl (by decide) (by decide)
  let u := wr h 25 (m 25+m 82)
  have t7' : Traced P ρ ⟨p+32,r,m⟩ 7 ⟨p+41,r,u⟩ := by
    simpa only [u,show h 25=m 25 by simp [h,q,z,v,wr,show 25≠F+c by omega],
      show h 82=m 82 by simp [h,q,z,v,wr,show 82≠F+c by omega]] using t7
  have outc : (u 27).toNat=c+1 := by
    simpa [u,h,wr] using alloc_add_exact count oneNat (by omega)
  have outs : (u 25).toNat=s+1 := by
    have bound := (m 26).isLt
    rw [limit] at bound
    simpa [u,wr] using alloc_add_exact sign oneNat (by omega)
  have outlim : (u 26).toNat=S := by
    simpa [u,h,q,z,v,wr,show 26≠F+c by omega] using limit
  have cond : u 25<u 26 ↔ s+1<S := by rw [BitVec.lt_def,outs,outlim]
  have t8 := branch (a:=25) (b:=26) (i:=p+11) t7' (e 41 (by decide)) (by decide) (by decide)
  refine ⟨u,?_,?_,outc,outs,?_,?_⟩
  · by_cases hh : s+1<S
    · rw [ite_eq_left (cond.mpr hh)] at t8
      rw [ite_eq_left hh]; exact t8
    · rw [ite_eq_right (mt cond.mp hh)] at t8
      rw [ite_eq_right hh]; exact t8
  · have hval := route_sub_exact credit oneNat (by omega)
    simpa [u,h,q,z,v,wr,show 23≠F+c by omega] using hval
  · simp [u,h,q,wr,show F+c≠25 by omega,show F+c≠27 by omega]
  · intro i h23 h25 h27 h29 ho
    simp [u,h,q,z,v,wr,h23,h25,h27,h29,ho]

#print axioms alias_offset_emit51
end OffsetStore
#print axioms aliasOffsets51_length


/-- Literal stable bottom-up merge sort from symmetric.py sort_rows,
    on the two- or four-column single-word alias records. This is not
    the multiword checksum-key sorter. Inputs: 16 source,17 scratch,
    18 row count,19 column stride,20 row width (2 or 4),23 alias fuel.
    The two width*stride arenas are disjoint and beyond the fence.
    Returns sorted bank in 16 (swapped on each pass), other bank in 17.
    Each emitted row debits once, before any of its columns is written;
    exactly count*ceil(log2 count) debits for count>0, zero for count=0.
    All comparisons are lexicographic, including ties in the first key.
    No draws, no pair expansion, and no deduplication. -/
def aliasRowSort51 (p : Nat) : List Instr := [
  .add 24 82 83, .blt 24 18 (p+3), .blt 83 82 (p+63),
  .add 25 83 83, .blt 25 18 (p+6), .blt 83 82 (p+57),
  .add 26 25 24, .blt 26 18 (p+9), .add 26 18 83,
  .add 27 26 24, .blt 27 18 (p+12), .add 27 18 83,
  .add 28 25 83, .add 29 26 83, .add 30 25 83,
  .blt 28 26 (p+18), .blt 29 27 (p+36), .blt 83 82 (p+55),
  .blt 29 27 (p+20), .blt 83 82 (p+33), .add 31 83 83,
  .blt 31 20 (p+23), .blt 83 82 (p+33), .mul 32 31 19,
  .add 32 32 16, .add 33 32 28, .add 34 32 29,
  .load 35 33, .load 36 34, .blt 35 36 (p+33),
  .blt 36 35 (p+36), .add 31 31 82, .blt 83 82 (p+21),
  .add 37 28 83, .add 28 28 82, .blt 83 82 (p+38),
  .add 37 29 83, .add 29 29 82, .blt 83 23 (p+40),
  .blt 83 82 (p+62), .sub 23 23 82, .add 31 83 83,
  .blt 31 20 (p+44), .blt 83 82 (p+53), .mul 32 31 19,
  .add 33 16 32, .add 33 33 37, .load 35 33,
  .add 34 17 32, .add 34 34 30, .store 34 35,
  .add 31 31 82, .blt 83 82 (p+42), .add 30 30 82,
  .blt 83 82 (p+15), .add 25 27 83, .blt 83 82 (p+4),
  .add 38 16 83, .add 16 17 83, .add 17 38 83,
  .add 24 24 24, .blt 83 82 (p+1), .reject
]

theorem aliasRowSort51_length (p : Nat) : (aliasRowSort51 p).length=63 := rfl

#print axioms aliasRowSort51_length


/-- Build the actual core residue index before the existing stable sort.
    Input 16 core dense base,17 count,18 index base,19 column stride,
    23 alias fuel,47 secondary prime,63 packed radix,82 one,83 zero.
    The unsigned high digit minus half the radix is the signed lifted
    coordinate; reduction is performed without a negative word.
    Column zero is residue, column one is dense index. Charge once
    per row, before writing either column. -/
def aliasResidueIndex51 (p : Nat) : List Instr := [
  .blt 19 17 (p+22), .shr 32 63 82, .rem 32 32 47,
  .add 31 83 83, .blt 31 17 (p+6), .blt 83 82 (p+23),
  .blt 83 23 (p+8), .blt 83 82 (p+22), .sub 23 23 82,
  .add 33 16 31, .load 34 33, .div 34 34 63,
  .rem 34 34 47, .add 34 34 47, .sub 34 34 32,
  .rem 34 34 47, .add 35 18 31, .store 35 34,
  .add 35 35 19, .store 35 31, .add 31 31 82,
  .blt 83 82 (p+4), .reject
]

/-- Actual frozen records loop on a sorted residue index. Retains
    every matching dense index and every signed-offset occurrence.
    Inputs: 16/17 core dense base/count,18/19 tail dense base/count,
    20/21 offsets base/count,22 normalized target residue,23 fuel,
    24/25 sorted index key/payload bases,26/27 record base/stride,
    47 secondary prime,58 right flag (0 left,1 right),63 radix,
    94 bias,82 one,83 zero.
    Output count 39. Four columns: sum key, core dense index,
    tail dense index, signed offset key. The debit of 3 per
    offset-tail pair pays for that pair and both binary lower bounds;
    each emitted row pays 1 plus right flag (right rr.push).
    Materializing left records uses a disjoint bank; no additional
    abstract fuel is charged for the physical left write. The actual
    instruction clock and complete arena still need to be proved.
    Register 7 is restored after all calls. No random draws. -/
def aliasRecords51 (p : Nat) : List Instr :=
  [
  .add 60 7 83, .add 50 24 83, .shr 28 63 82,
  .rem 28 28 47, .add 29 83 83, .add 39 83 83,
  .add 64 82 82, .add 64 64 82, .blt 29 21 (p+10),
  .blt 83 82 (p+93), .add 44 20 29, .load 31 44,
  .add 30 83 83, .blt 30 19 (p+15), .blt 83 82 (p+91),
  .blt 23 64 (p+95), .sub 23 23 64, .add 44 18 30,
  .load 32 44, .add 32 32 31, .sub 32 32 94,
  .div 33 32 63, .rem 33 33 47, .add 34 22 47,
  .add 34 34 28, .sub 33 34 33, .rem 33 33 47,
  .add 34 33 82
  ] ++
  (aliasLowerCall (p+28) 83 17 33 35 ++
  (aliasLowerCall (p+46) 35 17 34 36 ++ [
  .add 37 35 83, .blt 37 36 (p+67), .blt 83 82 (p+89),
  .blt 39 27 (p+69), .blt 83 82 (p+95), .add 44 58 82,
  .blt 23 44 (p+95), .sub 23 23 44, .add 44 25 37,
  .load 38 44, .add 44 16 38, .load 45 44,
  .add 45 45 32, .sub 45 45 94, .add 44 26 39,
  .store 44 45, .add 44 44 27, .store 44 38,
  .add 44 44 27, .store 44 30, .add 44 44 27,
  .store 44 31, .add 39 39 82, .add 37 37 82,
  .blt 83 82 (p+65), .add 30 30 82, .blt 83 82 (p+13),
  .add 29 29 82, .blt 83 82 (p+8), .add 7 60 83,
  .blt 83 82 (p+96), .reject
  ]))

theorem aliasResidueIndex51_length (p : Nat) : (aliasResidueIndex51 p).length=23 := rfl
theorem aliasRecords51_length (p : Nat) : (aliasRecords51 p).length=96 := rfl

#print axioms aliasResidueIndex51_length
#print axioms aliasRecords51_length


/-- Traverse the complete physical left record bank, invoking the
    already existing 166-instruction alias join for each row.
    Inputs: 104..107 left column bases,108 left count,109 packed
    target (ordinary target, lifted target residue plus carry*P),
    50..54 right sorted column bases and count, the existing core
    dictionary descriptors, 55..57 name dictionary and 23 fuel.
    The required key is target+bias-leftKey. Load the actual
    left core key and left tail index and signed displacement.
    The inner join excludes exact keys and pays for each visit.
    Names remain accumulated across this loop and across trials.
    No new draws or fuel charges beyond the existing join. -/
def aliasJoinRows51 (p : Nat) : List Instr :=
  [
  .add 110 83 83, .blt 110 108 (p+3), .blt 83 82 (p+183),
  .add 111 104 110, .load 49 111, .add 112 109 94,
  .sub 49 112 49, .add 111 105 110, .load 90 111,
  .add 111 97 90, .load 90 111, .add 111 106 110,
  .load 88 111, .add 111 107 110, .load 92 111
  ] ++ (aliasJoinCode (p+15) ++
  [.add 110 110 82,.blt 83 82 (p+1)])

theorem aliasJoinRows51_length (p : Nat) : (aliasJoinRows51 p).length=183 := by
  simp only [aliasJoinRows51,List.length_append,aliasJoinCode_length]
  rfl

#print axioms aliasJoinRows51_length


/-- Literal complete single frozen alias trial after the four lifted
    key maps and current target's name dictionary have been prepared.
    Shared inputs: 97..102 core dictionaries, 113/114 L dense base/count,
    115/116 R dense base/count, 118/119 raw A/B bases,120 d,121 k,
    122 workspace base F,123 alias capacity C,124 packed target.
    The 18*C workspace contains: C coordinate words; C offsets;
    2*C index; 2*C index scratch; 4*C right records; 4*C right sort
    scratch; 4*C left records. These disjoint regions are reused.
    The first successful secondary prime is followed by one shift.
    Invalid y>=prime skips the ENTIRE row body without resampling.
    Right shifts come from A, left shifts from B. The actual record
    columns feed the unchanged corrected alias join. No name reset here.
    This literal trial still needs the full protected trace, caller
    allocator, outer target/carry/repetition loop and packet payouts. -/
def aliasTrialCode51 (p : Nat) : List Instr :=
  aliasSecondaryCode51 (p+0) ++
  [
    .blt 48 47 (p+107), .blt 83 82 (p+988), .add 16 118 83,
    .add 17 120 83, .add 18 121 83, .add 19 122 83,
    .one 80, .mul 20 123 80, .add 20 122 20,
    .add 21 123 83
  ] ++
  aliasOffsets51 (p+115) ++
  [
    .add 103 27 83, .add 16 100 83, .add 17 102 83,
    .one 80, .add 80 80 80, .mul 18 123 80,
    .add 18 122 18, .add 19 123 83
  ] ++
  aliasResidueIndex51 (p+186) ++
  [
    .one 80, .add 80 80 80, .mul 16 123 80,
    .add 16 122 16, .one 80, .add 80 80 80,
    .add 80 80 80, .mul 17 123 80, .add 17 122 17,
    .add 18 102 83, .add 19 123 83, .add 20 82 82
  ] ++
  aliasRowSort51 (p+221) ++
  [
    .add 24 16 83, .add 25 24 123, .add 16 100 83,
    .add 17 102 83, .add 18 115 83, .add 19 116 83,
    .one 80, .mul 20 123 80, .add 20 122 20,
    .add 21 103 83, .div 22 124 63, .rem 22 22 47,
    .shr 28 63 82, .rem 28 28 47, .add 22 22 47,
    .sub 22 22 28, .rem 22 22 47, .add 22 22 47,
    .sub 22 22 48, .rem 22 22 47, .one 80,
    .add 80 80 80, .add 80 80 82, .add 80 80 80,
    .mul 26 123 80, .add 26 122 26, .add 27 123 83,
    .add 58 82 83
  ] ++
  aliasRecords51 (p+312) ++
  [
    .one 80, .add 80 80 80, .add 80 80 82,
    .add 80 80 80, .mul 16 123 80, .add 16 122 16,
    .one 80, .add 80 80 80, .add 80 80 80,
    .add 80 80 82, .add 80 80 80, .mul 17 123 80,
    .add 17 122 17, .add 18 39 83, .add 19 123 83,
    .add 20 82 82, .add 20 20 20
  ] ++
  aliasRowSort51 (p+425) ++
  [
    .add 104 16 83, .add 105 104 123, .add 106 105 123,
    .add 107 106 123, .add 108 18 83, .add 16 119 83,
    .add 17 120 83, .add 18 121 83, .add 19 122 83,
    .one 80, .mul 20 123 80, .add 20 122 20,
    .add 21 123 83
  ] ++
  aliasOffsets51 (p+501) ++
  [
    .add 103 27 83, .add 16 97 83, .add 17 99 83,
    .one 80, .add 80 80 80, .mul 18 123 80,
    .add 18 122 18, .add 19 123 83
  ] ++
  aliasResidueIndex51 (p+572) ++
  [
    .one 80, .add 80 80 80, .mul 16 123 80,
    .add 16 122 16, .one 80, .add 80 80 80,
    .add 80 80 80, .mul 17 123 80, .add 17 122 17,
    .add 18 99 83, .add 19 123 83, .add 20 82 82
  ] ++
  aliasRowSort51 (p+607) ++
  [
    .add 24 16 83, .add 25 24 123, .add 16 97 83,
    .add 17 99 83, .add 18 113 83, .add 19 114 83,
    .one 80, .mul 20 123 80, .add 20 122 20,
    .add 21 103 83, .add 22 48 83, .one 80,
    .add 80 80 80, .add 80 80 82, .add 80 80 80,
    .add 80 80 82, .add 80 80 80, .mul 26 123 80,
    .add 26 122 26, .add 27 123 83, .add 58 83 83
  ] ++
  aliasRecords51 (p+691) ++
  [
    .add 50 104 83, .add 51 105 83, .add 52 106 83,
    .add 53 107 83, .add 54 108 83, .one 80,
    .add 80 80 80, .add 80 80 82, .add 80 80 80,
    .add 80 80 82, .add 80 80 80, .mul 104 123 80,
    .add 104 122 104, .add 105 104 123, .add 106 105 123,
    .add 107 106 123, .add 108 39 83, .add 109 124 83
  ] ++
  aliasJoinRows51 (p+805)

theorem aliasTrialCode51_length (p : Nat) : (aliasTrialCode51 p).length=988 := by
  simp only [aliasTrialCode51,List.length_append,aliasSecondaryCode51_length,
    aliasOffsets51_length,aliasResidueIndex51_length,aliasRowSort51_length,
    aliasRecords51_length,aliasJoinRows51_length]
  rfl

#print axioms aliasTrialCode51_length

end Stage51.Composition
