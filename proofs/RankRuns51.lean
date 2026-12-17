import LabelBank51
import Borrow50
import Stage49.ram.proof.Lookup

/-! Frozen checksum rank-space construction, using the existing protected
    multiword comparison walk. High/low keys are fixed-width little-endian
    limb vectors, sorted numerically. Counts include every row, including
    invalid frequencies. No Cartesian-product expansion or random draw.
    Inputs: 16/17 key bases,18/19 row counts,20 positive limb count,
    21 run-bank base,22 run capacity,82 one,83 zero. Five disjoint
    output columns of stride capacity: stop,start,highStart,lowStart,
    lowSize. Registers 25 total,26 run count. All addresses and the
    product of the two row counts must fit; output beyond fence.
    Actual caller allocation, score lists and protected whole-loop
    theorem are outstanding. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxRecDepth 16384

def checksumRankRuns (p : Nat) : List Instr :=
  [
  .add 63 83 83, .add 64 82 83, .add 23 63 63,
  .add 24 63 63, .add 25 63 63, .add 26 63 63,
  .blt 23 18 (p+8), .blt 63 64 (p+109), .blt 24 19 (p+10),
  .blt 63 64 (p+109), .mul 60 23 20, .add 60 16 60,
  .mul 61 24 20, .add 61 17 61, .add 62 60 20,
  .add 65 63 63, .add 66 63 63
  ] ++
  Stage50.Fix.walk (p+17) ++
  [
  .blt 63 65 (p+105), .blt 63 66 (p+107), .add 27 23 63,
  .add 28 24 63, .add 23 23 64, .blt 23 18 (p+37),
  .blt 63 64 (p+60), .mul 60 27 20, .add 60 16 60,
  .mul 61 23 20, .add 61 16 61, .add 62 60 20,
  .add 65 63 63, .add 66 63 63
  ] ++
  Stage50.Fix.walk (p+44) ++
  [
  .blt 63 65 (p+60), .blt 63 66 (p+60), .blt 63 64 (p+34),
  .add 24 24 64, .blt 24 19 (p+63), .blt 63 64 (p+86),
  .mul 60 28 20, .add 60 17 60, .mul 61 24 20,
  .add 61 17 61, .add 62 60 20, .add 65 63 63,
  .add 66 63 63
  ] ++
  Stage50.Fix.walk (p+70) ++
  [
  .blt 63 65 (p+86), .blt 63 66 (p+86), .blt 63 64 (p+60),
  .blt 26 22 (p+88), .reject, .sub 31 23 27,
  .sub 32 24 28, .mul 33 31 32, .add 34 25 33,
  .add 35 21 26, .store 35 34, .add 35 35 22,
  .store 35 25, .add 35 35 22, .store 35 27,
  .add 35 35 22, .store 35 28, .add 35 35 22,
  .store 35 32, .add 25 34 63, .add 26 26 64,
  .blt 63 64 (p+6), .add 23 23 64, .blt 63 64 (p+6),
  .add 24 24 64, .blt 63 64 (p+6)
  ]

theorem checksumRankRuns_length (p : Nat) : (checksumRankRuns p).length = 109 := rfl

/-- Existing lower bound on cumulative stops; input rank 37, high/low
    digit columns 38/39. Outputs high/low row indices 27/28 and digits
    29/30. Does not filter an invalid frequency; the caller pays zero.
    Restores the original factor 7 after search. -/
def checksumRankDecode (p : Nat) : List Instr :=
  [
  .blt 37 25 (p+2), .reject, .add 59 7 83,
  .add 0 83 83, .add 1 26 83, .add 2 21 83,
  .add 3 37 82
  ] ++
  Stage49.Lookup.code (p+7) ++
  [
  .add 7 59 83, .add 35 21 0, .add 35 35 22,
  .load 29 35, .sub 33 37 29, .add 35 35 22,
  .load 27 35, .add 35 35 22, .load 28 35,
  .add 35 35 22, .load 32 35, .div 31 33 32,
  .rem 33 33 32, .add 27 27 31, .add 28 28 33,
  .add 29 38 27, .load 29 29, .add 30 39 28,
  .load 30 30
  ]

theorem checksumRankDecode_length (p : Nat) : (checksumRankDecode p).length = 39 := rfl

#print axioms checksumRankRuns_length
#print axioms checksumRankDecode_length
end Stage51.Composition
