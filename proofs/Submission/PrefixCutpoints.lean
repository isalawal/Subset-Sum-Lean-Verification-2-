import Submission.ScanSimulation

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum

-- Literal exact transitions on arbitrary memories and tapes.
-- Generated from the unchanged FallbackProgram by generate_prefix_cutpoints.py.
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def prefixWork0 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 0 (m 0 + m 0)
  let m := scanWrite m 0 (m 0 + m 0)
  let m := scanWrite m 0 (m 0 + m 0)
  let m := scanWrite m 0 (m 0 + m 0)
  let m := scanWrite m 0 (m 0 + m 0)
  let m := scanWrite m 0 (m 0 + m 0)
  scanWrite m 0 (m 0 + m 0)

theorem prefix_at_0_7 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 7 ⟨0, rpos, m⟩ = .running ⟨7, rpos, prefixWork0 m⟩ := by
  rfl

def prefixWork7 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m (m 0).toNat (m 1)
  let m := scanWrite m 1 1
  let m := scanWrite m 0 (m 0 + m 1)
  let m := scanWrite m (m 0).toNat (m 2)
  let m := scanWrite m 0 (m 0 + m 1)
  scanWrite m (m 0).toNat (m 3)

theorem prefix_at_7_13 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 6 ⟨7, rpos, m⟩ = .running ⟨13, rpos, prefixWork7 m⟩ := by
  rfl

def prefixWork13 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 2 (m 0 + m 1)
  let m := scanWrite m 0 (m 0 - m 1)
  scanWrite m 0 (m 0 - m 1)

theorem prefix_at_13_16 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 3 ⟨13, rpos, m⟩ = .running ⟨16, rpos, prefixWork13 m⟩ := by
  rfl

def prefixWork16 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 0 (m 0 >>> m 1)
  let m := scanWrite m 0 (m 0 >>> m 1)
  let m := scanWrite m 0 (m 0 >>> m 1)
  let m := scanWrite m 0 (m 0 >>> m 1)
  let m := scanWrite m 0 (m 0 >>> m 1)
  let m := scanWrite m 0 (m 0 >>> m 1)
  scanWrite m 0 (m 0 >>> m 1)

theorem prefix_at_16_23 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 7 ⟨16, rpos, m⟩ = .running ⟨23, rpos, prefixWork16 m⟩ := by
  rfl

def prefixWork23 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 0 (m 0 + m 1)
  let m := scanWrite m 0 (m 0 + m 1)
  let m := scanWrite m 1 (m 1 + m 1)
  scanWrite m 1 (m 1 + m 1)

theorem prefix_at_23_27 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨23, rpos, m⟩ = .running ⟨27, rpos, prefixWork23 m⟩ := by
  rfl

theorem prefix_at_27_28 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨27, rpos, m⟩ = .running ⟨if m 1 < m 0 then 30 else 28, rpos, m⟩ := by
  rfl

def prefixWork28 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  scanWrite m 3 1

theorem prefix_at_28_29 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨28, rpos, m⟩ = .running ⟨29, rpos, prefixWork28 m⟩ := by
  rfl

theorem prefix_at_29_30 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨29, rpos, m⟩ = .running ⟨if m 3 < m 1 then 36 else 30, rpos, m⟩ := by
  rfl

def prefixWork30 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 3 (m (m 1).toNat)
  let m := scanWrite m (m 2).toNat (m 3)
  let m := scanWrite m 3 1
  let m := scanWrite m 1 (m 1 + m 3)
  scanWrite m 2 (m 2 + m 3)

theorem prefix_at_30_35 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 5 ⟨30, rpos, m⟩ = .running ⟨35, rpos, prefixWork30 m⟩ := by
  rfl

theorem prefix_at_35_36 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨35, rpos, m⟩ = .running ⟨if m 3 < m 1 then 27 else 36, rpos, m⟩ := by
  rfl

def prefixWork36 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 2 1
  let m := scanWrite m 0 (m 0 - m 2)
  let m := scanWrite m 0 (m 0 - m 2)
  scanWrite m 1 (m 2 - m 2)

theorem prefix_at_36_40 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨36, rpos, m⟩ = .running ⟨40, rpos, prefixWork36 m⟩ := by
  rfl

def prefixWork40 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 3 (m 0 + m 1)
  let m := scanWrite m 3 (m 3 + m 3)
  let m := scanWrite m 3 (m 3 + m 3)
  let m := scanWrite m 3 (m 3 + m 3)
  let m := scanWrite m 3 (m 3 + m 3)
  let m := scanWrite m 3 (m 3 + m 3)
  scanWrite m 3 (m 3 + m 3)

theorem prefix_at_40_47 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 7 ⟨40, rpos, m⟩ = .running ⟨47, rpos, prefixWork40 m⟩ := by
  rfl

def prefixWork47 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  scanWrite m 3 (m 3 + m 3)

theorem prefix_at_47_48 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨47, rpos, m⟩ = .running ⟨48, rpos, prefixWork47 m⟩ := by
  rfl

def prefixWork48 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 4 (m 0 >>> m 2)
  let m := scanWrite m 5 (m 0 - m 4)
  let m := scanWrite m 6 (m 3 <<< m 2)
  scanWrite m 22 (m 2 <<< m 5)

theorem prefix_at_48_52 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨48, rpos, m⟩ = .running ⟨52, rpos, prefixWork48 m⟩ := by
  rfl

def prefixWork52 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 7 (m 6 + m 1)
  let m := scanWrite m 9 (m 7 + m 1)
  let m := scanWrite m 10 (m 9 + m 22)
  scanWrite m 8 (m 10 + m 22)

theorem prefix_at_52_56 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨52, rpos, m⟩ = .running ⟨56, rpos, prefixWork52 m⟩ := by
  rfl

def prefixWork56 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 3 + m 0)
  scanWrite m 24 (m (m 19).toNat)

theorem prefix_at_56_58 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 2 ⟨56, rpos, m⟩ = .running ⟨58, rpos, prefixWork56 m⟩ := by
  rfl

def prefixWork58 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 13 (m 3 + m 1)
  let m := scanWrite m 12 (m 13 + m 4)
  let m := scanWrite m 9 (m 7 + m 1)
  let m := scanWrite m 10 (m 10 + m 1)
  let m := scanWrite m (m 9).toNat (m 1)
  scanWrite m 11 (m 2 + m 1)

theorem prefix_at_58_64 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 6 ⟨58, rpos, m⟩ = .running ⟨64, rpos, prefixWork58 m⟩ := by
  rfl

theorem prefix_at_64_65 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨64, rpos, m⟩ = .running ⟨if m 13 < m 12 then 66 else 65, rpos, m⟩ := by
  rfl

theorem prefix_at_65_66 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨65, rpos, m⟩ = .running ⟨if m 1 < m 2 then 100 else 66, rpos, m⟩ := by
  rfl

def prefixWork66 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 23 (m (m 13).toNat)
  let m := scanWrite m 14 (m 1 + m 1)
  let m := scanWrite m 15 (m 1 + m 1)
  scanWrite m 21 (m 10 + m 1)

theorem prefix_at_66_70 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨66, rpos, m⟩ = .running ⟨70, rpos, prefixWork66 m⟩ := by
  rfl

theorem prefix_at_70_71 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨70, rpos, m⟩ = .running ⟨if m 14 < m 11 then 73 else 71, rpos, m⟩ := by
  rfl

theorem prefix_at_71_72 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨71, rpos, m⟩ = .running ⟨if m 15 < m 11 then 87 else 72, rpos, m⟩ := by
  rfl

theorem prefix_at_72_73 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨72, rpos, m⟩ = .running ⟨if m 1 < m 2 then 94 else 73, rpos, m⟩ := by
  rfl

theorem prefix_at_73_74 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨73, rpos, m⟩ = .running ⟨if m 15 < m 11 then 75 else 74, rpos, m⟩ := by
  rfl

theorem prefix_at_74_75 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨74, rpos, m⟩ = .running ⟨if m 1 < m 2 then 82 else 75, rpos, m⟩ := by
  rfl

def prefixWork75 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 9 + m 14)
  let m := scanWrite m 17 (m (m 19).toNat)
  let m := scanWrite m 20 (m 9 + m 15)
  let m := scanWrite m 18 (m (m 20).toNat)
  scanWrite m 18 (m 18 + m 23)

theorem prefix_at_75_80 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 5 ⟨75, rpos, m⟩ = .running ⟨80, rpos, prefixWork75 m⟩ := by
  rfl

theorem prefix_at_80_81 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨80, rpos, m⟩ = .running ⟨if m 18 < m 17 then 87 else 81, rpos, m⟩ := by
  rfl

theorem prefix_at_81_82 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨81, rpos, m⟩ = .running ⟨if m 1 < m 2 then 82 else 82, rpos, m⟩ := by
  rfl

def prefixWork82 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 9 + m 14)
  let m := scanWrite m 29 (m (m 19).toNat)
  let m := scanWrite m (m 21).toNat (m 29)
  scanWrite m 14 (m 14 + m 2)

theorem prefix_at_82_86 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨82, rpos, m⟩ = .running ⟨86, rpos, prefixWork82 m⟩ := by
  rfl

theorem prefix_at_86_87 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨86, rpos, m⟩ = .running ⟨if m 1 < m 2 then 92 else 87, rpos, m⟩ := by
  rfl

def prefixWork87 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 20 (m 9 + m 15)
  let m := scanWrite m 29 (m (m 20).toNat)
  let m := scanWrite m 29 (m 29 + m 23)
  let m := scanWrite m (m 21).toNat (m 29)
  scanWrite m 15 (m 15 + m 2)

theorem prefix_at_87_92 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 5 ⟨87, rpos, m⟩ = .running ⟨92, rpos, prefixWork87 m⟩ := by
  rfl

def prefixWork92 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  scanWrite m 21 (m 21 + m 2)

theorem prefix_at_92_93 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨92, rpos, m⟩ = .running ⟨93, rpos, prefixWork92 m⟩ := by
  rfl

theorem prefix_at_93_94 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨93, rpos, m⟩ = .running ⟨if m 1 < m 2 then 70 else 94, rpos, m⟩ := by
  rfl

def prefixWork94 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 9 + m 1)
  let m := scanWrite m 9 (m 10 + m 1)
  let m := scanWrite m 10 (m 19 + m 1)
  let m := scanWrite m 11 (m 11 + m 11)
  scanWrite m 13 (m 13 + m 2)

theorem prefix_at_94_99 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 5 ⟨94, rpos, m⟩ = .running ⟨99, rpos, prefixWork94 m⟩ := by
  rfl

theorem prefix_at_99_100 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨99, rpos, m⟩ = .running ⟨if m 1 < m 2 then 64 else 100, rpos, m⟩ := by
  rfl

def prefixWork100 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  scanWrite m 7 (m 9 + m 1)

theorem prefix_at_100_101 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨100, rpos, m⟩ = .running ⟨101, rpos, prefixWork100 m⟩ := by
  rfl

def prefixWork101 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 16 (m 3 + m 4)
  let m := scanWrite m 22 (m 2 <<< m 5)
  scanWrite m 10 (m 8 + m 22)

theorem prefix_at_101_104 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 3 ⟨101, rpos, m⟩ = .running ⟨104, rpos, prefixWork101 m⟩ := by
  rfl

def prefixWork104 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 13 (m 16 + m 1)
  let m := scanWrite m 12 (m 13 + m 5)
  let m := scanWrite m 9 (m 8 + m 1)
  let m := scanWrite m 10 (m 10 + m 1)
  let m := scanWrite m (m 9).toNat (m 1)
  scanWrite m 11 (m 2 + m 1)

theorem prefix_at_104_110 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 6 ⟨104, rpos, m⟩ = .running ⟨110, rpos, prefixWork104 m⟩ := by
  rfl

theorem prefix_at_110_111 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨110, rpos, m⟩ = .running ⟨if m 13 < m 12 then 112 else 111, rpos, m⟩ := by
  rfl

theorem prefix_at_111_112 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨111, rpos, m⟩ = .running ⟨if m 1 < m 2 then 146 else 112, rpos, m⟩ := by
  rfl

def prefixWork112 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 23 (m (m 13).toNat)
  let m := scanWrite m 14 (m 1 + m 1)
  let m := scanWrite m 15 (m 1 + m 1)
  scanWrite m 21 (m 10 + m 1)

theorem prefix_at_112_116 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨112, rpos, m⟩ = .running ⟨116, rpos, prefixWork112 m⟩ := by
  rfl

theorem prefix_at_116_117 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨116, rpos, m⟩ = .running ⟨if m 14 < m 11 then 119 else 117, rpos, m⟩ := by
  rfl

theorem prefix_at_117_118 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨117, rpos, m⟩ = .running ⟨if m 15 < m 11 then 133 else 118, rpos, m⟩ := by
  rfl

theorem prefix_at_118_119 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨118, rpos, m⟩ = .running ⟨if m 1 < m 2 then 140 else 119, rpos, m⟩ := by
  rfl

theorem prefix_at_119_120 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨119, rpos, m⟩ = .running ⟨if m 15 < m 11 then 121 else 120, rpos, m⟩ := by
  rfl

theorem prefix_at_120_121 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨120, rpos, m⟩ = .running ⟨if m 1 < m 2 then 128 else 121, rpos, m⟩ := by
  rfl

def prefixWork121 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 9 + m 14)
  let m := scanWrite m 17 (m (m 19).toNat)
  let m := scanWrite m 20 (m 9 + m 15)
  let m := scanWrite m 18 (m (m 20).toNat)
  scanWrite m 18 (m 18 + m 23)

theorem prefix_at_121_126 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 5 ⟨121, rpos, m⟩ = .running ⟨126, rpos, prefixWork121 m⟩ := by
  rfl

theorem prefix_at_126_127 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨126, rpos, m⟩ = .running ⟨if m 18 < m 17 then 133 else 127, rpos, m⟩ := by
  rfl

theorem prefix_at_127_128 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨127, rpos, m⟩ = .running ⟨if m 1 < m 2 then 128 else 128, rpos, m⟩ := by
  rfl

def prefixWork128 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 9 + m 14)
  let m := scanWrite m 29 (m (m 19).toNat)
  let m := scanWrite m (m 21).toNat (m 29)
  scanWrite m 14 (m 14 + m 2)

theorem prefix_at_128_132 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨128, rpos, m⟩ = .running ⟨132, rpos, prefixWork128 m⟩ := by
  rfl

theorem prefix_at_132_133 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨132, rpos, m⟩ = .running ⟨if m 1 < m 2 then 138 else 133, rpos, m⟩ := by
  rfl

def prefixWork133 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 20 (m 9 + m 15)
  let m := scanWrite m 29 (m (m 20).toNat)
  let m := scanWrite m 29 (m 29 + m 23)
  let m := scanWrite m (m 21).toNat (m 29)
  scanWrite m 15 (m 15 + m 2)

theorem prefix_at_133_138 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 5 ⟨133, rpos, m⟩ = .running ⟨138, rpos, prefixWork133 m⟩ := by
  rfl

def prefixWork138 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  scanWrite m 21 (m 21 + m 2)

theorem prefix_at_138_139 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨138, rpos, m⟩ = .running ⟨139, rpos, prefixWork138 m⟩ := by
  rfl

theorem prefix_at_139_140 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨139, rpos, m⟩ = .running ⟨if m 1 < m 2 then 116 else 140, rpos, m⟩ := by
  rfl

def prefixWork140 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 19 (m 9 + m 1)
  let m := scanWrite m 9 (m 10 + m 1)
  let m := scanWrite m 10 (m 19 + m 1)
  let m := scanWrite m 11 (m 11 + m 11)
  scanWrite m 13 (m 13 + m 2)

theorem prefix_at_140_145 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 5 ⟨140, rpos, m⟩ = .running ⟨145, rpos, prefixWork140 m⟩ := by
  rfl

theorem prefix_at_145_146 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨145, rpos, m⟩ = .running ⟨if m 1 < m 2 then 110 else 146, rpos, m⟩ := by
  rfl

def prefixWork146 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  scanWrite m 8 (m 9 + m 1)

theorem prefix_at_146_147 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 1 ⟨146, rpos, m⟩ = .running ⟨147, rpos, prefixWork146 m⟩ := by
  rfl

def prefixWork147 {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let m := scanWrite m 25 (m 2 <<< m 4)
  let m := scanWrite m 26 (m 2 <<< m 5)
  let m := scanWrite m 27 (m 1 + m 1)
  scanWrite m 28 (m 26 + m 1)

theorem prefix_at_147_151 {w : Nat} (ρ : Nat → BitVec w) (rpos : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 4 ⟨147, rpos, m⟩ = .running ⟨151, rpos, prefixWork147 m⟩ := by
  rfl

#print axioms prefix_at_0_7
#print axioms prefix_at_7_13
#print axioms prefix_at_13_16
#print axioms prefix_at_16_23
#print axioms prefix_at_23_27
#print axioms prefix_at_27_28
#print axioms prefix_at_28_29
#print axioms prefix_at_29_30
#print axioms prefix_at_30_35
#print axioms prefix_at_35_36
#print axioms prefix_at_36_40
#print axioms prefix_at_40_47
#print axioms prefix_at_47_48
#print axioms prefix_at_48_52
#print axioms prefix_at_52_56
#print axioms prefix_at_56_58
#print axioms prefix_at_58_64
#print axioms prefix_at_64_65
#print axioms prefix_at_65_66
#print axioms prefix_at_66_70
#print axioms prefix_at_70_71
#print axioms prefix_at_71_72
#print axioms prefix_at_72_73
#print axioms prefix_at_73_74
#print axioms prefix_at_74_75
#print axioms prefix_at_75_80
#print axioms prefix_at_80_81
#print axioms prefix_at_81_82
#print axioms prefix_at_82_86
#print axioms prefix_at_86_87
#print axioms prefix_at_87_92
#print axioms prefix_at_92_93
#print axioms prefix_at_93_94
#print axioms prefix_at_94_99
#print axioms prefix_at_99_100
#print axioms prefix_at_100_101
#print axioms prefix_at_101_104
#print axioms prefix_at_104_110
#print axioms prefix_at_110_111
#print axioms prefix_at_111_112
#print axioms prefix_at_112_116
#print axioms prefix_at_116_117
#print axioms prefix_at_117_118
#print axioms prefix_at_118_119
#print axioms prefix_at_119_120
#print axioms prefix_at_120_121
#print axioms prefix_at_121_126
#print axioms prefix_at_126_127
#print axioms prefix_at_127_128
#print axioms prefix_at_128_132
#print axioms prefix_at_132_133
#print axioms prefix_at_133_138
#print axioms prefix_at_138_139
#print axioms prefix_at_139_140
#print axioms prefix_at_140_145
#print axioms prefix_at_145_146
#print axioms prefix_at_146_147
#print axioms prefix_at_147_151

end SpeedrunDraft
