import Submission.CopySimulation

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

-- Explicit equality/inequality handling; avoid simplification of addresses before alias checks.
theorem stage_write_at {w : Nat} (m : Nat → BitVec w) (a q : Nat)
    (v : BitVec w) (h : q = a) : scanWrite m a v q = v := by
  simp only [scanWrite, if_pos h]

theorem stage_write_other {w : Nat} (m : Nat → BitVec w) (a q : Nat)
    (v : BitVec w) (h : q ≠ a) : scanWrite m a v q = m q := by
  simp only [scanWrite, if_neg h]

def bootstrapMemory {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  prefixWork23 (prefixWork16 (prefixWork13 (prefixWork7 (prefixWork0 m))))

theorem bootstrap_drive {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) :
    drive fallback ρ 27 ⟨0,r,m⟩ = .running ⟨27,r,bootstrapMemory m⟩ := by
  -- Separate each composition so the running match reduces before the next cutpoint.
  calc
    drive fallback ρ 27 ⟨0,r,m⟩ =
        drive fallback ρ (6 + (3 + (7 + 4))) ⟨7,r,prefixWork0 m⟩ := by
      rw [show (27 : Nat) = 7 + (6 + (3 + (7 + 4))) by decide, drive_add, prefix_at_0_7] <;> rfl
    _ = drive fallback ρ (3 + (7 + 4)) ⟨13,r,prefixWork7 (prefixWork0 m)⟩ := by
      rw [drive_add, prefix_at_7_13] <;> rfl
    _ = drive fallback ρ (7 + 4) ⟨16,r,prefixWork13 (prefixWork7 (prefixWork0 m))⟩ := by
      rw [drive_add, prefix_at_13_16] <;> rfl
    _ = drive fallback ρ 4 ⟨23,r,prefixWork16 (prefixWork13 (prefixWork7 (prefixWork0 m)))⟩ := by
      rw [drive_add, prefix_at_16_23] <;> rfl
    _ = .running ⟨27,r,bootstrapMemory m⟩ :=
      prefix_at_23_27 ρ r _

/-- The actual 27-step bootstrap establishes the existing CopyRep. No condition
    on the three saved input words (including the n=2 target) is needed. -/
theorem bootstrap_rep {w n : Nat} (input : Nat → BitVec w)
    (hn : 2 ≤ n) (hs : 128*n+n+1 < 2^w)
    (h0 : (input 0).toNat = n) (hone : (1 : BitVec w).toNat = 1) :
    CopyRep (bootstrapMemory input) input n (128*n) 4 := by
  let m0 := input
  have read1 : m0 (0) = input (0) := by
    rfl
  have read1n : (m0 (0)).toNat = n := by
    exact ((congrArg BitVec.toNat read1).trans h0)
  let a0 : Nat := 0
  have ha0 : a0 = 0 := by
    exact (rfl)
  let v0 : BitVec w := m0 0 + m0 0
  have hv0 : v0.toNat = 2*n := by
    change (m0 0 + m0 0).toNat = _
    rw [scan_nat_add _ _ (by omega), read1n] <;> omega
  let m1 := scanWrite m0 a0 v0
  have read2 : m1 (0) = v0 := by
    exact (stage_write_at m0 a0 (0) v0 (by rw [ha0] <;> omega))
  have read2n : (m1 (0)).toNat = 2*n := by
    exact ((congrArg BitVec.toNat read2).trans hv0)
  let a1 : Nat := 0
  have ha1 : a1 = 0 := by
    exact (rfl)
  let v1 : BitVec w := m1 0 + m1 0
  have hv1 : v1.toNat = 4*n := by
    change (m1 0 + m1 0).toNat = _
    rw [scan_nat_add _ _ (by omega), read2n] <;> omega
  let m2 := scanWrite m1 a1 v1
  have read3 : m2 (0) = v1 := by
    exact (stage_write_at m1 a1 (0) v1 (by rw [ha1] <;> omega))
  have read3n : (m2 (0)).toNat = 4*n := by
    exact ((congrArg BitVec.toNat read3).trans hv1)
  let a2 : Nat := 0
  have ha2 : a2 = 0 := by
    exact (rfl)
  let v2 : BitVec w := m2 0 + m2 0
  have hv2 : v2.toNat = 8*n := by
    change (m2 0 + m2 0).toNat = _
    rw [scan_nat_add _ _ (by omega), read3n] <;> omega
  let m3 := scanWrite m2 a2 v2
  have read4 : m3 (0) = v2 := by
    exact (stage_write_at m2 a2 (0) v2 (by rw [ha2] <;> omega))
  have read4n : (m3 (0)).toNat = 8*n := by
    exact ((congrArg BitVec.toNat read4).trans hv2)
  let a3 : Nat := 0
  have ha3 : a3 = 0 := by
    exact (rfl)
  let v3 : BitVec w := m3 0 + m3 0
  have hv3 : v3.toNat = 16*n := by
    change (m3 0 + m3 0).toNat = _
    rw [scan_nat_add _ _ (by omega), read4n] <;> omega
  let m4 := scanWrite m3 a3 v3
  have read5 : m4 (0) = v3 := by
    exact (stage_write_at m3 a3 (0) v3 (by rw [ha3] <;> omega))
  have read5n : (m4 (0)).toNat = 16*n := by
    exact ((congrArg BitVec.toNat read5).trans hv3)
  let a4 : Nat := 0
  have ha4 : a4 = 0 := by
    exact (rfl)
  let v4 : BitVec w := m4 0 + m4 0
  have hv4 : v4.toNat = 32*n := by
    change (m4 0 + m4 0).toNat = _
    rw [scan_nat_add _ _ (by omega), read5n] <;> omega
  let m5 := scanWrite m4 a4 v4
  have read6 : m5 (0) = v4 := by
    exact (stage_write_at m4 a4 (0) v4 (by rw [ha4] <;> omega))
  have read6n : (m5 (0)).toNat = 32*n := by
    exact ((congrArg BitVec.toNat read6).trans hv4)
  let a5 : Nat := 0
  have ha5 : a5 = 0 := by
    exact (rfl)
  let v5 : BitVec w := m5 0 + m5 0
  have hv5 : v5.toNat = 64*n := by
    change (m5 0 + m5 0).toNat = _
    rw [scan_nat_add _ _ (by omega), read6n] <;> omega
  let m6 := scanWrite m5 a5 v5
  have read7 : m6 (0) = v5 := by
    exact (stage_write_at m5 a5 (0) v5 (by rw [ha5] <;> omega))
  have read7n : (m6 (0)).toNat = 64*n := by
    exact ((congrArg BitVec.toNat read7).trans hv5)
  let a6 : Nat := 0
  have ha6 : a6 = 0 := by
    exact (rfl)
  let v6 : BitVec w := m6 0 + m6 0
  have hv6 : v6.toNat = 128*n := by
    change (m6 0 + m6 0).toNat = _
    rw [scan_nat_add _ _ (by omega), read7n] <;> omega
  let m7 := scanWrite m6 a6 v6
  have read8 : m7 (0) = v6 := by
    exact (stage_write_at m6 a6 (0) v6 (by rw [ha6] <;> omega))
  have read8n : (m7 (0)).toNat = 128*n := by
    exact ((congrArg BitVec.toNat read8).trans hv6)
  have read9 : m7 (1) = input (1) := by
    exact (Eq.trans (stage_write_other m6 a6 (1) v6 (by rw [ha6] <;> omega))
      (Eq.trans (stage_write_other m5 a5 (1) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (1) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (1) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (1) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (1) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (1) v0 (by rw [ha0] <;> omega))
      ((show m0 (1) = input (1) from rfl)))))))))
  let a7 : Nat := (m7 0).toNat
  have ha7 : a7 = 128*n := by
    exact (read8n)
  let v7 : BitVec w := m7 1
  have hv7 : v7 = input 1 := by
    exact (read9)
  let m8 := scanWrite m7 a7 v7
  let a8 : Nat := 1
  have ha8 : a8 = 1 := by
    exact (rfl)
  let v8 : BitVec w := 1
  have hv8 : v8.toNat = 1 := by
    exact (hone)
  let m9 := scanWrite m8 a8 v8
  have read10 : m9 (0) = v6 := by
    exact (Eq.trans (stage_write_other m8 a8 (0) v8 (by rw [ha8] <;> omega))
      (Eq.trans (stage_write_other m7 a7 (0) v7 (by rw [ha7] <;> omega))
      (stage_write_at m6 a6 (0) v6 (by rw [ha6] <;> omega))))
  have read10n : (m9 (0)).toNat = 128*n := by
    exact ((congrArg BitVec.toNat read10).trans hv6)
  have read11 : m9 (1) = v8 := by
    exact (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))
  have read11n : (m9 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read11).trans hv8)
  let a9 : Nat := 0
  have ha9 : a9 = 0 := by
    exact (rfl)
  let v9 : BitVec w := m9 0 + m9 1
  have hv9 : v9.toNat = 128*n+1 := by
    change (m9 0 + m9 1).toNat = _
    rw [scan_nat_add _ _ (by omega), read10n, read11n] <;> omega
  let m10 := scanWrite m9 a9 v9
  have read12 : m10 (0) = v9 := by
    exact (stage_write_at m9 a9 (0) v9 (by rw [ha9] <;> omega))
  have read12n : (m10 (0)).toNat = 128*n+1 := by
    exact ((congrArg BitVec.toNat read12).trans hv9)
  have read13 : m10 (2) = input (2) := by
    exact (Eq.trans (stage_write_other m9 a9 (2) v9 (by rw [ha9] <;> omega))
      (Eq.trans (stage_write_other m8 a8 (2) v8 (by rw [ha8] <;> omega))
      (Eq.trans (stage_write_other m7 a7 (2) v7 (by rw [ha7] <;> omega))
      (Eq.trans (stage_write_other m6 a6 (2) v6 (by rw [ha6] <;> omega))
      (Eq.trans (stage_write_other m5 a5 (2) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (2) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (2) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = input (2) from rfl))))))))))))
  let a10 : Nat := (m10 0).toNat
  have ha10 : a10 = 128*n+1 := by
    exact (read12n)
  let v10 : BitVec w := m10 2
  have hv10 : v10 = input 2 := by
    exact (read13)
  let m11 := scanWrite m10 a10 v10
  have read14 : m11 (0) = v9 := by
    exact (Eq.trans (stage_write_other m10 a10 (0) v10 (by rw [ha10] <;> omega))
      (stage_write_at m9 a9 (0) v9 (by rw [ha9] <;> omega)))
  have read14n : (m11 (0)).toNat = 128*n+1 := by
    exact ((congrArg BitVec.toNat read14).trans hv9)
  have read15 : m11 (1) = v8 := by
    exact (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))
  have read15n : (m11 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read15).trans hv8)
  let a11 : Nat := 0
  have ha11 : a11 = 0 := by
    exact (rfl)
  let v11 : BitVec w := m11 0 + m11 1
  have hv11 : v11.toNat = 128*n+2 := by
    change (m11 0 + m11 1).toNat = _
    rw [scan_nat_add _ _ (by omega), read14n, read15n] <;> omega
  let m12 := scanWrite m11 a11 v11
  have read16 : m12 (0) = v11 := by
    exact (stage_write_at m11 a11 (0) v11 (by rw [ha11] <;> omega))
  have read16n : (m12 (0)).toNat = 128*n+2 := by
    exact ((congrArg BitVec.toNat read16).trans hv11)
  have read17 : m12 (3) = input (3) := by
    exact (Eq.trans (stage_write_other m11 a11 (3) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (3) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (3) v9 (by rw [ha9] <;> omega))
      (Eq.trans (stage_write_other m8 a8 (3) v8 (by rw [ha8] <;> omega))
      (Eq.trans (stage_write_other m7 a7 (3) v7 (by rw [ha7] <;> omega))
      (Eq.trans (stage_write_other m6 a6 (3) v6 (by rw [ha6] <;> omega))
      (Eq.trans (stage_write_other m5 a5 (3) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (3) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (3) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (3) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (3) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (3) v0 (by rw [ha0] <;> omega))
      ((show m0 (3) = input (3) from rfl))))))))))))))
  let a12 : Nat := (m12 0).toNat
  have ha12 : a12 = 128*n+2 := by
    exact (read16n)
  let v12 : BitVec w := m12 3
  have hv12 : v12 = input 3 := by
    exact (read17)
  let m13 := scanWrite m12 a12 v12
  have read18 : m13 (0) = v11 := by
    exact (Eq.trans (stage_write_other m12 a12 (0) v12 (by rw [ha12] <;> omega))
      (stage_write_at m11 a11 (0) v11 (by rw [ha11] <;> omega)))
  have read18n : (m13 (0)).toNat = 128*n+2 := by
    exact ((congrArg BitVec.toNat read18).trans hv11)
  have read19 : m13 (1) = v8 := by
    exact (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))))
  have read19n : (m13 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read19).trans hv8)
  let a13 : Nat := 2
  have ha13 : a13 = 2 := by
    exact (rfl)
  let v13 : BitVec w := m13 0 + m13 1
  have hv13 : v13.toNat = 128*n+3 := by
    change (m13 0 + m13 1).toNat = _
    rw [scan_nat_add _ _ (by omega), read18n, read19n] <;> omega
  let m14 := scanWrite m13 a13 v13
  have read20 : m14 (0) = v11 := by
    exact (Eq.trans (stage_write_other m13 a13 (0) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (0) v12 (by rw [ha12] <;> omega))
      (stage_write_at m11 a11 (0) v11 (by rw [ha11] <;> omega))))
  have read20n : (m14 (0)).toNat = 128*n+2 := by
    exact ((congrArg BitVec.toNat read20).trans hv11)
  have read21 : m14 (1) = v8 := by
    exact (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega)))))))
  have read21n : (m14 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read21).trans hv8)
  let a14 : Nat := 0
  have ha14 : a14 = 0 := by
    exact (rfl)
  let v14 : BitVec w := m14 0 - m14 1
  have hv14 : v14.toNat = 128*n+1 := by
    change (m14 0 - m14 1).toNat = _
    rw [scan_nat_sub _ _ (by omega), read20n, read21n] <;> omega
  let m15 := scanWrite m14 a14 v14
  have read22 : m15 (0) = v14 := by
    exact (stage_write_at m14 a14 (0) v14 (by rw [ha14] <;> omega))
  have read22n : (m15 (0)).toNat = 128*n+1 := by
    exact ((congrArg BitVec.toNat read22).trans hv14)
  have read23 : m15 (1) = v8 := by
    exact (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))))))
  have read23n : (m15 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read23).trans hv8)
  let a15 : Nat := 0
  have ha15 : a15 = 0 := by
    exact (rfl)
  let v15 : BitVec w := m15 0 - m15 1
  have hv15 : v15.toNat = 128*n := by
    change (m15 0 - m15 1).toNat = _
    rw [scan_nat_sub _ _ (by omega), read22n, read23n] <;> omega
  let m16 := scanWrite m15 a15 v15
  have read24 : m16 (0) = v15 := by
    exact (stage_write_at m15 a15 (0) v15 (by rw [ha15] <;> omega))
  have read24n : (m16 (0)).toNat = 128*n := by
    exact ((congrArg BitVec.toNat read24).trans hv15)
  have read25 : m16 (1) = v8 := by
    exact (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega)))))))))
  have read25n : (m16 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read25).trans hv8)
  let a16 : Nat := 0
  have ha16 : a16 = 0 := by
    exact (rfl)
  let v16 : BitVec w := m16 0 >>> m16 1
  have hv16 : v16.toNat = 64*n := by
    change (m16 0 >>> m16 1).toNat = _
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, read24n, read25n] <;> omega
  let m17 := scanWrite m16 a16 v16
  have read26 : m17 (0) = v16 := by
    exact (stage_write_at m16 a16 (0) v16 (by rw [ha16] <;> omega))
  have read26n : (m17 (0)).toNat = 64*n := by
    exact ((congrArg BitVec.toNat read26).trans hv16)
  have read27 : m17 (1) = v8 := by
    exact (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))))))))
  have read27n : (m17 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read27).trans hv8)
  let a17 : Nat := 0
  have ha17 : a17 = 0 := by
    exact (rfl)
  let v17 : BitVec w := m17 0 >>> m17 1
  have hv17 : v17.toNat = 32*n := by
    change (m17 0 >>> m17 1).toNat = _
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, read26n, read27n] <;> omega
  let m18 := scanWrite m17 a17 v17
  have read28 : m18 (0) = v17 := by
    exact (stage_write_at m17 a17 (0) v17 (by rw [ha17] <;> omega))
  have read28n : (m18 (0)).toNat = 32*n := by
    exact ((congrArg BitVec.toNat read28).trans hv17)
  have read29 : m18 (1) = v8 := by
    exact (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega)))))))))))
  have read29n : (m18 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read29).trans hv8)
  let a18 : Nat := 0
  have ha18 : a18 = 0 := by
    exact (rfl)
  let v18 : BitVec w := m18 0 >>> m18 1
  have hv18 : v18.toNat = 16*n := by
    change (m18 0 >>> m18 1).toNat = _
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, read28n, read29n] <;> omega
  let m19 := scanWrite m18 a18 v18
  have read30 : m19 (0) = v18 := by
    exact (stage_write_at m18 a18 (0) v18 (by rw [ha18] <;> omega))
  have read30n : (m19 (0)).toNat = 16*n := by
    exact ((congrArg BitVec.toNat read30).trans hv18)
  have read31 : m19 (1) = v8 := by
    exact (Eq.trans (stage_write_other m18 a18 (1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))))))))))
  have read31n : (m19 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read31).trans hv8)
  let a19 : Nat := 0
  have ha19 : a19 = 0 := by
    exact (rfl)
  let v19 : BitVec w := m19 0 >>> m19 1
  have hv19 : v19.toNat = 8*n := by
    change (m19 0 >>> m19 1).toNat = _
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, read30n, read31n] <;> omega
  let m20 := scanWrite m19 a19 v19
  have read32 : m20 (0) = v19 := by
    exact (stage_write_at m19 a19 (0) v19 (by rw [ha19] <;> omega))
  have read32n : (m20 (0)).toNat = 8*n := by
    exact ((congrArg BitVec.toNat read32).trans hv19)
  have read33 : m20 (1) = v8 := by
    exact (Eq.trans (stage_write_other m19 a19 (1) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega)))))))))))))
  have read33n : (m20 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read33).trans hv8)
  let a20 : Nat := 0
  have ha20 : a20 = 0 := by
    exact (rfl)
  let v20 : BitVec w := m20 0 >>> m20 1
  have hv20 : v20.toNat = 4*n := by
    change (m20 0 >>> m20 1).toNat = _
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, read32n, read33n] <;> omega
  let m21 := scanWrite m20 a20 v20
  have read34 : m21 (0) = v20 := by
    exact (stage_write_at m20 a20 (0) v20 (by rw [ha20] <;> omega))
  have read34n : (m21 (0)).toNat = 4*n := by
    exact ((congrArg BitVec.toNat read34).trans hv20)
  have read35 : m21 (1) = v8 := by
    exact (Eq.trans (stage_write_other m20 a20 (1) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (1) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))))))))))))
  have read35n : (m21 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read35).trans hv8)
  let a21 : Nat := 0
  have ha21 : a21 = 0 := by
    exact (rfl)
  let v21 : BitVec w := m21 0 >>> m21 1
  have hv21 : v21.toNat = 2*n := by
    change (m21 0 >>> m21 1).toNat = _
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, read34n, read35n] <;> omega
  let m22 := scanWrite m21 a21 v21
  have read36 : m22 (0) = v21 := by
    exact (stage_write_at m21 a21 (0) v21 (by rw [ha21] <;> omega))
  have read36n : (m22 (0)).toNat = 2*n := by
    exact ((congrArg BitVec.toNat read36).trans hv21)
  have read37 : m22 (1) = v8 := by
    exact (Eq.trans (stage_write_other m21 a21 (1) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (1) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (1) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega)))))))))))))))
  have read37n : (m22 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read37).trans hv8)
  let a22 : Nat := 0
  have ha22 : a22 = 0 := by
    exact (rfl)
  let v22 : BitVec w := m22 0 >>> m22 1
  have hv22 : v22.toNat = 1*n := by
    change (m22 0 >>> m22 1).toNat = _
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, read36n, read37n] <;> omega
  let m23 := scanWrite m22 a22 v22
  have read38 : m23 (0) = v22 := by
    exact (stage_write_at m22 a22 (0) v22 (by rw [ha22] <;> omega))
  have read38n : (m23 (0)).toNat = 1*n := by
    exact ((congrArg BitVec.toNat read38).trans hv22)
  have read39 : m23 (1) = v8 := by
    exact (Eq.trans (stage_write_other m22 a22 (1) v22 (by rw [ha22] <;> omega))
      (Eq.trans (stage_write_other m21 a21 (1) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (1) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (1) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))))))))))))))
  have read39n : (m23 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read39).trans hv8)
  let a23 : Nat := 0
  have ha23 : a23 = 0 := by
    exact (rfl)
  let v23 : BitVec w := m23 0 + m23 1
  have hv23 : v23.toNat = n+1 := by
    change (m23 0 + m23 1).toNat = _
    rw [scan_nat_add _ _ (by omega), read38n, read39n] <;> omega
  let m24 := scanWrite m23 a23 v23
  have read40 : m24 (0) = v23 := by
    exact (stage_write_at m23 a23 (0) v23 (by rw [ha23] <;> omega))
  have read40n : (m24 (0)).toNat = n+1 := by
    exact ((congrArg BitVec.toNat read40).trans hv23)
  have read41 : m24 (1) = v8 := by
    exact (Eq.trans (stage_write_other m23 a23 (1) v23 (by rw [ha23] <;> omega))
      (Eq.trans (stage_write_other m22 a22 (1) v22 (by rw [ha22] <;> omega))
      (Eq.trans (stage_write_other m21 a21 (1) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (1) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (1) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega)))))))))))))))))
  have read41n : (m24 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read41).trans hv8)
  let a24 : Nat := 0
  have ha24 : a24 = 0 := by
    exact (rfl)
  let v24 : BitVec w := m24 0 + m24 1
  have hv24 : v24.toNat = n+2 := by
    change (m24 0 + m24 1).toNat = _
    rw [scan_nat_add _ _ (by omega), read40n, read41n] <;> omega
  let m25 := scanWrite m24 a24 v24
  have read42 : m25 (1) = v8 := by
    exact (Eq.trans (stage_write_other m24 a24 (1) v24 (by rw [ha24] <;> omega))
      (Eq.trans (stage_write_other m23 a23 (1) v23 (by rw [ha23] <;> omega))
      (Eq.trans (stage_write_other m22 a22 (1) v22 (by rw [ha22] <;> omega))
      (Eq.trans (stage_write_other m21 a21 (1) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (1) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (1) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (1) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (1) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (1) v9 (by rw [ha9] <;> omega))
      (stage_write_at m8 a8 (1) v8 (by rw [ha8] <;> omega))))))))))))))))))
  have read42n : (m25 (1)).toNat = 1 := by
    exact ((congrArg BitVec.toNat read42).trans hv8)
  let a25 : Nat := 1
  have ha25 : a25 = 1 := by
    exact (rfl)
  let v25 : BitVec w := m25 1 + m25 1
  have hv25 : v25.toNat = 2 := by
    change (m25 1 + m25 1).toNat = _
    rw [scan_nat_add _ _ (by omega), read42n] <;> omega
  let m26 := scanWrite m25 a25 v25
  have read43 : m26 (1) = v25 := by
    exact (stage_write_at m25 a25 (1) v25 (by rw [ha25] <;> omega))
  have read43n : (m26 (1)).toNat = 2 := by
    exact ((congrArg BitVec.toNat read43).trans hv25)
  let a26 : Nat := 1
  have ha26 : a26 = 1 := by
    exact (rfl)
  let v26 : BitVec w := m26 1 + m26 1
  have hv26 : v26.toNat = 4 := by
    change (m26 1 + m26 1).toNat = _
    rw [scan_nat_add _ _ (by omega), read43n] <;> omega
  let m27 := scanWrite m26 a26 v26
  have read44 : m27 (0) = v24 := by
    exact (Eq.trans (stage_write_other m26 a26 (0) v26 (by rw [ha26] <;> omega))
      (Eq.trans (stage_write_other m25 a25 (0) v25 (by rw [ha25] <;> omega))
      (stage_write_at m24 a24 (0) v24 (by rw [ha24] <;> omega))))
  have read44n : (m27 (0)).toNat = n+2 := by
    exact ((congrArg BitVec.toNat read44).trans hv24)
  have read45 : m27 (1) = v26 := by
    exact (stage_write_at m26 a26 (1) v26 (by rw [ha26] <;> omega))
  have read45n : (m27 (1)).toNat = 4 := by
    exact ((congrArg BitVec.toNat read45).trans hv26)
  have read46 : m27 (2) = v13 := by
    exact (Eq.trans (stage_write_other m26 a26 (2) v26 (by rw [ha26] <;> omega))
      (Eq.trans (stage_write_other m25 a25 (2) v25 (by rw [ha25] <;> omega))
      (Eq.trans (stage_write_other m24 a24 (2) v24 (by rw [ha24] <;> omega))
      (Eq.trans (stage_write_other m23 a23 (2) v23 (by rw [ha23] <;> omega))
      (Eq.trans (stage_write_other m22 a22 (2) v22 (by rw [ha22] <;> omega))
      (Eq.trans (stage_write_other m21 a21 (2) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (2) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (2) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (2) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (2) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (2) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (2) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (2) v14 (by rw [ha14] <;> omega))
      (stage_write_at m13 a13 (2) v13 (by rw [ha13] <;> omega)))))))))))))))
  have read46n : (m27 (2)).toNat = 128*n+3 := by
    exact ((congrArg BitVec.toNat read46).trans hv13)
  have read47 : m27 (128*n) = v7 := by
    exact (Eq.trans (stage_write_other m26 a26 (128*n) v26 (by rw [ha26] <;> omega))
      (Eq.trans (stage_write_other m25 a25 (128*n) v25 (by rw [ha25] <;> omega))
      (Eq.trans (stage_write_other m24 a24 (128*n) v24 (by rw [ha24] <;> omega))
      (Eq.trans (stage_write_other m23 a23 (128*n) v23 (by rw [ha23] <;> omega))
      (Eq.trans (stage_write_other m22 a22 (128*n) v22 (by rw [ha22] <;> omega))
      (Eq.trans (stage_write_other m21 a21 (128*n) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (128*n) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (128*n) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (128*n) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (128*n) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (128*n) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (128*n) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (128*n) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (128*n) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (128*n) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (128*n) v11 (by rw [ha11] <;> omega))
      (Eq.trans (stage_write_other m10 a10 (128*n) v10 (by rw [ha10] <;> omega))
      (Eq.trans (stage_write_other m9 a9 (128*n) v9 (by rw [ha9] <;> omega))
      (Eq.trans (stage_write_other m8 a8 (128*n) v8 (by rw [ha8] <;> omega))
      (stage_write_at m7 a7 (128*n) v7 (by rw [ha7] <;> omega)))))))))))))))))))))
  have read47w : m27 (128*n) = input 1 := by
    exact (read47.trans hv7)
  have read48 : m27 (128*n+1) = v10 := by
    exact (Eq.trans (stage_write_other m26 a26 (128*n+1) v26 (by rw [ha26] <;> omega))
      (Eq.trans (stage_write_other m25 a25 (128*n+1) v25 (by rw [ha25] <;> omega))
      (Eq.trans (stage_write_other m24 a24 (128*n+1) v24 (by rw [ha24] <;> omega))
      (Eq.trans (stage_write_other m23 a23 (128*n+1) v23 (by rw [ha23] <;> omega))
      (Eq.trans (stage_write_other m22 a22 (128*n+1) v22 (by rw [ha22] <;> omega))
      (Eq.trans (stage_write_other m21 a21 (128*n+1) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (128*n+1) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (128*n+1) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (128*n+1) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (128*n+1) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (128*n+1) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (128*n+1) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (128*n+1) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (128*n+1) v13 (by rw [ha13] <;> omega))
      (Eq.trans (stage_write_other m12 a12 (128*n+1) v12 (by rw [ha12] <;> omega))
      (Eq.trans (stage_write_other m11 a11 (128*n+1) v11 (by rw [ha11] <;> omega))
      (stage_write_at m10 a10 (128*n+1) v10 (by rw [ha10] <;> omega))))))))))))))))))
  have read48w : m27 (128*n+1) = input 2 := by
    exact (read48.trans hv10)
  have read49 : m27 (128*n+2) = v12 := by
    exact (Eq.trans (stage_write_other m26 a26 (128*n+2) v26 (by rw [ha26] <;> omega))
      (Eq.trans (stage_write_other m25 a25 (128*n+2) v25 (by rw [ha25] <;> omega))
      (Eq.trans (stage_write_other m24 a24 (128*n+2) v24 (by rw [ha24] <;> omega))
      (Eq.trans (stage_write_other m23 a23 (128*n+2) v23 (by rw [ha23] <;> omega))
      (Eq.trans (stage_write_other m22 a22 (128*n+2) v22 (by rw [ha22] <;> omega))
      (Eq.trans (stage_write_other m21 a21 (128*n+2) v21 (by rw [ha21] <;> omega))
      (Eq.trans (stage_write_other m20 a20 (128*n+2) v20 (by rw [ha20] <;> omega))
      (Eq.trans (stage_write_other m19 a19 (128*n+2) v19 (by rw [ha19] <;> omega))
      (Eq.trans (stage_write_other m18 a18 (128*n+2) v18 (by rw [ha18] <;> omega))
      (Eq.trans (stage_write_other m17 a17 (128*n+2) v17 (by rw [ha17] <;> omega))
      (Eq.trans (stage_write_other m16 a16 (128*n+2) v16 (by rw [ha16] <;> omega))
      (Eq.trans (stage_write_other m15 a15 (128*n+2) v15 (by rw [ha15] <;> omega))
      (Eq.trans (stage_write_other m14 a14 (128*n+2) v14 (by rw [ha14] <;> omega))
      (Eq.trans (stage_write_other m13 a13 (128*n+2) v13 (by rw [ha13] <;> omega))
      (stage_write_at m12 a12 (128*n+2) v12 (by rw [ha12] <;> omega))))))))))))))))
  have read49w : m27 (128*n+2) = input 3 := by
    exact (read49.trans hv12)
  change CopyRep m27 input n (128*n) 4
  refine ⟨by omega, by omega, by omega, hs, hone, read44n, read45n, ?_, ?_, ?_⟩
  · rw [read46n] <;> omega
  · intro u hu huv
    have hh : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hh with hh | hh | hh
    · subst u
      rw [show 128*n+1-1 = 128*n by omega]
      exact read47w
    · subst u
      rw [show 128*n+2-1 = 128*n+1 by omega]
      exact read48w
    · subst u
      rw [show 128*n+3-1 = 128*n+2 by omega]
      exact read49w
  · intro u hu huv
    have read50 : m27 (u) = input (u) := by
      exact (Eq.trans (stage_write_other m26 a26 (u) v26 (by rw [ha26] <;> omega))
        (Eq.trans (stage_write_other m25 a25 (u) v25 (by rw [ha25] <;> omega))
        (Eq.trans (stage_write_other m24 a24 (u) v24 (by rw [ha24] <;> omega))
        (Eq.trans (stage_write_other m23 a23 (u) v23 (by rw [ha23] <;> omega))
        (Eq.trans (stage_write_other m22 a22 (u) v22 (by rw [ha22] <;> omega))
        (Eq.trans (stage_write_other m21 a21 (u) v21 (by rw [ha21] <;> omega))
        (Eq.trans (stage_write_other m20 a20 (u) v20 (by rw [ha20] <;> omega))
        (Eq.trans (stage_write_other m19 a19 (u) v19 (by rw [ha19] <;> omega))
        (Eq.trans (stage_write_other m18 a18 (u) v18 (by rw [ha18] <;> omega))
        (Eq.trans (stage_write_other m17 a17 (u) v17 (by rw [ha17] <;> omega))
        (Eq.trans (stage_write_other m16 a16 (u) v16 (by rw [ha16] <;> omega))
        (Eq.trans (stage_write_other m15 a15 (u) v15 (by rw [ha15] <;> omega))
        (Eq.trans (stage_write_other m14 a14 (u) v14 (by rw [ha14] <;> omega))
        (Eq.trans (stage_write_other m13 a13 (u) v13 (by rw [ha13] <;> omega))
        (Eq.trans (stage_write_other m12 a12 (u) v12 (by rw [ha12] <;> omega))
        (Eq.trans (stage_write_other m11 a11 (u) v11 (by rw [ha11] <;> omega))
        (Eq.trans (stage_write_other m10 a10 (u) v10 (by rw [ha10] <;> omega))
        (Eq.trans (stage_write_other m9 a9 (u) v9 (by rw [ha9] <;> omega))
        (Eq.trans (stage_write_other m8 a8 (u) v8 (by rw [ha8] <;> omega))
        (Eq.trans (stage_write_other m7 a7 (u) v7 (by rw [ha7] <;> omega))
        (Eq.trans (stage_write_other m6 a6 (u) v6 (by rw [ha6] <;> omega))
        (Eq.trans (stage_write_other m5 a5 (u) v5 (by rw [ha5] <;> omega))
        (Eq.trans (stage_write_other m4 a4 (u) v4 (by rw [ha4] <;> omega))
        (Eq.trans (stage_write_other m3 a3 (u) v3 (by rw [ha3] <;> omega))
        (Eq.trans (stage_write_other m2 a2 (u) v2 (by rw [ha2] <;> omega))
        (Eq.trans (stage_write_other m1 a1 (u) v1 (by rw [ha1] <;> omega))
        (Eq.trans (stage_write_other m0 a0 (u) v0 (by rw [ha0] <;> omega))
        ((show m0 (u) = input (u) from rfl)))))))))))))))))))))))))))))
    exact read50

/-- The 27-step proof composes with the already verified exact copy loop. -/
theorem bootstrap_copy {w n : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (input : Nat → BitVec w) (hn : 2 ≤ n) (hs : 128*n+n+1 < 2^w)
    (h0 : (input 0).toNat = n) (hone : (1 : BitVec w).toNat = 1) :
    ∃ m', drive fallback ρ (7*n+16) ⟨0,r,input⟩ = .running ⟨36,r,m'⟩ ∧
      CopyRep m' input n (128*n) (n+2) := by
  have h := bootstrap_rep input hn hs h0 hone
  obtain ⟨m', hm', hr⟩ := copy_ram_rank ρ r (n-2) n (128*n) 4 (bootstrapMemory input) input h (by omega)
  refine ⟨m', ?_, hr⟩
  rw [show 7*n+16 = 27 + (7*(n-2)+3) by omega, drive_add, bootstrap_drive]
  exact hm'

-- Word-length arithmetic, independent of the numerical inputs.
theorem stage_pow_pos (k : Nat) : 0 < 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem stage_pow_mono {a b : Nat} (h : a ≤ b) : 2^a ≤ 2^b := by
  have hh : a + (b-a) = b := by omega
  have hp : 1 ≤ 2^(b-a) := stage_pow_pos _
  calc
    2^a = 2^a * 1 := by simp
    _ ≤ 2^a * 2^(b-a) := Nat.mul_le_mul_left _ hp
    _ = 2^b := by rw [← Nat.pow_add, hh]

theorem stage_n_le_pow (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp := stage_pow_pos n
    rw [Nat.pow_succ]; omega

theorem bootstrap_official_safe (n b : Nat) (hn : 2 ≤ n) (hb : 1 ≤ b) :
    128*n+n+1 < 2^(wordLength n b) := by
  have hw : n+8 ≤ wordLength n b := by unfold wordLength; omega
  have hh := stage_pow_mono hw
  rw [Nat.pow_add, show (2 : Nat)^8 = 256 by decide] at hh
  have hp := stage_n_le_pow n
  omega

theorem bootstrap_official {n : Nat} (x : Instance n) (hn : 2 ≤ n)
    (ρ : Nat → BitVec (wordLength n x.bits)) :
    ∃ m', drive fallback ρ (7*n+16) ⟨0,0,loadWords _ x.input⟩ = .running ⟨36,0,m'⟩ ∧
      CopyRep m' (loadWords _ x.input) n (128*n) (n+2) := by
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  have hs := bootstrap_official_safe n x.bits hn hb
  apply bootstrap_copy ρ 0 _ hn hs
  · change n % 2^(wordLength n x.bits) = n
    exact Nat.mod_eq_of_lt (by omega)
  · change 1 % 2^(wordLength n x.bits) = 1
    exact Nat.mod_eq_of_lt (by omega)

#print axioms stage_write_at
#print axioms stage_write_other
#print axioms bootstrap_drive
#print axioms bootstrap_rep
#print axioms bootstrap_copy
#print axioms stage_pow_pos
#print axioms stage_pow_mono
#print axioms stage_n_le_pow
#print axioms bootstrap_official_safe
#print axioms bootstrap_official

end SpeedrunDraft
