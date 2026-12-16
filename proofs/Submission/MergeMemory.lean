import Submission.MergeState
namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem merge_compare_memory {w : Nat} {m : Nat → BitVec w}
    {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hjl : j < s) (hkr : k < s) :
    let m' := prefixWork75 m
    MergeRep m' a A B s d j k ∧ (m' 17).toNat = a j ∧ (m' 18).toNat = a k+d ∧ MergeFrame m m' (B+j+k) := by
  have hA := h.old_min
  have hB := h.new_min
  have hAe := h.old_end
  have hBe := h.new_end
  have hsep := h.separated
  have hj := h.left_bound
  have hk := h.right_bound
  have hsafej : j < s → a j+d < 2^w := by
    exact (h.shifted_safe j)
  have hsafek : k < s → a k+d < 2^w := by
    exact (h.shifted_safe k)
  let m0 := m
  have hsj := hsafej hjl
  have hsk := hsafek hkr
  have rd1 : m0 (9) = m (9) := by
    rfl
  have rd1n : (m0 (9)).toNat = A := by
    exact ((congrArg BitVec.toNat rd1).trans (h.old_cell))
  have rd2 : m0 (14) = m (14) := by
    rfl
  have rd2n : (m0 (14)).toNat = j := by
    exact ((congrArg BitVec.toNat rd2).trans (h.left_cell))
  let a0 : Nat := 19
  have ha0 : a0 = 19 := by
    exact (rfl)
  let v0 : BitVec w := m0 9 + m0 14
  have hv0 : v0.toNat = A+j := by
    change (m0 9 + m0 14).toNat = _
    rw [scan_nat_add _ _ (by omega), rd1n, rd2n] <;> omega
  let m1 := scanWrite m0 a0 v0
  have rd3 : m1 (19) = v0 := by
    exact (stage_write_at m0 a0 (19) v0 (by rw [ha0] <;> omega))
  have rd3n : (m1 (19)).toNat = A+j := by
    exact ((congrArg BitVec.toNat rd3).trans (hv0))
  have rd4 : m1 (A+j) = m (A+j) := by
    exact (Eq.trans (stage_write_other m0 a0 (A+j) v0 (by rw [ha0] <;> omega))
      ((show m0 (A+j) = m (A+j) from rfl)))
  have rd4n : (m1 (A+j)).toNat = a j := by
    exact ((congrArg BitVec.toNat rd4).trans (h.source j hjl))
  let a1 : Nat := 17
  have ha1 : a1 = 17 := by
    exact (rfl)
  let v1 : BitVec w := m1 (m1 19).toNat
  have hv1 : v1.toNat = a j := by
    change (m1 (m1 19).toNat).toNat = _
    rw [rd3n]
    exact rd4n
  let m2 := scanWrite m1 a1 v1
  have rd5 : m2 (9) = m (9) := by
    exact (Eq.trans (stage_write_other m1 a1 (9) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (9) v0 (by rw [ha0] <;> omega))
      ((show m0 (9) = m (9) from rfl))))
  have rd5n : (m2 (9)).toNat = A := by
    exact ((congrArg BitVec.toNat rd5).trans (h.old_cell))
  have rd6 : m2 (15) = m (15) := by
    exact (Eq.trans (stage_write_other m1 a1 (15) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (15) v0 (by rw [ha0] <;> omega))
      ((show m0 (15) = m (15) from rfl))))
  have rd6n : (m2 (15)).toNat = k := by
    exact ((congrArg BitVec.toNat rd6).trans (h.right_cell))
  let a2 : Nat := 20
  have ha2 : a2 = 20 := by
    exact (rfl)
  let v2 : BitVec w := m2 9 + m2 15
  have hv2 : v2.toNat = A+k := by
    change (m2 9 + m2 15).toNat = _
    rw [scan_nat_add _ _ (by omega), rd5n, rd6n] <;> omega
  let m3 := scanWrite m2 a2 v2
  have rd7 : m3 (20) = v2 := by
    exact (stage_write_at m2 a2 (20) v2 (by rw [ha2] <;> omega))
  have rd7n : (m3 (20)).toNat = A+k := by
    exact ((congrArg BitVec.toNat rd7).trans (hv2))
  have rd8 : m3 (A+k) = m (A+k) := by
    exact (Eq.trans (stage_write_other m2 a2 (A+k) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (A+k) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (A+k) v0 (by rw [ha0] <;> omega))
      ((show m0 (A+k) = m (A+k) from rfl)))))
  have rd8n : (m3 (A+k)).toNat = a k := by
    exact ((congrArg BitVec.toNat rd8).trans (h.source k hkr))
  let a3 : Nat := 18
  have ha3 : a3 = 18 := by
    exact (rfl)
  let v3 : BitVec w := m3 (m3 20).toNat
  have hv3 : v3.toNat = a k := by
    change (m3 (m3 20).toNat).toNat = _
    rw [rd7n]
    exact rd8n
  let m4 := scanWrite m3 a3 v3
  have rd9 : m4 (18) = v3 := by
    exact (stage_write_at m3 a3 (18) v3 (by rw [ha3] <;> omega))
  have rd9n : (m4 (18)).toNat = a k := by
    exact ((congrArg BitVec.toNat rd9).trans (hv3))
  have rd10 : m4 (23) = m (23) := by
    exact (Eq.trans (stage_write_other m3 a3 (23) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (23) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (23) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (23) v0 (by rw [ha0] <;> omega))
      ((show m0 (23) = m (23) from rfl))))))
  have rd10n : (m4 (23)).toNat = d := by
    exact ((congrArg BitVec.toNat rd10).trans (h.delta_cell))
  let a4 : Nat := 18
  have ha4 : a4 = 18 := by
    exact (rfl)
  let v4 : BitVec w := m4 18 + m4 23
  have hv4 : v4.toNat = a k+d := by
    change (m4 18 + m4 23).toNat = _
    rw [scan_nat_add _ _ (by omega), rd9n, rd10n] <;> omega
  let m5 := scanWrite m4 a4 v4
  have rd11 : m5 (1) = m (1) := by
    exact (Eq.trans (stage_write_other m4 a4 (1) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (1) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (1) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (1) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (1) v0 (by rw [ha0] <;> omega))
      ((show m0 (1) = m (1) from rfl)))))))
  have rd11n : (m5 (1)).toNat = 0 := by
    exact ((congrArg BitVec.toNat rd11).trans (h.zero_cell))
  have rd12 : m5 (2) = m (2) := by
    exact (Eq.trans (stage_write_other m4 a4 (2) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (2) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = m (2) from rfl)))))))
  have rd12n : (m5 (2)).toNat = 1 := by
    exact ((congrArg BitVec.toNat rd12).trans (h.one_cell))
  have rd13 : m5 (9) = m (9) := by
    exact (Eq.trans (stage_write_other m4 a4 (9) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (9) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (9) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (9) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (9) v0 (by rw [ha0] <;> omega))
      ((show m0 (9) = m (9) from rfl)))))))
  have rd13n : (m5 (9)).toNat = A := by
    exact ((congrArg BitVec.toNat rd13).trans (h.old_cell))
  have rd14 : m5 (10) = m (10) := by
    exact (Eq.trans (stage_write_other m4 a4 (10) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (10) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (10) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (10) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (10) v0 (by rw [ha0] <;> omega))
      ((show m0 (10) = m (10) from rfl)))))))
  have rd14n : (m5 (10)).toNat = B := by
    exact ((congrArg BitVec.toNat rd14).trans (h.new_cell))
  have rd15 : m5 (11) = m (11) := by
    exact (Eq.trans (stage_write_other m4 a4 (11) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (11) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (11) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (11) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (11) v0 (by rw [ha0] <;> omega))
      ((show m0 (11) = m (11) from rfl)))))))
  have rd15n : (m5 (11)).toNat = s := by
    exact ((congrArg BitVec.toNat rd15).trans (h.size_cell))
  have rd16 : m5 (14) = m (14) := by
    exact (Eq.trans (stage_write_other m4 a4 (14) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (14) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (14) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (14) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (14) v0 (by rw [ha0] <;> omega))
      ((show m0 (14) = m (14) from rfl)))))))
  have rd16n : (m5 (14)).toNat = j := by
    exact ((congrArg BitVec.toNat rd16).trans (h.left_cell))
  have rd17 : m5 (15) = m (15) := by
    exact (Eq.trans (stage_write_other m4 a4 (15) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (15) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (15) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (15) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (15) v0 (by rw [ha0] <;> omega))
      ((show m0 (15) = m (15) from rfl)))))))
  have rd17n : (m5 (15)).toNat = k := by
    exact ((congrArg BitVec.toNat rd17).trans (h.right_cell))
  have rd18 : m5 (21) = m (21) := by
    exact (Eq.trans (stage_write_other m4 a4 (21) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (21) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (21) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (21) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (21) v0 (by rw [ha0] <;> omega))
      ((show m0 (21) = m (21) from rfl)))))))
  have rd18n : (m5 (21)).toNat = B+j+k := by
    exact ((congrArg BitVec.toNat rd18).trans (h.out_cell))
  have rd19 : m5 (23) = m (23) := by
    exact (Eq.trans (stage_write_other m4 a4 (23) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (23) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (23) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (23) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (23) v0 (by rw [ha0] <;> omega))
      ((show m0 (23) = m (23) from rfl)))))))
  have rd19n : (m5 (23)).toNat = d := by
    exact ((congrArg BitVec.toNat rd19).trans (h.delta_cell))
  have rd20 : m5 (17) = v1 := by
    exact (Eq.trans (stage_write_other m4 a4 (17) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (17) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (17) v2 (by rw [ha2] <;> omega))
      (stage_write_at m1 a1 (17) v1 (by rw [ha1] <;> omega)))))
  have rd20n : (m5 (17)).toNat = a j := by
    exact ((congrArg BitVec.toNat rd20).trans (hv1))
  have rd21 : m5 (18) = v4 := by
    exact (stage_write_at m4 a4 (18) v4 (by rw [ha4] <;> omega))
  have rd21n : (m5 (18)).toNat = a k+d := by
    exact ((congrArg BitVec.toNat rd21).trans (hv4))
  have hf : MergeFrame m m5 (B+j+k) := by
    intro q hq
    exact (Eq.trans (stage_write_other m4 a4 q v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 q v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 q v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 q v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 q v0 (by rw [ha0] <;> omega))
      ((show m0 q = m q from rfl)))))))
  change MergeRep m5 a A B s d j k ∧ (m5 17).toNat = a j ∧ (m5 18).toNat = a k+d ∧ MergeFrame m m5 (B+j+k)
  refine ⟨?_, rd20n, rd21n, hf⟩
  refine ⟨hA, hB, hAe, hBe, hsep, h.shifted_safe, by omega, by omega, rd11n, rd12n, rd13n, rd14n, rd15n, rd16n, rd17n, ?_, rd19n, ?_⟩
  · rw [rd18n] <;> omega
  · intro u hu
    rw [hf (A+u) (by omega)]
    exact h.source u hu

theorem merge_left_memory {w : Nat} {m : Nat → BitVec w}
    {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hjl : j < s) :
    let m' := prefixWork92 (prefixWork82 m)
    MergeRep m' a A B s d (j+1) k ∧ (m' (B+j+k)).toNat = a j ∧ MergeFrame m m' (B+j+k) := by
  have hA := h.old_min
  have hB := h.new_min
  have hAe := h.old_end
  have hBe := h.new_end
  have hsep := h.separated
  have hj := h.left_bound
  have hk := h.right_bound
  have hsafej : j < s → a j+d < 2^w := by
    exact (h.shifted_safe j)
  have hsafek : k < s → a k+d < 2^w := by
    exact (h.shifted_safe k)
  let m0 := m
  have hsj := hsafej hjl
  have rd1 : m0 (9) = m (9) := by
    rfl
  have rd1n : (m0 (9)).toNat = A := by
    exact ((congrArg BitVec.toNat rd1).trans (h.old_cell))
  have rd2 : m0 (14) = m (14) := by
    rfl
  have rd2n : (m0 (14)).toNat = j := by
    exact ((congrArg BitVec.toNat rd2).trans (h.left_cell))
  let a0 : Nat := 19
  have ha0 : a0 = 19 := by
    exact (rfl)
  let v0 : BitVec w := m0 9 + m0 14
  have hv0 : v0.toNat = A+j := by
    change (m0 9 + m0 14).toNat = _
    rw [scan_nat_add _ _ (by omega), rd1n, rd2n] <;> omega
  let m1 := scanWrite m0 a0 v0
  have rd3 : m1 (19) = v0 := by
    exact (stage_write_at m0 a0 (19) v0 (by rw [ha0] <;> omega))
  have rd3n : (m1 (19)).toNat = A+j := by
    exact ((congrArg BitVec.toNat rd3).trans (hv0))
  have rd4 : m1 (A+j) = m (A+j) := by
    exact (Eq.trans (stage_write_other m0 a0 (A+j) v0 (by rw [ha0] <;> omega))
      ((show m0 (A+j) = m (A+j) from rfl)))
  have rd4n : (m1 (A+j)).toNat = a j := by
    exact ((congrArg BitVec.toNat rd4).trans (h.source j hjl))
  let a1 : Nat := 29
  have ha1 : a1 = 29 := by
    exact (rfl)
  let v1 : BitVec w := m1 (m1 19).toNat
  have hv1 : v1.toNat = a j := by
    change (m1 (m1 19).toNat).toNat = _
    rw [rd3n]
    exact rd4n
  let m2 := scanWrite m1 a1 v1
  have rd5 : m2 (21) = m (21) := by
    exact (Eq.trans (stage_write_other m1 a1 (21) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (21) v0 (by rw [ha0] <;> omega))
      ((show m0 (21) = m (21) from rfl))))
  have rd5n : (m2 (21)).toNat = B+j+k := by
    exact ((congrArg BitVec.toNat rd5).trans (h.out_cell))
  have rd6 : m2 (29) = v1 := by
    exact (stage_write_at m1 a1 (29) v1 (by rw [ha1] <;> omega))
  have rd6n : (m2 (29)).toNat = a j := by
    exact ((congrArg BitVec.toNat rd6).trans (hv1))
  let a2 : Nat := (m2 21).toNat
  have ha2 : a2 = B+j+k := by
    exact (rd5n)
  let v2 : BitVec w := m2 29
  have hv2 : v2.toNat = a j := by
    exact (rd6n)
  let m3 := scanWrite m2 a2 v2
  have rd7 : m3 (14) = m (14) := by
    exact (Eq.trans (stage_write_other m2 a2 (14) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (14) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (14) v0 (by rw [ha0] <;> omega))
      ((show m0 (14) = m (14) from rfl)))))
  have rd7n : (m3 (14)).toNat = j := by
    exact ((congrArg BitVec.toNat rd7).trans (h.left_cell))
  have rd8 : m3 (2) = m (2) := by
    exact (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = m (2) from rfl)))))
  have rd8n : (m3 (2)).toNat = 1 := by
    exact ((congrArg BitVec.toNat rd8).trans (h.one_cell))
  let a3 : Nat := 14
  have ha3 : a3 = 14 := by
    exact (rfl)
  let v3 : BitVec w := m3 14 + m3 2
  have hv3 : v3.toNat = j+1 := by
    change (m3 14 + m3 2).toNat = _
    rw [scan_nat_add _ _ (by omega), rd7n, rd8n] <;> omega
  let m4 := scanWrite m3 a3 v3
  have rd9 : m4 (21) = m (21) := by
    exact (Eq.trans (stage_write_other m3 a3 (21) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (21) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (21) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (21) v0 (by rw [ha0] <;> omega))
      ((show m0 (21) = m (21) from rfl))))))
  have rd9n : (m4 (21)).toNat = B+j+k := by
    exact ((congrArg BitVec.toNat rd9).trans (h.out_cell))
  have rd10 : m4 (2) = m (2) := by
    exact (Eq.trans (stage_write_other m3 a3 (2) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = m (2) from rfl))))))
  have rd10n : (m4 (2)).toNat = 1 := by
    exact ((congrArg BitVec.toNat rd10).trans (h.one_cell))
  let a4 : Nat := 21
  have ha4 : a4 = 21 := by
    exact (rfl)
  let v4 : BitVec w := m4 21 + m4 2
  have hv4 : v4.toNat = B+j+k+1 := by
    change (m4 21 + m4 2).toNat = _
    rw [scan_nat_add _ _ (by omega), rd9n, rd10n] <;> omega
  let m5 := scanWrite m4 a4 v4
  have rd11 : m5 (1) = m (1) := by
    exact (Eq.trans (stage_write_other m4 a4 (1) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (1) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (1) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (1) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (1) v0 (by rw [ha0] <;> omega))
      ((show m0 (1) = m (1) from rfl)))))))
  have rd11n : (m5 (1)).toNat = 0 := by
    exact ((congrArg BitVec.toNat rd11).trans (h.zero_cell))
  have rd12 : m5 (2) = m (2) := by
    exact (Eq.trans (stage_write_other m4 a4 (2) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (2) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = m (2) from rfl)))))))
  have rd12n : (m5 (2)).toNat = 1 := by
    exact ((congrArg BitVec.toNat rd12).trans (h.one_cell))
  have rd13 : m5 (9) = m (9) := by
    exact (Eq.trans (stage_write_other m4 a4 (9) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (9) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (9) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (9) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (9) v0 (by rw [ha0] <;> omega))
      ((show m0 (9) = m (9) from rfl)))))))
  have rd13n : (m5 (9)).toNat = A := by
    exact ((congrArg BitVec.toNat rd13).trans (h.old_cell))
  have rd14 : m5 (10) = m (10) := by
    exact (Eq.trans (stage_write_other m4 a4 (10) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (10) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (10) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (10) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (10) v0 (by rw [ha0] <;> omega))
      ((show m0 (10) = m (10) from rfl)))))))
  have rd14n : (m5 (10)).toNat = B := by
    exact ((congrArg BitVec.toNat rd14).trans (h.new_cell))
  have rd15 : m5 (11) = m (11) := by
    exact (Eq.trans (stage_write_other m4 a4 (11) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (11) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (11) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (11) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (11) v0 (by rw [ha0] <;> omega))
      ((show m0 (11) = m (11) from rfl)))))))
  have rd15n : (m5 (11)).toNat = s := by
    exact ((congrArg BitVec.toNat rd15).trans (h.size_cell))
  have rd16 : m5 (14) = v3 := by
    exact (Eq.trans (stage_write_other m4 a4 (14) v4 (by rw [ha4] <;> omega))
      (stage_write_at m3 a3 (14) v3 (by rw [ha3] <;> omega)))
  have rd16n : (m5 (14)).toNat = j+1 := by
    exact ((congrArg BitVec.toNat rd16).trans (hv3))
  have rd17 : m5 (15) = m (15) := by
    exact (Eq.trans (stage_write_other m4 a4 (15) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (15) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (15) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (15) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (15) v0 (by rw [ha0] <;> omega))
      ((show m0 (15) = m (15) from rfl)))))))
  have rd17n : (m5 (15)).toNat = k := by
    exact ((congrArg BitVec.toNat rd17).trans (h.right_cell))
  have rd18 : m5 (21) = v4 := by
    exact (stage_write_at m4 a4 (21) v4 (by rw [ha4] <;> omega))
  have rd18n : (m5 (21)).toNat = B+j+k+1 := by
    exact ((congrArg BitVec.toNat rd18).trans (hv4))
  have rd19 : m5 (23) = m (23) := by
    exact (Eq.trans (stage_write_other m4 a4 (23) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (23) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (23) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (23) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (23) v0 (by rw [ha0] <;> omega))
      ((show m0 (23) = m (23) from rfl)))))))
  have rd19n : (m5 (23)).toNat = d := by
    exact ((congrArg BitVec.toNat rd19).trans (h.delta_cell))
  have rd20 : m5 (B+j+k) = v2 := by
    exact (Eq.trans (stage_write_other m4 a4 (B+j+k) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (B+j+k) v3 (by rw [ha3] <;> omega))
      (stage_write_at m2 a2 (B+j+k) v2 (by rw [ha2] <;> omega))))
  have rd20n : (m5 (B+j+k)).toNat = a j := by
    exact ((congrArg BitVec.toNat rd20).trans (hv2))
  have hf : MergeFrame m m5 (B+j+k) := by
    intro q hq
    exact (Eq.trans (stage_write_other m4 a4 q v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 q v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 q v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 q v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 q v0 (by rw [ha0] <;> omega))
      ((show m0 q = m q from rfl)))))))
  change MergeRep m5 a A B s d (j+1) k ∧ (m5 (B+j+k)).toNat = a j ∧ MergeFrame m m5 (B+j+k)
  refine ⟨?_, rd20n, hf⟩
  refine ⟨hA, hB, hAe, hBe, hsep, h.shifted_safe, by omega, by omega, rd11n, rd12n, rd13n, rd14n, rd15n, rd16n, rd17n, ?_, rd19n, ?_⟩
  · rw [rd18n] <;> omega
  · intro u hu
    rw [hf (A+u) (by omega)]
    exact h.source u hu

theorem merge_right_memory {w : Nat} {m : Nat → BitVec w}
    {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hkr : k < s) :
    let m' := prefixWork92 (prefixWork87 m)
    MergeRep m' a A B s d j (k+1) ∧ (m' (B+j+k)).toNat = a k+d ∧ MergeFrame m m' (B+j+k) := by
  have hA := h.old_min
  have hB := h.new_min
  have hAe := h.old_end
  have hBe := h.new_end
  have hsep := h.separated
  have hj := h.left_bound
  have hk := h.right_bound
  have hsafej : j < s → a j+d < 2^w := by
    exact (h.shifted_safe j)
  have hsafek : k < s → a k+d < 2^w := by
    exact (h.shifted_safe k)
  let m0 := m
  have hsk := hsafek hkr
  have rd1 : m0 (9) = m (9) := by
    rfl
  have rd1n : (m0 (9)).toNat = A := by
    exact ((congrArg BitVec.toNat rd1).trans (h.old_cell))
  have rd2 : m0 (15) = m (15) := by
    rfl
  have rd2n : (m0 (15)).toNat = k := by
    exact ((congrArg BitVec.toNat rd2).trans (h.right_cell))
  let a0 : Nat := 20
  have ha0 : a0 = 20 := by
    exact (rfl)
  let v0 : BitVec w := m0 9 + m0 15
  have hv0 : v0.toNat = A+k := by
    change (m0 9 + m0 15).toNat = _
    rw [scan_nat_add _ _ (by omega), rd1n, rd2n] <;> omega
  let m1 := scanWrite m0 a0 v0
  have rd3 : m1 (20) = v0 := by
    exact (stage_write_at m0 a0 (20) v0 (by rw [ha0] <;> omega))
  have rd3n : (m1 (20)).toNat = A+k := by
    exact ((congrArg BitVec.toNat rd3).trans (hv0))
  have rd4 : m1 (A+k) = m (A+k) := by
    exact (Eq.trans (stage_write_other m0 a0 (A+k) v0 (by rw [ha0] <;> omega))
      ((show m0 (A+k) = m (A+k) from rfl)))
  have rd4n : (m1 (A+k)).toNat = a k := by
    exact ((congrArg BitVec.toNat rd4).trans (h.source k hkr))
  let a1 : Nat := 29
  have ha1 : a1 = 29 := by
    exact (rfl)
  let v1 : BitVec w := m1 (m1 20).toNat
  have hv1 : v1.toNat = a k := by
    change (m1 (m1 20).toNat).toNat = _
    rw [rd3n]
    exact rd4n
  let m2 := scanWrite m1 a1 v1
  have rd5 : m2 (29) = v1 := by
    exact (stage_write_at m1 a1 (29) v1 (by rw [ha1] <;> omega))
  have rd5n : (m2 (29)).toNat = a k := by
    exact ((congrArg BitVec.toNat rd5).trans (hv1))
  have rd6 : m2 (23) = m (23) := by
    exact (Eq.trans (stage_write_other m1 a1 (23) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (23) v0 (by rw [ha0] <;> omega))
      ((show m0 (23) = m (23) from rfl))))
  have rd6n : (m2 (23)).toNat = d := by
    exact ((congrArg BitVec.toNat rd6).trans (h.delta_cell))
  let a2 : Nat := 29
  have ha2 : a2 = 29 := by
    exact (rfl)
  let v2 : BitVec w := m2 29 + m2 23
  have hv2 : v2.toNat = a k+d := by
    change (m2 29 + m2 23).toNat = _
    rw [scan_nat_add _ _ (by omega), rd5n, rd6n] <;> omega
  let m3 := scanWrite m2 a2 v2
  have rd7 : m3 (21) = m (21) := by
    exact (Eq.trans (stage_write_other m2 a2 (21) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (21) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (21) v0 (by rw [ha0] <;> omega))
      ((show m0 (21) = m (21) from rfl)))))
  have rd7n : (m3 (21)).toNat = B+j+k := by
    exact ((congrArg BitVec.toNat rd7).trans (h.out_cell))
  have rd8 : m3 (29) = v2 := by
    exact (stage_write_at m2 a2 (29) v2 (by rw [ha2] <;> omega))
  have rd8n : (m3 (29)).toNat = a k+d := by
    exact ((congrArg BitVec.toNat rd8).trans (hv2))
  let a3 : Nat := (m3 21).toNat
  have ha3 : a3 = B+j+k := by
    exact (rd7n)
  let v3 : BitVec w := m3 29
  have hv3 : v3.toNat = a k+d := by
    exact (rd8n)
  let m4 := scanWrite m3 a3 v3
  have rd9 : m4 (15) = m (15) := by
    exact (Eq.trans (stage_write_other m3 a3 (15) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (15) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (15) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (15) v0 (by rw [ha0] <;> omega))
      ((show m0 (15) = m (15) from rfl))))))
  have rd9n : (m4 (15)).toNat = k := by
    exact ((congrArg BitVec.toNat rd9).trans (h.right_cell))
  have rd10 : m4 (2) = m (2) := by
    exact (Eq.trans (stage_write_other m3 a3 (2) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = m (2) from rfl))))))
  have rd10n : (m4 (2)).toNat = 1 := by
    exact ((congrArg BitVec.toNat rd10).trans (h.one_cell))
  let a4 : Nat := 15
  have ha4 : a4 = 15 := by
    exact (rfl)
  let v4 : BitVec w := m4 15 + m4 2
  have hv4 : v4.toNat = k+1 := by
    change (m4 15 + m4 2).toNat = _
    rw [scan_nat_add _ _ (by omega), rd9n, rd10n] <;> omega
  let m5 := scanWrite m4 a4 v4
  have rd11 : m5 (21) = m (21) := by
    exact (Eq.trans (stage_write_other m4 a4 (21) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (21) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (21) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (21) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (21) v0 (by rw [ha0] <;> omega))
      ((show m0 (21) = m (21) from rfl)))))))
  have rd11n : (m5 (21)).toNat = B+j+k := by
    exact ((congrArg BitVec.toNat rd11).trans (h.out_cell))
  have rd12 : m5 (2) = m (2) := by
    exact (Eq.trans (stage_write_other m4 a4 (2) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (2) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = m (2) from rfl)))))))
  have rd12n : (m5 (2)).toNat = 1 := by
    exact ((congrArg BitVec.toNat rd12).trans (h.one_cell))
  let a5 : Nat := 21
  have ha5 : a5 = 21 := by
    exact (rfl)
  let v5 : BitVec w := m5 21 + m5 2
  have hv5 : v5.toNat = B+j+k+1 := by
    change (m5 21 + m5 2).toNat = _
    rw [scan_nat_add _ _ (by omega), rd11n, rd12n] <;> omega
  let m6 := scanWrite m5 a5 v5
  have rd13 : m6 (1) = m (1) := by
    exact (Eq.trans (stage_write_other m5 a5 (1) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (1) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (1) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (1) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (1) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (1) v0 (by rw [ha0] <;> omega))
      ((show m0 (1) = m (1) from rfl))))))))
  have rd13n : (m6 (1)).toNat = 0 := by
    exact ((congrArg BitVec.toNat rd13).trans (h.zero_cell))
  have rd14 : m6 (2) = m (2) := by
    exact (Eq.trans (stage_write_other m5 a5 (2) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (2) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (2) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (2) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (2) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (2) v0 (by rw [ha0] <;> omega))
      ((show m0 (2) = m (2) from rfl))))))))
  have rd14n : (m6 (2)).toNat = 1 := by
    exact ((congrArg BitVec.toNat rd14).trans (h.one_cell))
  have rd15 : m6 (9) = m (9) := by
    exact (Eq.trans (stage_write_other m5 a5 (9) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (9) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (9) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (9) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (9) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (9) v0 (by rw [ha0] <;> omega))
      ((show m0 (9) = m (9) from rfl))))))))
  have rd15n : (m6 (9)).toNat = A := by
    exact ((congrArg BitVec.toNat rd15).trans (h.old_cell))
  have rd16 : m6 (10) = m (10) := by
    exact (Eq.trans (stage_write_other m5 a5 (10) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (10) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (10) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (10) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (10) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (10) v0 (by rw [ha0] <;> omega))
      ((show m0 (10) = m (10) from rfl))))))))
  have rd16n : (m6 (10)).toNat = B := by
    exact ((congrArg BitVec.toNat rd16).trans (h.new_cell))
  have rd17 : m6 (11) = m (11) := by
    exact (Eq.trans (stage_write_other m5 a5 (11) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (11) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (11) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (11) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (11) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (11) v0 (by rw [ha0] <;> omega))
      ((show m0 (11) = m (11) from rfl))))))))
  have rd17n : (m6 (11)).toNat = s := by
    exact ((congrArg BitVec.toNat rd17).trans (h.size_cell))
  have rd18 : m6 (14) = m (14) := by
    exact (Eq.trans (stage_write_other m5 a5 (14) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (14) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (14) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (14) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (14) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (14) v0 (by rw [ha0] <;> omega))
      ((show m0 (14) = m (14) from rfl))))))))
  have rd18n : (m6 (14)).toNat = j := by
    exact ((congrArg BitVec.toNat rd18).trans (h.left_cell))
  have rd19 : m6 (15) = v4 := by
    exact (Eq.trans (stage_write_other m5 a5 (15) v5 (by rw [ha5] <;> omega))
      (stage_write_at m4 a4 (15) v4 (by rw [ha4] <;> omega)))
  have rd19n : (m6 (15)).toNat = k+1 := by
    exact ((congrArg BitVec.toNat rd19).trans (hv4))
  have rd20 : m6 (21) = v5 := by
    exact (stage_write_at m5 a5 (21) v5 (by rw [ha5] <;> omega))
  have rd20n : (m6 (21)).toNat = B+j+k+1 := by
    exact ((congrArg BitVec.toNat rd20).trans (hv5))
  have rd21 : m6 (23) = m (23) := by
    exact (Eq.trans (stage_write_other m5 a5 (23) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (23) v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 (23) v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 (23) v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 (23) v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 (23) v0 (by rw [ha0] <;> omega))
      ((show m0 (23) = m (23) from rfl))))))))
  have rd21n : (m6 (23)).toNat = d := by
    exact ((congrArg BitVec.toNat rd21).trans (h.delta_cell))
  have rd22 : m6 (B+j+k) = v3 := by
    exact (Eq.trans (stage_write_other m5 a5 (B+j+k) v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 (B+j+k) v4 (by rw [ha4] <;> omega))
      (stage_write_at m3 a3 (B+j+k) v3 (by rw [ha3] <;> omega))))
  have rd22n : (m6 (B+j+k)).toNat = a k+d := by
    exact ((congrArg BitVec.toNat rd22).trans (hv3))
  have hf : MergeFrame m m6 (B+j+k) := by
    intro q hq
    exact (Eq.trans (stage_write_other m5 a5 q v5 (by rw [ha5] <;> omega))
      (Eq.trans (stage_write_other m4 a4 q v4 (by rw [ha4] <;> omega))
      (Eq.trans (stage_write_other m3 a3 q v3 (by rw [ha3] <;> omega))
      (Eq.trans (stage_write_other m2 a2 q v2 (by rw [ha2] <;> omega))
      (Eq.trans (stage_write_other m1 a1 q v1 (by rw [ha1] <;> omega))
      (Eq.trans (stage_write_other m0 a0 q v0 (by rw [ha0] <;> omega))
      ((show m0 q = m q from rfl))))))))
  change MergeRep m6 a A B s d j (k+1) ∧ (m6 (B+j+k)).toNat = a k+d ∧ MergeFrame m m6 (B+j+k)
  refine ⟨?_, rd22n, hf⟩
  refine ⟨hA, hB, hAe, hBe, hsep, h.shifted_safe, by omega, by omega, rd13n, rd14n, rd15n, rd16n, rd17n, rd18n, rd19n, ?_, rd21n, ?_⟩
  · rw [rd20n] <;> omega
  · intro u hu
    rw [hf (A+u) (by omega)]
    exact h.source u hu

#print axioms merge_compare_memory
#print axioms merge_left_memory
#print axioms merge_right_memory
end SpeedrunDraft
