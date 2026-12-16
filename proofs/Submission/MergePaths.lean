import Submission.MergeMemory
namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def mergePC (right : Bool) : Nat := if right then 116 else 70
def mergeExit (right : Bool) : Nat := if right then 140 else 94

-- The match is reduced once in this lemma, before another cutpoint is used.
private theorem merge_drive_next {w : Nat} (ρ : Nat → BitVec w)
    (k t : Nat) (s s' : Config w)
    (h : drive fallback ρ k s = .running s') :
    drive fallback ρ (k+t) s = drive fallback ρ t s' := by
  rw [drive_add, h] <;> rfl

theorem merge_uncond {w : Nat} {m : Nat → BitVec w} {a : Nat → Nat}
    {A B s d j k : Nat} (h : MergeRep m a A B s d j k) : m 1 < m 2 := by
  rw [BitVec.lt_def, h.zero_cell, h.one_cell]
  decide

theorem merge_path_exit {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (right : Bool) {m : Nat → BitVec w} {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hj : j = s) (hk : k = s) :
    drive fallback ρ 3 ⟨mergePC right,r,m⟩ = .running ⟨mergeExit right,r,m⟩ := by
  have hl : ¬ m 14 < m 11 := by rw [BitVec.lt_def, h.left_cell, h.size_cell]; omega
  have hr : ¬ m 15 < m 11 := by rw [BitVec.lt_def, h.right_cell, h.size_cell]; omega
  have hun := merge_uncond h
  cases right
  ·
    change drive fallback ρ 3 ⟨70,r,m⟩ = .running ⟨94,r,m⟩
    have hstep0 : drive fallback ρ 1 ⟨70,r,m⟩ = .running ⟨71,r,m⟩ := by
      simpa only [if_neg hl] using (prefix_at_70_71 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨71,r,m⟩ = .running ⟨72,r,m⟩ := by
      simpa only [if_neg hr] using (prefix_at_71_72 ρ r (m))
    have hstep2 : drive fallback ρ 1 ⟨72,r,m⟩ = .running ⟨94,r,m⟩ := by
      simpa only [if_pos hun] using (prefix_at_72_73 ρ r (m))
    calc
      drive fallback ρ 3 ⟨70,r,m⟩ = drive fallback ρ 2 ⟨71,r,m⟩ :=
        merge_drive_next ρ 1 2 ⟨70,r,m⟩ ⟨71,r,m⟩ hstep0
      _ = drive fallback ρ 1 ⟨72,r,m⟩ :=
        merge_drive_next ρ 1 1 ⟨71,r,m⟩ ⟨72,r,m⟩ hstep1
      _ = .running ⟨94,r,m⟩ := hstep2
  ·
    change drive fallback ρ 3 ⟨116,r,m⟩ = .running ⟨140,r,m⟩
    have hstep0 : drive fallback ρ 1 ⟨116,r,m⟩ = .running ⟨117,r,m⟩ := by
      simpa only [if_neg hl] using (prefix_at_116_117 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨117,r,m⟩ = .running ⟨118,r,m⟩ := by
      simpa only [if_neg hr] using (prefix_at_117_118 ρ r (m))
    have hstep2 : drive fallback ρ 1 ⟨118,r,m⟩ = .running ⟨140,r,m⟩ := by
      simpa only [if_pos hun] using (prefix_at_118_119 ρ r (m))
    calc
      drive fallback ρ 3 ⟨116,r,m⟩ = drive fallback ρ 2 ⟨117,r,m⟩ :=
        merge_drive_next ρ 1 2 ⟨116,r,m⟩ ⟨117,r,m⟩ hstep0
      _ = drive fallback ρ 1 ⟨118,r,m⟩ :=
        merge_drive_next ρ 1 1 ⟨117,r,m⟩ ⟨118,r,m⟩ hstep1
      _ = .running ⟨140,r,m⟩ := hstep2

theorem merge_path_left_only {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (right : Bool) {m : Nat → BitVec w} {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hj : j < s) (hk : k = s) :
    let m' := prefixWork92 (prefixWork82 m)
    drive fallback ρ 10 ⟨mergePC right,r,m⟩ = .running ⟨mergePC right,r,m'⟩ ∧
    MergeRep m' a A B s d (j+1) k ∧
    (m' (B+j+k)).toNat = a j ∧ MergeFrame m m' (B+j+k) := by
  have hl : m 14 < m 11 := by rw [BitVec.lt_def, h.left_cell, h.size_cell]; omega
  have hr : ¬ m 15 < m 11 := by rw [BitVec.lt_def, h.right_cell, h.size_cell]; omega
  have hun := merge_uncond h
  obtain ⟨hp, hv, hf⟩ := merge_left_memory h hj
  have hfinalun := merge_uncond hp
  have hpostun : prefixWork82 m 1 < prefixWork82 m 2 := hfinalun
  refine ⟨?_, hp, hv, hf⟩
  cases right
  ·
    change drive fallback ρ 10 ⟨70,r,m⟩ = .running ⟨70,r,prefixWork92 (prefixWork82 m)⟩
    have hstep0 : drive fallback ρ 1 ⟨70,r,m⟩ = .running ⟨73,r,m⟩ := by
      simpa only [if_pos hl] using (prefix_at_70_71 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨73,r,m⟩ = .running ⟨74,r,m⟩ := by
      simpa only [if_neg hr] using (prefix_at_73_74 ρ r (m))
    have hstep2 : drive fallback ρ 1 ⟨74,r,m⟩ = .running ⟨82,r,m⟩ := by
      simpa only [if_pos hun] using (prefix_at_74_75 ρ r (m))
    have hstep3 : drive fallback ρ 4 ⟨82,r,m⟩ = .running ⟨86,r,prefixWork82 (m)⟩ := by
      exact prefix_at_82_86 ρ r (m)
    have hstep4 : drive fallback ρ 1 ⟨86,r,prefixWork82 (m)⟩ = .running ⟨92,r,prefixWork82 (m)⟩ := by
      simpa only [if_pos hpostun] using (prefix_at_86_87 ρ r (prefixWork82 (m)))
    have hstep5 : drive fallback ρ 1 ⟨92,r,prefixWork82 (m)⟩ = .running ⟨93,r,prefixWork92 (prefixWork82 (m))⟩ := by
      exact prefix_at_92_93 ρ r (prefixWork82 (m))
    have hstep6 : drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork82 (m))⟩ = .running ⟨70,r,prefixWork92 (prefixWork82 (m))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_93_94 ρ r (prefixWork92 (prefixWork82 (m))))
    calc
      drive fallback ρ 10 ⟨70,r,m⟩ = drive fallback ρ 9 ⟨73,r,m⟩ :=
        merge_drive_next ρ 1 9 ⟨70,r,m⟩ ⟨73,r,m⟩ hstep0
      _ = drive fallback ρ 8 ⟨74,r,m⟩ :=
        merge_drive_next ρ 1 8 ⟨73,r,m⟩ ⟨74,r,m⟩ hstep1
      _ = drive fallback ρ 7 ⟨82,r,m⟩ :=
        merge_drive_next ρ 1 7 ⟨74,r,m⟩ ⟨82,r,m⟩ hstep2
      _ = drive fallback ρ 3 ⟨86,r,prefixWork82 (m)⟩ :=
        merge_drive_next ρ 4 3 ⟨82,r,m⟩ ⟨86,r,prefixWork82 (m)⟩ hstep3
      _ = drive fallback ρ 2 ⟨92,r,prefixWork82 (m)⟩ :=
        merge_drive_next ρ 1 2 ⟨86,r,prefixWork82 (m)⟩ ⟨92,r,prefixWork82 (m)⟩ hstep4
      _ = drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork82 (m))⟩ :=
        merge_drive_next ρ 1 1 ⟨92,r,prefixWork82 (m)⟩ ⟨93,r,prefixWork92 (prefixWork82 (m))⟩ hstep5
      _ = .running ⟨70,r,prefixWork92 (prefixWork82 (m))⟩ := hstep6
  ·
    change drive fallback ρ 10 ⟨116,r,m⟩ = .running ⟨116,r,prefixWork92 (prefixWork82 m)⟩
    have hstep0 : drive fallback ρ 1 ⟨116,r,m⟩ = .running ⟨119,r,m⟩ := by
      simpa only [if_pos hl] using (prefix_at_116_117 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨119,r,m⟩ = .running ⟨120,r,m⟩ := by
      simpa only [if_neg hr] using (prefix_at_119_120 ρ r (m))
    have hstep2 : drive fallback ρ 1 ⟨120,r,m⟩ = .running ⟨128,r,m⟩ := by
      simpa only [if_pos hun] using (prefix_at_120_121 ρ r (m))
    have hstep3 : drive fallback ρ 4 ⟨128,r,m⟩ = .running ⟨132,r,prefixWork82 (m)⟩ := by
      exact prefix_at_128_132 ρ r (m)
    have hstep4 : drive fallback ρ 1 ⟨132,r,prefixWork82 (m)⟩ = .running ⟨138,r,prefixWork82 (m)⟩ := by
      simpa only [if_pos hpostun] using (prefix_at_132_133 ρ r (prefixWork82 (m)))
    have hstep5 : drive fallback ρ 1 ⟨138,r,prefixWork82 (m)⟩ = .running ⟨139,r,prefixWork92 (prefixWork82 (m))⟩ := by
      exact prefix_at_138_139 ρ r (prefixWork82 (m))
    have hstep6 : drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork82 (m))⟩ = .running ⟨116,r,prefixWork92 (prefixWork82 (m))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_139_140 ρ r (prefixWork92 (prefixWork82 (m))))
    calc
      drive fallback ρ 10 ⟨116,r,m⟩ = drive fallback ρ 9 ⟨119,r,m⟩ :=
        merge_drive_next ρ 1 9 ⟨116,r,m⟩ ⟨119,r,m⟩ hstep0
      _ = drive fallback ρ 8 ⟨120,r,m⟩ :=
        merge_drive_next ρ 1 8 ⟨119,r,m⟩ ⟨120,r,m⟩ hstep1
      _ = drive fallback ρ 7 ⟨128,r,m⟩ :=
        merge_drive_next ρ 1 7 ⟨120,r,m⟩ ⟨128,r,m⟩ hstep2
      _ = drive fallback ρ 3 ⟨132,r,prefixWork82 (m)⟩ :=
        merge_drive_next ρ 4 3 ⟨128,r,m⟩ ⟨132,r,prefixWork82 (m)⟩ hstep3
      _ = drive fallback ρ 2 ⟨138,r,prefixWork82 (m)⟩ :=
        merge_drive_next ρ 1 2 ⟨132,r,prefixWork82 (m)⟩ ⟨138,r,prefixWork82 (m)⟩ hstep4
      _ = drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork82 (m))⟩ :=
        merge_drive_next ρ 1 1 ⟨138,r,prefixWork82 (m)⟩ ⟨139,r,prefixWork92 (prefixWork82 (m))⟩ hstep5
      _ = .running ⟨116,r,prefixWork92 (prefixWork82 (m))⟩ := hstep6

theorem merge_path_right_only {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (right : Bool) {m : Nat → BitVec w} {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hj : j = s) (hk : k < s) :
    let m' := prefixWork92 (prefixWork87 m)
    drive fallback ρ 9 ⟨mergePC right,r,m⟩ = .running ⟨mergePC right,r,m'⟩ ∧
    MergeRep m' a A B s d j (k+1) ∧
    (m' (B+j+k)).toNat = a k+d ∧ MergeFrame m m' (B+j+k) := by
  have hl : ¬ m 14 < m 11 := by rw [BitVec.lt_def, h.left_cell, h.size_cell]; omega
  have hr : m 15 < m 11 := by rw [BitVec.lt_def, h.right_cell, h.size_cell]; omega
  have hun := merge_uncond h
  obtain ⟨hp, hv, hf⟩ := merge_right_memory h hk
  have hfinalun := merge_uncond hp
  refine ⟨?_, hp, hv, hf⟩
  cases right
  ·
    change drive fallback ρ 9 ⟨70,r,m⟩ = .running ⟨70,r,prefixWork92 (prefixWork87 m)⟩
    have hstep0 : drive fallback ρ 1 ⟨70,r,m⟩ = .running ⟨71,r,m⟩ := by
      simpa only [if_neg hl] using (prefix_at_70_71 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨71,r,m⟩ = .running ⟨87,r,m⟩ := by
      simpa only [if_pos hr] using (prefix_at_71_72 ρ r (m))
    have hstep2 : drive fallback ρ 5 ⟨87,r,m⟩ = .running ⟨92,r,prefixWork87 (m)⟩ := by
      exact prefix_at_87_92 ρ r (m)
    have hstep3 : drive fallback ρ 1 ⟨92,r,prefixWork87 (m)⟩ = .running ⟨93,r,prefixWork92 (prefixWork87 (m))⟩ := by
      exact prefix_at_92_93 ρ r (prefixWork87 (m))
    have hstep4 : drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork87 (m))⟩ = .running ⟨70,r,prefixWork92 (prefixWork87 (m))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_93_94 ρ r (prefixWork92 (prefixWork87 (m))))
    calc
      drive fallback ρ 9 ⟨70,r,m⟩ = drive fallback ρ 8 ⟨71,r,m⟩ :=
        merge_drive_next ρ 1 8 ⟨70,r,m⟩ ⟨71,r,m⟩ hstep0
      _ = drive fallback ρ 7 ⟨87,r,m⟩ :=
        merge_drive_next ρ 1 7 ⟨71,r,m⟩ ⟨87,r,m⟩ hstep1
      _ = drive fallback ρ 2 ⟨92,r,prefixWork87 (m)⟩ :=
        merge_drive_next ρ 5 2 ⟨87,r,m⟩ ⟨92,r,prefixWork87 (m)⟩ hstep2
      _ = drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork87 (m))⟩ :=
        merge_drive_next ρ 1 1 ⟨92,r,prefixWork87 (m)⟩ ⟨93,r,prefixWork92 (prefixWork87 (m))⟩ hstep3
      _ = .running ⟨70,r,prefixWork92 (prefixWork87 (m))⟩ := hstep4
  ·
    change drive fallback ρ 9 ⟨116,r,m⟩ = .running ⟨116,r,prefixWork92 (prefixWork87 m)⟩
    have hstep0 : drive fallback ρ 1 ⟨116,r,m⟩ = .running ⟨117,r,m⟩ := by
      simpa only [if_neg hl] using (prefix_at_116_117 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨117,r,m⟩ = .running ⟨133,r,m⟩ := by
      simpa only [if_pos hr] using (prefix_at_117_118 ρ r (m))
    have hstep2 : drive fallback ρ 5 ⟨133,r,m⟩ = .running ⟨138,r,prefixWork87 (m)⟩ := by
      exact prefix_at_133_138 ρ r (m)
    have hstep3 : drive fallback ρ 1 ⟨138,r,prefixWork87 (m)⟩ = .running ⟨139,r,prefixWork92 (prefixWork87 (m))⟩ := by
      exact prefix_at_138_139 ρ r (prefixWork87 (m))
    have hstep4 : drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork87 (m))⟩ = .running ⟨116,r,prefixWork92 (prefixWork87 (m))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_139_140 ρ r (prefixWork92 (prefixWork87 (m))))
    calc
      drive fallback ρ 9 ⟨116,r,m⟩ = drive fallback ρ 8 ⟨117,r,m⟩ :=
        merge_drive_next ρ 1 8 ⟨116,r,m⟩ ⟨117,r,m⟩ hstep0
      _ = drive fallback ρ 7 ⟨133,r,m⟩ :=
        merge_drive_next ρ 1 7 ⟨117,r,m⟩ ⟨133,r,m⟩ hstep1
      _ = drive fallback ρ 2 ⟨138,r,prefixWork87 (m)⟩ :=
        merge_drive_next ρ 5 2 ⟨133,r,m⟩ ⟨138,r,prefixWork87 (m)⟩ hstep2
      _ = drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork87 (m))⟩ :=
        merge_drive_next ρ 1 1 ⟨138,r,prefixWork87 (m)⟩ ⟨139,r,prefixWork92 (prefixWork87 (m))⟩ hstep3
      _ = .running ⟨116,r,prefixWork92 (prefixWork87 (m))⟩ := hstep4

theorem merge_path_both_left {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (right : Bool) {m : Nat → BitVec w} {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hj : j < s) (hk : k < s) (hc : a j ≤ a k+d) :
    let m' := prefixWork92 (prefixWork82 (prefixWork75 m))
    drive fallback ρ 16 ⟨mergePC right,r,m⟩ = .running ⟨mergePC right,r,m'⟩ ∧
    MergeRep m' a A B s d (j+1) k ∧
    (m' (B+j+k)).toNat = a j ∧ MergeFrame m m' (B+j+k) := by
  have hl : m 14 < m 11 := by rw [BitVec.lt_def, h.left_cell, h.size_cell]; omega
  have hr : m 15 < m 11 := by rw [BitVec.lt_def, h.right_cell, h.size_cell]; omega
  have hun := merge_uncond h
  obtain ⟨hrep, hv1, hv2, hframe⟩ := merge_compare_memory h hj hk
  have hcompareun := merge_uncond hrep
  have hcmp : ¬ prefixWork75 m 18 < prefixWork75 m 17 := by rw [BitVec.lt_def, hv1, hv2]; omega
  obtain ⟨hp, hv, hf⟩ := merge_left_memory hrep hj
  have hfinalun := merge_uncond hp
  have hpostun : prefixWork82 (prefixWork75 m) 1 < prefixWork82 (prefixWork75 m) 2 := hfinalun
  refine ⟨?_, hp, hv, merge_frame_trans hframe hf⟩
  cases right
  ·
    change drive fallback ρ 16 ⟨70,r,m⟩ = .running ⟨70,r,prefixWork92 (prefixWork82 (prefixWork75 m))⟩
    have hstep0 : drive fallback ρ 1 ⟨70,r,m⟩ = .running ⟨73,r,m⟩ := by
      simpa only [if_pos hl] using (prefix_at_70_71 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨73,r,m⟩ = .running ⟨75,r,m⟩ := by
      simpa only [if_pos hr] using (prefix_at_73_74 ρ r (m))
    have hstep2 : drive fallback ρ 5 ⟨75,r,m⟩ = .running ⟨80,r,prefixWork75 (m)⟩ := by
      exact prefix_at_75_80 ρ r (m)
    have hstep3 : drive fallback ρ 1 ⟨80,r,prefixWork75 (m)⟩ = .running ⟨81,r,prefixWork75 (m)⟩ := by
      simpa only [if_neg hcmp] using (prefix_at_80_81 ρ r (prefixWork75 (m)))
    have hstep4 : drive fallback ρ 1 ⟨81,r,prefixWork75 (m)⟩ = .running ⟨82,r,prefixWork75 (m)⟩ := by
      simpa only [if_pos hcompareun] using (prefix_at_81_82 ρ r (prefixWork75 (m)))
    have hstep5 : drive fallback ρ 4 ⟨82,r,prefixWork75 (m)⟩ = .running ⟨86,r,prefixWork82 (prefixWork75 (m))⟩ := by
      exact prefix_at_82_86 ρ r (prefixWork75 (m))
    have hstep6 : drive fallback ρ 1 ⟨86,r,prefixWork82 (prefixWork75 (m))⟩ = .running ⟨92,r,prefixWork82 (prefixWork75 (m))⟩ := by
      simpa only [if_pos hpostun] using (prefix_at_86_87 ρ r (prefixWork82 (prefixWork75 (m))))
    have hstep7 : drive fallback ρ 1 ⟨92,r,prefixWork82 (prefixWork75 (m))⟩ = .running ⟨93,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ := by
      exact prefix_at_92_93 ρ r (prefixWork82 (prefixWork75 (m)))
    have hstep8 : drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ = .running ⟨70,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_93_94 ρ r (prefixWork92 (prefixWork82 (prefixWork75 (m)))))
    calc
      drive fallback ρ 16 ⟨70,r,m⟩ = drive fallback ρ 15 ⟨73,r,m⟩ :=
        merge_drive_next ρ 1 15 ⟨70,r,m⟩ ⟨73,r,m⟩ hstep0
      _ = drive fallback ρ 14 ⟨75,r,m⟩ :=
        merge_drive_next ρ 1 14 ⟨73,r,m⟩ ⟨75,r,m⟩ hstep1
      _ = drive fallback ρ 9 ⟨80,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 5 9 ⟨75,r,m⟩ ⟨80,r,prefixWork75 (m)⟩ hstep2
      _ = drive fallback ρ 8 ⟨81,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 1 8 ⟨80,r,prefixWork75 (m)⟩ ⟨81,r,prefixWork75 (m)⟩ hstep3
      _ = drive fallback ρ 7 ⟨82,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 1 7 ⟨81,r,prefixWork75 (m)⟩ ⟨82,r,prefixWork75 (m)⟩ hstep4
      _ = drive fallback ρ 3 ⟨86,r,prefixWork82 (prefixWork75 (m))⟩ :=
        merge_drive_next ρ 4 3 ⟨82,r,prefixWork75 (m)⟩ ⟨86,r,prefixWork82 (prefixWork75 (m))⟩ hstep5
      _ = drive fallback ρ 2 ⟨92,r,prefixWork82 (prefixWork75 (m))⟩ :=
        merge_drive_next ρ 1 2 ⟨86,r,prefixWork82 (prefixWork75 (m))⟩ ⟨92,r,prefixWork82 (prefixWork75 (m))⟩ hstep6
      _ = drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ :=
        merge_drive_next ρ 1 1 ⟨92,r,prefixWork82 (prefixWork75 (m))⟩ ⟨93,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ hstep7
      _ = .running ⟨70,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ := hstep8
  ·
    change drive fallback ρ 16 ⟨116,r,m⟩ = .running ⟨116,r,prefixWork92 (prefixWork82 (prefixWork75 m))⟩
    have hstep0 : drive fallback ρ 1 ⟨116,r,m⟩ = .running ⟨119,r,m⟩ := by
      simpa only [if_pos hl] using (prefix_at_116_117 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨119,r,m⟩ = .running ⟨121,r,m⟩ := by
      simpa only [if_pos hr] using (prefix_at_119_120 ρ r (m))
    have hstep2 : drive fallback ρ 5 ⟨121,r,m⟩ = .running ⟨126,r,prefixWork75 (m)⟩ := by
      exact prefix_at_121_126 ρ r (m)
    have hstep3 : drive fallback ρ 1 ⟨126,r,prefixWork75 (m)⟩ = .running ⟨127,r,prefixWork75 (m)⟩ := by
      simpa only [if_neg hcmp] using (prefix_at_126_127 ρ r (prefixWork75 (m)))
    have hstep4 : drive fallback ρ 1 ⟨127,r,prefixWork75 (m)⟩ = .running ⟨128,r,prefixWork75 (m)⟩ := by
      simpa only [if_pos hcompareun] using (prefix_at_127_128 ρ r (prefixWork75 (m)))
    have hstep5 : drive fallback ρ 4 ⟨128,r,prefixWork75 (m)⟩ = .running ⟨132,r,prefixWork82 (prefixWork75 (m))⟩ := by
      exact prefix_at_128_132 ρ r (prefixWork75 (m))
    have hstep6 : drive fallback ρ 1 ⟨132,r,prefixWork82 (prefixWork75 (m))⟩ = .running ⟨138,r,prefixWork82 (prefixWork75 (m))⟩ := by
      simpa only [if_pos hpostun] using (prefix_at_132_133 ρ r (prefixWork82 (prefixWork75 (m))))
    have hstep7 : drive fallback ρ 1 ⟨138,r,prefixWork82 (prefixWork75 (m))⟩ = .running ⟨139,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ := by
      exact prefix_at_138_139 ρ r (prefixWork82 (prefixWork75 (m)))
    have hstep8 : drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ = .running ⟨116,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_139_140 ρ r (prefixWork92 (prefixWork82 (prefixWork75 (m)))))
    calc
      drive fallback ρ 16 ⟨116,r,m⟩ = drive fallback ρ 15 ⟨119,r,m⟩ :=
        merge_drive_next ρ 1 15 ⟨116,r,m⟩ ⟨119,r,m⟩ hstep0
      _ = drive fallback ρ 14 ⟨121,r,m⟩ :=
        merge_drive_next ρ 1 14 ⟨119,r,m⟩ ⟨121,r,m⟩ hstep1
      _ = drive fallback ρ 9 ⟨126,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 5 9 ⟨121,r,m⟩ ⟨126,r,prefixWork75 (m)⟩ hstep2
      _ = drive fallback ρ 8 ⟨127,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 1 8 ⟨126,r,prefixWork75 (m)⟩ ⟨127,r,prefixWork75 (m)⟩ hstep3
      _ = drive fallback ρ 7 ⟨128,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 1 7 ⟨127,r,prefixWork75 (m)⟩ ⟨128,r,prefixWork75 (m)⟩ hstep4
      _ = drive fallback ρ 3 ⟨132,r,prefixWork82 (prefixWork75 (m))⟩ :=
        merge_drive_next ρ 4 3 ⟨128,r,prefixWork75 (m)⟩ ⟨132,r,prefixWork82 (prefixWork75 (m))⟩ hstep5
      _ = drive fallback ρ 2 ⟨138,r,prefixWork82 (prefixWork75 (m))⟩ :=
        merge_drive_next ρ 1 2 ⟨132,r,prefixWork82 (prefixWork75 (m))⟩ ⟨138,r,prefixWork82 (prefixWork75 (m))⟩ hstep6
      _ = drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ :=
        merge_drive_next ρ 1 1 ⟨138,r,prefixWork82 (prefixWork75 (m))⟩ ⟨139,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ hstep7
      _ = .running ⟨116,r,prefixWork92 (prefixWork82 (prefixWork75 (m)))⟩ := hstep8

theorem merge_path_both_right {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (right : Bool) {m : Nat → BitVec w} {a : Nat → Nat} {A B s d j k : Nat}
    (h : MergeRep m a A B s d j k) (hj : j < s) (hk : k < s) (hc : a k+d < a j) :
    let m' := prefixWork92 (prefixWork87 (prefixWork75 m))
    drive fallback ρ 15 ⟨mergePC right,r,m⟩ = .running ⟨mergePC right,r,m'⟩ ∧
    MergeRep m' a A B s d j (k+1) ∧
    (m' (B+j+k)).toNat = a k+d ∧ MergeFrame m m' (B+j+k) := by
  have hl : m 14 < m 11 := by rw [BitVec.lt_def, h.left_cell, h.size_cell]; omega
  have hr : m 15 < m 11 := by rw [BitVec.lt_def, h.right_cell, h.size_cell]; omega
  have hun := merge_uncond h
  obtain ⟨hrep, hv1, hv2, hframe⟩ := merge_compare_memory h hj hk
  have hcompareun := merge_uncond hrep
  have hcmp : prefixWork75 m 18 < prefixWork75 m 17 := by rw [BitVec.lt_def, hv1, hv2]; omega
  obtain ⟨hp, hv, hf⟩ := merge_right_memory hrep hk
  have hfinalun := merge_uncond hp
  refine ⟨?_, hp, hv, merge_frame_trans hframe hf⟩
  cases right
  ·
    change drive fallback ρ 15 ⟨70,r,m⟩ = .running ⟨70,r,prefixWork92 (prefixWork87 (prefixWork75 m))⟩
    have hstep0 : drive fallback ρ 1 ⟨70,r,m⟩ = .running ⟨73,r,m⟩ := by
      simpa only [if_pos hl] using (prefix_at_70_71 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨73,r,m⟩ = .running ⟨75,r,m⟩ := by
      simpa only [if_pos hr] using (prefix_at_73_74 ρ r (m))
    have hstep2 : drive fallback ρ 5 ⟨75,r,m⟩ = .running ⟨80,r,prefixWork75 (m)⟩ := by
      exact prefix_at_75_80 ρ r (m)
    have hstep3 : drive fallback ρ 1 ⟨80,r,prefixWork75 (m)⟩ = .running ⟨87,r,prefixWork75 (m)⟩ := by
      simpa only [if_pos hcmp] using (prefix_at_80_81 ρ r (prefixWork75 (m)))
    have hstep4 : drive fallback ρ 5 ⟨87,r,prefixWork75 (m)⟩ = .running ⟨92,r,prefixWork87 (prefixWork75 (m))⟩ := by
      exact prefix_at_87_92 ρ r (prefixWork75 (m))
    have hstep5 : drive fallback ρ 1 ⟨92,r,prefixWork87 (prefixWork75 (m))⟩ = .running ⟨93,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ := by
      exact prefix_at_92_93 ρ r (prefixWork87 (prefixWork75 (m)))
    have hstep6 : drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ = .running ⟨70,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_93_94 ρ r (prefixWork92 (prefixWork87 (prefixWork75 (m)))))
    calc
      drive fallback ρ 15 ⟨70,r,m⟩ = drive fallback ρ 14 ⟨73,r,m⟩ :=
        merge_drive_next ρ 1 14 ⟨70,r,m⟩ ⟨73,r,m⟩ hstep0
      _ = drive fallback ρ 13 ⟨75,r,m⟩ :=
        merge_drive_next ρ 1 13 ⟨73,r,m⟩ ⟨75,r,m⟩ hstep1
      _ = drive fallback ρ 8 ⟨80,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 5 8 ⟨75,r,m⟩ ⟨80,r,prefixWork75 (m)⟩ hstep2
      _ = drive fallback ρ 7 ⟨87,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 1 7 ⟨80,r,prefixWork75 (m)⟩ ⟨87,r,prefixWork75 (m)⟩ hstep3
      _ = drive fallback ρ 2 ⟨92,r,prefixWork87 (prefixWork75 (m))⟩ :=
        merge_drive_next ρ 5 2 ⟨87,r,prefixWork75 (m)⟩ ⟨92,r,prefixWork87 (prefixWork75 (m))⟩ hstep4
      _ = drive fallback ρ 1 ⟨93,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ :=
        merge_drive_next ρ 1 1 ⟨92,r,prefixWork87 (prefixWork75 (m))⟩ ⟨93,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ hstep5
      _ = .running ⟨70,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ := hstep6
  ·
    change drive fallback ρ 15 ⟨116,r,m⟩ = .running ⟨116,r,prefixWork92 (prefixWork87 (prefixWork75 m))⟩
    have hstep0 : drive fallback ρ 1 ⟨116,r,m⟩ = .running ⟨119,r,m⟩ := by
      simpa only [if_pos hl] using (prefix_at_116_117 ρ r (m))
    have hstep1 : drive fallback ρ 1 ⟨119,r,m⟩ = .running ⟨121,r,m⟩ := by
      simpa only [if_pos hr] using (prefix_at_119_120 ρ r (m))
    have hstep2 : drive fallback ρ 5 ⟨121,r,m⟩ = .running ⟨126,r,prefixWork75 (m)⟩ := by
      exact prefix_at_121_126 ρ r (m)
    have hstep3 : drive fallback ρ 1 ⟨126,r,prefixWork75 (m)⟩ = .running ⟨133,r,prefixWork75 (m)⟩ := by
      simpa only [if_pos hcmp] using (prefix_at_126_127 ρ r (prefixWork75 (m)))
    have hstep4 : drive fallback ρ 5 ⟨133,r,prefixWork75 (m)⟩ = .running ⟨138,r,prefixWork87 (prefixWork75 (m))⟩ := by
      exact prefix_at_133_138 ρ r (prefixWork75 (m))
    have hstep5 : drive fallback ρ 1 ⟨138,r,prefixWork87 (prefixWork75 (m))⟩ = .running ⟨139,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ := by
      exact prefix_at_138_139 ρ r (prefixWork87 (prefixWork75 (m)))
    have hstep6 : drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ = .running ⟨116,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ := by
      simpa only [if_pos hfinalun] using (prefix_at_139_140 ρ r (prefixWork92 (prefixWork87 (prefixWork75 (m)))))
    calc
      drive fallback ρ 15 ⟨116,r,m⟩ = drive fallback ρ 14 ⟨119,r,m⟩ :=
        merge_drive_next ρ 1 14 ⟨116,r,m⟩ ⟨119,r,m⟩ hstep0
      _ = drive fallback ρ 13 ⟨121,r,m⟩ :=
        merge_drive_next ρ 1 13 ⟨119,r,m⟩ ⟨121,r,m⟩ hstep1
      _ = drive fallback ρ 8 ⟨126,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 5 8 ⟨121,r,m⟩ ⟨126,r,prefixWork75 (m)⟩ hstep2
      _ = drive fallback ρ 7 ⟨133,r,prefixWork75 (m)⟩ :=
        merge_drive_next ρ 1 7 ⟨126,r,prefixWork75 (m)⟩ ⟨133,r,prefixWork75 (m)⟩ hstep3
      _ = drive fallback ρ 2 ⟨138,r,prefixWork87 (prefixWork75 (m))⟩ :=
        merge_drive_next ρ 5 2 ⟨133,r,prefixWork75 (m)⟩ ⟨138,r,prefixWork87 (prefixWork75 (m))⟩ hstep4
      _ = drive fallback ρ 1 ⟨139,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ :=
        merge_drive_next ρ 1 1 ⟨138,r,prefixWork87 (prefixWork75 (m))⟩ ⟨139,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ hstep5
      _ = .running ⟨116,r,prefixWork92 (prefixWork87 (prefixWork75 (m)))⟩ := hstep6

#print axioms merge_path_exit
#print axioms merge_path_left_only
#print axioms merge_path_right_only
#print axioms merge_path_both_left
#print axioms merge_path_both_right
#print axioms merge_uncond
end SpeedrunDraft
