import Submission.PrefixCutpoints

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum

/-- A word-valued input frame: source cells i..n+1 remain untouched. -/
structure CopyRep {w : Nat} (m input : Nat → BitVec w) (n B i : Nat) : Prop where
  first : 4 ≤ i
  last : i ≤ n + 2
  base : n + 2 ≤ B
  safe : B + n + 1 < 2 ^ w
  one : (1 : BitVec w).toNat = 1
  end_cell : (m 0).toNat = n + 2
  source_cell : (m 1).toNat = i
  dest_cell : (m 2).toNat = B + i - 1
  copied : ∀ u, 1 ≤ u → u < i → m (B + u - 1) = input u
  unread : ∀ u, i ≤ u → u < n + 2 → m u = input u

def copyAdvance {w : Nat} (m : Nat → BitVec w) : Nat → BitVec w :=
  let p := scanWrite m (m 2).toNat (m (m 1).toNat)
  let p := scanWrite p 3 1
  let p := scanWrite p 1 (m 1 + 1)
  scanWrite p 2 (m 2 + 1)

set_option maxHeartbeats 2000000 in
theorem copy_work_eq {w : Nat} (m : Nat → BitVec w) (hd : 4 ≤ (m 2).toNat) :
    prefixWork30 m = copyAdvance m := by
  have h1 : (1 : Nat) ≠ (m 2).toNat := by omega
  have h2 : (2 : Nat) ≠ (m 2).toNat := by omega
  have h3 : (3 : Nat) ≠ (m 2).toNat := by omega
  funext k
  by_cases k1 : k = 1 <;> by_cases k2 : k = 2 <;> by_cases k3 : k = 3 <;>
    simp_all [prefixWork30, copyAdvance, scanWrite]

/-- Copy one word while maintaining both memory frames. -/
theorem copy_rep_next {w : Nat} {m input : Nat → BitVec w} {n B i : Nat}
    (h : CopyRep m input n B i) (hi : i < n + 2) :
    CopyRep (copyAdvance m) input n B (i + 1) := by
  have hf := h.first
  have hb := h.base
  have hs := h.safe
  have hd := h.dest_cell
  have hsrc := h.source_cell
  have hone := h.one
  have hdest : 4 ≤ (m 2).toNat := by omega
  have hsum1 : (m 1 + (1 : BitVec w)).toNat = i + 1 := by
    rw [scan_nat_add _ _ (by omega), hsrc, hone]
  have hsum2 : (m 2 + (1 : BitVec w)).toNat = B + i := by
    rw [scan_nat_add _ _ (by omega), hd, hone]
    omega
  refine ⟨by omega, by omega, hb, hs, hone, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [copyAdvance, scanWrite, show (0 : Nat) ≠ (m 2).toNat by omega] using h.end_cell
  · simpa [copyAdvance, scanWrite] using hsum1
  · simp only [copyAdvance, scanWrite, eq_self, if_true]
    omega
  · intro u hu huv
    have h1 : B + u - 1 ≠ 1 := by omega
    have h2 : B + u - 1 ≠ 2 := by omega
    have h3 : B + u - 1 ≠ 3 := by omega
    by_cases he : u = i
    · subst u
      have ha : B + i - 1 = (m 2).toNat := hd.symm
      -- Discharge the scratch-address tests before rewriting the destination.
      simp only [copyAdvance, scanWrite, if_neg h1, if_neg h2, if_neg h3]
      rw [if_pos ha, hsrc]
      exact h.unread i (by omega) hi
    · have hne : B + u - 1 ≠ (m 2).toNat := by omega
      simpa only [copyAdvance, scanWrite, h1, h2, h3, hne, if_false] using h.copied u hu (by omega)
  · intro u hu huv
    have h1 : u ≠ 1 := by omega
    have h2 : u ≠ 2 := by omega
    have h3 : u ≠ 3 := by omega
    have hne : u ≠ (m 2).toNat := by omega
    simpa only [copyAdvance, scanWrite, h1, h2, h3, hne, if_false] using h.unread u (by omega) huv

/-- Actual seven-instruction copy path. -/
theorem copy_ram_next {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    {m input : Nat → BitVec w} {n B i : Nat}
    (h : CopyRep m input n B i) (hi : i < n + 2) :
    drive fallback ρ 7 ⟨27, r, m⟩ = .running ⟨27, r, copyAdvance m⟩ := by
  have hl : m 1 < m 0 := by rw [BitVec.lt_def, h.source_cell, h.end_cell]; exact hi
  have hf := h.first
  have hb := h.base
  have hs := h.safe
  have hd := h.dest_cell
  have hw : prefixWork30 m = copyAdvance m := copy_work_eq m (by omega)
  have hr := copy_rep_next h hi
  have h3 : (copyAdvance m 3).toNat = 1 := by simpa [copyAdvance, scanWrite] using h.one
  have hback : copyAdvance m 3 < copyAdvance m 1 := by
    rw [BitVec.lt_def, h3, hr.source_cell]; omega
  rw [show (7 : Nat) = 1 + (5 + 1) by decide, drive_add, prefix_at_27_28]
  simp only [hl, if_true]
  rw [drive_add, prefix_at_30_35, hw]
  simp only [prefix_at_35_36, hback, if_true]

/-- Actual three-instruction exit; the scratch write preserves the frame. -/
theorem copy_ram_exit {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    {m input : Nat → BitVec w} {n B : Nat}
    (h : CopyRep m input n B (n + 2)) :
    drive fallback ρ 3 ⟨27, r, m⟩ = .running ⟨36, r, prefixWork28 m⟩ ∧
    CopyRep (prefixWork28 m) input n B (n + 2) := by
  have hl : ¬ m 1 < m 0 := by rw [BitVec.lt_def, h.source_cell, h.end_cell]; omega
  have hf := h.first
  have hb := h.base
  have hback : prefixWork28 m 3 < prefixWork28 m 1 := by
    rw [BitVec.lt_def]
    simp only [prefixWork28, scanWrite, eq_self, if_true, if_neg (show (1 : Nat) ≠ 3 by decide), h.one, h.source_cell]
    omega
  constructor
  · rw [show (3 : Nat) = 1 + (1 + 1) by decide, drive_add, prefix_at_27_28]
    simp only [hl, if_false]
    rw [drive_add, prefix_at_28_29]
    simp only [prefix_at_29_30, hback, if_true]
  · refine ⟨h.first, h.last, h.base, h.safe, h.one, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [prefixWork28, scanWrite] using h.end_cell
    · simpa [prefixWork28, scanWrite] using h.source_cell
    · simpa [prefixWork28, scanWrite] using h.dest_cell
    · intro u hu huv
      simpa only [prefixWork28, scanWrite, if_neg (show B + u - 1 ≠ 3 by omega)] using h.copied u hu huv
    · intro u hu huv
      omega

/-- Exact rank induction from any valid copy-loop head. -/
theorem copy_ram_rank {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (k n B i : Nat) (m input : Nat → BitVec w)
    (h : CopyRep m input n B i) (hk : i + k = n + 2) :
    ∃ m', drive fallback ρ (7*k + 3) ⟨27, r, m⟩ = .running ⟨36, r, m'⟩ ∧
      CopyRep m' input n B (n+2) := by
  induction k generalizing i m with
  | zero =>
    have he : i = n + 2 := by omega
    subst i
    have hh := copy_ram_exit ρ r h
    exact ⟨prefixWork28 m, by simpa using hh.1, hh.2⟩
  | succ k ih =>
    have hi : i < n + 2 := by omega
    obtain ⟨m', hm', hp⟩ := ih (i+1) (copyAdvance m) (copy_rep_next h hi) (by omega)
    refine ⟨m', ?_, hp⟩
    rw [show 7 * (k+1) + 3 = 7 + (7*k+3) by omega, drive_add, copy_ram_next ρ r h hi]
    exact hm'

#print axioms copy_work_eq
#print axioms copy_rep_next
#print axioms copy_ram_next
#print axioms copy_ram_exit
#print axioms copy_ram_rank

end SpeedrunDraft
