import Submission.ScanCutpoints
import Submission.ScanCorrectness

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum

/-- Stable representation of the two buffers and the constants. The bounds
    are on addresses and mathematical sums, not on already wrapped words. -/
structure ScanLayout (w : Nat) (a b : Nat → Nat) (L R t A B : Nat) : Prop where
  left_safe : 30 ≤ A
  right_safe : 30 ≤ B
  left_end : A + L ≤ 2 ^ w
  right_end : B + R ≤ 2 ^ w
  separated : A + L ≤ B ∨ B + R ≤ A
  pair_safe : ∀ u v, u < L → v < R → a u + b v < 2 ^ w

structure ScanFixed {w : Nat} (m : Nat → BitVec w) (a b : Nat → Nat)
    (L R t A B : Nat) : Prop where
  zero_cell : (m 1).toNat = 0
  one_cell : (m 2).toNat = 1
  left_base : (m 7).toNat = A
  right_base : (m 8).toNat = B
  target : (m 24).toNat = t
  left_len : (m 25).toNat = L
  right_len : (m 26).toNat = R
  left_data : ∀ u, u < L → (m (A + u)).toNat = a u
  right_data : ∀ v, v < R → (m (B + v)).toNat = b v

structure ScanRep {w : Nat} (m : Nat → BitVec w) (a b : Nat → Nat)
    (L R t A B i j : Nat) : Prop where
  fixed : ScanFixed m a b L R t A B
  left_index : (m 27).toNat = i
  right_index : (m 28).toNat = j
  left_bound : i ≤ L
  right_bound : j ≤ R

/-- Checked natural-number addition. -/
theorem scan_nat_add {w : Nat} (x y : BitVec w)
    (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- Checked natural-number subtraction. -/
theorem scan_nat_sub {w : Nat} (x y : BitVec w)
    (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  have hx := x.toFin.isLt
  have hy := y.toFin.isLt
  change x.toNat < 2 ^ w at hx
  change y.toNat < 2 ^ w at hy
  rw [BitVec.toNat_sub]
  have he : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Static cells and buffer words form a frame independent of the pointers. -/
theorem scan_fixed_frame {w : Nat} {m m' : Nat → BitVec w} {a b : Nat → Nat}
    {L R t A B : Nat} (h : ScanFixed m a b L R t A B)
    (hA : 30 ≤ A) (hB : 30 ≤ B)
    (hf : ∀ k, k = 1 ∨ k = 2 ∨ k = 7 ∨ k = 8 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ 30 ≤ k → m' k = m k) :
    ScanFixed m' a b L R t A B := by
  constructor
  · rw [hf 1 (by omega)]; exact h.zero_cell
  · rw [hf 2 (by omega)]; exact h.one_cell
  · rw [hf 7 (by omega)]; exact h.left_base
  · rw [hf 8 (by omega)]; exact h.right_base
  · rw [hf 24 (by omega)]; exact h.target
  · rw [hf 25 (by omega)]; exact h.left_len
  · rw [hf 26 (by omega)]; exact h.right_len
  · intro u hu; rw [hf (A + u) (by omega)]; exact h.left_data u hu
  · intro v hv; rw [hf (B + v) (by omega)]; exact h.right_data v hv

theorem scan_work_rep {w : Nat} {m : Nat → BitVec w} {a b : Nat → Nat}
    {L R t A B i j : Nat} (lay : ScanLayout w a b L R t A B)
    (h : ScanRep m a b L R t A B i j) : ScanRep (scanWork m) a b L R t A B i j := by
  refine ⟨?_, ?_, ?_, h.left_bound, h.right_bound⟩
  · apply scan_fixed_frame h.fixed lay.left_safe lay.right_safe
    intro k hk
    exact scan_work_frame m k (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [scan_work_frame m 27 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.left_index
  · rw [scan_work_frame m 28 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.right_index

/-- At a nonempty rectangle the actual scratch calculation represents the
    mathematical corner value. No assumption about previous scratch contents. -/
theorem scan_corner {w : Nat} {m : Nat → BitVec w} {a b : Nat → Nat}
    {L R t A B i j : Nat} (lay : ScanLayout w a b L R t A B)
    (h : ScanRep m a b L R t A B i j) (hi : i < L) (hj : 0 < j) :
    (scanWork m 29).toNat = a i + b (j - 1) := by
  have heA := lay.left_end
  have heB := lay.right_end
  have hb := h.right_bound
  have hs : (m 28 - m 2).toNat = j - 1 := by
    rw [scan_nat_sub _ _ (by rw [h.right_index, h.fixed.one_cell]; omega), h.right_index, h.fixed.one_cell]
  have hl : (m 7 + m 27).toNat = A + i := by
    rw [scan_nat_add _ _ (by rw [h.fixed.left_base, h.left_index]; omega), h.fixed.left_base, h.left_index]
  have hr : (m 8 + (m 28 - m 2)).toNat = B + (j - 1) := by
    rw [scan_nat_add _ _ (by rw [h.fixed.right_base, hs]; omega), h.fixed.right_base, hs]
  have hA := lay.left_safe
  have hB := lay.right_safe
  rw [scan_work_value m (by rw [hl]; omega) (by rw [hr]; omega), hl, hr]
  have hjR : j - 1 < R := by omega
  have ha := h.fixed.left_data i hi
  have hv := h.fixed.right_data (j - 1) hjR
  rw [scan_nat_add _ _ (by rw [ha, hv]; exact lay.pair_safe i (j - 1) hi hjR), ha, hv]

theorem scan_rep_inc {w : Nat} {m : Nat → BitVec w} {a b : Nat → Nat}
    {L R t A B i j : Nat} (lay : ScanLayout w a b L R t A B)
    (h : ScanRep m a b L R t A B i j) (hi : i < L) :
    ScanRep (scanWrite m 27 (m 27 + m 2)) a b L R t A B (i + 1) j := by
  refine ⟨?_, ?_, ?_, by omega, h.right_bound⟩
  · apply scan_fixed_frame h.fixed lay.left_safe lay.right_safe
    intro k hk
    have hn : k ≠ 27 := by omega
    simp only [scanWrite, hn, if_false]
  · have hL := (m 25).toFin.isLt
    change (m 25).toNat < 2 ^ w at hL
    rw [h.fixed.left_len] at hL
    simp only [scanWrite, eq_self, if_true]
    rw [scan_nat_add _ _ (by rw [h.left_index, h.fixed.one_cell]; omega), h.left_index, h.fixed.one_cell]
  · simpa only [scanWrite, if_neg (show (28 : Nat) ≠ 27 by decide)] using h.right_index

theorem scan_rep_dec {w : Nat} {m : Nat → BitVec w} {a b : Nat → Nat}
    {L R t A B i j : Nat} (lay : ScanLayout w a b L R t A B)
    (h : ScanRep m a b L R t A B i j) (hj : 0 < j) :
    ScanRep (scanWrite m 28 (m 28 - m 2)) a b L R t A B i (j - 1) := by
  have hb := h.right_bound
  refine ⟨?_, ?_, ?_, h.left_bound, by omega⟩
  · apply scan_fixed_frame h.fixed lay.left_safe lay.right_safe
    intro k hk
    have hn : k ≠ 28 := by omega
    simp only [scanWrite, hn, if_false]
  · simpa only [scanWrite, if_neg (show (27 : Nat) ≠ 28 by decide)] using h.left_index
  · simp only [scanWrite, eq_self, if_true]
    rw [scan_nat_sub _ _ (by rw [h.right_index, h.fixed.one_cell]; omega), h.right_index, h.fixed.one_cell]

/-- Exact finite execution from any represented rectangle, uniformly in tape
    and random position. The fuel parameter bounds the remaining rank. -/
theorem scan_ram_rank {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (a b : Nat → Nat) (L R t A B : Nat)
    (lay : ScanLayout w a b L R t A B)
    (ha : increasingPrefix a L) (hb : increasingPrefix b R)
    (fuel : Nat) (m : Nat → BitVec w) (i j : Nat)
    (h : ScanRep m a b L R t A B i j) (hf : L - i + j ≤ fuel) :
    ∃ v : Bool, ∃ k : Nat, k ≤ 12 * fuel + 3 ∧
      drive fallback ρ k ⟨151, r, m⟩ = .halted v ∧
      (v = true ↔ rectangle a b L t i j) := by
  induction fuel generalizing m i j with
  | zero =>
    have hi := h.left_bound
    have he : L ≤ i := by omega
    have hl : ¬ m 27 < m 25 := by rw [BitVec.lt_def, h.left_index, h.fixed.left_len]; omega
    refine ⟨false, 2, by omega, scan_left_empty ρ r m hl, ?_⟩
    simp [rectangle_empty a b L t i j (Or.inl he)]
  | succ fuel ih =>
    have hiBound := h.left_bound
    have hjBound := h.right_bound
    by_cases hi : i < L
    · have hl : m 27 < m 25 := by rw [BitVec.lt_def, h.left_index, h.fixed.left_len]; exact hi
      by_cases hj : 0 < j
      · have hr : m 1 < m 28 := by rw [BitVec.lt_def, h.fixed.zero_cell, h.right_index]; exact hj
        have hw := scan_work_rep lay h
        have hc := scan_corner lay h hi hj
        have hz : scanWork m 1 < scanWork m 2 := by
          rw [BitVec.lt_def, hw.fixed.zero_cell, hw.fixed.one_cell]; decide
        by_cases hs : a i + b (j - 1) < t
        · have hsmall : scanWork m 29 < scanWork m 24 := by rw [BitVec.lt_def, hc, hw.fixed.target]; exact hs
          have hn := scan_rep_inc lay hw hi
          obtain ⟨v,k,hk,hd,hv⟩ := ih _ (i+1) j hn (by omega)
          refine ⟨v,11+k,by omega,?_, hv.trans (rectangle_drop_left a b L R t i j hb h.right_bound hs).symm⟩
          rw [drive_add, scan_turn_left ρ r m hl hr hsmall hz]
          exact hd
        · have hnsmall : ¬ scanWork m 29 < scanWork m 24 := by rw [BitVec.lt_def, hc, hw.fixed.target]; exact hs
          by_cases hg : t < a i + b (j - 1)
          · have hlarge : scanWork m 24 < scanWork m 29 := by rw [BitVec.lt_def, hc, hw.fixed.target]; exact hg
            have hn := scan_rep_dec lay hw hj
            obtain ⟨v,k,hk,hd,hv⟩ := ih _ i (j-1) hn (by omega)
            refine ⟨v,12+k,by omega,?_,hv.trans (rectangle_drop_right a b L t i j ha hg).symm⟩
            rw [drive_add, scan_turn_right ρ r m hl hr hnsmall hlarge hz]
            exact hd
          · have hnlarge : ¬ scanWork m 24 < scanWork m 29 := by rw [BitVec.lt_def, hc, hw.fixed.target]; exact hg
            refine ⟨true,11,by omega,scan_turn_equal ρ r m hl hr hnsmall hnlarge,?_⟩
            constructor
            · intro _; exact ⟨i,j-1,Nat.le_refl _,hi,by omega,by omega⟩
            · intro _; rfl
      · have hr : ¬ m 1 < m 28 := by rw [BitVec.lt_def, h.fixed.zero_cell, h.right_index]; exact hj
        refine ⟨false,3,by omega,scan_right_empty ρ r m hl hr,?_⟩
        simp [rectangle_empty a b L t i j (Or.inr (by omega))]
    · have hl : ¬ m 27 < m 25 := by rw [BitVec.lt_def, h.left_index, h.fixed.left_len]; exact hi
      refine ⟨false,2,by omega,scan_left_empty ρ r m hl,?_⟩
      simp [rectangle_empty a b L t i j (Or.inl (by omega))]

/-- Direct connection to the trusted `exec`, at the explicit uniform horizon. -/
theorem scan_ram_correct {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (a b : Nat → Nat) (L R t A B : Nat)
    (lay : ScanLayout w a b L R t A B)
    (ha : increasingPrefix a L) (hb : increasingPrefix b R)
    (m : Nat → BitVec w) (i j : Nat) (h : ScanRep m a b L R t A B i j) :
    ∃ v : Bool, exec fallback ρ (12 * (L - i + j) + 3) 151 r m = some v ∧
      (v = true ↔ rectangle a b L t i j) := by
  obtain ⟨v,k,hk,hd,hv⟩ := scan_ram_rank ρ r a b L R t A B lay ha hb (L-i+j) m i j h (Nat.le_refl _)
  refine ⟨v,?_,hv⟩
  let T := 12 * (L-i+j) + 3
  have he : T = k + (T-k) := by dsimp [T]; omega
  change exec fallback ρ T 151 r m = some v
  have hh := exec_split fallback ρ k (T-k) ⟨151,r,m⟩
  rw [hd] at hh
  rw [← he] at hh
  exact hh

/-- The scan entry condition needed by the half-sum construction. -/
theorem scan_ram_full {w : Nat} (ρ : Nat → BitVec w) (r : Nat)
    (a b : Nat → Nat) (L R t A B : Nat)
    (lay : ScanLayout w a b L R t A B)
    (ha : increasingPrefix a L) (hb : increasingPrefix b R)
    (m : Nat → BitVec w) (h : ScanRep m a b L R t A B 0 R) :
    ∃ v : Bool, exec fallback ρ (12 * (L + R) + 3) 151 r m = some v ∧
      (v = true ↔ ∃ u v, u < L ∧ v < R ∧ a u + b v = t) := by
  obtain ⟨v,hv,he⟩ := scan_ram_correct ρ r a b L R t A B lay ha hb m 0 R h
  refine ⟨v,?_,?_⟩
  · simpa only [Nat.sub_zero] using hv
  · exact he.trans (by simp [rectangle])

#print axioms scan_nat_add
#print axioms scan_nat_sub
#print axioms scan_fixed_frame
#print axioms scan_work_rep
#print axioms scan_corner
#print axioms scan_rep_inc
#print axioms scan_rep_dec
#print axioms scan_ram_rank
#print axioms scan_ram_correct
#print axioms scan_ram_full
end SpeedrunDraft
