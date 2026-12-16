import Submission.HalfSums
import Submission.BootstrapSimulation

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum

private theorem fold_bound (xs : List Nat) (t : Nat) :
    t ≤ xs.foldl max t ∧ ∀ a ∈ xs, a ≤ xs.foldl max t := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h,h'⟩ := ih (max t a)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨by omega, ?_⟩
    rintro b (rfl | hb)
    · omega
    · exact h' b hb

theorem weight_bound {n : Nat} (x : Instance n) (i : Nat) : weight x i ≤ 2^x.bits := by
  unfold weight
  split
  · apply Nat.le_trans _ (Nat.le_of_lt (Nat.lt_log2_self (n := x.maxValue)))
    exact (fold_bound (List.ofFn x.a) x.t).2 _ (List.mem_ofFn.mpr ⟨_,rfl⟩)
  · exact Nat.zero_le _

theorem word_room {n : Nat} (x : Instance n) (hn : 2 ≤ n) :
    256*n+4*2^(n-n/2) < 2^wordLength n x.bits ∧
    n*2^x.bits < 2^wordLength n x.bits ∧ 2^x.bits < 2^wordLength n x.bits := by
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  have hw : n+9 ≤ wordLength n x.bits := by unfold wordLength; omega
  have hv : n+x.bits < wordLength n x.bits := by unfold wordLength; omega
  refine ⟨?_, ?_, Nat.pow_lt_pow_right (by decide) (by omega)⟩
  · have h := stage_pow_mono hw
    rw [Nat.pow_add, show 2^9 = (512:Nat) by decide] at h
    have := stage_n_le_pow n
    have := stage_pow_mono (show n-n/2 ≤ n by omega)
    omega
  · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (stage_n_le_pow n))
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) hv

theorem copy_values {n : Nat} (x : Instance n) (hn : 2 ≤ n)
    {m : Nat → BitVec (wordLength n x.bits)}
    (h : CopyRep m (loadWords _ x.input) n (128*n) (n+2)) :
    (∀ i, i < n → (m (128*n+i)).toNat = weight x i) ∧
    (m (128*n+n)).toNat = x.t := by
  have hw := (word_room x hn).2.2
  have read (i : Nat) (hi : i ≤ n) :
      (m (128*n+i)).toNat = ((List.ofFn x.a ++ [x.t])[i]?).getD 0 % 2^wordLength n x.bits := by
    have hc := h.copied (i+1) (by omega) (by omega)
    rw [show 128*n+(i+1)-1 = 128*n+i by omega] at hc
    rw [hc, loadWords, BitVec.toNat_ofNat, Instance.input, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ]
  constructor
  · intro i hi
    have hb := Nat.lt_of_le_of_lt (weight_bound x i) hw
    have hl : i < (List.ofFn x.a).length := by simpa
    rw [read i (by omega), List.getElem?_append_left hl, List.getElem?_eq_getElem hl,
        List.getElem_ofFn]
    simp only [weight, dite_eq_left hi] at hb ⊢
    exact Nat.mod_eq_of_lt hb
  · have ht : x.t ≤ x.maxValue := (fold_bound (List.ofFn x.a) x.t).1
    have hv : x.maxValue < 2^x.bits := Nat.lt_log2_self
    rw [read n (by omega), List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self]
    exact Nat.mod_eq_of_lt (by omega : x.t < 2^wordLength n x.bits)

theorem word_shl {w : Nat} (a b : BitVec w) (h : a.toNat * 2^b.toNat < 2^w) :
    (a <<< b).toNat = a.toNat * 2^b.toNat := by
  change (a <<< b.toNat).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem word_shr {w : Nat} (a b : BitVec w) (h : b.toNat = 1) :
    (a >>> b).toNat = a.toNat / 2 := by
  change (a >>> b.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, Nat.pow_one]

#print axioms weight_bound
#print axioms word_room
#print axioms copy_values
#print axioms word_shl
#print axioms word_shr
end SpeedrunDraft
