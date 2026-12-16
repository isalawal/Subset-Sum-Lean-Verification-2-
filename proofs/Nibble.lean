import WitnessPhase
namespace Stage49.Probe
open Stage48.Reduction Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {P n : ℕ} [NeZero P]

def nibble (a : ℝ) : ℕ := min 15 ⌊32*|a|⌋₊
theorem cap (a : ℝ) : nibble a ≤ 15 := min_le_left _ _
theorem significant (a : ℝ) : 14 ≤ nibble a ↔ 14 ≤ 32*|a| := by
  rw [nibble,le_min_iff,and_iff_right (by decide),Nat.le_floor_iff (by positivity)]
  norm_num

def bit (z : ℂ) := 14 ≤ nibble z.re ∨ 14 ≤ nibble z.im

theorem off {z : ℂ} (h : ‖z‖ ≤ 3/8) : ¬bit z := by
  rw [bit,significant,significant]
  push_neg
  constructor <;> linarith [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]

theorem onBit {z : ℂ} (h : 5/8 ≤ ‖z‖) : bit z := by
  rw [bit,significant,significant]
  by_contra! small
  have b {u : ℝ} (hs : 32*|u| < 14) : u*u < (14/32:ℝ)^2 := by
    rw [←pow_two,←sq_abs]
    exact pow_lt_pow_left₀ (by linarith) (abs_nonneg _) (by decide)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/8) h 2
  rw [Complex.sq_norm,Complex.normSq_apply] at e
  linarith only [e,b small.1,b small.2]

theorem decode_nibbles (hP : 2 ≤ P) (x : Phase P n) (S : Finset (Fin n))
    (d : Option (Fin n) → ℂ)
    (h : ∀ i, ‖d i - phase (probe x i) S‖ ≤ 3/16) (i : Fin n) :
    bit (d (some i)-d none) ↔ i ∈ S := by
  have h₀ := h none
  rw [show probe x none = x by ext; simp [probe,offset]] at h₀
  have h₁ := h (some i)
  rw [change] at h₁
  by_cases hi : i ∈ S
  · rw [if_pos hi] at h₁
    refine iff_of_true (onBit ?_) hi
    have b : 1 ≤ ‖phase x S * char (turn P) - phase x S‖ := by
      rw [←mul_sub_one,norm_mul,phase,norm_char,one_mul]
      exact separation hP
    have h₂ := abs_norm_sub_norm_le (d (some i)-d none) (phase x S * char (turn P) - phase x S)
    rw [show d (some i) - d none - (phase x S * char (turn P) - phase x S) =
      d (some i) - phase x S * char (turn P) - (d none - phase x S) by ring] at h₂
    linarith only [b,h₀,h₁,(abs_le.mp (h₂.trans (norm_sub_le _ _))).1]
  · rw [if_neg hi,mul_one] at h₁
    refine iff_of_false (off ?_) hi
    rw [show d (some i) - d none = (d (some i)-phase x S)-(d none-phase x S) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [h₀,h₁])

#print axioms cap
#print axioms significant
#print axioms onBit
#print axioms off
#print axioms decode_nibbles
end
end Stage49.Probe
