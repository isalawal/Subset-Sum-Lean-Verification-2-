import Circle
namespace Stage48.Entropy
open SubsetSumTransfer Stage46 Stage47 Finset
noncomputable section
set_option maxHeartbeats 2400000
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def gain (f g : G → ℝ) (k : G → G → ℝ) (x : G) :=
  score (k x) (fun w => f (x+w)) + score (k x) g - score (k x) (k x)

def cross (a b : G → ℝ) := circleMean (fun x => a x * Real.log (b x))

omit [DecidableEq G] [AddCommGroup G] in
theorem avg_le {a b : G → ℝ} (h : ∀ x, a x ≤ b x) : circleMean a ≤ circleMean b :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem tangent {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < s → 0 < t)
    (ht' : 0 ≤ t) : s * (Real.log t - Real.log s) ≤ t - s := by
  rcases eq_or_lt_of_le hs with e|e
  · rw [← e]; simpa using ht'
  rw [← Real.log_div (ht e).ne' e.ne']
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (ht e) e)) hs
  rwa [mul_sub,mul_div_cancel₀ _ e.ne',mul_one] at h

omit [DecidableEq G] in
theorem point (f g : G → ℝ) (k : G → G → ℝ)
    (hf : ∀ w, 0 < f w) (hg : ∀ w, 0 < g w) (hk : ∀ x w, 0 < k x w)
    (kn : ∀ x, circleMean (k x) = 1) (x : G) {s : ℝ} (hs : 0 ≤ s) :
    s * (gain f g k x - Real.log s) ≤
      circleMean (fun w => f (x+w)*g w) - s := by
  have t (w : G) :
      s*(k x w * Real.log (f (x+w)) + k x w * Real.log (g w) -
        k x w * Real.log (k x w) - k x w * Real.log s) ≤ f (x+w)*g w - s*k x w := by
    rcases eq_or_lt_of_le hs with e|e
    · rw [← e,zero_mul,zero_mul,sub_zero]; exact (mul_pos (hf _) (hg _)).le
    have h := tangent (t:=f (x+w)*g w) (mul_pos e (hk x w)).le (fun _ => mul_pos (hf _) (hg _))
      (mul_pos (hf _) (hg _)).le
    rw [Real.log_mul (hf _).ne' (hg _).ne',Real.log_mul e.ne' (hk _ _).ne'] at h
    linarith only [h]
  have r := avg_le t
  have a := kn x
  unfold circleMean at a r
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sub_div,add_div,
    mul_div_assoc,mul_div_right_comm _ (Real.log s)] at r
  unfold gain score circleMean
  simpa only [a,one_mul,mul_one] using r

theorem mass (f g : G → ℝ) (fnorm : circleMean f = 1) (gnorm : circleMean g = 1) :
    circleMean (fun x => circleMean (fun w => f (x+w)*g w)) = 1 := by
  unfold circleMean
  rw [← sum_div,Finset.sum_comm]
  have e (w : G) : ∑ x, f (x+w)*g w = (∑ x, f x)*g w := by
    rw [← Finset.sum_mul]
    simp_rw [add_comm _ w]
    rw [circle_shift_sum]
  simp_rw [e]
  rw [← Finset.mul_sum,mul_div_right_comm]
  unfold circleMean at fnorm gnorm
  rw [fnorm,one_mul,gnorm]

/-- A normalized reference law on the difference x, including zero masses.
    This is uniform in group size, and includes finite product groups. -/
theorem gain_cap (f g : G → ℝ) (k : G → G → ℝ) (ν : G → ℝ)
    (hf : ∀ w, 0 < f w) (hg : ∀ w, 0 < g w) (hk : ∀ x w, 0 < k x w)
    (fnorm : circleMean f = 1) (gnorm : circleMean g = 1)
    (kn : ∀ x, circleMean (k x) = 1) (hn : ∀ x, 0 ≤ ν x) (massν : circleMean ν = 1) :
    circleMean (fun x => ν x * gain f g k x) ≤ cross ν ν := by
  have t := avg_le (fun x => point f g k hf hg hk kn x (hn x))
  have r := mass f g fnorm gnorm
  unfold cross circleMean
  unfold circleMean at t r massν
  simp only [mul_sub,sum_sub_distrib,sub_div,r,massν,sub_self] at t
  exact sub_nonpos.mp t

theorem gain_mass (f g : G → ℝ) (k : G → G → ℝ)
    (hf : ∀ w, 0 < f w) (hg : ∀ w, 0 < g w) (hk : ∀ x w, 0 < k x w)
    (fnorm : circleMean f = 1) (gnorm : circleMean g = 1)
    (kn : ∀ x, circleMean (k x) = 1) :
    circleMean (fun x => Real.exp (gain f g k x)) ≤ 1 := by
  rw [← mass f g fnorm gnorm]
  apply avg_le
  intro x
  have h := point f g k hf hg hk kn x (Real.exp_pos (gain f g k x)).le
  rw [Real.log_exp,sub_self,mul_zero] at h
  exact sub_nonneg.mp h

#print axioms gain_cap
#print axioms gain_mass
end
end Stage48.Entropy
