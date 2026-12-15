import RealRecurrence51

/-! Closed form of the previously verified ideal recurrences, the actual
final as_test rounding, and error transfer for finite averages and ratios.
No new accuracy assumption is hidden in a definition. -/
namespace GateB.Numerics
open Finset
noncomputable section

theorem idealTerm_closed (scale t : Int) (j : ℕ) :
    idealTerm scale t j = (scale:ℝ)*((t:ℝ)/(scale:ℝ))^j / (j.factorial:ℝ) := by
  induction j with
  | zero => simp [idealTerm]
  | succ j ih =>
    rw [idealTerm, ih, pow_succ, Nat.factorial_succ]
    push_cast
    have hf : (j.factorial:ℝ) ≠ 0 := by positivity
    have hj : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp [hf,hj] <;> ring

theorem idealLog_closed (scale z : Int) (hs : 0 < scale) (j : ℕ) :
    idealLog scale z j = (scale:ℝ)*((z:ℝ)/(scale:ℝ))^(2*j+1) := by
  have h : (scale:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  induction j with
  | zero =>
    simp only [idealLog, Nat.mul_zero, zero_add, pow_one]
    field_simp [h]
  | succ j ih =>
    rw [idealLog,ih,show 2*(j+1)+1=2*j+1+2 by omega,pow_add]
    ring

theorem near_real (a d : Int) (hd : 0 < d) :
    |(near a d:ℝ) - (a:ℝ)/(d:ℝ)| ≤ 1/2 := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1,h2⟩ := near_residual a d hd
  have h1' : -(d:ℝ) ≤ 2*((near a d:ℝ)*(d:ℝ)-(a:ℝ)) := by exact_mod_cast h1
  have h2' : 2*((near a d:ℝ)*(d:ℝ)-(a:ℝ)) ≤ (d:ℝ) := by exact_mod_cast h2
  have l : (a:ℝ)/(d:ℝ) ≤ (near a d:ℝ)+1/2 :=
    (div_le_iff₀ dp).mpr (by linarith)
  have u : (near a d:ℝ)-1/2 ≤ (a:ℝ)/(d:ℝ) :=
    (le_div_iff₀ dp).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Exact integers and scales of fixed.py as_test, not an abstract rounding
hypothesis. Applicable to each of the five actual signed score integers. -/
def asTest (x : Int) : Int := near (x*2^40) (2^160)

theorem asTest_accuracy (x : Int) :
    |(asTest x:ℝ)/2^40 - (x:ℝ)/2^160| ≤ 1/2^41 := by
  have h := near_real (x*2^40) (2^160) (by decide)
  have e : ((x*2^40:Int):ℝ)/((2^160:Int):ℝ) =
      ((x:ℝ)/2^160)*2^40 := by push_cast; ring
  rw [e] at h
  change |(asTest x:ℝ)-((x:ℝ)/2^160)*2^40| ≤ 1/2 at h
  rw [show (asTest x:ℝ)/2^40-(x:ℝ)/2^160 =
    ((asTest x:ℝ)-((x:ℝ)/2^160)*2^40)/2^40 by ring, abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2^40), div_le_iff₀ (by positivity : (0:ℝ)<2^40)]
  norm_num at h ⊢
  exact h

/-- Finite arithmetic mean of the actual per-node values: no probabilistic
assumption or conditioning enters this lemma. -/
theorem mean_error (N : ℕ) (hN : 0 < N) (a b : ℕ → ℝ)
    (δ : ℝ) (h : ∀ j < N, |a j-b j| ≤ δ) :
    |(∑ j ∈ range N, a j)/(N:ℝ) - (∑ j ∈ range N, b j)/(N:ℝ)| ≤ δ := by
  have np : (0:ℝ) < N := by exact_mod_cast hN
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos np,div_le_iff₀ np]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range N, δ := sum_le_sum (fun j hj => h j (mem_range.mp hj))
    _ = _ := by simp [mul_comm]

/-- Uniform primitive weighted product error; one operand may be signed. -/
theorem product_error (a b ah bh A B e f : ℝ)
    (ha : |a| ≤ A) (hb : |bh| ≤ B)
    (he : |ah-a| ≤ e) (hf : |bh-b| ≤ f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |ah*bh-a*b| ≤ B*e+A*f := by
  rw [show ah*bh-a*b=(ah-a)*bh+a*(bh-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul he hb (abs_nonneg _) (le_trans (abs_nonneg _) he)
  have h₂ := mul_le_mul ha hf (abs_nonneg _) hA
  linarith only [h₁,h₂,show e*B=B*e by ring]

/-- Raw mass and weighted-sum quotient perturbation at the frozen
denominator and primitive error budgets. -/
theorem ratio_error (a b c d : ℝ)
    (hb : 1/512 ≤ b) (hd : 1/256 ≤ d) (hc : |c/d| ≤ 4)
    (h1 : |a-c| ≤ 1/2^130) (h2 : |b-d| ≤ 1/2^130) :
    |a/b-c/d| ≤ 1/2^118 := by
  have bp : 0 < b := by linarith
  have dp : 0 < d := by linarith
  rw [show a/b-c/d=((a-c)-(c/d)*(b-d))/b by field_simp; ring,
      abs_div,abs_of_pos bp,div_le_iff₀ bp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul hc h2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
  norm_num at *
  linarith

/-- Logarithm perturbation on the certified mass interval. -/
theorem log2_error (a b : ℝ) (ha : 1/512 ≤ a) (hb : 1/512 ≤ b)
    (hl : 1/2 ≤ Real.log 2) (h : |a-b| ≤ 1/2^130) :
    |Real.log a / Real.log 2 - Real.log b / Real.log 2| ≤ 1/2^120 := by
  have step (u v : ℝ) (hu : 1/512 ≤ u) (hv : 1/512 ≤ v)
      (huv : u-v ≤ 1/2^130) :
      Real.log u/Real.log 2-Real.log v/Real.log 2 ≤ 1/2^120 := by
    have up : 0 < u := by linarith
    have vp : 0 < v := by linarith
    have lp : 0 < Real.log 2 := by linarith
    rw [← sub_div,div_le_iff₀ lp,← Real.log_div up.ne' vp.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos up vp)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ vp]
    have ht := mul_le_mul hl hv (by norm_num : (0:ℝ) ≤ 1/512)
      lp.le
    norm_num at *
    nlinarith
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [step b a hb ha (by linarith)],step a b ha hb hhi⟩

#print axioms idealTerm_closed
#print axioms idealLog_closed
#print axioms near_real
#print axioms asTest_accuracy
#print axioms mean_error
#print axioms product_error
#print axioms ratio_error
#print axioms log2_error
end
end GateB.Numerics
