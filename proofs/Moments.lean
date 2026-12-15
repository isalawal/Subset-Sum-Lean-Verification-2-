import KernelBridge
namespace Stage47
open Stage46 Complex Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Two score slopes, with natural logs in the complex continuation. -/
def U (P : ℕ) (second : Bool) :=
  if second then lambda₂*q*(1+α)*K P else lambda₂*p*(Δ+K P)
def V (second : Bool) :=
  if second then lambda₂*q*(α*(2-κ)-(κ-1)) else -(lambda₂*p*(κ-1))
def W (second : Bool) := if second then q*(1+2*α) else p
def weight (P : ℕ) (second : Bool) :=
  outer (C P 0) (C P 1) (U P second) (V second) (W second)
def moment (P : ℕ) (second : Bool) := (mean P (weight P second)).re
def logMoment (P : ℕ) (second : Bool) := lg (moment P second)

def formula (b : Bool) (cx c h k : ℝ) :=
  let x := h/c
  let u := (κ-1)*x + lg c - k
  let w := (2-κ)*x - 2*lg c + k
  (2+2*cx)*unitWeight (if b then q*(α*w-u) else p*(Δ-u))
def realWeight (P : ℕ) (b : Bool) (x : ℝ) :=
  formula b (Real.cos x) (C P 0 x).re (C P 1 x).re (K P)

def theta := lambda₂ * env rCoeffs Real.sinh
def B := Real.cos theta
def ratioMax := (env rCoeffs Real.cosh + envelope sa sb 0 Real.cosh) / B

theorem pi3 : (3:ℝ) < Real.pi := by
  simpa using strict_ok (whole_ok 3) pi_ok (by decide +kernel)
theorem theta_bound : 0 ≤ theta ∧ theta < 895/1000 := by
  have h := (abs_nonneg _).trans (poly_strip ra rb 0 (1/10) (by norm_num)).2
  have t : 0 ≤ env rCoeffs Real.sinh := h
  exact ⟨mul_nonneg lambda_pos.le t, (mul_le_mul lambda_bounds.2.le imR.le t (by norm_num)).trans_lt
    (by norm_num)⟩
theorem sector_arg : theta < Real.pi / 2 := by linarith [theta_bound.2,pi3]
theorem b_lower : 625/1000 < B := cosLower.trans_le
  (Real.cos_le_cos_of_nonneg_of_le_pi theta_bound.1 (by linarith [pi3]) theta_bound.2.le)
theorem ratio_upper : ratioMax ≤ 121/10 := by
  have b := b_lower
  have h : envelope sa sb 0 Real.cosh < 36/10 := normSreal
  unfold ratioMax
  rw [div_le_iff₀ (by linarith : 0 < B)]
  linarith [normR]

theorem real_positive {P : ℕ} (hp : P = 0 ∨ 16 < P) (x : ℝ) : 0 < (C P 0 x).re := by
  have hx : |(x:ℂ).im| ≤ 1/10 := by norm_num
  rcases hp with rfl|hp
  · obtain ⟨a,b,_⟩ := continuous_sector ra rb sa sb lambda₂ lambda_pos.le x (1/10) hx sector_arg
    exact a.trans_le b
  · obtain ⟨a,b,_⟩ := sampled_sector ra rb sa sb lambda₂ P hp lambda_pos.le x (1/10) hx sector_arg
    unfold C mean
    rw [if_neg (by omega)]
    exact a.trans_le b

theorem weight_real {P : ℕ} (hp : P=0 ∨ 16 < P) (b : Bool) (x : ℝ) :
    weight P b x = (realWeight P b x : ℂ) := by
  have hc := real_positive hp x
  have h (m : ℕ) : ((C P m x).re:ℂ) = C P m x := by
    apply Complex.ext
    · simp
    · simp [c_real]
  have hl : (lambda₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr lambda_pos.ne'
  unfold weight outer realWeight formula unitWeight lg
  dsimp only
  cases b <;> simp only [U,V,W,if_true,Bool.false_eq_true,if_false,ofReal_add,ofReal_mul,ofReal_sub,
    ofReal_neg,ofReal_div,ofReal_ofNat,ofReal_one,ofReal_cos,ofReal_exp,ofReal_log hc.le,h]
  all_goals
    congr 2
    field_simp
    <;> ring

theorem weight_strip {P : ℕ} (hp : P=0 ∨ 16 < P) (hk : K P ≤ 596/1000)
    (b : Bool) : Strip (weight P b) (1/10) 163840 := by
  have hw : 0 ≤ W b := by cases b <;> norm_num [W,p,q,α,Δ,τ,η]
  have hlog : -(471/1000) ≤ Real.log B :=
    logLower.le.trans (Real.log_le_log (by norm_num) b_lower.le)
  have hex : U P b+|V b| * ratioMax-W b*Real.log B ≤ lambda₂*15 := by
    refine (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left ratio_upper (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left hlog hw)).trans ?_
    have kp := mul_le_mul_of_nonneg_left hk lambda_pos.le
    have hl := lambda_pos
    have hlo := lambda_bounds.1
    cases b
    · simp only [U,V,W,Bool.false_eq_true,if_false,abs_neg]
      rw [abs_of_pos (by unfold p κ; norm_num; positivity : 0 < lambda₂*p*(κ-1))]
      unfold p κ Δ τ η
      linarith
    · simp only [U,V,W,if_true]
      have t : 0 < α*(2-κ)-(κ-1) := by norm_num [α,κ,Δ,η,τ]
      rw [abs_of_pos (mul_pos (mul_pos hl (show 0 < q by norm_num [q])) t)]
      unfold q α κ Δ τ η
      linarith
  have h1 : Real.exp (U P b+|V b| * ratioMax-W b*Real.log B) ≤ 32768 :=
    (Real.exp_le_exp.mpr hex).trans_eq (by have h := exp_bits 15; norm_num at h; exact h)
  have h2 : (2+2*Real.cosh (1/10)) * Real.exp (U P b+|V b| * ratioMax-W b*Real.log B) ≤ 163840 :=
    (mul_le_mul (show 2+2*Real.cosh (1/10) ≤ 5 by linarith [chSmall]) h1
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  rcases hp with h|h
  · subst P
    exact relax (moment_strip ra rb sa sb lambda₂ lambda_pos.le (1/10) (U 0 b) (V b)
      (W b) (by norm_num) hw sector_arg) h2
  · have c (m : ℕ) : C P m = fun x => sampled ra rb sa sb lambda₂ m P x := by
      funext x; unfold C mean; rw [if_neg (by omega)]; rfl
    unfold weight
    rw [c,c]
    exact relax (sampled_moment_strip ra rb sa sb lambda₂ P h lambda_pos.le (1/10) (U P b)
      (V b) (W b) (by norm_num) hw sector_arg) h2

#print axioms weight_real
#print axioms weight_strip
end
end Stage47
