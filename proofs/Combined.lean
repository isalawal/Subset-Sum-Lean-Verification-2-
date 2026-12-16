import Decision
import Grouping
import Blocks

/-! Deterministic composition of the per-pattern tolerance with the
indexed decision reduction, and frozen bounds used for block tables. -/
namespace Stage48.Reduction
open scoped Fin.NatCast
open Stage47 Stage46 SubsetSumTransfer Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {P n : ℕ} [NeZero P]

omit [NeZero P] in
theorem field_bound (a : List ℤ) (x : Fin P)
    (h : Stage46.envelope (co a 0) (co a 16) 0 Real.cosh < 37/10) :
    |fieldAt a x| ≤ lambda₂*(37/10) := by
  rw [fieldAt,abs_mul,abs_of_pos lambda_pos]
  apply mul_le_mul_of_nonneg_left _ lambda_pos.le
  rw [← Real.norm_eq_abs,← Complex.norm_real,coe_trig]
  exact (poly_strip _ _ _ 0 (by simp)).1.trans h.le

theorem real_r : Stage46.envelope (co rCoeffs 0) (co rCoeffs 16) 0 Real.cosh < 37/10 := by
  unfold Stage46.envelope
  simp only [mul_zero,Real.cosh_zero,mul_one]
  norm_num [Fin.sum_univ_succ,co,entry,rCoeffs,coeffDen,abs_of_neg,abs_of_pos]

/-- The likelihood, high and low log-density bounds in natural units. -/
theorem bounded_logs (x w : Fin P) :
    |Real.log (filterK (fieldAt rCoeffs) (fieldAt sCoeffs) x w)| ≤ 15*lambda₂ ∧
    |Real.log (filterF (fieldAt rCoeffs) κ (x+w))| ≤ 15*lambda₂ ∧
    |Real.log (filterG (fieldAt sCoeffs) κ w)| ≤ 15*lambda₂ := by
  have hr := field_bound (P := P) rCoeffs
  have hs := field_bound (P := P) sCoeffs
  have rb (i : Fin P) := hr i real_r
  have sb (i : Fin P) := hs i (normSreal.trans (by norm_num))
  have k (i : Fin P) : |fieldAt rCoeffs (x+i)+fieldAt sCoeffs i| ≤
      lambda₂*(37/10)+lambda₂*(37/10) :=
    (abs_add_le _ _).trans (add_le_add (rb _) (sb _))
  have lift (f : Fin P → ℝ) (h : ∀ i, |f i| ≤ lambda₂*(37/10)) (i : Fin P) :
      |κ*f i| ≤ κ*(lambda₂*(37/10)) := by
    have hk : 0 < κ := by norm_num [κ]
    rw [abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (h _) hk.le
  exact ⟨(exp_density_log_bound _ _ k w).trans (by linarith [lambda_pos]),
    (exp_density_log_bound _ _ (lift _ rb) (x+w)).trans (by unfold κ; linarith [lambda_pos]),
    (exp_density_log_bound _ _ (lift _ sb) w).trans (by unfold κ; linarith [lambda_pos])⟩

omit [NeZero P] in
theorem score_bound (k f : Fin P → ℝ) (hk : ∀ i, 0 < k i) (hn : circleMean k = 1)
    (hf : ∀ i, |Real.log (f i)| ≤ 15*lambda₂) :
    |score k f / lambda₂| ≤ 15 := by
  rw [abs_div,abs_of_pos lambda_pos,div_le_iff₀ lambda_pos]
  change |(∑ i, k i * Real.log (f i)) / _| ≤ _
  have hC : 0 ≤ (Fintype.card (Fin P):ℝ) := by positivity
  rw [abs_div,abs_of_nonneg hC]
  calc
    _ ≤ (∑ i, k i * (15*lambda₂)) / Fintype.card (Fin P) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_pos (hk i)]
        exact mul_le_mul_of_nonneg_left (hf i) (hk i).le
    _ = _ := by
      unfold circleMean at hn
      rw [← sum_mul,mul_div_right_comm,hn,one_mul]

theorem bounded_scores (x : Fin P) :
    |(scores x).D| ≤ 15 ∧ |(scores x).A| ≤ 15 ∧ |(scores x).E| ≤ 15 := by
  let k := filterK (fieldAt rCoeffs) (fieldAt sCoeffs) x
  have h := score_bound k
  exact ⟨h _ (exp_density_positive _) (exp_density_mean _) (fun i => (bounded_logs x i).1),
    h _ (exp_density_positive _) (exp_density_mean _) (fun i => (bounded_logs x i).2.1),
    h _ (exp_density_positive _) (exp_density_mean _) (fun i => (bounded_logs x i).2.2)⟩

/-- Q accounts for direct patterns too. Only sampled patterns incur error
under the ideal estimator on Good. Use δ=1/16 for the statistical tolerance. -/
theorem all_pattern_error {M : Type} {Q : ℕ} (hQ : 0 < Q)
    (a : Fin Q → Trial P n M) (assign : Fin P → Fin Q) (c : Fin n → ℕ)
    (x : Phase P n) (t : ℕ)
    (ha : ∀ i k, (a i).eligible k ↔ assign k = i)
    (hx : ∀ i, (a i).freq = vector c x)
    (v : Fin Q → ℂ) (V : ℂ)
    (hs : ∀ i, ‖v i - (a i).value (t:Fin P)‖ ≤ (1/16)/(Q:ℝ))
    (hr : ‖V - ∑ i, v i‖ ≤ 1/16) :
    ‖V - fourier c x t‖ ≤ 1/8 := by
  have he : (∑ i, (a i).value (t:Fin P)) = fourier c x t :=
    partition_sum a assign (vector c x) _ ha hx
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hsum : ‖(∑ i, v i) - fourier c x t‖ ≤ 1/16 := by
    rw [← he,← sum_sub_distrib]
    apply (norm_sum_le_of_le _ (n := fun _ => (1/16)/(Q:ℝ)) (fun i _ => hs i)).trans_eq
    rw [sum_const,nsmul_eq_mul,card_fin,mul_div_cancel₀ _ hq]
  rw [← sub_add_sub_cancel V (∑ i, v i) (fourier c x t)]
  exact (norm_add_le _ _).trans (by linarith)

#print axioms bounded_logs
#print axioms bounded_scores
#print axioms all_pattern_error
end
end Stage48.Reduction
