import Circle
namespace Stage47
open SubsetSumTransfer Stage46 Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {P : ℕ} [NeZero P]

theorem circle_positive (b : Bool) : 0 < circleMean (circleWeight (P := P) b) := by
  unfold circleMean
  apply div_pos _ (by positivity)
  apply sum_pos'
  · intro i _
    unfold circleWeight
    dsimp only
    exact mul_nonneg (by linarith [Real.neg_one_le_cos (angleAt i)]) (Real.exp_pos _).le
  · refine ⟨0,mem_univ _,?_⟩
    unfold circleWeight
    dsimp only
    apply mul_pos _ (Real.exp_pos _)
    norm_num [angleAt,node]

theorem raw_moment {r : ℝ} {b : Bool} (h : actual P b < r) :
    circleMean (circleWeight (P := P) b) < unitWeight r := by
  rw [← circle_actual,lg,div_lt_iff₀ lambda_pos,mul_comm] at h
  exact (Real.log_lt_iff_lt_exp (circle_positive b)).mp h

/-- The checksum envelope still requires the application-specific pointwise bound. -/
theorem checksum_transfer {r : ℝ} {b : Bool} (hm : actual P b < r) (n : ℕ)
    (d : Fin P → Fin n → Fin P) (Y : Fin P → (Fin n → Fin P) → ℝ)
    (c N : ℝ) (hc : 0 ≤ c) (hN : 0 < N)
    (bound : ∀ k x, Y k x ≤ c * ∏ i, circleWeight b (d k i + x i)) :
    circleMean (fun x => ∑ k, Y k x) / (N*(P:ℝ)^2) ≤
      c * unitWeight r ^ n / (N*P) := by
  have h := checksum_mean n (circleWeight b) d Y c N hN bound
  simp only [Fintype.card_fin] at h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (circle_positive b).le
      (raw_moment hm).le n) hc) (by positivity))
#print axioms circle_positive
#print axioms raw_moment
#print axioms checksum_transfer
end
end Stage47
