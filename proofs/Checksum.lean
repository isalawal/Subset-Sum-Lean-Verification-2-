import FilterBridge

noncomputable section
namespace Stage46
open SubsetSumTransfer Finset
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Shifts may differ at every coordinate and frequency. The expectation
    is under the full product law, before imposing any coverage event. -/
theorem phase_product (n : ℕ) (f : G → ℝ) (d : Fin n → G) :
    circleMean (fun x : Fin n → G => ∏ i, f (d i + x i)) = circleMean f ^ n := by
  have shift := circle_mean_shift (fun x : Fin n → G => ∏ i, f (x i)) d
  refine shift.trans ?_
  unfold circleMean
  rw [div_pow,Fintype.sum_pow,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

/-- A pointwise bound on the event-weighted contribution, already
    averaged over table randomness at fixed phases, transfers to the
    checksum. The same phases may be reused at every frequency. -/
theorem checksum_mean (n : ℕ) (f : G → ℝ) (d : G → Fin n → G)
    (Y : G → (Fin n → G) → ℝ) (C N : ℝ) (hN : 0 < N)
    (bound : ∀ k x, Y k x ≤ C * ∏ i, f (d k i + x i)) :
    let P : ℝ := Fintype.card G
    circleMean (fun x => ∑ k, Y k x) / (N*P^2) ≤ C * circleMean f ^ n / (N*P) := by
  intro P
  have hp : 0 < P := by unfold P; exact_mod_cast Fintype.card_pos
  have h (k : G) : circleMean (Y k) ≤ C * circleMean f ^ n := by
    rw [← phase_product n f (d k)]
    unfold circleMean
    rw [← mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => bound k x)) (by positivity)
  have H : circleMean (fun x => ∑ k, Y k x) ≤ P * (C * circleMean f ^ n) := by
    calc
      _ = ∑ k, circleMean (Y k) := by unfold circleMean; rw [sum_comm,Finset.sum_div]
      _ ≤ ∑ _k : G, C * circleMean f ^ n := sum_le_sum (fun k _ => h k)
      _ = _ := by simp [P]
  apply (div_le_div_of_nonneg_right H (by positivity : 0 ≤ N*P^2)).trans_eq
  field_simp
  ring

#print axioms phase_product
#print axioms checksum_mean
end Stage46
