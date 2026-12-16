import Budget
import ConsumerBase
import Final
open SubsetSumTransfer
namespace Stage47.Spec

theorem finite_F (P : ℕ) (h : 36 ≤ P) :
    moment P false < 5159959155/10000000000 ∧ moment P true < 5159959155/10000000000 := by
  rw [moment_eq,moment_eq]
  exact finite36 P h

theorem finite_C (P : ℕ) (h : 38 ≤ P) :
    moment P false < 5159949155/10000000000 ∧ moment P true < 5159949155/10000000000 := by
  rw [moment_eq,moment_eq]
  exact finite38 P h

theorem cutoff_F (n : ℕ) :
    (∀ P ≥ n, moment P false < 5159959155/10000000000 ∧
      moment P true < 5159959155/10000000000) ↔ 36 ≤ n := by
  simp only [moment_eq]
  exact sharpF n

theorem cutoff_C (n : ℕ) :
    (∀ P ≥ n, moment P false < 5159949155/10000000000 ∧
      moment P true < 5159949155/10000000000) ↔ 38 ≤ n := by
  simp only [moment_eq]
  exact sharpC n

theorem density_bounds (P : ℕ) (h : 36 ≤ P) (b : Bool) :
    densityMoment P b < (if 38 ≤ P then rhoC else rhoF) := by
  rw [density_eq]
  split
  · rename_i hc
    cases b
    · exact (finite38 P hc).1
    · exact (finite38 P hc).2
  · cases b
    · exact (finite36 P h).1
    · exact (finite36 P h).2

theorem circle_bounds (P : ℕ) [NeZero P] (h : 36 ≤ P) (b : Bool) :
    lg (circleMean (circleWeight (P := P) b)) < (if 38 ≤ P then rhoC else rhoF) := by
  rw [circle_actual,← density_eq]
  exact density_bounds P h b

theorem checksum_bound (P : ℕ) [NeZero P] (hp : 36 ≤ P) (b : Bool) (n : ℕ)
    (d : Fin P → Fin n → Fin P) (Y : Fin P → (Fin n → Fin P) → ℝ)
    (c N : ℝ) (hc : 0 ≤ c) (hN : 0 < N)
    (bound : ∀ k x, Y k x ≤ c * ∏ i, circleWeight b (d k i + x i)) :
    circleMean (fun x => ∑ k, Y k x) / (N*(P:ℝ)^2) ≤
      c * unitWeight (if 38 ≤ P then rhoC else rhoF) ^ n / (N*P) := by
  have h := density_bounds P hp b
  rw [density_eq] at h
  exact checksum_transfer h n d Y c N hc hN bound

theorem checksum_decay (P : ℕ) [NeZero P] (b : Bool) (n : ℕ) (hn : 14 ≤ n)
    (d : Fin P → Fin n → Fin P) (Y : Fin P → (Fin n → Fin P) → ℝ)
    (N : ℝ) (hp : unitWeight (η*n-2) ≤ P) (hs : unitWeight (τ*n) ≤ N)
    (bound : ∀ k x, Y k x ≤ budget n b * ∏ i, circleWeight b (d k i + x i)) :
    circleMean (fun x => ∑ k, Y k x) / (N*(P:ℝ)^2) ≤
      unitWeight (2-(4059522351/5000000000000000)*n) := by
  have h : actual P b < rhoF := by
    have u := finite36 P (grid_size hn hp)
    cases b
    · exact u.1
    · exact u.2
  rw [← exact_slack.1]
  exact transfer_decay h n d Y N hp hs bound

#check checksum_decay
#print axioms checksum_decay
#check finite_F
#check finite_C
#check cutoff_F
#check cutoff_C
#check density_bounds
#check circle_bounds
#check checksum_bound
#print axioms finite_F
#print axioms finite_C
#print axioms cutoff_F
#print axioms cutoff_C
#print axioms density_bounds
#print axioms circle_bounds
#print axioms checksum_bound
end Stage47.Spec
