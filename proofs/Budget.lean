import Stage47.proof.Transfer
namespace Stage47
open SubsetSumTransfer
noncomputable section
set_option maxHeartbeats 1500000

def eps : ℝ := 1 / 100000000
def loss (b : Bool) := if b then q * (4*α+3) else 3*p
def budget (n : ℕ) (b : Bool) := unitWeight ((η-Δ + (18+loss b)*eps)*n)
def reserve (r : ℝ) := η - r - (18 + 6*max p q)*eps

theorem losses (b : Bool) : loss b ≤ 6 * max p q := by
  rw [max_eq_left (show q ≤ p by norm_num [p,q])]
  cases b <;> norm_num [loss,p,q,α,τ,η,Δ]

theorem exact_slack : reserve rhoF = 4059522351/5000000000000000 ∧
    reserve rhoC = 9059522351/5000000000000000 ∧ 0 < reserve rhoF := by
  unfold reserve
  rw [max_eq_left (show q ≤ p by norm_num [p,q])]
  norm_num [p,η,eps,rhoF,rhoC]

theorem grid_size {n P : ℕ} (hn : 14 ≤ n)
    (hp : unitWeight (η*n-2) ≤ P) : 36 ≤ P := by
  have h : (26:ℝ)/5 ≤ η*n-2 := by
    have d : (14:ℝ) ≤ n := by exact_mod_cast hn
    unfold η; linarith
  have e : unitWeight (26/5) ≤ P :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h lambda_pos.le)).trans hp
  have k : unitWeight (26/5) ^ 5 = (2:ℝ)^26 := by
    rw [unitWeight,← Real.exp_nat_mul,← exp_bits 26]
    congr 1
    push_cast; ring
  have j : (36:ℝ) ≤ P := by
    by_contra! h'
    have r := pow_le_pow_left₀ (show 0 ≤ unitWeight (26/5) from (Real.exp_pos _).le)
      (e.trans h'.le) 5
    rw [k] at r
    norm_num at r
  exact_mod_cast j

theorem exponent_budget {P n : ℕ} (b : Bool) (r N : ℝ)
    (hp : unitWeight (η*n-2) ≤ P) (hs : unitWeight (τ*n) ≤ N) :
    budget n b * unitWeight r ^ n / (N*P) ≤ unitWeight (2-reserve r*n) := by
  have hp' : 0 < (P:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hp
  have hn' : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hs
  rw [div_le_iff₀ (mul_pos hn' hp')]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul hs hp (Real.exp_pos _).le hn'.le) (Real.exp_pos _).le)
  unfold budget unitWeight
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have z := mul_nonneg (mul_nonneg (mul_nonneg lambda_pos.le
    (sub_nonneg.mpr (losses b))) (show 0 ≤ eps by norm_num [eps])) (Nat.cast_nonneg (α := ℝ) n)
  unfold reserve Δ
  linarith only [z]

theorem transfer_decay {P : ℕ} [NeZero P] {r : ℝ} {b : Bool} (hm : actual P b < r)
    (n : ℕ) (d : Fin P → Fin n → Fin P) (Y : Fin P → (Fin n → Fin P) → ℝ)
    (N : ℝ) (hp : unitWeight (η*n-2) ≤ P) (hs : unitWeight (τ*n) ≤ N)
    (bound : ∀ k x, Y k x ≤ budget n b * ∏ i, circleWeight b (d k i + x i)) :
    circleMean (fun x => ∑ k, Y k x) / (N*(P:ℝ)^2) ≤ unitWeight (2-reserve r*n) :=
  (checksum_transfer hm n d Y _ N (Real.exp_pos _).le
    (lt_of_lt_of_le (Real.exp_pos _) hs) bound).trans (exponent_budget b r N hp hs)
#print axioms losses
#print axioms exact_slack
#print axioms grid_size
#print axioms exponent_budget
#print axioms transfer_decay
end
end Stage47
