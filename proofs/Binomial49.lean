import Certificate
import Mathlib.Data.Nat.Choose.Sum
namespace Stage49.Randomness
open Finset Stage47
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

/-- Binomial weights with the *fixed* rational probability s=5981/2000000.
    The floor k is at the mode or immediately before it. -/
def wt (m i : ℕ) := m.choose i * 5981^i * 1994019^(m-i)

theorem consecutive (m i : ℕ) (hi : i<m) :
    wt m (i+1)*((i+1)*1994019) = wt m i*((m-i)*5981) := by
  have hp : 1994019^(m-(i+1)) * 1994019 = (1994019:ℕ)^(m-i) := by
    rw [← pow_succ,show m-(i+1)+1=m-i by omega]
  unfold wt
  rw [pow_succ 5981]
  calc
    _ = (m.choose (i+1)*(i+1))*(5981^i*5981)*(1994019^(m-(i+1))*1994019) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq,hp]; ring

theorem near_mode (m k : ℕ) (hk : k=5981*m/2000000) :
    ∀ i ≤ m, wt m i ≤ 2*wt m k := by
  have rise : ∀ i < k, wt m i ≤ wt m (i+1) := by
    intro i hi
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*1994019 by positivity)
    rw [consecutive m i (by omega)]
    exact Nat.mul_le_mul_left _ (by omega)
  have fall : ∀ i < m, k < i → wt m (i+1) ≤ wt m i := by
    intro i hi hki
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*1994019 by positivity)
    rw [consecutive m i hi]
    exact Nat.mul_le_mul_left _ (by omega)
  intro i hi
  rcases le_or_gt i k with hl | hl
  · have aux : ∀ j, i≤j → j≤k → wt m i ≤ wt m j := by
      intro j hij hj
      induction j with
      | zero => rw [show i=0 by omega]
      | succ j ih =>
        rcases eq_or_ne i (j+1) with h|h
        · rw [h]
        · exact (ih (by omega) (by omega)).trans (rise j (by omega))
    have hh := aux k hl le_rfl
    omega
  · induction i with
    | zero => omega
    | succ i ih =>
      rcases eq_or_ne i k with rfl|h
      · apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*1994019 by positivity)
        rw [consecutive m i (by omega),mul_comm 2 (wt m i), mul_assoc (wt m i) 2]
        exact Nat.mul_le_mul_left _ (by omega)
      · exact (fall i hi (by omega)).trans (ih (by omega) (by omega))

theorem sandwich {m k : ℕ} (hk : k=5981*m/2000000) :
    wt m k ≤ 2000000^m ∧ 2000000^m ≤ ((m+1)*2)*wt m k := by
  have ht : (∑ i ∈ range (m+1), wt m i) = 2000000^m := by
    rw [show (2000000:ℕ) = 5981+1994019 by decide,add_pow]
    apply sum_congr rfl
    intro i _
    unfold wt; rw [Nat.cast_id]; ring
  rw [← ht]
  constructor
  · exact single_le_sum (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega : k<m+1))
  · apply (sum_le_sum (s:=range (m+1)) (g:=fun _ => 2*wt m k)
        (fun i hi => near_mode m k hk i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
    simp [mul_assoc]

theorem shift_logs :
    4320843485/10^12 < lg (2000000/1994019) ∧
    lg (2000000/1994019) < 4320843486/10^12 ∧
    8381076723570/10^12 < lg (1994019/5981) ∧
    lg (1994019/5981) < 8381076723571/10^12 := by
  have h₁ : 4320843485/1000000000000 < lg (2000000/1994019) := by
    simpa using strict_ok (frac_ok 4320843485 1000000000000)
      (bitlog_ok (frac_ok 2000000 1994019)) (by decide)
  have h₂ : lg (2000000/1994019) < 4320843486/1000000000000 := by
    simpa using strict_ok (bitlog_ok (frac_ok 2000000 1994019))
      (frac_ok 4320843486 1000000000000) (by decide)
  have h₃ : 381076723570/1000000000000 < lg (1994019/1531136) := by
    simpa using strict_ok (frac_ok 381076723570 1000000000000)
      (bitlog_ok (frac_ok 1994019 1531136)) (by decide)
  have h₄ : lg (1994019/1531136) < 381076723571/1000000000000 := by
    simpa using strict_ok (bitlog_ok (frac_ok 1994019 1531136))
      (frac_ok 381076723571 1000000000000) (by decide)
  have hr : lg (1994019/5981) = 8 + lg (1994019/1531136) := by
    rw [show (1994019:ℝ)/5981=2^8*(1994019/1531136) by norm_num,
      lg,lg,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have hh := lambda_pos.ne'
    unfold lambda₂ at *
    push_cast
    field_simp
  rw [show (10:ℝ)^12=1000000000000 by norm_num]
  exact ⟨h₁,h₂,by linarith,by linarith⟩

#print axioms consecutive
#print axioms near_mode
#print axioms sandwich
#print axioms shift_logs
end Stage49.Randomness
