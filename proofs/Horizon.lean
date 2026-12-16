import Stage48.bounds.proof.Absorb
import Stage49.bounds.proof.Dispatch
import Submission.UnconditionalRAM
namespace Stage49.Link
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Bounds
set_option maxHeartbeats 2000000

def quick (n : Nat) := 21*n + 72 + 4*2^(1213*n/2490)
def exactCost (n : Nat) := 12*n + 41 + fallbackBudget n

def horizon (n b : Nat) := if guarded n b then quick n else exactCost n
def uniform (c n : Nat) :=
  if guarded n (n^c) then quick n else max (quick n) (exactCost n)

theorem horizon_le {b c n : Nat} (hb : b ≤ n^c) : horizon n b ≤ uniform c n := by
  unfold horizon uniform
  split <;> split <;> unfold guarded at * <;> omega

theorem quick_le (n : Nat) : quick n ≤ 144 * 2^(1213*n/2490) := by
  have h := Nat.lt_two_pow_self (n := 1213*n/2490)
  have h₀ : n < 3 * 2^(1213*n/2490) := by omega
  have h₁ : 1 ≤ 2^(1213*n/2490) := Nat.pow_pos (by decide)
  clear h
  unfold quick
  omega

theorem uniform_power (a : Rat)
    (gap : 1213 * a.den ≤ 2490 * a.num.toNat) (c : Nat) :
    BigO (uniform c) a := by
  let N := 2^256 + Stage48.Bounds.cutoff (100000000*(c+1))
  have finite (k : Nat) : ∃ K, ∀ n < k, uniform c n ^ a.den ≤ K := by
    induction k with
    | zero => exact ⟨0, by omega⟩
    | succ k ih =>
      obtain ⟨K,h⟩ := ih
      refine ⟨max K (uniform c k ^ a.den), ?_⟩
      intro n hn
      by_cases he : n = k
      · subst n; exact Nat.le_max_right _ _
      exact Nat.le_trans (h n (by omega)) (Nat.le_max_left _ _)
  obtain ⟨K,hK⟩ := finite N
  refine ⟨max K (144^a.den), ?_⟩
  intro n _
  by_cases hs : n < N
  · exact Nat.le_trans (hK n hs) (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  have hg : guarded n (n^c) :=
    Stage48.Bounds.eventually_guarded ⟨0,0,0,2^256⟩ c n (Nat.le_of_not_lt hs)
  rw [uniform,ite_eq_left hg]
  have hh : (1213*n/2490) * a.den ≤ a.num.toNat * n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2490)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    have h' := Nat.mul_div_le (1213*n) 2490
    apply Nat.le_trans (Nat.mul_le_mul_right a.den h')
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right n gap
  apply Nat.le_trans (Nat.pow_le_pow_left (quick_le n) a.den)
  rw [Nat.mul_pow, ← Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.pow_le_pow_right (by decide) hh)

theorem official_bigO (c : Nat) : BigO (uniform c) ((76147:Rat)/156250) :=
  uniform_power _ (by decide +kernel) c

theorem candidate_bigO (c : Nat) : BigO (uniform c) ((487149:Rat)/1000000) :=
  uniform_power _ (by decide +kernel) c

#print axioms horizon_le
#print axioms quick_le
#print axioms uniform_power
#print axioms official_bigO
#print axioms candidate_bigO
end Stage49.Link
