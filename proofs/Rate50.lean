import Work50

namespace Stage50.Cost
open Stage49.Frozen Stage49.Randomness Stage49.Physical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

def half (n : ℕ) := (n+1)/2
def phi (n : ℕ) := (1576660232*n+99999999999)/100000000000
def cut (n : ℕ) := 2^(digits n - n/2000000)
def high (n : ℕ) := 2^(hlog n+half n+phi n)
def pair (n : ℕ) := 2^(2*half n+2*phi n+n/100000000)

theorem absorb {n : ℕ} (hn : 2^256 ≤ n) :
    n^100*(high n + pair n) ≤ 2^(hlog n)*(2*2^(llog n))*cut n := by
  have h := huge hn
  have hg : n^100 ≤ 2^((n/1000000000000)*100) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (growth hn) _
  let M := 2^(hlog n+llog n+(digits n-n/2000000))
  have hi : n^100*high n ≤ M := by
    apply (Nat.mul_le_mul_right (high n) hg).trans
    unfold M high
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold half phi hlog digits llog
    omega
  have hp : n^100*pair n ≤ M := by
    apply (Nat.mul_le_mul_right (pair n) hg).trans
    unfold M pair
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold half phi hlog digits llog
    omega
  rw [mul_add]
  refine (Nat.add_le_add hi hp).trans_eq ?_
  unfold M cut
  rw [pow_add,pow_add]
  ring

theorem reserves {n : ℕ} (hn : 2^256 ≤ n) : n^200 * cut n ≤ 2^(digits n) := by
  have h := huge hn
  apply (Nat.mul_le_mul_right (cut n) (Nat.pow_le_pow_left (growth hn) 200)).trans
  unfold cut
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold digits
  omega

#print axioms absorb
#print axioms reserves
end
end Stage50.Cost
