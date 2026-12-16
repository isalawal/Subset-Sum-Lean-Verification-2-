import Dyadic51
import PrimeCounts

/-! Same finite prime predicate and candidate alphabet as the official
sampler. The only imported mathematical theorem is the historical
Stage48.dyadic_count, compiled from its source with the selected kernel. -/
namespace Stage51.Probability
open Stage48 Stage48.Randomness Stage49.Randomness Finset
set_option maxHeartbeats 1800000

theorem prime_total_range (n : Nat) (f : Nat → Nat) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem accepted_prime {L z : Nat} (hz : z < 2^L) :
    primeTest L z = true ↔ candidate L z ∈ highPrimes (2^L) := by
  have hn : 2 ≤ candidate L z := by
    have h : 0 < 2^L := Nat.pow_pos (by decide)
    unfold candidate
    omega
  have hlo : 2^L < candidate L z := by unfold candidate; omega
  have hhi : candidate L z ≤ 2*2^L := by unfold candidate; omega
  have hp : candidate L z ∈ highPrimes (2^L) ↔ (candidate L z).Prime := by
    rw [mem_high]
    exact ⟨And.left,fun h => ⟨h,hlo,hhi⟩⟩
  rw [hp,primeTest_ok hz,Nat.prime_def_le_sqrt,and_iff_right hn]
  simp only [Nat.le_sqrt,Nat.dvd_iff_mod_eq_zero,ne_eq]

theorem exact_prime_pay (L : Nat) (f : Nat → Nat) :
    primePay L f = ∑ p ∈ highPrimes (2^L), f p := by
  rw [primePay,prime_total_range,← sum_filter]
  apply sum_bij (fun i _ => candidate L i)
  · intro i hi
    exact (accepted_prime (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2
  · intro i hi j hj h; unfold candidate at h; omega
  · intro p hp
    have h := (mem_high.mp hp).2
    have hi : p-(2^L+1) < 2^L := by omega
    have he : candidate L (p-(2^L+1)) = p := by unfold candidate; omega
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr hi,
      (accepted_prime hi).mpr (by rw [he]; exact hp)⟩,he⟩
  · intro i _; rfl

theorem exact_prime_count (L : Nat) :
    primeCount L = (highPrimes (2^L)).card := by
  rw [primeCount,exact_prime_pay]
  simp

/-- Exactly the PrimeDensityPremise of the core composition module.
No change to the cutoff, accepted candidates or retry count. -/
theorem prime_density_port (L : Nat) (hl : 20 ≤ L) :
    2^L ≤ 2*(L+1)*primeCount L := by
  rw [exact_prime_count]
  exact dyadic_count L hl

#print axioms prime_total_range
#print axioms accepted_prime
#print axioms exact_prime_pay
#print axioms exact_prime_count
#print axioms prime_density_port
end Stage51.Probability
