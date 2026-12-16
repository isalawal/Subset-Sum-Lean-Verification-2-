import Dyadic
namespace Stage48
open Finset SubsetSumAudit
set_option maxHeartbeats 1200000

theorem candidate_count (n : ℕ) : (highPrimes n).card ≤ n := by
  have e : highPrimes n ⊆ Finset.Ioc n (2*n) :=
    fun _ h => Finset.mem_Ioc.mpr (mem_high.mp h).2
  exact (card_le_card e).trans (by rw [Nat.card_Ioc]; omega)

theorem candidate_ok (L z : ℕ) (hz : z < 2^L) :
    2^L + 1 + z ∈ highPrimes (2^L) ↔ Nat.Prime (2^L + 1 + z) := by
  rw [mem_high]
  exact ⟨And.left,fun h => ⟨h,by omega,by omega⟩⟩

/-- A count bound on all independent candidate strings. A failed search is charged. -/
theorem bounded_prime_miss (L t : ℕ) (h : 20 ≤ L) :
    let a := 2^L - (highPrimes (2^L)).card
    2^t * a^(2*(L+1)*t) ≤ (2^L)^(2*(L+1)*t) := by
  intro a
  have e : a + (highPrimes (2^L)).card = 2^L := Nat.sub_add_cancel (candidate_count _)
  have v := failure_power_amplify a (highPrimes (2^L)).card (2*(L+1)) t
    (by rw [e]; positivity) (by rw [e]; exact dyadic_count L h)
  rwa [e] at v

theorem cap_cost {L n : ℕ} (lo : 20 ≤ L) (hi : L ≤ n) :
    2*(L+1)*(n^2/3) ≤ n^3 := by
  calc
    _ ≤ (3*n)*(n^2/3) := Nat.mul_le_mul_right _ (by omega)
    _ = n*(3*(n^2/3)) := by ring
    _ ≤ n*n^2 := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = _ := by ring

/-- This discharges the historical prime-family cardinality premise with
    exact bit bound B on the discrepancy, including signed inputs. -/
theorem dyadic_collision {L B : ℕ} (h : 20 ≤ L) (x y : ℤ)
    (hne : x ≠ y) (size : (x-y).natAbs < 2^B) :
    2^L * pairCount (highPrimes (2^L)) (fun (p : ℕ) (v : ℤ) => v % (p : ℤ)) x y ≤
      3*B*(highPrimes (2^L)).card := by
  let T := highPrimes (2^L)
  have hp : 0 < L := by omega
  have e : (x-y).natAbs < (2^L)^(B/L+1) := by
    rw [← pow_mul]
    apply lt_of_lt_of_le size
    apply Nat.pow_le_pow_right (by decide)
    have k := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (B/L))
    rw [mul_comm]; exact k.le
  apply prime_pair_collision_cap T x y (2^L) (B/L) (3*B) hne (Nat.one_le_iff_ne_zero.mpr (by positivity)) e
    (fun p hv => (mem_high.mp hv).1) (fun p hv => (mem_high.mp hv).2.1.le)
  calc
    _ ≤ (2*(L+1)*T.card)*(B/L) := Nat.mul_le_mul_right _ (dyadic_count L h)
    _ = (2*(L+1)*(B/L))*T.card := by ring
    _ ≤ (3*L*(B/L))*T.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = 3*(L*(B/L))*T.card := by ring
    _ ≤ 3*B*T.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

/-- Specialize to the size condition for the historical energy constant.
    The bit-size premise is checked separately for signed keys. -/
theorem auxiliary_energy_cap {L n : ℕ} (h : 20 ≤ L) (x y : ℤ)
    (hne : x ≠ y) (size : (x-y).natAbs < 2^n) :
    2^L * pairCount (highPrimes (2^L)) (fun (p : ℕ) (v : ℤ) => v % (p : ℤ)) x y ≤
      4*n*(highPrimes (2^L)).card :=
  (dyadic_collision h x y hne size).trans (Nat.mul_le_mul_right _ (by omega))

#print axioms Stage48.candidate_count
#print axioms Stage48.candidate_ok
#print axioms Stage48.bounded_prime_miss
#print axioms Stage48.cap_cost
#print axioms Stage48.dyadic_collision
#print axioms Stage48.auxiliary_energy_cap
end Stage48
