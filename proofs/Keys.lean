import Sampling

namespace Stage48
open Finset SubsetSumAudit
set_option maxHeartbeats 1200000

theorem linear_guard (m : ℕ) (h : 8 ≤ m) : 16*m+12 < 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ]; omega

/-- Covers the primary-prime sizes near ηn, with considerable rounding room. -/
theorem key_envelope {n P : ℕ} (hn : 32 ≤ n) (hp : P ≤ 2^(3*n/5+1)) :
    2*n*P < 2^n := by
  have e : 4*n < 2^(n/4) := lt_of_le_of_lt (by omega) (linear_guard (n/4) (by omega))
  calc
    _ ≤ 2*n*2^(3*n/5+1) := Nat.mul_le_mul_left _ hp
    _ = (4*n)*2^(3*n/5) := by rw [pow_succ]; ring
    _ < 2^(n/4)*2^(3*n/5) := Nat.mul_lt_mul_of_pos_right e (by positivity)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega

theorem signed_key {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    {n P : ℕ} (hn : s.card ≤ n) (hf : ∀ i ∈ s, (f i).natAbs ≤ P) :
    (∑ i ∈ s, f i).natAbs ≤ n*P := by
  classical
  have bound : (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
    clear hn hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  exact bound.trans ((sum_le_sum hf).trans (by simpa using Nat.mul_le_mul_right P hn))

/-- Two signed sums may use different subsets and signs. Coincident keys
    must be combined before applying this estimate. -/
theorem signed_collision {ι : Type*} (s t : Finset ι) (f g : ι → ℤ)
    {n P L : ℕ} (hn : 32 ≤ n) (hp : P ≤ 2^(3*n/5+1)) (hl : 20 ≤ L)
    (hs : s.card ≤ n) (ht : t.card ≤ n)
    (hf : ∀ i ∈ s, (f i).natAbs ≤ P) (hg : ∀ i ∈ t, (g i).natAbs ≤ P)
    (hne : ∑ i ∈ s, f i ≠ ∑ i ∈ t, g i) :
    2^L * pairCount (highPrimes (2^L)) (fun (p : ℕ) (v : ℤ) => v % (p : ℤ))
        (∑ i ∈ s, f i) (∑ i ∈ t, g i) ≤ 3*n*(highPrimes (2^L)).card := by
  apply dyadic_collision hl _ _ hne
  have x := signed_key s f hs hf
  have y := signed_key t g ht hg
  rw [sub_eq_add_neg]
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rw [Int.natAbs_neg]
  apply lt_of_le_of_lt (Nat.add_le_add x y)
  simpa only [two_mul,add_mul] using key_envelope hn hp

#print axioms Stage48.linear_guard
#print axioms Stage48.key_envelope
#print axioms Stage48.signed_key
#print axioms Stage48.signed_collision
end Stage48
