import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
A finite Markov and counting bridge for the symmetric alias proposal.
This module uses Lean 4.19 and Mathlib, separately from the RAM proofs.
-/
namespace Stage48.Bounds
open Finset

def exceptional {α : Type*} (S : Finset α) (a b : α → ℕ) (n : ℕ) : Finset α :=
  S.filter fun i => n^2*(∑ j ∈ S, a j) < S.card * max (a i) (b i)

/-- The exception set depends on ordinary untagged supports only.
In particular it is independent of target, signing, and primes. -/
theorem exceptional_bound {α : Type*} (S : Finset α) (a b : α → ℕ) (n : ℕ)
    (hs : (∑ i ∈ S, b i) = ∑ i ∈ S, a i) :
    n^2*(exceptional S a b n).card ≤ 2*S.card := by
  let M := ∑ i ∈ S, a i
  let E := exceptional S a b n
  by_cases hz : M = 0
  · have ht : (∑ i ∈ S, (a i + b i)) = 0 := by
      rw [sum_add_distrib,hs]; exact congrArg (fun x => x+x) hz
    have hem : E = ∅ := by
      ext i
      simp
      intro hi
      obtain ⟨hi, hgt⟩ := mem_filter.mp hi
      have hv : a i + b i ≤ ∑ j ∈ S, (a j + b j) :=
        single_le_sum (f := fun j => a j + b j) (fun _ _ => Nat.zero_le _) hi
      have h0 : max (a i) (b i) = 0 := by omega
      rw [h0, mul_zero] at hgt
      omega
    change n^2 * E.card ≤ _
    simp [hem]
  have hpos : 0 < M := by omega
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = ∑ _i ∈ E, n^2*M := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; unfold E; ring
    _ ≤ ∑ i ∈ E, S.card * (a i + b i) := by
      apply sum_le_sum
      intro i hi
      have hg := (mem_filter.mp hi).2
      exact hg.le.trans (Nat.mul_le_mul_left _ (by omega))
    _ ≤ ∑ i ∈ S, S.card * (a i + b i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro _ _ _
      exact Nat.zero_le _
    _ = _ := by rw [←mul_sum,sum_add_distrib,hs]; unfold M; ring

theorem profile_density {α : Type*} {S : Finset α} {a b : α → ℕ} {i : α}
    {n m Z : ℕ} (hi : i ∈ S) (hgood : i ∉ exceptional S a b n)
    (hc : 2^(2*m) ≤ (2*m+1)*S.card)
    (hz : 2^m * (∑ j ∈ S, a j) ≤ Z) :
    4^(2*m)*max (a i) (b i) ≤ n^2*(2*m+1)*2^m*Z := by
  let s := max (a i) (b i)
  have h : S.card*s ≤ n^2*(∑ j ∈ S, a j) :=
    le_of_not_gt (fun h => hgood (mem_filter.mpr ⟨hi,h⟩))
  calc
    _ = 2^(2*m)*(2^m*2^m)*s := by
      rw [←pow_add,←two_mul,←mul_pow]; rfl
    _ ≤ ((2*m+1)*S.card)*(2^m*2^m)*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = ((2*m+1)*2^m*2^m)*(S.card*s) := by ring
    _ ≤ ((2*m+1)*2^m*2^m)*(n^2*(∑ j ∈ S, a j)) := Nat.mul_le_mul_left _ h
    _ = n^2*(2*m+1)*2^m*(2^m*(∑ j ∈ S, a j)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hz

/-- For the usual balanced layer, N=choose(m,k)^2, C=choose(2m,2k),
L the number of distinct signed sums, q=ceil(2^m/max(a,b)).
The full signing and balanced layer may vary *after* the split is fixed. -/
theorem profile_hit {α : Type*} {S : Finset α} {a b : α → ℕ} {i : α}
    {n m Z N C L q : ℕ} (hi : i ∈ S) (hgood : i ∉ exceptional S a b n)
    (hc : 2^(2*m) ≤ (2*m+1)*S.card)
    (hz : 2^m * (∑ j ∈ S, a j) ≤ Z)
    (hj : Z*N^2 ≤ 4^(2*m) * C * L) (hb : C ≤ (m+1)*N)
    (hq : 2^m ≤ q*max (a i) (b i)) :
    N ≤ n^2*(2*m+1)*(m+1)*q*L := by
  by_cases hN : N = 0
  · simp [hN]
  have hp := profile_density hi hgood hc hz
  let s := max (a i) (b i)
  let d := n^2*(2*m+1)*2^m
  have hx : 0 < 4^(2*m)*2^m*N :=
    Nat.mul_pos (Nat.mul_pos (by exact pow_pos (by decide) _) (by exact pow_pos (by decide) _))
      (by omega)
  apply le_of_mul_le_mul_left _ hx
  calc
    _ = 4^(2*m)*N^2*2^m := by ring
    _ ≤ 4^(2*m)*N^2*(q*s) := Nat.mul_le_mul_left _ hq
    _ = (N^2*q)*(4^(2*m)*s) := by ring
    _ ≤ (N^2*q)*(d*Z) := Nat.mul_le_mul_left _ hp
    _ = (d*q)*(Z*N^2) := by ring
    _ ≤ (d*q)*(4^(2*m)*C*L) := Nat.mul_le_mul_left _ hj
    _ ≤ (d*q)*(4^(2*m)*((m+1)*N)*L) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))
    _ = _ := by unfold d; ring

#print axioms exceptional_bound
#print axioms profile_density
#print axioms profile_hit
end Stage48.Bounds
