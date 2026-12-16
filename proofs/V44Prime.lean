import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace SubsetSumAudit
section
variable {π α β : Type*} [DecidableEq β]
def pairCount (T : Finset π) (f : π → α → β) (x y : α) : ℕ :=
  (T.filter fun p => f p x = f p y).card

end
/-- Distinct prime divisors have a product dividing the original integer. -/
theorem distinct_prime_product_dvd (T : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ T, Nat.Prime p) (hd : ∀ p ∈ T, p ∣ n) :
    (∏ p ∈ T, p) ∣ n := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p T hpT ih =>
    have hp' := hp p (Finset.mem_insert_self p T)
    obtain ⟨a, ha⟩ := hd p (Finset.mem_insert_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hp r (Finset.mem_insert_of_mem hr)
    have hdT : ∀ r ∈ T, r ∣ a := by
      intro r hr
      have hrp : r ≠ p := by
        intro e
        exact hpT (e ▸ hr)
      have h := hd r (Finset.mem_insert_of_mem hr)
      rw [ha] at h
      rcases (hT r hr).dvd_mul.mp h with h | h
      · exact False.elim (hrp ((Nat.prime_dvd_prime_iff_eq (hT r hr) hp').mp h))
      · exact h
    obtain ⟨c, hc⟩ := ih a hT hdT
    refine ⟨c, ?_⟩
    rw [Finset.prod_insert hpT, ha, hc, mul_assoc]

/-- A product of distinct prime divisors, all at least q, is at least q^card. -/
theorem prime_divisor_power_le (T : Finset ℕ) (n q : ℕ) (hn : 0 < n)
    (hp : ∀ p ∈ T, Nat.Prime p) (hd : ∀ p ∈ T, p ∣ n)
    (hq : ∀ p ∈ T, q ≤ p) : q^T.card ≤ n := by
  have hprod : q^T.card ≤ ∏ p ∈ T, p := by
    calc
      q^T.card = ∏ _p ∈ T, q := by simp
      _ ≤ ∏ p ∈ T, p := by
        exact Finset.prod_le_prod' hq
  exact hprod.trans (Nat.le_of_dvd hn (distinct_prime_product_dvd T n hp hd))

/-- Count prime divisors without logarithms. R is a certified exponent cap. -/
def divisorPrimes (T : Finset ℕ) (n : ℕ) : Finset ℕ := T.filter (fun p => p ∣ n)

theorem prime_divisor_count (T : Finset ℕ) (n q R : ℕ)
    (hn : 0 < n) (hq : 1 ≤ q) (hsize : n < q^(R+1))
    (hp : ∀ p ∈ T, Nat.Prime p) (hlow : ∀ p ∈ T, q ≤ p) :
    (divisorPrimes T n).card ≤ R := by
  have hh := prime_divisor_power_le (divisorPrimes T n) n q hn
    (fun p hp' => hp p (Finset.mem_filter.mp hp').1)
    (fun p hp' => (Finset.mem_filter.mp hp').2)
    (fun p hp' => hlow p (Finset.mem_filter.mp hp').1)
  by_contra h
  have hR : R+1 ≤ (divisorPrimes T n).card := by omega
  have hpow : q^(R+1) ≤ q^(divisorPrimes T n).card := by
    first | exact Nat.pow_le_pow_right hq hR | exact Nat.pow_le_pow_right (by omega : 0 < q) hR
  omega

/-- Equal integer remainders imply that the modulus divides the absolute difference. -/
theorem mod_collision_dvd (p : ℕ) (x y : ℤ)
    (h : x % (p : ℤ) = y % (p : ℤ)) : p ∣ (x-y).natAbs := by
  have hx := Int.emod_add_mul_ediv x (p : ℤ)
  have hy := Int.emod_add_mul_ediv y (p : ℤ)
  have hd : (p : ℤ) ∣ x-y := by
    refine ⟨x / (p : ℤ) - y / (p : ℤ), ?_⟩
    rw [mul_sub]
    linarith
  simpa using (Int.natAbs_dvd_natAbs.mpr hd)

/-- Uniform finite distinct-pair cap, with the prime count budget explicit. -/
theorem prime_pair_collision_cap (T : Finset ℕ) (x y : ℤ) (q R C : ℕ)
    (hne : x ≠ y) (hq : 1 ≤ q) (hsize : (x-y).natAbs < q^(R+1))
    (hp : ∀ p ∈ T, Nat.Prime p) (hlow : ∀ p ∈ T, q ≤ p)
    (hbudget : q*R ≤ C*T.card) :
    q*pairCount T (fun (p : ℕ) (v : ℤ) => v % (p : ℤ)) x y ≤ C*T.card := by
  have hn : 0 < (x-y).natAbs := by
    exact Nat.pos_of_ne_zero (by simpa [sub_eq_zero] using hne)
  have hc := prime_divisor_count T (x-y).natAbs q R hn hq hsize hp hlow
  have hsub : T.filter (fun p : ℕ => x % (p : ℤ) = y % (p : ℤ)) ⊆
      divisorPrimes T (x-y).natAbs := by
    intro p hm
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨ht, mod_collision_dvd p x y he⟩
  have hle := (Finset.card_le_card hsub).trans hc
  exact (Nat.mul_le_mul_left q hle).trans hbudget

/-- Elementary amplification bound on product counts, a bad outcomes and b good outcomes.
    No independence claim about an actual implementation is encoded here. -/
theorem failure_power_linear (a b r : ℕ) :
    a^r*((a+b)+r*b) ≤ (a+b)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : a*((a+b)+(r+1)*b) ≤ (a+b)*((a+b)+r*b) := by
      calc
        _ ≤ a*((a+b)+(r+1)*b) + (r+1)*b*b := by omega
        _ = _ := by ring
    calc
      _ = a^r*(a*((a+b)+(r+1)*b)) := by rw [pow_succ]; ring
      _ ≤ a^r*((a+b)*((a+b)+r*b)) := Nat.mul_le_mul_left _ hstep
      _ = (a+b)*(a^r*((a+b)+r*b)) := by ring
      _ ≤ (a+b)*(a+b)^(r+1) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (a+b) (r+1)]; ring

/-- A block of r independent trials has at most half failure mass when r*b ≥ a+b. -/
theorem failure_power_half (a b r : ℕ) (hD : 0 < a+b) (hr : a+b ≤ r*b) :
    2*a^r ≤ (a+b)^r := by
  have h := failure_power_linear a b r
  have hs : 2*(a+b) ≤ (a+b)+r*b := by omega
  have h' := (Nat.mul_le_mul_left (a^r) hs).trans h
  have h'' : (2*a^r)*(a+b) ≤ (a+b)^r*(a+b) := by
    calc
      _ = a^r*(2*(a+b)) := by ring
      _ ≤ (a+b)^(r+1) := h'
      _ = _ := by rw [pow_succ]
  exact Nat.le_of_mul_le_mul_right h'' hD

/-- Repeating L independent halving blocks gives failure mass at most 2^-L. -/
theorem failure_power_amplify (a b r L : ℕ) (hD : 0 < a+b) (hr : a+b ≤ r*b) :
    2^L*a^(r*L) ≤ (a+b)^(r*L) := by
  have h := failure_power_half a b r hD hr
  rw [pow_mul a r L, pow_mul (a+b) r L, ← mul_pow]
  exact Nat.pow_le_pow_left h L

end SubsetSumAudit
#print axioms SubsetSumAudit.prime_pair_collision_cap
#print axioms SubsetSumAudit.failure_power_amplify
