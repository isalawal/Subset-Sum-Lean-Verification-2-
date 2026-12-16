import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/- This refinement of the Erdős central binomial argument follows the partition
   in Mathlib/NumberTheory/Bertrand.lean (Patrick Stevens and Bolton Bailey,
   Apache 2.0). We retain all large prime factors instead of excluding them. -/
namespace Stage48
open Nat Finset
set_option maxHeartbeats 1500000

def primesTo (n : ℕ) := (range (n+1)).filter Nat.Prime
def highPrimes (n : ℕ) := (primesTo (2*n)).filter (fun p => ¬p ≤ n)
theorem mem_high {n p : ℕ} : p ∈ highPrimes n ↔ p.Prime ∧ n < p ∧ p ≤ 2*n := by
  simp [highPrimes,primesTo,Nat.lt_succ_iff]
  tauto

theorem binom_split {n : ℕ} (hn : 2 < n) :
    centralBinom n ≤ ((2*n)^sqrt (2*n) * 4^(2*n/3)) * (2*n)^(highPrimes n).card := by
  let f (p : ℕ) := p^(centralBinom n).factorization p
  have pos : 1 ≤ 2*n := by omega
  have point (p : ℕ) : f p ≤ 2*n := pow_factorization_choose_le (by omega)
  have all : centralBinom n = ∏ p ∈ primesTo (2*n), f p := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    symm
    apply prod_filter_of_ne
    intro p _ h
    by_contra he
    simp [f,factorization_eq_zero_of_not_prime _ he] at h
  rw [all,← prod_filter_mul_prod_filter_not (primesTo (2*n)) (· ≤ n)]
  apply Nat.mul_le_mul
  · have cut : ∏ p ∈ (primesTo (2*n)).filter (· ≤ n), f p =
        ∏ p ∈ primesTo (2*n/3), f p := by
      symm
      apply prod_subset
      · intro p hp
        simp only [primesTo,mem_filter,mem_range] at hp ⊢
        exact ⟨⟨by omega,hp.2⟩,by omega⟩
      · intro p hp no
        simp only [primesTo,mem_filter,mem_range] at hp no
        have hcut : ¬ p < 2*n/3 + 1 := fun h => no ⟨h,hp.1.2⟩
        have k : 2*n < 3*p := by omega
        unfold f
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.2 k,pow_zero]
    rw [cut,← prod_filter_mul_prod_filter_not (primesTo (2*n/3)) (· ≤ sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' (fun p _ => point p)).trans ?_
      rw [prod_const]
      apply Nat.pow_le_pow_right pos
      have card : (Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by simp
      refine (card_le_card ?_).trans card.le
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp h).2.one_lt.le,h'⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' (fun p hp => (?_ : f p ≤ p))).trans ?_
      · obtain ⟨h,h'⟩ := mem_filter.mp hp
        apply (Nat.pow_le_pow_right (mem_filter.mp h).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h'))
      · exact Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
  · simpa only [prod_const,highPrimes] using
      (Finset.prod_le_prod' (s := highPrimes n) (fun p _ => point p))

/-- All rounding losses, including the central-binomial denominator, are charged here. -/
theorem small_loss (L : ℕ) (h : 20 ≤ L) :
    6 * ((L+1) * (2^((L+2)/2) + 1)) ≤ 2^L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    match L with
    | 0 | 1 => omega
    | k+2 =>
      by_cases h₀ : 20 ≤ k
      · have t := ih k (by omega) h₀
        rw [show (k+2+2)/2 = (k+2)/2+1 by omega,pow_succ,pow_add (2:ℕ) k 2]
        have r := Nat.mul_le_mul_right (2^((k+2)/2)) (show 4 ≤ 2*k by omega)
        nlinarith only [t,r,h₀]
      · have e : k = 18 ∨ k = 19 := by omega
        rcases e with rfl|rfl <;> decide

theorem dyadic_count (L : ℕ) (h : 20 ≤ L) :
    2^L ≤ 2*(L+1)*(highPrimes (2^L)).card := by
  let n := 2^L
  let k := (highPrimes n).card
  have a : 2 < n := lt_of_lt_of_le (by decide : 2 < 2^20)
    (Nat.pow_le_pow_right (by decide) h)
  have e : 2*n = 2^(L+1) := by rw [pow_succ,mul_comm]
  have t : 2^(2*n) ≤ 2^((L+1)*(sqrt (2*n)+1)+2*(2*n/3)+(L+1)*k) := by
    calc
      _ = 4^n := by rw [pow_mul]; rfl
      _ ≤ 2*n*(centralBinom n) := four_pow_le_two_mul_self_mul_centralBinom _ (by omega)
      _ ≤ 2*n*(((2*n)^sqrt (2*n) * 4^(2*n/3)) * (2*n)^k) := Nat.mul_le_mul_left _ (binom_split a)
      _ = _ := by
        rw [pow_add (2:ℕ) _ ((L+1)*k),pow_add (2:ℕ) _ (2*(2*n/3)),pow_mul,pow_mul,pow_mul,
            pow_succ (2^(L+1)) (sqrt (2*n)),← e]
        ring
  have v := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp t
  have x : sqrt (2*n) ≤ 2^((L+2)/2) := by
    refine (Nat.sqrt_le_sqrt ?_).trans (Nat.sqrt_eq' _).le
    rw [← pow_mul,e]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have u : 6*((L+1)*(sqrt (2*n)+1)) ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right x 1)))
      (small_loss L h)
  change n ≤ 2*(L+1)*k
  rw [mul_assoc]
  omega
#print axioms Stage48.binom_split
#print axioms Stage48.small_loss
#print axioms Stage48.dyadic_count
end Stage48
