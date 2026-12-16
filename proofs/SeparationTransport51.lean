import PlanOrder51
import Mathlib.Data.Finset.Powerset
import PrimeDensityPort51
import RawBudget51

/-! Selective port of the historical finite prime divisor and sparse
separation argument (v44 PrimeAmplification, Stage48 Sampling/Sparse,
Stage50 Primary50). The event is over the same accepted primary prime
alphabet; no additional prime hypothesis or conditional work law. -/
namespace Stage51.Probability.SeparationTransport
open Stage48 Stage51.Probability
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem distinct_prime_product_dvd (T : Finset Nat) (n : Nat)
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

theorem prime_divisor_power_le (T : Finset Nat) (n q : Nat) (hn : 0 < n)
    (hp : ∀ p ∈ T, Nat.Prime p) (hd : ∀ p ∈ T, p ∣ n)
    (hq : ∀ p ∈ T, q ≤ p) : q^T.card ≤ n := by
  have hprod : q^T.card ≤ ∏ p ∈ T, p := by
    calc
      q^T.card = ∏ _p ∈ T, q := by simp
      _ ≤ ∏ p ∈ T, p := by exact Finset.prod_le_prod' hq
  exact hprod.trans (Nat.le_of_dvd hn (distinct_prime_product_dvd T n hp hd))

def divisorPrimes (T : Finset Nat) (n : Nat) := T.filter (fun p => p ∣ n)

theorem prime_divisor_count (T : Finset Nat) (n q R : Nat)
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

theorem mod_collision_dvd (p : Nat) (x y : Int)
    (h : x % (p : Int) = y % (p : Int)) : p ∣ (x-y).natAbs := by
  exact Int.natCast_dvd.mp (Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h))

def colliding (L : Nat) (x y : Int) :=
  (highPrimes (2^L)).filter (fun p : Nat => x % (p:Int) = y % (p:Int))

theorem dyadic_collision {L B : Nat} (h : 20 ≤ L) (x y : Int)
    (hne : x ≠ y) (size : (x-y).natAbs < 2^B) :
    2^L*(colliding L x y).card ≤ 3*B*(highPrimes (2^L)).card := by
  let T := highPrimes (2^L)
  have hp : 0 < L := by omega
  have e : (x-y).natAbs < (2^L)^(B/L+1) := by
    rw [← pow_mul]
    apply lt_of_lt_of_le size
    apply Nat.pow_le_pow_right (by decide)
    have k := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (B/L))
    rw [mul_comm]; exact k.le
  have hn : 0 < (x-y).natAbs := by
    exact Nat.pos_of_ne_zero (by simpa [sub_eq_zero] using hne)
  have hc := prime_divisor_count T (x-y).natAbs (2^L) (B/L) hn
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) e
    (fun p hv => (mem_high.mp hv).1) (fun p hv => (mem_high.mp hv).2.1.le)
  have hsub : colliding L x y ⊆ divisorPrimes T (x-y).natAbs := by
    intro p hm
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨ht, mod_collision_dvd p x y he⟩
  calc
    _ ≤ 2^L*(B/L) := Nat.mul_le_mul_left _ ((card_le_card hsub).trans hc)
    _ ≤ (2*(L+1)*T.card)*(B/L) := Nat.mul_le_mul_right _ (dyadic_count L h)
    _ = (2*(L+1)*(B/L))*T.card := by ring
    _ ≤ (3*L*(B/L))*T.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = 3*(L*(B/L))*T.card := by ring
    _ ≤ 3*B*T.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

def exactLayer (d s : Nat) := (range d).powersetCard s
def sumWeight (w : Nat → Int) (S : Finset Nat) := ∑ i ∈ S, w i

def separate (m k : Nat) (w : Nat → Int) (P : Nat) : Prop :=
  ∀ R ∈ exactLayer (2*m) (4*k), ∀ X ⊆ R, ∀ Y ⊆ R,
    sumWeight w X % (P:Int) = sumWeight w Y % (P:Int) → sumWeight w X = sumWeight w Y

theorem bad_primary {L B m k : Nat} {w : Nat → Int} (hl : 20 ≤ L)
    (hw : ∀ X ⊆ range (2*m), ∀ Y ⊆ range (2*m),
        (sumWeight w X - sumWeight w Y).natAbs < 2^B) :
    let T := highPrimes (2^L)
    2^L * (T.filter (fun p => ¬separate m k w p)).card ≤
      (2*m).choose (4*k) * (2^(4*k) * (2^(4*k) * (3*B*T.card))) := by
  intro T
  let badXY := fun X Y => T.filter (fun p : Nat =>
    sumWeight w X ≠ sumWeight w Y ∧ sumWeight w X % (p:Int) = sumWeight w Y % (p:Int))
  let U := fun R : Finset Nat => R.powerset.biUnion (fun X => R.powerset.biUnion (badXY X))
  have sub : T.filter (fun p => ¬separate m k w p) ⊆ (exactLayer (2*m) (4*k)).biUnion U := by
    intro p hp
    obtain ⟨ht,h⟩ := mem_filter.mp hp
    unfold separate at h
    push_neg at h
    obtain ⟨R,hr,X,hx,Y,hy,he,hn⟩ := h
    exact mem_biUnion.mpr ⟨R,hr,mem_biUnion.mpr ⟨X,mem_powerset.mpr hx,
      mem_biUnion.mpr ⟨Y,mem_powerset.mpr hy,mem_filter.mpr ⟨ht,hn,he⟩⟩⟩⟩
  have pair (X Y : Finset Nat) (hx : X ⊆ range (2*m)) (hy : Y ⊆ range (2*m)) :
      2^L * (badXY X Y).card ≤ 3*B*T.card := by
    by_cases h : sumWeight w X = sumWeight w Y
    · simp [badXY,h]
    exact le_trans (Nat.mul_le_mul_left _ (card_le_card (fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩)))
      (dyadic_collision hl _ _ h (hw X hx Y hy))
  have bound (R : Finset Nat) (hr : R ∈ exactLayer (2*m) (4*k)) :
      2^L * (U R).card ≤ 2^(4*k)*(2^(4*k)*(3*B*T.card)) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hr
    have card : R.powerset.card = 2^(4*k) := by rw [card_powerset,hc]
    unfold U
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mul_sum]
    apply le_trans (b := ∑ _ ∈ R.powerset, 2^(4*k)*(3*B*T.card)) _ (by simp [card])
    apply sum_le_sum
    intro X hx
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mul_sum]
    apply le_trans (b := ∑ _ ∈ R.powerset, 3*B*T.card) _ (by simp [card])
    exact sum_le_sum (fun Y hy => pair X Y ((mem_powerset.mp hx).trans hs) ((mem_powerset.mp hy).trans hs))
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
  rw [mul_sum]
  exact (sum_le_sum bound).trans_eq (by simp [exactLayer])

/-- The original separation event, now over the same actual primeCount
denominator as primePlan. A fixed transformed indexed weight vector is
required before this prime choice; it is not selected after separation. -/
theorem primary_transport {n b m k : Nat} (w : Nat → Int)
    (hn : 2^256≤n) (hb : b<2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (hw : ∀ X ⊆ range (2*m), ∀ Y ⊆ range (2*m),
      (sumWeight w X-sumWeight w Y).natAbs < 2^(b+10*n)) :
    (∑ p ∈ highPrimes (2^Stage49.Randomness.primary n),
      if ¬separate m k w p then (1:ℝ) else 0) /
      Stage49.Randomness.primeCount (Stage49.Randomness.primary n) ≤ 1/1024 := by
  let L := Stage49.Randomness.primary n
  let S := highPrimes (2^L)
  have hn' : 1024≤n := by omega
  have hl : 20≤L := (Stage49.Randomness.frozen_primes hn').1
  have hc : 0<S.card := by
    have h := dyadic_count L hl
    by_contra! hz
    rw [show (highPrimes (2^L)).card=0 from Nat.eq_zero_of_le_zero hz,mul_zero] at h
    exact (Nat.not_le_of_gt (Nat.pow_pos (by decide))) h
  have hcr : (0:ℝ)<S.card := by exact_mod_cast hc
  rw [exact_prime_count,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change ((S.filter (fun p => ¬separate m k w p)).card:ℝ)/S.card ≤ 1/1024
  apply le_trans _ (LossBudget.sparse_loss hn hb hm hk)
  apply (div_le_div_iff₀ hcr (by positivity)).mpr
  have h := bad_primary (L := L) (B := b+10*n) (k := k) hl hw
  have ha : 2^L*(S.filter (fun p => ¬separate m k w p)).card ≤
      (2*m).choose (4*k)*2^(8*k)*3*(b+10*n)*S.card := by
    apply h.trans_eq
    rw [show 8*k=4*k+4*k by omega,pow_add]
    unfold S
    ring
  change ((S.filter (fun p => ¬separate m k w p)).card:ℝ)*2^L ≤ _
  rw [mul_comm _ ((2:ℝ)^L)]
  exact_mod_cast ha

#print axioms distinct_prime_product_dvd
#print axioms dyadic_collision
#print axioms bad_primary
#print axioms primary_transport
end
end Stage51.Probability.SeparationTransport
