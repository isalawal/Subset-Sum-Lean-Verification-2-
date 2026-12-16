import PrimeCode
import PrimeCounts
import Schedule

namespace Stage49.Randomness
open Stage48.Randomness BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1400000

variable {L w M n D A H Q : Nat} {v : Bool}

def capFactor (n L : Nat) := (2^L)^attempts n L

theorem prime_law (hL : L ≤ w) (hg : 2^L ≤ 2*(L+1)*primeCount L)
    (K : Nat → Tree) (f : Nat → Nat)
    (hk : ∀ i, i < 2^L → primeTest L i = true →
      Approx (2^w) M (2^(n^2/3)) A D v (K (candidate L i)) H (f (candidate L i))) :
    Approx (2^w) M (2^(n^2/3)) (A+1) (capFactor n L * (primeCount L * D))
      v (primeTree L (attempts n L) K) (H+attempts n L)
      (capFactor n L * primePay L f) := by
  rw [Nat.mul_left_comm (capFactor n L)]
  exact Approx.prime (g := primeTest L)
    (next := fun i => K (candidate L i)) (u := fun i => f (candidate L i)) hL hg hk

/-- Prime proposals use the accepted symbol, then draw an independent
    dyadic shift. Keep the entire shift in the experiment, even on a miss. -/
def primeTrial (n L : Nat) (K : Nat → Nat → Tree) :=
  primeTree L (attempts n L) (fun p => .ask (2*2^L) (K p))

theorem trial_law (hL : L+1 ≤ w) (hg : 2^L ≤ 2*(L+1)*primeCount L)
    (K : Nat → Nat → Tree) (f : Nat → Nat → Nat)
    (hk : ∀ p y, Approx (2^w) M (2^(n^2/3)) A D v (K p y) H (f p y)) :
    Approx (2^w) M (2^(n^2/3)) (A+1) (capFactor n L * (pairCount L * D))
      v (primeTrial n L K) (H+(1+attempts n L))
      (capFactor n L * pairPay L f) := by
  rw [pairCount,Nat.mul_comm (2*2^L),Nat.mul_assoc (primeCount L),
    ← Nat.add_assoc H,primeTrial,pairPay]
  apply prime_law (by omega) hg
  intro i hi hp
  have he : 2^w % (2*2^L) ≤ M := by
    rw [Nat.mul_comm 2,← Nat.pow_succ,dyadic_draw hL]; omega
  exact Approx.menu (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) he
    (fun y _ => hk _ y)

def bank (n L : Nat) : Nat → (List (Nat × Nat) → Tree) → Tree
  | 0, K => K []
  | q+1, K => primeTrial n L (fun p y => bank n L q (fun xs => K ((p,y)::xs)))

def bankPay (L : Nat) : Nat → (List (Nat × Nat) → Nat) → Nat
  | 0, f => f []
  | q+1, f => pairPay L (fun p y => bankPay L q (fun xs => f ((p,y)::xs)))

theorem bank_law (hL : L+1 ≤ w) (hg : 2^L ≤ 2*(L+1)*primeCount L)
    (K : List (Nat × Nat) → Tree) (f : List (Nat × Nat) → Nat)
    (hk : ∀ xs, xs.length = Q →
      Approx (2^w) M (2^(n^2/3)) A D v (K xs) H (f xs)) :
    Approx (2^w) M (2^(n^2/3)) (A+Q)
      (capFactor n L ^ Q * (pairCount L ^ Q * D)) v
      (bank n L Q K) (H+(1+attempts n L)*Q)
      (capFactor n L ^ Q * bankPay L Q f) := by
  induction Q generalizing K f with
  | zero =>
    rw [bank,bankPay,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
      Nat.one_mul,Nat.mul_zero]
    exact hk [] rfl
  | succ q ih =>
    have hs (p y : Nat) := ih (fun xs => K ((p,y)::xs)) (fun xs => f ((p,y)::xs))
      (fun xs h => hk _ (by simp [h]))
    have hx := trial_law hL hg _ _ hs
    have he : ∀ (F : Nat → Nat → Nat) (c : Nat),
        pairPay L (fun p y => c * F p y) = c * pairPay L F := by
      intro F c
      unfold pairPay primePay
      rw [← total_scale]
      apply totals
      intro i _
      split
      · exact total_scale _ _ (F (candidate L i))
      · rw [Nat.mul_zero]
    rw [he (fun p y => bankPay L q (fun xs => f ((p,y)::xs)))] at hx
    rw [bank,bankPay,Nat.mul_succ,← Nat.add_assoc H,
      Nat.pow_succ (capFactor n L),Nat.pow_succ (pairCount L)]
    rw [show (capFactor n L ^ q * capFactor n L) *
        (pairCount L ^ q * pairCount L * D) =
          capFactor n L*(pairCount L*(capFactor n L ^ q*(pairCount L ^ q*D))) by ac_rfl]
    rw [Nat.mul_comm (capFactor n L ^ q) (capFactor n L), Nat.mul_assoc (capFactor n L) (capFactor n L ^ q)]
    exact hx

/-- A visit can use y only when y<p. A large y is a trial miss.
    No renormalization after clipping is applied. -/
def clipped (p y : Nat) := if y < p then some (p,y) else none

theorem clipped_total (p d : Nat) (hp : p ≤ d) (f : Option (Nat×Nat) → Nat) :
    total d (fun y => f (clipped p y)) =
      total p (fun y => f (some (p,y))) + (d-p)*f none := by
  conv => lhs; arg 1; rw [← Nat.add_sub_of_le hp]
  rw [total_append]
  congr 1
  · exact totals fun i hi => by simp [clipped,hi]
  · rw [← total_const (d-p) (f none)]
    exact totals fun i _ => by simp [clipped,show ¬i+p<p by omega]

#print axioms prime_law
#print axioms trial_law
#print axioms bank_law
#print axioms clipped_total
end Stage49.Randomness
