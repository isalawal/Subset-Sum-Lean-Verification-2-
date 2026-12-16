import Box
import PrimeBase

namespace Stage49.Randomness
open Stage48.Randomness

def primePay (L : Nat) (f : Nat → Nat) :=
  total (2^L) (fun i => if primeTest L i then f (candidate L i) else 0)

def primeCount (L : Nat) := primePay L (fun _ => 1)
def pairCount (L : Nat) := 2*2^L * primeCount L

/-- This is the full dyadic experiment. If y ≥ p it still counts once. -/
def pairPay (L : Nat) (f : Nat → Nat → Nat) :=
  primePay L (fun p => total (2*2^L) (f p))

end Stage49.Randomness
