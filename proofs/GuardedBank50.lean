import FrozenWork50
namespace Stage50.Cost
open Finset Stage47 Stage48 Stage48.Reduction Stage49 Stage49.Frozen Stage49.Randomness
open Stage49.Physical Stage49.Sampling SmallLayer.Cube Stage50.Shared
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
variable {n m k b B : ℕ} {A : Physical.Mask} {c : Fin n → ℕ}

/-- The variable charge event in isolation. Extend this model to the
actual machine only after deterministic preprocessing and the remaining
work on every in-budget path have been bounded. -/
def atBudget (t : ℕ) (d : Family c B m k) : Family c B m k :=
  fun u A p _ => { d u A p with
    timeout := fun _ _ a =>
        overflow (n^12*rounds (base (encode c u) m k A)) (base (encode c u) m k A)
          (fun i => (target t i:ℤ)) (cut n) p a}

theorem guarded_bank (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000)) (hB : B ≤ 24*n)
    (hv : ∀ i, c i ≤ 2^b) {t : ℕ} (ht : t ≤ 2^b)
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (ha : A ∈ exactLayer (2*m) m)
    (d : Family c B m k) (u : Ties n B) :
    (Law.uniform _ (primaries hn)).ev (workAt hn (atBudget t d) u A) ≤ 1/1024 :=
  work hn hb hB hv ht hm hk ha (atBudget t d) u (fun _ _ _ _ _ _ h => h)

#print axioms guarded_bank
end
end Stage50.Cost
