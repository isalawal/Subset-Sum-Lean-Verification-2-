import FiniteComposition51
import FiniteReal51
import PrimeDensityPort51
import RawBudget51

/-! Final interface for the *same* finite plan and the *same* instruction
list. The prime-count premise is now discharged by the analytical port.
The concrete plan certificate, historical experiment equality, and
true-leaf trace are still necessary and are not assumed as new axioms. -/
namespace Stage51.Probability
open Stage48.Randomness Stage49.Randomness Stage49.Machine Stage49.Bounds
open BigOSpeedrun.SubsetSum SpeedrunDraft

theorem proved_prime_density : PrimeDensityPremise :=
  prime_density_port

theorem prime_fits_unconditional {n L w M H A : Nat}
    (hl : 20 ≤ L) (hw : L ≤ w) (K : Nat → FinitePlan)
    (hk : ∀ z, z < 2^L → primeTest L z = true →
      Fits (2^w) M (2^(n^2/3)) (K (candidate L z)) H A) :
    Fits (2^w) M (2^(n^2/3))
      (.capped (2^L) (primeTest L) (attempts n L) (fun z => K (candidate L z)))
      (H+attempts n L) (A+1) :=
  prime_fits proved_prime_density hl hw K hk

/-- Real probability of exactly Q, not merely a lower bound for some
unrelated analytical experiment. This is the remaining Gate C interface
to the port of Coupled.charged and Agent2's tables. -/
theorem success_of_real_risk {n H A M R : Nat} {x : Instance n}
    (P : List Instr) (m : Memory x) (Q : FinitePlan)
    (fits : Fits (2^wordLength n x.bits) M R Q H A)
    (hH : H ≤ ticks n) (hM : M ≤ 2^(2*(n+x.bits)))
    (hR : 0 < R) (hcalls : 1024*A ≤ R)
    (risk : 1-Q.idealReal ≤ 1/12 + 7/1024)
    (found : ∀ ρ, Q.tape.read ρ = true → Found P x m ρ) :
    Success P x m :=
  success_of_finite_plan P m Q fits hH hM hR hcalls
    (fun _ _ h => h.margin risk) found

#print axioms proved_prime_density
#print axioms prime_fits_unconditional
#print axioms success_of_real_risk
end Stage51.Probability
