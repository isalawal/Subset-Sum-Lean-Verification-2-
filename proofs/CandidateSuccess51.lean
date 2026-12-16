import PlanOrder51
import JointSuccess51

/-! Frozen schedule instantiation of the complete plan. No new timing
constant or input promise. The only remaining inputs are actual menus,
historical risk refinement for this plan, and the same-program true-leaf
traces. All n+1 residuals are charged. -/
namespace Stage51.Probability
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Bounds
open Stage48.Randomness Stage49.Randomness Stage49.RAM
set_option maxHeartbeats 2200000

def rowTrials (n q : Nat) := targets n*(n+1)*(n^12*q)

private theorem label_factors (n J Z N : Nat) :
    J*(N+2*(n*Z)) = J*N+2*n*J*Z := by
  rw [Nat.mul_add]
  congr 1
  ac_rfl

theorem candidate_words_bound {n q J Z : Nat} (hn : 1024 ≤ n) :
    candidateWords n (rowTrials n q) J (n*Z) (2^digits n) ≤
      (n+1)*schedule n (targets n) q J Z (2^digits n) := by
  let N := 2^digits n
  let Q := rowTrials n q
  have hl := frozen_primes hn
  have ha := attempt_cap (n := n) (L := primary n) (by omega) (by omega)
  have hb := attempt_cap (n := n) (L := secondary n) (by omega) (by omega)
  have hT : 0 < targets n := by unfold targets; omega
  have hRank : J*N ≤ targets n*J*N := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hT
  have hRow : rowWords n Q J (n*Z) N ≤ targets n*J*N+2*n*J*Z+(n^3+1)*Q := by
    unfold rowWords
    rw [label_factors]
    exact Nat.add_le_add (Nat.add_le_add_right hRank _) (Nat.mul_le_mul_right Q (show 1+attempts n (secondary n) ≤ n^3+1 by omega))
  let prefixCost := 2*n+2*coreSize n+(n^3+1)
  let row := targets n*J*N+2*n*J*Z+(n^3+1)*Q
  have hPrefix : n+attempts n (primary n)+2*middle n+n ≤ prefixCost := by
    unfold prefixCost middle coreSize
    omega
  have hs : row+prefixCost = schedule n (targets n) q J Z N := by
    change targets n*J*N+2*n*J*Z+(n^3+1)*Q+
      (2*n+2*coreSize n+(n^3+1)) =
      2*n+2*coreSize n+(1+Q)*(n^3+1)+2*n*J*Z+targets n*J*N
    rw [Nat.add_mul 1 Q (n^3+1),Nat.one_mul,Nat.mul_comm Q (n^3+1)]
    omega
  have he : (n+1)*rowWords n Q J (n*Z) N+
      (n+attempts n (primary n)+2*middle n+n) ≤ (n+1)*(row+prefixCost) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hRow)
      (Nat.le_trans hPrefix (Nat.le_mul_of_pos_left _ (by omega)))
  change candidateWords n Q J (n*Z) N ≤ _
  unfold candidateWords
  rw [hs] at he
  simpa only [Nat.add_assoc] using he

theorem candidate_calls_bound (n q : Nat) :
    candidateCalls n (rowTrials n q) ≤ (n+1)*calls n (targets n) q := by
  change (n+1)*rowTrials n q+1 ≤ (n+1)*(1+rowTrials n q)
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Actual reference-order finite-plan instance of the already audited
Machine.Success theorem. No existential choice of a new instruction list.
The remaining risk and true-leaf premises explicitly refer to this plan. -/
theorem candidate_success {n q J Z g : Nat} {x : Instance n}
    (P : List Instr) (m : Memory x) (s : CandidateSpec)
    (hg : guarded n x.bits) (hg' : (g-1)^2 < n)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*g)) (hZ : Z ≤ 2^(17*g))
    (menus : MenuBounds n (2^tieLog n) (wordLength n x.bits)
      (2^(2*(n+x.bits))) (rowTrials n q) J (n*Z) (2^digits n) s)
    (risk : 1-(candidatePlan n (2^tieLog n) s).idealReal ≤ 1/12+7/1024)
    (found : ∀ ρ, (candidatePlan n (2^tieLog n) s).tape.read ρ = true → Found P x m ρ) :
    Success P x m := by
  have hn : 1024 ≤ n := by have := hg.1; omega
  have fits := candidate_fits proved_prime_density hn s menus
  have hH := all_probe_horizon hg hg' hq hJ hZ (candidate_words_bound (q := q) (J := J) (Z := Z) hn)
  have hA := all_probe_retry_allowance hg hg' hq hJ hZ (candidate_calls_bound n q)
  exact success_of_real_risk P m _ fits hH (Nat.le_refl _) (Nat.pow_pos (by decide)) hA risk found

#print axioms candidate_words_bound
#print axioms candidate_calls_bound
#print axioms candidate_success
end Stage51.Probability
