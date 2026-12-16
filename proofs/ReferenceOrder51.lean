import SuffixLaw51
import PrimeMenu
import Labels
import Ranks

/-! Links to the unchanged historical core modules and the reference draw
order in witness.py and symmetric.py. No analytic premise is discharged
by these identities and no RAM instruction list is replaced. -/
namespace Stage51.Probability
open Stage48.Randomness Stage49.Randomness
set_option maxHeartbeats 1800000

theorem alias_matches (n L : Nat) (K : Nat → Nat → Tree) :
    aliasTrialTree L (attempts n L) K = primeTrial n L K := by
  unfold aliasTrialTree primeTrial
  rw [Nat.pow_succ,Nat.mul_comm (2^L) 2]

theorem label_matches (P : Nat) (a : Odds) (K : Nat → Tree) :
    labelTree a.den a.num P K = label P a K := rfl

/-- Physical primary prime followed by exactly n phase words.
The base phase is not resampled for translated probes. -/
def primePhaseTree (L k n : Nat) (K : Nat → List Nat → Tree) : Tree :=
  primeTree L k (fun P => residues P n (K P))

theorem primePhase_read {w : Nat} (ρ : Nat → BitVec w) (L k n r : Nat)
    (K : Nat → List Nat → Tree) :
    (primePhaseTree L k n K).read (fun i => ρ (r+i)) =
      match firstGood ρ (2^L) (primeTest L) k r with
      | none => false
      | some (z,s) => (K (candidate L z) (residueList ρ (candidate L z) n s)).read
          (fun j => ρ (s+n+j)) := by
  unfold primePhaseTree primeTree
  rw [retry_read]
  cases h : firstGood ρ (2^L) (primeTest L) k r with
  | none => rfl
  | some a =>
    rcases a with ⟨z,s⟩
    exact residues_read ρ _ n s (K _)

/-- Translation acts on one indexed coordinate only. The list of rows
is in base, 0, ..., n-1 order, not a product of independent phases. -/
def halfTurn (P : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | 0, x::xs => ((x+P/2)%P)::xs
  | i+1, x::xs => x::halfTurn P i xs

def probePhases (P n : Nat) (x : List Nat) : List (List Nat) :=
  x :: (List.range n).map (fun i => halfTurn P i x)

def sharedPhaseTree (L k n : Nat) (K : Nat → List (List Nat) → Tree) : Tree :=
  primePhaseTree L k n (fun P x => K P (probePhases P n x))

theorem sharedPhase_read {w : Nat} (ρ : Nat → BitVec w) (L k n r : Nat)
    (K : Nat → List (List Nat) → Tree) :
    (sharedPhaseTree L k n K).read (fun i => ρ (r+i)) =
      match firstGood ρ (2^L) (primeTest L) k r with
      | none => false
      | some (z,s) => (K (candidate L z)
          (probePhases (candidate L z) n (residueList ρ (candidate L z) n s))).read
          (fun j => ρ (s+n+j)) := by
  unfold sharedPhaseTree
  exact primePhase_read ρ L k n r _

/-- Complete alias bank in physical order. Return none on the first
exhausted prime sampler. A guard timeout is a separate reject, not a
conditional renormalization of this bank. -/
def bankRead {w : Nat} (ρ : Nat → BitVec w) (n L : Nat) :
    Nat → Nat → Option (List (Nat × Nat) × Nat)
  | 0,r => some ([],r)
  | q+1,r =>
    match firstGood ρ (2^L) (primeTest L) (attempts n L) r with
    | none => none
    | some (z,s) =>
      match bankRead ρ n L q (s+1) with
      | none => none
      | some (xs,t) => some ((candidate L z,(ρ s).toNat%2^(L+1))::xs,t)

theorem bank_read {w : Nat} (ρ : Nat → BitVec w) (n L q r : Nat)
    (K : List (Nat × Nat) → Tree) :
    (bank n L q K).read (fun i => ρ (r+i)) =
      match bankRead ρ n L q r with
      | none => false
      | some (xs,t) => (K xs).read (fun i => ρ (t+i)) := by
  induction q generalizing r K with
  | zero => rfl
  | succ q ih =>
    rw [bank,←alias_matches,aliasTrial_read,bankRead]
    cases h : firstGood ρ (2^L) (primeTest L) (attempts n L) r with
    | none => rfl
    | some a =>
      rcases a with ⟨z,s⟩
      simp only
      rw [ih]
      split <;> rfl

/-- Flatten the fixed physical label positions in their existing order.
The branch continuation sees all labels, not discarded residues. -/
def labelsRead {w : Nat} (ρ : Nat → BitVec w) (P : Nat) :
    List Odds → Nat → List Nat
  | [],_ => []
  | a::as,r => drawLabel ρ r P a :: labelsRead ρ P as (r+2)

theorem labels_read {w : Nat} (ρ : Nat → BitVec w) (P r : Nat)
    (as : List Odds) (K : List Nat → Tree) :
    (labels P as K).read (fun i => ρ (r+i)) =
      (K (labelsRead ρ P as r)).read (fun i => ρ (r+2*as.length+i)) := by
  induction as generalizing r K with
  | nil => rfl
  | cons a as ih =>
    rw [labels,Stage49.Randomness.label_read,labelsRead,ih]
    simp only [List.length_cons]
    have he : (fun i => ρ (r+2+2*as.length+i)) =
        (fun i => ρ (r+2*(as.length+1)+i)) := by
      funext i
      congr 1
      omega
    rw [he]

/-- The new raw-rank menu is identical to the existing multiplicity-
bearing occurrence law after deterministic unranking. -/
theorem mapped_ranks (gs : List RunPair) (N : Nat) (K : List Occurrence → Tree) :
    residues (span gs) N (fun rs => K (rs.map (unrank gs 0))) =
      manyRanks gs N K := by
  induction N generalizing K with
  | zero => rfl
  | succ N ih =>
    rw [residues,manyRanks]
    congr 1
    funext i
    exact ih (fun t => K (unrank gs 0 i::t))

theorem sampled_matches (gs : List RunPair) (N : Nat) (K : List Occurrence → Tree) :
    rankTree (span gs) N false (fun rs => K (rs.map (unrank gs 0))) =
      rankSamples gs N K := by
  unfold rankTree rankSamples
  split
  · rfl
  · simp only [Bool.false_eq_true,if_false]
    exact mapped_ranks gs N K

#print axioms alias_matches
#print axioms label_matches
#print axioms primePhase_read
#print axioms sharedPhase_read
#print axioms bank_read
#print axioms labels_read
#print axioms mapped_ranks
#print axioms sampled_matches
end Stage51.Probability
