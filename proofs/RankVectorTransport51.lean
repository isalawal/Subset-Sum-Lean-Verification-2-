import RowTransport51
import JointDraw

/-!
Candidate extension (not kernel-audited). A generic full-vector rank law.
It deliberately makes no claim to construct the concrete table-rank
bijection or discharge the fixed RAM refinement.
-/
namespace Stage51.Probability.RankVectorTransport
open Stage51.Probability Stage49.Sampling Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/- Historical Law and vectors are on Type 0. Match indices use that
exact universe, while the generic accumulator may use a larger one. -/
variable {M : Type} {V : Type*}

/-- Rank lookup is total, but only ranks in range S.card are averaged. -/
def liftRank (S : Finset M) (e : Fin S.card ≃ ↑S)
    (f : M → V) (fallback : V) (r : Nat) : V :=
  if hr : r < S.card then f (e ⟨r,hr⟩).val else fallback

theorem rank_mean (S : Finset M) (hS : S.Nonempty)
    (e : Fin S.card ≃ ↑S) (g : Nat → ℝ) (f : M → ℝ)
    (h : ∀ r : Fin S.card, g r.val = f (e r).val) :
    meanRange S.card g = (Law.uniform S hS).ev f := by
  change (∑ r ∈ range S.card, g r)/(S.card:ℝ) =
    (∑ m ∈ S, f m)/(S.card:ℝ)
  congr 1
  apply sum_bij (fun r hr => (e ⟨r,mem_range.mp hr⟩).val)
  · intro r hr
    exact (e ⟨r,mem_range.mp hr⟩).property
  · intro r hr s hs he
    have he' : e ⟨r,mem_range.mp hr⟩ = e ⟨s,mem_range.mp hs⟩ :=
      Subtype.ext he
    exact congrArg Fin.val (e.injective he')
  · intro m hm
    let r := e.symm ⟨m,hm⟩
    exact ⟨r.val,mem_range.mpr r.isLt,by
      change (e r).val=m
      simp [r]⟩
  · intro r hr
    exact h ⟨r,mem_range.mp hr⟩

/-- Accumulate a whole vector using each drawn rank, including zero pay. -/
def accumulate [Add V] (p : Nat → V) (z : V) : List Nat → V
  | [] => z
  | r::rs => accumulate p (z+p r) rs

/-- Any real-valued test of the final target vector has the same mean
under independent uniform ranks and historical independent uniform
matches. This is stronger than coordinatewise expectations. -/
theorem vectors_mean {T : Nat} (S : Finset M) (hS : S.Nonempty)
    (e : Fin S.card ≃ ↑S) (pay : M → Fin T → ℂ)
    (N : Nat) (z : Fin T → ℂ) (f : (Fin T → ℂ) → ℝ) :
    phaseMean S.card N
      (fun rs => f (accumulate (liftRank S e pay 0) z rs)) =
    (vectors S hS pay N z).ev f := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih =>
    calc
      _ = meanRange S.card (fun r => phaseMean S.card N
          (fun rs => f (accumulate (liftRank S e pay 0)
            (z+liftRank S e pay 0 r) rs))) := rfl
      _ = meanRange S.card (fun r =>
          (vectors S hS pay N (z+liftRank S e pay 0 r)).ev f) := by
            unfold meanRange
            congr 1
            exact sum_congr rfl (fun r _ => ih (z+liftRank S e pay 0 r))
      _ = (Law.uniform S hS).ev
          (fun m => (vectors S hS pay N (z+pay m)).ev f) := by
            apply rank_mean S hS e
            intro r
            simp [liftRank,r.isLt]
      _ = _ := rfl

#print axioms rank_mean
#print axioms vectors_mean
end
end Stage51.Probability.RankVectorTransport
