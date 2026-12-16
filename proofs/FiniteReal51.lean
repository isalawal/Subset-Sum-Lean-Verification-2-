import FiniteLaw51
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Exact bridge from the common integer law to a real-valued finite
expectation. This is not yet a refinement of Stage50.Coupled.full. -/
namespace Stage51.Probability
open Stage48.Randomness Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def FinitePlan.idealReal : FinitePlan → ℝ
  | .leaf b => if b then 1 else 0
  | .menu d next => (∑ i ∈ range d, (next i).idealReal) / d
  | .capped d g _ next =>
    (∑ i ∈ range d, if g i then (next i).idealReal else 0) / acceptedCount d g

private theorem range_total (d : Nat) (f : Nat → Nat) :
    total d f = ∑ i ∈ range d, f i := by
  induction d with
  | zero => simp [total]
  | succ d ih => rw [total,ih,sum_range_succ]

theorem ExactMass.real_eq {Q : FinitePlan} {D p : Nat} (h : ExactMass Q D p) :
    Q.idealReal = (p:ℝ)/D := by
  induction h with
  | leaf b D hD =>
    have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
    cases b <;> simp [FinitePlan.idealReal,hD']
  | @menu d C next f hd hC kids ih =>
    have hC' : (C:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    have e : (∑ i ∈ range d, (next i).idealReal) = (total d f:ℝ)/C := by
      rw [range_total,Nat.cast_sum,Finset.sum_div]
      exact Finset.sum_congr rfl (fun i hi => ih i (mem_range.mp hi))
    rw [FinitePlan.idealReal,e,Nat.cast_mul]
    field_simp
  | @capped d k C g next f hg hC kids ih =>
    have hC' : (C:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
    have hg' : (acceptedCount d g:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
    have e : (∑ i ∈ range d, if g i then (next i).idealReal else 0) =
        (selected d g f:ℝ)/C := by
      rw [selected,range_total,Nat.cast_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hgi : g i = true
      · simp only [hgi,if_true]
        exact ih i (mem_range.mp hi) hgi
      · simp [hgi]
    rw [FinitePlan.idealReal,e,Nat.cast_mul]
    field_simp
  | @scale P E q h c hc ih =>
    rw [ih,Nat.cast_mul,Nat.cast_mul]
    have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
    have hD' : (E:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.pos)
    field_simp

/-- The historic rational risk threshold, with no floating point step.
The inequality is on the same ideal plan, not on an unrelated event. -/
theorem ExactMass.margin {Q : FinitePlan} {D p : Nat} (h : ExactMass Q D p)
    (hr : 1-Q.idealReal ≤ 1/12 + 7/1024) : 2795*D ≤ 3072*p := by
  rw [h.real_eq] at hr
  have hD : (0:ℝ) < D := by exact_mod_cast h.pos
  have he : (2795:ℝ)*D ≤ 3072*p := by
    have hx : (2795:ℝ)/3072 ≤ (p:ℝ)/D := by linarith
    have hy := (le_div_iff₀ hD).mp hx
    linarith
  exact_mod_cast he

#print axioms ExactMass.real_eq
#print axioms ExactMass.margin
end
end Stage51.Probability
