import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace SubsetSumTransfer
variable {G : Type*} [Fintype G] [DecidableEq G] [groupG : AddCommGroup G]
include groupG

noncomputable def circleMean (f : G → ℝ) : ℝ :=
  (∑ x : G, f x) / (Fintype.card G : ℝ)

noncomputable def expDensity (r : G → ℝ) (x : G) : ℝ :=
  Real.exp (r x) / circleMean (fun y => Real.exp (r y))

theorem circle_mean_positive (f : G → ℝ) (h : ∀ x, 0 < f x) :
    0 < circleMean f := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold circleMean
  exact div_pos (Finset.sum_pos (fun x _ => h x) Finset.univ_nonempty) hc

theorem exp_density_positive (r : G → ℝ) (x : G) : 0 < expDensity r x :=
  div_pos (Real.exp_pos _) (circle_mean_positive _ (fun _ => Real.exp_pos _))

theorem exp_density_mean (r : G → ℝ) : circleMean (expDensity r) = 1 := by
  have h := circle_mean_positive (fun x => Real.exp (r x)) (fun _ => Real.exp_pos _)
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card G))
  unfold circleMean expDensity
  rw [← Finset.sum_div]
  change ((∑ x : G, Real.exp (r x)) / ((∑ x : G, Real.exp (r x)) / (Fintype.card G : ℝ))) / (Fintype.card G : ℝ) = 1
  have hs : (∑ x : G, Real.exp (r x)) ≠ 0 := ne_of_gt (Finset.sum_pos (fun x _ => Real.exp_pos (r x)) Finset.univ_nonempty)
  field_simp [hc, hs] <;> ring

theorem circle_shift_sum (f : G → ℝ) (x : G) : (∑ w : G, f (x+w)) = ∑ w : G, f w := by
  refine Finset.sum_bij (fun w _ => x+w) ?_ ?_ ?_ ?_
  · simp
  · intro a ha b hb h
    exact add_left_cancel h
  · intro b hb
    exact ⟨b-x, Finset.mem_univ _, by
      change x + (b - x) = b
      rw [add_comm x (b-x), sub_add_cancel]⟩
  · intros; rfl

theorem circle_reflect_sum (f : G → ℝ) (z : G) : (∑ w : G, f (z-w)) = ∑ w : G, f w := by
  refine Finset.sum_bij (fun w _ => z-w) ?_ ?_ ?_ ?_
  · simp
  · intro a ha b hb h
    have h' := congrArg (fun u : G => z-u) h
    simpa using h'
  · intro b hb
    exact ⟨z-b, Finset.mem_univ _, sub_sub_cancel z b⟩
  · intros; rfl

theorem circle_mean_shift (f : G → ℝ) (x : G) : circleMean (fun w => f (x+w)) = circleMean f := by
  unfold circleMean
  rw [circle_shift_sum]

theorem circle_mean_bounds (f : G → ℝ) (l u : ℝ) (hl : ∀ x, l ≤ f x) (hu : ∀ x, f x ≤ u) :
    l ≤ circleMean f ∧ circleMean f ≤ u := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold circleMean
  constructor
  · apply (le_div_iff₀ hc).2
    calc
      _ = ∑ _ : G, l := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => hl x)
  · apply (div_le_iff₀ hc).2
    calc
      _ ≤ ∑ _ : G, u := Finset.sum_le_sum (fun x _ => hu x)
      _ = _ := by simp [mul_comm]

/-- Actual normalizers are bounded, hence so are the logarithmic scores. -/
theorem exp_density_log_bound (r : G → ℝ) (R : ℝ) (h : ∀ x, |r x| ≤ R) (x : G) :
    |Real.log (expDensity r x)| ≤ 2*R := by
  have hn := circle_mean_positive (fun x => Real.exp (r x)) (fun _ => Real.exp_pos _)
  have hb := circle_mean_bounds (fun x => Real.exp (r x)) (Real.exp (-R)) (Real.exp R)
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (h x)).1)
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (h x)).2)
  have hl := Real.log_le_log (Real.exp_pos (-R)) hb.1
  have hu := Real.log_le_log hn hb.2
  rw [Real.log_exp] at hl hu
  unfold expDensity
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hn), Real.log_exp]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h x)).1], by linarith [(abs_le.mp (h x)).2]⟩

noncomputable def filterK (r s : G → ℝ) (x w : G) : ℝ := expDensity (fun v => r (x+v)+s v) w
noncomputable def filterF (r : G → ℝ) (κ : ℝ) (w : G) : ℝ := expDensity (fun v => κ*r v) w
noncomputable def filterG (s : G → ℝ) (κ : ℝ) (w : G) : ℝ := expDensity (fun v => κ*s v) w

end SubsetSumTransfer
