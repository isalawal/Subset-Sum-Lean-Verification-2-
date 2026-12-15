import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace SubsetSumTransfer

/-- Finite geometric identity, with no analytic or convergence premise. -/
theorem grid_geom_identity (z : ℂ) (N : ℕ) :
    (z-1)*(∑ j ∈ Finset.range N, z^j) = z^N-1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem grid_geom_zero (z : ℂ) (N : ℕ) (hz : z^N=1) (hne : z≠1) :
    (∑ j ∈ Finset.range N, z^j)=0 := by
  have h := grid_geom_identity z N
  rw [hz, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)


end SubsetSumTransfer

/-! The finite geometric tail and limit step in the periodic strip
trapezoid certificate. This does NOT assert the contour coefficient bound,
primitive-root alias reindexing, or interval transcendental evaluator proof.
These hypotheses must come from the continuous analytic construction. -/
open scoped BigOperators
namespace SubsetSumTransfer

theorem geometric_positive_tail_identity (q : ℝ) (L : ℕ) :
    (1-q)*(∑ j ∈ Finset.range L, q^(j+1)) = q-q^(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ q (L+1)]
    ring

theorem geometric_positive_tail (q : ℝ) (L : ℕ) (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑ j ∈ Finset.range L, q^(j+1)) ≤ q/(1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr hq1)).2
  rw [mul_comm, geometric_positive_tail_identity]
  linarith [pow_nonneg hq (L+1)]

/-- Explicit positive and negative alias coefficient series, bounded uniformly
in the finite truncation length. q=exp(-hN) in the analytic-strip application. -/
theorem finite_alias_tail_bound (c d : ℕ → ℂ) (M q : ℝ) (L : ℕ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ j, ‖c j‖ ≤ M*q^(j+1)) (hd : ∀ j, ‖d j‖ ≤ M*q^(j+1)) :
    ‖∑ j ∈ Finset.range L, (c j+d j)‖ ≤ 2*M*(q/(1-q)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range L, ‖c j+d j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range L, (2*M)*q^(j+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := (norm_add_le (c j) (d j)).trans (add_le_add (hc j) (hd j))
      nlinarith only [h]
    _ = (2*M)*(∑ j ∈ Finset.range L, q^(j+1)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (geometric_positive_tail q L hq hq1) (by positivity)

/-- Pass the uniform finite bound to the actual residual, once its convergent
alias expansion is proved. The approximation hypothesis is explicit. -/
theorem alias_limit_bound (e : ℂ) (c d : ℕ → ℂ) (M q : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ j, ‖c j‖ ≤ M*q^(j+1)) (hd : ∀ j, ‖d j‖ ≤ M*q^(j+1))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
      ‖e-∑ j ∈ Finset.range L, (c j+d j)‖ ≤ ε) :
    ‖e‖ ≤ 2*M*(q/(1-q)) := by
  by_contra! h
  let ε : ℝ := (‖e‖-2*M*(q/(1-q)))/2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨L,hL⟩ := happrox ε he
  let v := ∑ j ∈ Finset.range L, (c j+d j)
  have hv : ‖v‖ ≤ 2*M*(q/(1-q)) := finite_alias_tail_bound c d M q L hM hq hq1 hc hd
  have htri : ‖e‖ ≤ ‖e-v‖+‖v‖ := by
    calc
      _ = ‖(e-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  change ‖e-v‖ ≤ ε at hL
  dsimp [ε] at hL
  linarith

/-- The rationalized form of the strip alias tail used in the certificate. -/
theorem strip_tail_rewrite (M x : ℝ) (hx : 0 < x) :
    2*M*(Real.exp (-x)/(1-Real.exp (-x))) = 2*M/(Real.exp x-1) := by
  have h : 1 < Real.exp x := by simpa using Real.exp_lt_exp.mpr hx
  have hp : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
  have hn : Real.exp x-1 ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have hh : 1-Real.exp (-x) ≠ 0 := ne_of_gt (sub_pos.mpr (by
    simpa using Real.exp_lt_exp.mpr (show -x < 0 by linarith)))
  rw [Real.exp_neg] at hh ⊢
  field_simp [hp, hn, hh] <;> ring

/-- Final strip bound from the coefficient envelope and the actual alias
expansion. hN is the product of strip half-width and grid length. -/
theorem analytic_strip_tail (e : ℂ) (c d : ℕ → ℂ) (M hN : ℝ)
    (hM : 0 ≤ M) (hh : 0 < hN)
    (hc : ∀ j, ‖c j‖ ≤ M*(Real.exp (-hN))^(j+1))
    (hd : ∀ j, ‖d j‖ ≤ M*(Real.exp (-hN))^(j+1))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
      ‖e-∑ j ∈ Finset.range L, (c j+d j)‖ ≤ ε) :
    ‖e‖ ≤ 2*M/(Real.exp hN-1) := by
  rw [← strip_tail_rewrite M hN hh]
  exact alias_limit_bound e c d M (Real.exp (-hN)) hM (le_of_lt (Real.exp_pos _))
    (by simpa using Real.exp_lt_exp.mpr (show -hN < 0 by linarith)) hc hd happrox

#print axioms geometric_positive_tail_identity
#print axioms geometric_positive_tail
#print axioms finite_alias_tail_bound
#print axioms alias_limit_bound
#print axioms strip_tail_rewrite
#print axioms analytic_strip_tail
end SubsetSumTransfer
