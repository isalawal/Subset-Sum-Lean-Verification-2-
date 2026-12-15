import Continuous
noncomputable section
namespace Stage46
open Complex Finset Filter
open scoped Topology
variable (a b c d : Coefs) (l : ℝ)
set_option maxHeartbeats 1200000

theorem sampled_sector (N : ℕ) (hN : 16 < N) (hl : 0 ≤ l) (x : ℂ) (h : ℝ) (hx : |x.im| ≤ h)
    (ht : l * envelope a b h Real.sinh < Real.pi / 2) :
    let B := Real.cos (l * envelope a b h Real.sinh)
    let C := sampled a b c d l 0 N x
    let H := sampled a b c d l 1 N x
    0 < B ∧ B ≤ C.re ∧ ‖H/C‖ ≤
      (envelope a b h Real.cosh + envelope c d 0 Real.cosh)/B := by
  intro B C H
  let U (m n : ℕ) := sampled a b c d l m n x
  constructor
  · have hn := mul_nonneg hl ((abs_nonneg _).trans (poly_strip a b x h hx).2)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht⟩
  · change B ≤ (U 0 N).re ∧ ‖U 1 N/U 0 N‖ ≤ _
    let v := shifted N a b c d x
    let w (i : Fin N) := exp (l * v i)
    have hg (m : ℕ) : U m N = (∑ i : Fin N, w i * (v i)^m) / N := by
      unfold U sampled grid
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    have hc : U 0 N = (∑ i : Fin N, w i) / N := by simp [hg]
    have hh : U 1 N = (∑ i : Fin N, w i * v i) / N := by simp [hg]
    have hn : 0 < N := by omega
    obtain ⟨h₁,h₂⟩ := finite_sector N hN a b c d x h l hx hl ht
    rw [hc,hh,div_natCast_re,le_div_iff₀ (by positivity : (0:ℝ) < N),mul_comm B,
      div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0)]
    exact ⟨h₁,h₂⟩

/-- The same lower bound holds for the complex integral. Prove the
    lower bound first so that division is continuous at the limit. -/
theorem continuous_sector (hl : 0 ≤ l) (x : ℂ) (h : ℝ) (hx : |x.im| ≤ h)
    (ht : l * envelope a b h Real.sinh < Real.pi / 2) :
    let B := Real.cos (l * envelope a b h Real.sinh)
    let C := inner a b c d l 0 x
    let H := inner a b c d l 1 x
    0 < B ∧ B ≤ C.re ∧ ‖H/C‖ ≤
      (envelope a b h Real.cosh + envelope c d 0 Real.cosh)/B := by
  intro B C H
  let R := envelope a b h Real.cosh + envelope c d 0 Real.cosh
  let U (m N : ℕ) := sampled a b c d l m N x
  have lim (m : ℕ) : Tendsto (U m) atTop (𝓝 (inner a b c d l m x)) :=
    (uniform_inner a b c d l hl m (h+1)).tendsto_at
      (show |x.im| < h+1 by linarith)
  have ev : ∀ᶠ N in atTop, B ≤ (U 0 N).re ∧ ‖U 1 N / U 0 N‖ ≤ R/B := by
    filter_upwards [eventually_gt_atTop 16] with N hN
    exact (sampled_sector a b c d l N hN hl x h hx ht).2
  have hb : 0 < B := by
    have hn := mul_nonneg hl ((abs_nonneg _).trans (poly_strip a b x h hx).2)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht⟩
  have hc : B ≤ C.re :=
    ge_of_tendsto (continuous_re.continuousAt.tendsto.comp (lim 0)) (ev.mono fun _ h => h.1)
  have hn : C ≠ 0 := norm_pos_iff.mp (hb.trans_le (hc.trans (re_le_norm _)))
  exact ⟨hb,hc,le_of_tendsto ((lim 1).div (lim 0) hn).norm (ev.mono fun _ h => h.2)⟩

#print axioms sampled_sector
#print axioms continuous_sector
end Stage46
