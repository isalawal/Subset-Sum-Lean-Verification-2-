import LimitSector
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace Stage46
open Complex Finset
set_option maxHeartbeats 1500000

/-- Real parameters absorb the factor ln 2 and the moment slope p or q.
    In particular v may be negative. -/
def outer (C H : ℂ → ℂ) (u v w : ℝ) (x : ℂ) : ℂ :=
  (2 + 2*cos x) * exp (u + v*(H x/C x) - w*log (C x))

theorem outer_strip (C H : ℂ → ℂ) (u v w h B R : ℝ) (hh : 0 < h) (hw : 0 ≤ w)
    (hc : Differentiable ℂ C) (hy : Differentiable ℂ H)
    (pc : Function.Periodic C (T : ℂ)) (ph : Function.Periodic H (T : ℂ))
    (sector : ∀ x : ℂ, |x.im| ≤ h → 0 < B ∧ B ≤ (C x).re ∧ ‖H x/C x‖ ≤ R) :
    Strip (outer C H u v w) h
      ((2+2*Real.cosh h)*Real.exp (u+|v| * R-w*Real.log B)) := by
  have hp := Real.cosh_pos h
  refine ⟨hh,by positivity,?_,?_,?_⟩
  · intro x
    have e : cos (x + T) = cos x := by
      unfold T
      push_cast
      exact Complex.cos_periodic x
    rw [outer,outer,e,pc x,ph x]
  · intro x hx
    obtain ⟨hb,hc',_⟩ := sector x hx
    have hpos := hb.trans_le hc'
    have slit : C x ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hpos)
    have nz : C x ≠ 0 := norm_pos_iff.mp (hpos.trans_le (re_le_norm _))
    have der : DifferentiableAt ℂ (fun z => log (C z)) x := (hc x).clog slit
    have ratio : DifferentiableAt ℂ (fun z => H z/C z) x := (hy x).div (hc x) nz
    unfold outer
    fun_prop (disch := assumption)
  · intro x hx
    obtain ⟨hb,hc',hr⟩ := sector x hx
    have mag : ‖(2:ℂ) + 2*cos x‖ ≤ 2+2*Real.cosh h := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_ofNat]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (trig_strip x h hx).1 (by norm_num))
    have hv : v*(H x/C x).re ≤ |v| * R := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans hr) (abs_nonneg _)
    have hm := Real.log_le_log hb (hc'.trans (re_le_norm _))
    rw [outer,norm_mul,norm_exp]
    apply mul_le_mul mag _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    simp only [sub_re,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,log_re]
    exact sub_le_sub (add_le_add le_rfl hv) (mul_le_mul_of_nonneg_left hm hw)

variable (a b c d : Coefs) (l : ℝ)

theorem kernel_period (m : ℕ) (x : ℂ) :
    kernel a b c d l m (x+T) = kernel a b c d l m x := by
  funext z
  have e : x+T+z = x+z+T := by ring
  simp only [kernel,e,poly_period a b (x+z)]

theorem moment_strip (hl : 0 ≤ l) (h u v w : ℝ) (hh : 0 < h)
    (hw : 0 ≤ w) (ht : l * envelope a b h Real.sinh < Real.pi / 2) :
    let B := Real.cos (l * envelope a b h Real.sinh)
    let R := (envelope a b h Real.cosh + envelope c d 0 Real.cosh)/B
    Strip (outer (inner a b c d l 0) (inner a b c d l 1) u v w) h
      ((2+2*Real.cosh h)*Real.exp (u+|v| * R-w*Real.log B)) := by
  intro B R
  have per (m : ℕ) : Function.Periodic (inner a b c d l m) (T:ℂ) := by
    intro x
    unfold inner
    rw [kernel_period]
  exact outer_strip _ _ u v w h B R hh hw (inner_entire a b c d l hl 0)
    (inner_entire a b c d l hl 1) (per 0) (per 1)
    (fun x hx => continuous_sector a b c d l hl x h hx ht)

theorem sampled_moment_strip (N : ℕ) (hN : 16 < N) (hl : 0 ≤ l) (h u v w : ℝ) (hh : 0 < h)
    (hw : 0 ≤ w) (ht : l * envelope a b h Real.sinh < Real.pi / 2) :
    let B := Real.cos (l * envelope a b h Real.sinh)
    let R := (envelope a b h Real.cosh + envelope c d 0 Real.cosh)/B
    Strip (outer (fun x => sampled a b c d l 0 N x) (fun x => sampled a b c d l 1 N x) u v w) h
      ((2+2*Real.cosh h)*Real.exp (u+|v| * R-w*Real.log B)) := by
  intro B R
  have per (m : ℕ) : Function.Periodic (fun x => sampled a b c d l m N x) (T:ℂ) := by
    intro x
    exact congrArg (grid N) (kernel_period a b c d l m x)
  have diff (m : ℕ) : Differentiable ℂ (sampled a b c d l m N) := by
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    unfold sampled grid kernel poly
    fun_prop (disch := assumption)
  exact outer_strip _ _ u v w h B R hh hw (diff 0) (diff 1) (per 0) (per 1)
    (fun x hx => sampled_sector a b c d l N hN hl x h hx ht)

#print axioms sampled_moment_strip
#print axioms outer_strip
#print axioms kernel_period
#print axioms moment_strip
end Stage46
