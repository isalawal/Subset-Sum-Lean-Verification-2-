import FiniteStrip
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace Stage46
open Complex Finset Filter
open scoped Topology
set_option maxHeartbeats 1600000

abbrev Coefs := Fin 16 → ℝ
variable (a b c d : Coefs) (l : ℝ)

theorem poly_period : Function.Periodic (poly a b) (T : ℂ) := by
  intro z
  unfold poly
  refine sum_congr rfl (fun j _ => ?_)
  have h : ((j.val:ℂ)+1)*(z+T) = ((j.val:ℂ)+1)*z + ↑(j.val+1 : ℕ)*(2*Real.pi) := by
    unfold T
    push_cast
    ring
  rw [h,Complex.cos_add_nat_mul_two_pi,Complex.sin_add_nat_mul_two_pi]

def kernel (m : ℕ) (x w : ℂ) :=
  let v := poly a b (x+w) + poly c d w
  exp (l * v) * v ^ m

def inner (m : ℕ) (x : ℂ) := coeff (kernel a b c d l m x) 0

/-- A uniform strip in the integration variable while the shift x
    itself ranges over a strip. Orders 0 and 1 are C and H. -/
theorem kernel_strip (hl : 0 ≤ l) (m : ℕ) (x : ℂ) (t u : ℝ)
    (hx : |x.im| ≤ t) (hu : 0 < u) :
    let A := envelope a b (t+u) Real.cosh + envelope c d u Real.cosh
    Strip (kernel a b c d l m x) u (Real.exp (l*A)*A^m) := by
  intro A
  have bound (w : ℂ) (hw : |w.im| ≤ u) : ‖poly a b (x+w) + poly c d w‖ ≤ A :=
    (norm_add_le _ _).trans (add_le_add
      (poly_strip a b (x+w) (t+u) (by rw [add_im]; exact (abs_add_le _ _).trans (add_le_add hx hw))).1
      (poly_strip c d w u hw).1)
  have hA := (norm_nonneg _).trans (bound 0 (by simpa using hu.le))
  refine ⟨hu,by positivity,?_,?_,?_⟩
  · intro w
    simp only [kernel,← add_assoc,poly_period a b (x+w),poly_period c d w]
  · intro w _
    unfold kernel poly
    fun_prop
  · intro w hw
    unfold kernel
    dsimp only
    rw [norm_mul,norm_exp,norm_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((re_le_norm _).trans (bound w hw)) hl))
      (pow_le_pow_left₀ (norm_nonneg _) (bound w hw) m) (by positivity) (Real.exp_pos _).le

def sampled (m N : ℕ) (x : ℂ) := grid N (kernel a b c d l m x)

theorem uniform_inner (hl : 0 ≤ l) (m : ℕ) (t : ℝ) :
    TendstoUniformlyOn (sampled a b c d l m) (inner a b c d l m)
      atTop {x : ℂ | |x.im| < t} := by
  let A := envelope a b (t+1) Real.cosh + envelope c d 1 Real.cosh
  let M := Real.exp (l*A)*A^m
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε he => ?_)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M/ε)
  filter_upwards [eventually_gt_atTop N] with j hj
  intro x hx
  change |x.im| < t at hx
  have h : 2*M/ε < (j:ℝ) := hN.trans (by exact_mod_cast hj)
  have hu : (j:ℝ) ≤ Real.exp (1*j)-1 := by rw [one_mul]; linarith [Real.add_one_le_exp (j:ℝ)]
  have hj' : 0 < j := by omega
  rw [dist_comm,dist_eq_norm]
  refine (trapezoid (kernel_strip a b c d l hl m x t 1 hx.le one_pos) j hj').trans_lt ?_
  exact (div_lt_iff₀ (lt_of_lt_of_le (by positivity : (0:ℝ) < j) hu)).mpr
    (by rw [mul_comm ε]; exact (div_lt_iff₀ he).mp (h.trans_le hu))

theorem inner_entire (hl : 0 ≤ l) (m : ℕ) :
    Differentiable ℂ (inner a b c d l m) := by
  intro x
  let t := |x.im|+1
  have hx : x ∈ {z : ℂ | |z.im| < t} := by simp [t]
  have ho : IsOpen {z : ℂ | |z.im| < t} := isOpen_lt continuous_im.abs continuous_const
  have h := (uniform_inner a b c d l hl m t).tendstoLocallyUniformlyOn
  refine (h.differentiableOn ?_ ho).differentiableAt (ho.mem_nhds hx)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Differentiable.differentiableOn
  unfold sampled grid kernel poly
  fun_prop (disch := assumption)

#print axioms poly_period
#print axioms kernel_strip
#print axioms uniform_inner
#print axioms inner_entire
end Stage46
