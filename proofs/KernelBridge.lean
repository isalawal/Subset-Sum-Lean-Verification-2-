import Quadrature
namespace Stage47
open Stage46 Complex Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

noncomputable def wgt (a : List ℤ) (n i : ℕ) := unitWeight (value a n i)
noncomputable def wg4 (a : List ℤ) (n i : ℕ) := wgt a n i * (value a n i + 4)
noncomputable def normalAvg (n : ℕ) (a : List ℤ) := avg n (fun i => unitWeight (κ*value a n i))
noncomputable def cAvg (n i : ℕ) := realCorr n (wgt rCoeffs n) (wgt sCoeffs n) i
noncomputable def hAvg (n i : ℕ) := realCorr n (wg4 rCoeffs n) (wgt sCoeffs n) i +
  realCorr n (wgt rCoeffs n) (wg4 sCoeffs n) i - 8 * cAvg n i

theorem grid_eq (n : ℕ) (F : ℂ → ℂ) (g : ℕ → ℝ)
    (h : ∀ j, F (node n j) = (g j:ℂ)) : grid n F = (avg n g : ℂ) := by
  unfold grid avg
  simp_rw [h]
  push_cast
  rfl
theorem grid_normal (n : ℕ) (a : List ℤ) :
    grid n (normalF a) = (normalAvg n a : ℂ) := by
  apply grid_eq
  intro j
  have hz : poly (fun _ => 0) (fun _ => 0) (node n j) = 0 := by simp [poly]
  simp only [normalF,kernel,zero_add,hz,add_zero,pow_zero,mul_one,unitWeight,value,
    ofReal_exp,ofReal_mul,coe_trig,waveR,mul_assoc]

theorem grid_real (m n : ℕ) (x : ℝ) : (grid n (kernelF m x)).im = 0 := by
  let v (j : ℕ) := trigR rCoeffs (x+node n j) + value sCoeffs n j
  rw [grid_eq n _ (fun j => unitWeight (v j)*(v j)^m) ?_,ofReal_im]
  intro j
  simp only [kernelF,kernel,unitWeight,v,value,ofReal_exp,ofReal_mul,ofReal_pow,ofReal_add,
    coe_trig,waveR,ra,rb,sa,sb]

theorem c_real (P m : ℕ) (x : ℝ) : (C P m x).im = 0 := by
  unfold C mean
  split
  · have lim := (uniform_inner ra rb sa sb lambda₂ lambda_pos.le m 1).tendsto_at
      (show (x:ℂ) ∈ {z : ℂ | |z.im| < 1} by simp)
    have hi := continuous_im.continuousAt.tendsto.comp lim
    exact tendsto_nhds_unique hi (show Tendsto (fun n => (grid n (kernelF m x)).im)
      atTop (𝓝 0) from by simp_rw [grid_real]; exact tendsto_const_nhds)
  exact grid_real _ _ _

theorem sample_shift (a : List ℤ) {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    waveR a ((node n i:ℂ) + node n j) = (value a n ((i+j)%n) : ℂ) := by
  rw [← ofReal_add,← node_add,← coe_trig, node_period hn (i+j)]
  exact congrArg Complex.ofReal ((show Function.Periodic (trigR a) T from shift_trig a).nat_mul
    ((i+j)/n) (node n ((i+j)%n)))

theorem kernel_at {n : ℕ} (hn : 0 < n) (i j m : ℕ) :
    kernelF m (node n i) (node n j) =
      ((wgt rCoeffs n ((i+j)%n) * wgt sCoeffs n j *
        (value rCoeffs n ((i+j)%n) + value sCoeffs n j)^m : ℝ) : ℂ) := by
  have t : waveR sCoeffs (node n j) = (value sCoeffs n j:ℂ) := (coe_trig _ _).symm
  change exp (↑lambda₂*(waveR rCoeffs (↑(node n i)+↑(node n j))+waveR sCoeffs (node n j))) *
    (waveR rCoeffs (↑(node n i)+↑(node n j))+waveR sCoeffs (node n j))^m = _
  rw [sample_shift rCoeffs hn,t,mul_add,Complex.exp_add]
  simp only [wgt,unitWeight,ofReal_mul,ofReal_exp,ofReal_pow,ofReal_add]

theorem grid_c {n : ℕ} (hn : 0 < n) (i : ℕ) :
    grid n (kernelF 0 (node n i)) = (cAvg n i : ℂ) := by
  apply grid_eq
  intro j
  simpa using kernel_at hn i j 0

theorem grid_h {n : ℕ} (hn : 0 < n) (i : ℕ) :
    grid n (kernelF 1 (node n i)) = (hAvg n i : ℂ) := by
  let g (j : ℕ) := wgt rCoeffs n ((i+j)%n) * wgt sCoeffs n j *
      (value rCoeffs n ((i+j)%n) + value sCoeffs n j)^1
  rw [grid_eq n _ g (fun j => kernel_at hn i j 1)]
  apply congrArg Complex.ofReal
  unfold hAvg cAvg realCorr avg
  rw [← add_div,← mul_div_assoc,← sub_div,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply congrArg (fun t : ℝ => t / (n:ℝ))
  apply sum_congr rfl
  intro j _
  unfold g wg4
  ring

def Case (P n : ℕ) (g : ℤ) : Prop :=
  (Large P ∧ n = 288 ∧ g = largeError) ∨ (P=n ∧ 16 < n ∧ g = 0)
theorem Case.pos {P n g} (e : Case P n g) : 0 < n := by
  rcases e with ⟨_,rfl,_⟩|⟨_,h,_⟩ <;> omega
theorem Case.gap {P n g} (e : Case P n g) {f : ℂ → ℂ} {b : ℤ}
    (h : Strip f (1/10) b) {x : ℝ} (k : grid n f = (x:ℂ)) :
    |(mean P f).re-x| ≤ val (b*g) := by
  rcases e with ⟨hp,rfl,rfl⟩|⟨rfl,hn,rfl⟩
  · have t := (abs_re_le_norm _).trans (mean_gap h hp)
    rw [k,sub_re,ofReal_re] at t
    exact t.trans_eq (by simp [val,mul_div_assoc])
  · rw [mean,if_neg (by omega),k,ofReal_re,sub_self,abs_zero,mul_zero,val_zero]
#print axioms c_real
#print axioms grid_c
#print axioms grid_h
#print axioms grid_normal
#print axioms Case.gap
end Stage47
