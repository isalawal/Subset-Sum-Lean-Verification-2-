import Compute
namespace Stage47
open Stage46 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem strict_ok {a b : Box} {x y : ℝ} (hx : Holds a x) (hy : Holds b y)
    (h : below a b = true) : x < y := by
  simp [below] at h
  exact lt_of_le_of_lt (hx h.1.1).2 ((div_lt_div_of_pos_right
    (by exact_mod_cast h.2 : (a.hi:ℝ) < b.lo) dr).trans_le (hy h.1.2).1)

theorem exp_lt {a b : Box} {x y : ℝ} (hx : Holds a x) (hy : Holds b y)
    (h : below (ex a) b = true) : Real.exp x < y :=
  strict_ok (ex_ok hx) hy h

theorem lambda_bounds : 6931/10000 < lambda₂ ∧ lambda₂ < 69315/100000 := by
  constructor
  · simpa using strict_ok (frac_ok 6931 10000) lambda_ok (by decide +kernel)
  · simpa using strict_ok lambda_ok (frac_ok 69315 100000) (by decide +kernel)

theorem lambda_pos : 0 < lambda₂ := by linarith [lambda_bounds.1]
def envBox (a : List ℤ) (plus : Bool) :=
  total (fun j =>
    let x := frac (j+1) 10
    let m := add (ab (frac (entry a j) coeffDen)) (ab (frac (entry a (j+16)) coeffDen))
    let z := if plus then add (ex x) (ex (neg x)) else sub (ex x) (ex (neg x))
    mul m (scaleDown z 2)) 16

noncomputable def env (a : List ℤ) (f : ℝ → ℝ) :=
  envelope (co a 0) (co a 16) (1/10) f
theorem env_ok (a : List ℤ) (u : Bool) :
    Holds (envBox a u) (env a (if u then Real.cosh else Real.sinh)) := by
  let F (j : ℕ) := (|(entry a j:ℝ)/coeffDen|+|(entry a (j+16):ℝ)/coeffDen|) *
    (if u then Real.cosh else Real.sinh) (((j:ℝ)+1)*(1/10))
  have eq : env a (if u then Real.cosh else Real.sinh) = ∑ j ∈ range 16, F j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [env,envelope,F,co]
  rw [eq]
  apply total_ok
  intro j _
  have k : Holds (frac (j+1) 10) (((j:ℝ)+1)*(1/10)) := by
    simpa [div_eq_mul_inv] using frac_ok (j+1) 10
  apply mul_ok (add_ok (ab_ok (frac_ok _ _)) (ab_ok (frac_ok _ _)))
  cases u
  · simpa [Real.sinh_eq] using scale_ok (sub_ok (ex_ok k) (ex_ok (neg_ok k))) 2
  · simpa [Real.cosh_eq] using scale_ok (add_ok (ex_ok k) (ex_ok (neg_ok k))) 2

theorem normR : env rCoeffs Real.cosh < 3962/1000 := by
  simpa using strict_ok (env_ok rCoeffs true) (frac_ok 3962 1000) (by decide +kernel)
theorem normS : env sCoeffs Real.cosh < 3957/1000 := by
  simpa using strict_ok (env_ok sCoeffs true) (frac_ok 3957 1000) (by decide +kernel)
theorem imR : env rCoeffs Real.sinh < 129113/100000 := by
  simpa using strict_ok (env_ok rCoeffs false) (frac_ok 129113 100000) (by decide +kernel)
theorem normSreal : envelope (co sCoeffs 0) (co sCoeffs 16) 0 Real.cosh < 36/10 := by
  unfold envelope
  simp only [mul_zero,Real.cosh_zero,mul_one]
  norm_num [Fin.sum_univ_succ,co,entry,sCoeffs,coeffDen,abs_of_neg,abs_of_pos]

theorem cosLower : 625/1000 < Real.cos (895/1000) := by
  simpa using strict_ok (frac_ok 625 1000) (trig_box_ok (frac_ok 895 1000)).1 (by decide +kernel)
theorem logLower : -(471/1000) < Real.log (625/1000) := by
  simpa using strict_ok (neg_ok (frac_ok 471 1000)) (ln_ok (frac_ok 625 1000)) (by decide +kernel)
theorem chSmall : Real.cosh (1/10) < 3/2 := by
  have p := strict_ok (ex_ok (frac_ok 1 10)) (whole_ok 2) (by decide +kernel)
  have h : Real.exp (1/10) < 2 := by simpa using p
  rw [Real.cosh_eq]
  linarith [Real.exp_lt_one_iff.mpr (show -(1/10:ℝ) < 0 by norm_num)]
#print axioms normR
#print axioms normS
#print axioms normSreal
#print axioms imR
#print axioms cosLower
#print axioms logLower
end Stage47
