import SeriesBridge51

/-! Actual last arithmetic of Circle.tilted and Circle.test in fixed.py.
The ratio and log inputs must still be produced by the preceding numerical
kernels. This lemma does not assume the desired five-score conclusion. -/
namespace GateB.Numerics
noncomputable section
set_option maxHeartbeats 2000000

def scoreScale : ℝ := 2^160
def kappaReal : ℝ := 103462910/100000000

theorem near_scaled (a d : Int) (hd : 0 < d) :
    |(near a d:ℝ)/scoreScale - (a:ℝ)/(d:ℝ)/scoreScale| ≤ 1/2^161 := by
  have h := near_real a d hd
  rw [←sub_div,abs_div,abs_of_pos (by norm_num [scoreScale] : 0<scoreScale)]
  apply (div_le_iff₀ (by norm_num [scoreScale] : 0<scoreScale)).mpr
  norm_num [scoreScale]
  exact h

/-- Exact raw expressions in tilted and test, before as_test. -/
def gridScores (c hr hs lc lr ls kr ks : Int) : Fin 5 → Int :=
  ![near (hr+hs) c-lc,
    near (hr*103462910) (c*100000000)-lr,
    near (hs*103462910) (c*100000000)-ls,
    kr-lr,ks-ls]

def exactScores (r s Lc Lr Ls R K : ℝ) : Fin 5 → ℝ :=
  ![r+s-Lc,kappaReal*r-Lr,kappaReal*s-Ls,R-Lr,K-Ls]

private theorem scaled_kappa (a c : Int) (hc : 0<c) :
    ((a*103462910:Int):ℝ)/((c*100000000:Int):ℝ)/scoreScale =
      kappaReal*((a:ℝ)/(c:ℝ)/scoreScale) := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  push_cast
  unfold kappaReal
  field_simp [cp.ne'] <;> ring

theorem actual_grid_from_components (c hr hs lc lr ls kr ks : Int) (hc : 0<c)
    (r s Lc Lr Ls R K : ℝ)
    (hR : |(hr:ℝ)/(c:ℝ)/scoreScale-r| ≤ 1/2^118)
    (hS : |(hs:ℝ)/(c:ℝ)/scoreScale-s| ≤ 1/2^118)
    (hcL : |(lc:ℝ)/scoreScale-Lc| ≤ 1/2^119)
    (hrL : |(lr:ℝ)/scoreScale-Lr| ≤ 1/2^119)
    (hsL : |(ls:ℝ)/scoreScale-Ls| ≤ 1/2^119)
    (hkr : |(kr:ℝ)/scoreScale-R| ≤ 1/2^118)
    (hks : |(ks:ℝ)/scoreScale-K| ≤ 1/2^118) :
    ∀ i, |(gridScores c hr hs lc lr ls kr ks i:ℝ)/scoreScale -
      exactScores r s Lc Lr Ls R K i| ≤ 1/2^114 := by
  have d := near_scaled (hr+hs) c hc
  push_cast at d
  rw [add_div,add_div] at d
  have den : 0<c*100000000 := Int.mul_pos hc (by decide)
  have a := near_scaled (hr*103462910) (c*100000000) den
  rw [scaled_kappa hr c hc] at a
  have e := near_scaled (hs*103462910) (c*100000000) den
  rw [scaled_kappa hs c hc] at e
  have d' := abs_le.mp d
  have a' := abs_le.mp a
  have e' := abs_le.mp e
  have r' := abs_le.mp hR
  have s' := abs_le.mp hS
  have cl := abs_le.mp hcL
  have rl := abs_le.mp hrL
  have sl := abs_le.mp hsL
  have rk := abs_le.mp hkr
  have sk := abs_le.mp hks
  intro i
  fin_cases i <;> simp [gridScores,exactScores] <;>
    push_cast <;> rw [sub_div,abs_le] <;>
    norm_num [kappaReal] at * <;> constructor <;> linarith

#print axioms near_scaled
#print axioms actual_grid_from_components
end
end GateB.Numerics
