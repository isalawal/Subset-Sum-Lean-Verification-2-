import EvalGrid

/-! Uniform approximation of individual real scores at finite P
by their real formulas with at most 1024 inner nodes. -/
namespace Stage48.Eval
open Stage46 Stage47 Complex Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem wave_bound {a : List ℤ} (ha : env a Real.cosh < 4) (x : ℝ) :
    |trigR a x| ≤ 4 := by
  have h : ‖waveR a x‖ ≤ 4 :=
    (poly_strip (co a 0) (co a 16) x (1/10) (by simp)).1.trans ha.le
  rw [← coe_trig,norm_real,Real.norm_eq_abs] at h
  exact h

private theorem exp_lower (x : ℝ) (h : -8 ≤ x) : 1/256 ≤ unitWeight x := by
  have hu := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h lambda_pos.le)
  rw [mul_neg,Real.exp_neg] at hu
  have he : Real.exp (lambda₂*8) = 256 := by simpa using (show Real.exp (lambda₂*↑(8:ℕ)) = 256 by rw [exp_bits]; norm_num)
  rw [he] at hu
  simpa only [one_div,unitWeight] using hu

private theorem mean_lower (P : ℕ) (hp : 0 < P) (f : ℝ → ℝ)
    (h : ∀ t, 1/256 ≤ f t) : 1/256 ≤ expectation P f := by
  have hb : (0:ℝ) < P := by exact_mod_cast hp
  rw [expectation,if_neg (by omega), le_div_iff₀ hb]
  have ht := Finset.sum_le_sum (s := range P) (fun j _ => h (T*j/P))
  simpa [Finset.sum_const,mul_comm] using ht

private theorem mass_lower (P : ℕ) (hp : 0 < P) (x : ℝ) : 1/256 ≤ mass P x := by
  apply mean_lower P hp
  intro w
  apply exp_lower
  unfold pair
  linarith [(abs_le.mp (wave_bound (show env rCoeffs Real.cosh < 4 by linarith [normR]) (x+w))).1,
    (abs_le.mp (wave_bound (show env sCoeffs Real.cosh < 4 by linarith [normS]) w)).1]

private theorem norm_lower (P : ℕ) (hp : 0 < P) {a : List ℤ} (ha : env a Real.cosh < 4) :
    1/256 ≤ normOne P a := by
  apply mean_lower P hp
  intro w
  apply exp_lower
  unfold κ
  linarith [(abs_le.mp (wave_bound ha w)).1]

private theorem weighted_bound (P : ℕ) (hp : 0 < P) (x : ℝ)
    {a : List ℤ} (ha : env a Real.cosh < 4) (z : ℝ) :
    |weighted P x a z / mass P x| ≤ 4 := by
  rw [abs_div,abs_of_pos (mass_pos P x),div_le_iff₀ (mass_pos P x)]
  unfold weighted mass expectation
  rw [if_neg (show P ≠ 0 by omega),if_neg (show P ≠ 0 by omega),abs_div,
    abs_of_pos (show (0:ℝ) < P by positivity),← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum ?_
  intro i _
  rw [abs_mul,abs_of_pos (show 0 < unitWeight _ from Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (wave_bound ha _) (Real.exp_pos _).le

private theorem ratio_bound {a b c d : ℝ}
    (hb : 1/256 ≤ b) (hd : 1/256 ≤ d) (hc : |c / d| ≤ 4)
    (h1 : |a-c| ≤ 1/2^128) (h2 : |b-d| ≤ 1/2^128) :
    |a/b-c/d| ≤ 1/2^117 := by
  have hb' : 0 < b := by linarith
  have hd' : 0 < d := by linarith
  rw [show a/b-c/d = ((a-c) - (c/d)*(b-d))/b by field_simp; ring,
    abs_div,abs_of_pos hb',div_le_iff₀ hb']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul hc h2 (abs_nonneg _) (by norm_num)]

private theorem log_bound {a b : ℝ} (ha : 1/256 ≤ a) (hb : 1/256 ≤ b)
    (h : |a-b| ≤ 1/2^128) : |lg a - lg b| ≤ 1/2^119 := by
  have step (u v : ℝ) (hu : 1/256 ≤ u) (hv : 1/256 ≤ v)
      (huv : u-v ≤ 1/2^128) : lg u-lg v ≤ 1/2^119 := by
    have u0 : 0 < u := by linarith
    have v0 : 0 < v := by linarith
    rw [lg,lg,← sub_div,div_le_iff₀ lambda_pos, ← Real.log_div u0.ne' v0.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos u0 v0)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ v0]
    linarith [mul_le_mul_of_nonneg_right lambda_bounds.1.le v0.le]
  obtain ⟨hl,hr⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [step b a hb ha (by linarith)],step a b ha hb hr⟩

private theorem lr_split (P : ℕ) (x : ℝ) :
    lrScore P x =
      weighted P x rCoeffs x / mass P x + weighted P x sCoeffs 0 / mass P x -
        lg (mass P x) := by
  have e : numerator P x = weighted P x rCoeffs x + weighted P x sCoeffs 0 := by
    unfold weighted numerator
    have cr : Continuous (fun w => unitWeight (pair x w)*trigR rCoeffs (x+w)) :=
      (weight_cont x).mul ((trig_cont _).comp (continuous_const.add continuous_id))
    have cs : Continuous (fun w => unitWeight (pair x w)*trigR sCoeffs (0+w)) := by
      simp only [zero_add]
      exact (weight_cont x).mul (trig_cont _)
    rw [← mean_add P cr cs]
    simp only [pair,zero_add,mul_add]
  rw [lr_eq,e,add_div]

/-- All five real scores, including the separate marginal tests.
The argument y need not align with the quadrature grid. -/
theorem score_gap {P : ℕ} (hp : 0 < P) (x y : ℝ) :
    |lrScore P x - lrScore (size P) x| ≤ 1/(2:ℝ)^115 ∧
    |highScore P x - highScore (size P) x| ≤ 1/(2:ℝ)^115 ∧
    |lowScore P x - lowScore (size P) x| ≤ 1/(2:ℝ)^115 ∧
    |lg (marginal P rCoeffs y) - lg (marginal (size P) rCoeffs y)| ≤ 1/(2:ℝ)^115 ∧
    |lg (marginal P sCoeffs y) - lg (marginal (size P) sCoeffs y)| ≤ 1/(2:ℝ)^115 := by
  have hq : 0 < size P := by unfold size; omega
  have hr : env rCoeffs Real.cosh < 4 := by linarith [normR]
  have hs : env sCoeffs Real.cosh < 4 := by linarith [normS]
  obtain ⟨c,r,s,zr,zs⟩ := inner_errors P x
  have h1 := mass_lower P hp x
  have h2 := mass_lower (size P) hq x
  obtain ⟨cl,cu⟩ := abs_le.mp (log_bound h1 h2 c)
  obtain ⟨rl,ru⟩ := abs_le.mp (ratio_bound h1 h2 (weighted_bound _ hq x hr x) r c)
  obtain ⟨sl,su⟩ := abs_le.mp (ratio_bound h1 h2 (weighted_bound _ hq x hs 0) s c)
  obtain ⟨al,au⟩ := abs_le.mp (log_bound (norm_lower _ hp hr) (norm_lower _ hq hr) zr)
  obtain ⟨el,eu⟩ := abs_le.mp (log_bound (norm_lower _ hp hs) (norm_lower _ hq hs) zs)
  rw [lr_split,lr_split,(scores P x).1,(scores (size P) x).1,
    (scores P x).2,(scores (size P) x).2]
  simp only [marginal,log_ratio _ _ (normOne_pos _ _),κ,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [cl,cu,rl,ru,sl,su,al,au,el,eu]

#print axioms score_gap
end
end Stage48.Eval
