import Decode50
import Wrap50

namespace Stage50.Wire
open Stage48.Reduction Stage49.Probe Stage49.Sampling Stage50.Shared SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
variable {P B n T : ℕ} [NeZero P]

theorem center_small {D : ℕ} {v : ℤ} (hd : 0 < D) (hv : |(v:ℝ)/D| < 2) :
    center D v = v := by
  have h : (0:ℝ) < D := by exact_mod_cast hd
  obtain ⟨a,b⟩ := abs_lt.mp hv
  have lo : (-2:ℝ)*D < v := (lt_div_iff₀ h).mp a
  have hi : (v:ℝ) < 2*D := (div_lt_iff₀ h).mp b
  apply id_center
  · exact_mod_cast lo.le
  · exact_mod_cast hi

theorem same (d : Signal n T) (j : Fin T) (i : Index n)
    (h : ‖evaluate d j i‖ < 2) : evaluate (wrap d) j i = evaluate d j i := by
  have hD : 0 < scale n := Nat.pow_pos (by decide)
  have hr := (Complex.abs_re_le_norm (evaluate d j i)).trans_lt h
  have hi := (Complex.abs_im_le_norm (evaluate d j i)).trans_lt h
  have e : wrap d j i = d j i := Prod.ext (center_small hD hr) (center_small hD hi)
  rw [evaluate,e]
  rfl

/-- Other target rows can wrap arbitrarily. The only one needed for
completeness has true modulus one. -/
theorem one_row (c : Fin n → ℕ) (t : ℕ) (d : Signal n T) (hP : 2 ≤ P) (x : Phase P n)
    (S : Finset (Fin n)) (hs : weight c S = t) (j : Fin T)
    (ok : ∀ i, ‖evaluate d j i - phase (probe x i) S‖ ≤ 3/16) :
    hit c t (wrap d) := by
  have e (i : Index n) : ‖evaluate (wrap d) j i - phase (probe x i) S‖ ≤ 3/16 := by
    have a : ‖phase (probe x i) S‖ = 1 := by rw [phase,norm_char]
    have b := (abs_le.mp (abs_norm_sub_norm_le (evaluate d j i) (phase (probe x i) S))).2
    rw [same d j i (by linarith only [b,a,ok i])]
    exact ok i
  have hm : mask (evaluate (wrap d) j) = S := by
    ext i
    rw [mask,mem_filter,and_iff_right (mem_univ _)]
    exact decode_nibbles hP x S _ e i
  exact ⟨j,by rw [signal_value,hm,hs]⟩

def lost (c : Fin n → ℕ) (t : ℕ) (y : Output n T) :=
  (∃ i, y i = none) ∨ ∃ d : Signal n T, admissible y (evaluate d) ∧ ¬hit c t (wrap d)

/-- Reuse the same one-row marginal, keeping stopping in the failure event. -/
theorem obstruction (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hP : 2 ≤ P) (hi : Isolated c u t) (x : Phase P n)
    (y : Output n (radix n B)) (h : lost c t y) :
    ∃ i, rejected (encode c u) (target t) (probe x i) (y i) := by
  rcases h with ⟨i,hh⟩ | ⟨d,hd,hbad⟩
  · exact ⟨i,Or.inr hh⟩
  by_contra bad
  obtain ⟨S,hs,unique⟩ := hi
  let j : Fin (radix n B) := ⟨_,cost_lt u S⟩
  apply hbad
  apply one_row c t d hP x S hs j
  intro i
  obtain ⟨v,hv,hpert⟩ := hd i
  have hv' : ‖v j - truth (encode c u) (probe x i) (target t j)‖ ≤ 1/16 := by
    apply le_of_not_gt
    intro e
    exact bad ⟨i,Or.inl (by rw [hv]; exact ⟨j,e⟩)⟩
  have e : truth (encode c u) (probe x i) (target t j) = phase (probe x i) S := by
    rw [truth,sum_eq_single_of_mem S (mem_powerset.mpr (subset_univ S)),
      if_pos ((encoded _ _ _ j _).mpr ⟨hs,rfl⟩)]
    intro R _ hr
    apply if_neg
    intro he
    obtain ⟨h₁,h₂⟩ := (encoded _ _ _ _ _).mp he
    exact hr (unique R h₁ h₂.le)
  rw [e] at hv'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v j) _).trans (by linarith only [hv',hpert j])

theorem risk (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hP : 2 ≤ P) (hi : Isolated c u t)
    (run : Phase P n → Law (Row (radix n B))) :
    (experiment run).ev (fun y => Law.indicator (lost c t y)) ≤
      ((n:ℝ)+1)*(abnormal run (inaccurate (encode c u) (target t)) + stopped run) := by
  rw [← decompose]
  apply le_trans _ (raw run (rejected (encode c u) (target t)))
  rw [← Shared.mean]
  apply (Stage50.Shared.avg _).mono
  intro x
  apply (probes run x).mono
  intro y
  by_cases e : lost c t y
  · simp [Law.indicator,e,obstruction c u t hP hi x y e]
  · simpa [Law.indicator,e] using Law.indicator_nonneg
      (∃ i, rejected (encode c u) (target t) (probe x i) (y i))

#print axioms center_small
#print axioms same
#print axioms one_row
#print axioms obstruction
#print axioms risk
end
end Stage50.Wire
