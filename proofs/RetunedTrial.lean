import Renewal
import Average
import Blocks

/-! The retuned guard differs from the original one. Recheck the normalizer
and second moment with that exact count bound. -/
namespace Stage49.Sampling
open Stage47 Stage48.Reduction Stage48.Retune SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {P n N : ℕ} [NeZero P] {M : Type}

def loss (s : Pattern) (ρ : Fin P) (N : ℕ) (δ : ℝ) (t : Trial P n M) :=
  if sampled true s ∧ valid true s t ∧ t.labels.indices.Nonempty then
    draw t.labels.indices (t.pay ρ)
      (fun z => if (N:ℝ)^2 * δ^2 < ‖z - (N:ℂ)*t.value ρ‖^2 then 1 else 0) N 0
  else 0

theorem direct_sum (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : valid true s t) :
    (∑ m ∈ t.labels.indices, t.part ρ (t.labels.key m)) = t.value ρ := by
  rw [group_by_key _ _ rfl]
  apply sum_congr rfl
  intro k _
  rw [Trial.part,nsmul_eq_mul]
  by_cases h : t.eligible k
  · have hm : (t.labels.mu k : ℂ) ≠ 0 := by exact_mod_cast (hg.2 k h).2.ne'
    field_simp
  · simp [Trial.portion,h]

theorem mean (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : valid true s t) :
    (∑ m ∈ t.labels.indices, t.pay ρ m) = (t.labels.indices.card:ℂ)*t.value ρ := by
  simp only [Trial.pay,← mul_sum,direct_sum s t ρ hg]

theorem empty_sum (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : valid true s t)
    (he : ¬ t.labels.indices.Nonempty) : t.value ρ = 0 := by
  rw [← direct_sum s t ρ hg,not_nonempty_iff_eq_empty.mp he,sum_empty]

theorem raw (s : Pattern) (a : Plan P n M) (x : Phase P n) (ρ : Fin P)
    (hg : valid true s (a.trial x)) (he : (a.trial x).labels.indices.Nonempty) :
    let t := a.trial x
    (∑ m ∈ t.labels.indices, ‖t.pay ρ m‖^2) / t.labels.indices.card ≤
      (∑ k, observe true s a ρ k x) / (P:ℝ)^2 := by
  intro t
  have h : 0 < (t.labels.indices.card:ℝ) := by exact_mod_cast card_pos.mpr he
  rw [div_le_iff₀ h,mul_comm,← mul_div_assoc,mul_sum,sum_div]
  unfold Trial.pay
  rw [group_by_key _ (fun j => ‖(t.labels.indices.card:ℂ)*t.part ρ j‖^2)
    (by simp [Trial.part])]
  apply sum_le_sum
  intro k _
  change _ ≤ _ * (if valid true s (a.trial x) ∧ t.eligible k
    then (t.labels.indices.card:ℝ) * ‖J ρ k (t.freq k)‖^2 else 0) / (P:ℝ)^2
  by_cases hk : t.eligible k
  · simp only [Trial.part,Trial.portion,hg,hk,and_self,if_true,norm_mul,norm_div,
      Complex.norm_natCast,nsmul_eq_mul]
    have h1 : 1 ≤ (t.labels.mu k:ℝ) := by exact_mod_cast (hg.2 k hk).2
    have hm : 0 < (t.labels.mu k:ℝ) := by linarith only [h1]
    have hp : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
    refine le_trans (b := (t.labels.indices.card:ℝ) *
      ((t.labels.indices.card:ℝ) * ‖J ρ k (t.freq k)‖^2) / (P:ℝ)^2 / (t.labels.mu k:ℝ)) ?_
      (div_le_self (by positivity) h1)
    apply le_of_eq
    field_simp
    ring
  · simp [Trial.part,Trial.portion,hk]

theorem at_phase (s : Pattern) (a : Plan P n M) (x : Phase P n) (ρ : Fin P)
    (hN : 0 < N) (δ : ℝ) (hd : 0 < δ) :
    loss s ρ N δ (a.trial x) ≤
      (∑ k, observe true s a ρ k x) / ((N:ℝ)*(P:ℝ)^2) / δ^2 := by
  unfold loss
  split
  · rename_i he
    have h := draw_bound _ _ _ N hN he.2.2 (mean s _ ρ he.2.1)
    have h' := h.trans (div_le_div_of_nonneg_right (raw s a x ρ he.2.1 he.2.2)
      (by positivity))
    rw [div_div _ ((P:ℝ)^2),mul_comm ((P:ℝ)^2)] at h'
    apply le_trans _ (div_le_div_of_nonneg_right h' (sq_nonneg δ))
    rw [div_div]
    exact draw_markov _ _ _ _ (fun _ => sq_nonneg _) (by positivity) _ _
  · apply div_nonneg _ (sq_nonneg _)
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro k _
    unfold observe
    split <;> positivity

def tailBound (n : ℕ) := unitWeight (2-19/2000000*n)

theorem fixed (s : Pattern) (a : Plan P n M) (ρ : Fin P) (δ : ℝ)
    (hd : 0 < δ) (hP : 36 ≤ P)
    (hp : unitWeight (size true*n-2) ≤ P) (hN : unitWeight (time true*n) ≤ (N:ℝ)) :
    circleMean (fun x => loss s ρ N δ (a.trial x)) ≤ tailBound n / δ^2 := by
  by_cases hs : sampled true s
  · have h : 0 < (N:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
    apply le_trans _ (div_le_div_of_nonneg_right
      (Stage48.Retune.decay true s a ρ N hs hP hp hN) (sq_nonneg _))
    rw [← mean_div,← mean_div]
    exact phase_mono (fun x => at_phase s a x ρ (by exact_mod_cast h) δ hd)
  · simp only [loss,hs,false_and,if_false,circleMean,sum_const_zero,zero_div]
    exact div_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem all_errors {T U J : ℕ} (s : Fin J → Pattern) (a : Fin U → Fin J → Plan P n M)
    (ρ : Fin T → Fin P) (hJ : 0 < J) (hU : 0 < U) (hP : 36 ≤ P)
    (hp : unitWeight (size true*n-2) ≤ P) (hN : unitWeight (time true*n) ≤ (N:ℝ)) :
    circleMean (fun u => ∑ i, ∑ j, circleMean
      (fun x => loss (s j) (ρ i) N ((1/16)/(J:ℝ)) ((a u j).trial x))) ≤
      256 * (T:ℝ) * (J:ℝ)^3 * tailBound n := by
  have hj : 0 < (J:ℝ) := by positivity
  have hu : 0 < (U:ℝ) := by positivity
  rw [circleMean,Fintype.card_fin]
  calc
    _ ≤ (∑ _u : Fin U, ∑ _i : Fin T, ∑ _j : Fin J,
        tailBound n / ((1/16)/(J:ℝ))^2) / (U:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun u _ => sum_le_sum fun i _ =>
        sum_le_sum fun j _ => fixed _ _ _ _ (by positivity) hP hp hN) hu.le
    _ = _ := by
      simp only [sum_const,card_fin,nsmul_eq_mul]
      field_simp
      ring

#print axioms direct_sum
#print axioms empty_sum
#print axioms raw
#print axioms at_phase
#print axioms fixed
#print axioms all_errors
end
end Stage49.Sampling
