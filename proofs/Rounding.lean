import Envelope
/-! Connect the proposed integer grid to the one-sided score tests.
The only accuracy hypothesis is at individual coordinates. -/
namespace Stage48.Reduction
open Stage47 Stage46 SubsetSumTransfer Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {P n m : ℕ} [NeZero P]

omit [NeZero P] in
theorem entropy (f g : Fin P → ℝ) (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (nf : circleMean f = 1) (ng : circleMean g = 1) : score f g ≤ score f f := by
  have h : ∀ i, f i * Real.log (g i) ≤
      f i * Real.log (f i) + (g i - f i) := by
    intro i
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hg i) (hf i))) (hf i).le
    rw [Real.log_div (hg i).ne' (hf i).ne',mul_sub,mul_sub,mul_div_cancel₀ _ (hf i).ne'] at he
    linarith
  unfold score circleMean
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_add_distrib,sum_sub_distrib,add_div,sub_div]
  unfold circleMean at nf ng
  rw [nf,ng,sub_self,add_zero]

theorem ordered (x : Fin P) :
    0 ≤ (scores x).D ∧ (scores x).A ≤ (scores x).D ∧ (scores x).E ≤ (scores x).D := by
  let f : Fin P → ℝ := fieldAt rCoeffs
  let g : Fin P → ℝ := fieldAt sCoeffs
  let k := filterK f g x
  have le (w : Fin P → ℝ) (hw : ∀ i, 0 < w i) (nw : circleMean w = 1) :
      score k w / lambda₂ ≤ score k k / lambda₂ :=
    div_le_div_of_nonneg_right
      (entropy k w (exp_density_positive _) hw (exp_density_mean _) nw) lambda_pos.le
  refine ⟨?_,le _ (fun i => exp_density_positive _ (x+i))
    ((circle_mean_shift (filterF f κ) x).trans (exp_density_mean _)),
    le _ (exp_density_positive _) (exp_density_mean _)⟩
  have h := le (fun _ => 1) (fun _ => one_pos) (by
    have h0 : (P:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    simp [circleMean,h0])
  change 0 ≤ score k k / lambda₂
  simpa only [score,Real.log_one,mul_zero,circleMean,sum_const_zero,zero_div] using h

def err : ℝ := 1 / 2^40
def up (t : ℝ) : ℝ := (⌈(t+err)*2^28⌉ : ℤ) / (2:ℝ)^28
def down (t : ℝ) : ℝ := -up (-t)

theorem up_bounds (x t : ℝ) (h : |t-x| ≤ err) :
    x ≤ up t ∧ up t - x < eps/2 := by
  have h1 := Int.le_ceil ((t+err)*2^28)
  have h2 := Int.ceil_lt_add_one ((t+err)*2^28)
  obtain ⟨ha,hb⟩ := abs_le.mp h
  unfold up
  unfold err eps at *
  constructor <;> linarith only [h1,h2,ha,hb]

theorem down_bounds (x t : ℝ) (h : |t-x| ≤ err) :
    down t ≤ x ∧ x - down t < eps/2 := by
  have hz : |-t - -x| ≤ err := by simpa only [neg_sub_neg,abs_sub_comm] using h
  obtain ⟨ha,hb⟩ := up_bounds _ _ hz
  unfold down
  constructor <;> linarith

def fibres (j : Fin n → Fin m) (b : Fin m) := univ.filter (fun i => j i = b)
def avg (I : Finset (Fin n)) (f : Fin n → ℝ) := (∑ i ∈ I, f i) / I.card

theorem avg_err (I : Finset (Fin n)) (f g : Fin n → ℝ) (h : ∀ i, |g i-f i| ≤ err) :
    |avg I g - avg I f| ≤ err := by
  by_cases hi : I.Nonempty
  · have hc : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hi
    rw [avg,avg,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hc,div_le_iff₀ hc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh := sum_le_card_nsmul I (fun i => |g i - f i|) err (fun i _ => h i)
    rwa [nsmul_eq_mul,mul_comm] at hh
  · simp [avg,not_nonempty_iff_eq_empty.mp hi,err]

theorem average_sum (j : Fin n → Fin m) (f : Fin n → ℝ) :
    (∑ i, avg (fibres j (j i)) f) = ∑ i, f i := by
  rw [← sum_fiberwise univ j (fun i => avg (fibres j (j i)) f),
    ← sum_fiberwise univ j f]
  apply sum_congr rfl
  intro b _
  have he : (∑ i ∈ fibres j b, avg (fibres j (j i)) f) =
      ∑ _i ∈ fibres j b, avg (fibres j b) f := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  change (∑ i ∈ fibres j b, avg (fibres j (j i)) f) = ∑ i ∈ fibres j b, f i
  rw [he,sum_const,nsmul_eq_mul,avg]
  by_cases h : (fibres j b).Nonempty
  · have hc : ((fibres j b).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [mul_div_cancel₀ _ hc]
  · change _ = ∑ i ∈ fibres j b, f i
    simp [not_nonempty_iff_eq_empty.mp h]

def pattern (j : Fin n → Fin m) (t : Fin n → Pattern) : Pattern :=
  ⟨(∑ i, up (avg (fibres j (j i)) (fun k => (t k).D))) / n,
   (∑ i, down (avg (fibres j (j i)) (fun k => (t k).A))) / n,
   (∑ i, down (avg (fibres j (j i)) (fun k => (t k).E))) / n⟩

theorem rounded_fit (x : Phase P n) (j : Fin n → Fin m) (t : Fin n → Pattern)
    (hn : 0 < n)
    (hd : ∀ i, |(t i).D - (scores (x i)).D| ≤ err)
    (ha : ∀ i, |(t i).A - (scores (x i)).A| ≤ err)
    (he : ∀ i, |(t i).E - (scores (x i)).E| ≤ err) :
    Fits (pattern j t) x := by
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 (f g : Fin n → ℝ) (h : ∀ i, |g i-f i| ≤ err) :
      (∑ i, up (avg (fibres j (j i)) g)) - (∑ i, f i) ≤ eps*n := by
    rw [← average_sum j f,← sum_sub_distrib]
    refine (sum_le_sum (g := fun _ => eps) fun i _ =>
      ((up_bounds _ _ (avg_err _ _ _ h)).2.le.trans (by norm_num [eps]))).trans_eq ?_
    simp [mul_comm]
  have h2 (f g : Fin n → ℝ) (h : ∀ i, |g i-f i| ≤ err) :
      (∑ i, f i) - (∑ i, down (avg (fibres j (j i)) g)) ≤ eps*n := by
    rw [← average_sum j f,← sum_sub_distrib]
    refine (sum_le_sum (g := fun _ => eps) fun i _ =>
      ((down_bounds _ _ (avg_err _ _ _ h)).2.le.trans (by norm_num [eps]))).trans_eq ?_
    simp [mul_comm]
  simp only [Fits,pattern,div_mul_cancel₀ _ h0]
  exact ⟨h1 _ _ hd,h2 _ _ ha,h2 _ _ he⟩

#print axioms ordered
#print axioms up_bounds
#print axioms down_bounds
#print axioms rounded_fit
end
end Stage48.Reduction
