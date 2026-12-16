import Envelope

/-! Direct and sampled match normalization, including invalid pairs and
the empty list. Every random choice below is uniform on a finite set. -/

namespace Stage48.Reduction
open Stage47 SubsetSumTransfer Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000

variable {M : Type} {P n : ℕ}

/-- Group by the actual fibre, not by distinct outside sums or table count. -/
theorem group_by_key {A : Type} [AddCommMonoid A]
    (t : Matches P M) (f : Option (Fin P) → A) (h0 : f none = 0) :
    (∑ m ∈ t.indices, f (t.key m)) = ∑ k, t.mu k • f (some k) := by
  rw [← sum_fiberwise t.indices t.key fun m => f (t.key m), Fintype.sum_option]
  have he (j : Option (Fin P)) :
      (∑ m ∈ t.indices.filter (fun m => t.key m = j), f (t.key m)) =
        (t.indices.filter (fun m => t.key m = j)).card • f j := by
    rw [← sum_const]
    exact sum_congr rfl (fun m hm => congrArg f (mem_filter.mp hm).2)
  simp only [he,h0,smul_zero,zero_add,Matches.mu]

variable [NeZero P]

def Trial.portion (t : Trial P n M) (ρ k : Fin P) :=
  if t.eligible k then J ρ k (t.freq k) / P else 0

def Trial.value (t : Trial P n M) (ρ : Fin P) := ∑ k, t.portion ρ k

def Trial.part (t : Trial P n M) (ρ : Fin P) : Option (Fin P) → ℂ
  | none => 0
  | some k => t.portion ρ k / t.labels.mu k

def Trial.pay (t : Trial P n M) (ρ : Fin P) (m : M) :=
  (t.labels.indices.card : ℂ) * t.part ρ (t.labels.key m)

theorem direct (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : Good s t) :
    (∑ m ∈ t.labels.indices, t.part ρ (t.labels.key m)) = t.value ρ := by
  rw [group_by_key _ _ rfl]
  apply sum_congr rfl
  intro k _
  rw [Trial.part, nsmul_eq_mul]
  by_cases h : t.eligible k
  · have hm : (t.labels.mu k : ℂ) ≠ 0 := by exact_mod_cast (hg.2 k h).2.ne'
    field_simp
  · simp [Trial.portion,h]

theorem empty (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : Good s t)
    (he : t.labels.indices = ∅) :
    (∀ k, ¬ t.eligible k) ∧ t.value ρ = 0 := by
  constructor
  · intro k hk
    have h := (hg.2 k hk).2
    simp [Matches.mu,he] at h
  · rw [← direct s t ρ hg,he,sum_empty]

theorem mean_pay (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : Good s t) :
    (∑ m ∈ t.labels.indices, t.pay ρ m) =
      (t.labels.indices.card : ℂ) * t.value ρ := by
  simp only [Trial.pay,← mul_sum,direct s t ρ hg]

theorem unbiased (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : Good s t)
    (he : t.labels.indices.Nonempty) :
    (∑ m ∈ t.labels.indices, t.pay ρ m) / t.labels.indices.card = t.value ρ := by
  rw [mean_pay s t ρ hg]
  have h : (t.labels.indices.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr he).ne'
  field_simp

theorem per_fibre (s : Pattern) (t : Trial P n M) (ρ k : Fin P) (hg : Good s t) :
    (t.labels.mu k : ℝ) * ‖(t.labels.indices.card : ℂ) * t.part ρ (some k)‖^2 ≤
      (t.labels.indices.card : ℝ) * term s ρ k t / (P:ℝ)^2 := by
  by_cases hk : t.eligible k
  · simp only [Trial.part,Trial.portion,term,hg,hk,and_self,if_true,norm_mul,norm_div,
      Complex.norm_natCast]
    have h : 1 ≤ (t.labels.mu k : ℝ) := by exact_mod_cast (hg.2 k hk).2
    have hm : 0 < (t.labels.mu k : ℝ) := by linarith
    have hp : 0 < (P : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (b := (t.labels.indices.card:ℝ) *
      ((t.labels.indices.card:ℝ) * ‖J ρ k (t.freq k)‖^2) / (P:ℝ)^2 / (t.labels.mu k:ℝ)) ?_
        (div_le_self (by positivity) h)
    apply le_of_eq
    field_simp
    ring
  · simp [Trial.part,Trial.portion,term,hk]

theorem second (s : Pattern) (t : Trial P n M) (ρ : Fin P) (hg : Good s t)
    (he : t.labels.indices.Nonempty) :
    (∑ m ∈ t.labels.indices, ‖t.pay ρ m‖^2) / t.labels.indices.card ≤
      (∑ k, term s ρ k t) / (P:ℝ)^2 := by
  have h : 0 < (t.labels.indices.card : ℝ) := by exact_mod_cast card_pos.mpr he
  rw [div_le_iff₀ h,mul_comm,← mul_div_assoc,mul_sum,sum_div]
  unfold Trial.pay
  rw [group_by_key _ (fun j => ‖(t.labels.indices.card:ℂ) * t.part ρ j‖^2)
    (by simp [Trial.part])]
  simp only [nsmul_eq_mul]
  exact sum_le_sum (fun k _ => per_fibre s t ρ k hg)

/-- N independent uniform draws with replacement. The state accumulates
the *uncentered* complex sum used by the algorithm. -/
def draw (S : Finset M) (X : M → ℂ) (F : ℂ → ℝ) : ℕ → ℂ → ℝ
  | 0, z => F z
  | l+1, z => (∑ m ∈ S, draw S X F l (z + X m)) / S.card

theorem centered_norm (S : Finset M) (Y : M → ℂ) (hy : ∑ m ∈ S, Y m = 0)
    (z : ℂ) :
    (∑ m ∈ S, ‖Y m + z‖^2) = (∑ m ∈ S, ‖Y m‖^2) + S.card * ‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_add,sum_add_distrib,← mul_sum,
    ← Complex.re_sum,← sum_mul,hy,zero_mul,Complex.zero_re,mul_zero,add_zero,
    sum_const,nsmul_eq_mul]

theorem draw_norm (S : Finset M) (X : M → ℂ) (v : ℂ)
    (he : S.Nonempty) (hv : ∑ m ∈ S, X m = (S.card:ℂ) * v)
    (a : ℂ) (N : ℕ) (z : ℂ) :
    draw S X (fun w => ‖w - a‖^2) N z =
      ‖z + (N:ℂ) * v - a‖^2 + (N:ℝ) * ((∑ m ∈ S, ‖X m - v‖^2) / S.card) := by
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr he
  have hy : ∑ m ∈ S, (X m - v) = 0 := by
    rw [sum_sub_distrib,hv,sum_const,nsmul_eq_mul,sub_self]
  induction N generalizing z with
  | zero => simp [draw]
  | succ N ih =>
    rw [draw]
    have hid (m : M) : z + X m + (N:ℂ) * v - a =
        X m - v + (z + ((N+1:ℕ):ℂ)*v - a) := by push_cast; ring
    simp only [ih,hid,sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [centered_norm S (fun m => X m - v) hy]
    push_cast
    field_simp
    ring

theorem draw_bound (S : Finset M) (X : M → ℂ) (v : ℂ) (N : ℕ) (hN : 0 < N)
    (he : S.Nonempty) (hv : ∑ m ∈ S, X m = (S.card:ℂ) * v) :
    draw S X (fun w => ‖w - (N:ℂ)*v‖^2) N 0 / (N:ℝ)^2 ≤
      ((∑ m ∈ S, ‖X m‖^2) / S.card) / (N:ℝ) := by
  rw [draw_norm _ _ _ he hv,zero_add,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hy : ∑ m ∈ S, (X m - v) = 0 := by
    rw [sum_sub_distrib,hv,sum_const,nsmul_eq_mul,sub_self]
  have h := centered_norm S (fun m => X m - v) hy v
  simp only [sub_add_cancel] at h
  have hle : (∑ m ∈ S, ‖X m - v‖^2) ≤ ∑ m ∈ S, ‖X m‖^2 := by
    rw [h]
    exact le_add_of_nonneg_right (by positivity)
  rw [pow_two,mul_div_mul_left _ _ hn.ne']
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle (by positivity)) hn.le

/-- On an empty index set return the zero estimate without a draw. -/
def mse (t : Trial P n M) (ρ : Fin P) (N : ℕ) :=
  if t.labels.indices.Nonempty then
    draw t.labels.indices (t.pay ρ) (fun w => ‖w - (N:ℂ)*t.value ρ‖^2) N 0 / (N:ℝ)^2
  else ‖t.value ρ‖^2

def guarded (s : Pattern) (t : Trial P n M) (ρ : Fin P) (N : ℕ) :=
  if Good s t then mse t ρ N else 0

theorem guarded_bound (s : Pattern) (t : Trial P n M) (ρ : Fin P) (N : ℕ) (hN : 0 < N) :
    guarded s t ρ N ≤ (∑ k, term s ρ k t) / ((N:ℝ) * (P:ℝ)^2) := by
  by_cases hg : Good s t
  · rw [guarded,if_pos hg,mse]
    by_cases he : t.labels.indices.Nonempty
    · rw [if_pos he,mul_comm (N:ℝ),← div_div]
      exact (draw_bound _ _ _ N hN he (mean_pay s t ρ hg)).trans
        (div_le_div_of_nonneg_right (second s t ρ hg he) (by positivity))
    · obtain ⟨hk, hv⟩ := empty s t ρ hg (not_nonempty_iff_eq_empty.mp he)
      simp [he,hv,term,hk]
  · simp [guarded,hg,term]

#print axioms direct
#print axioms empty
#print axioms unbiased
#print axioms second
#print axioms draw_bound
#print axioms guarded_bound
end
end Stage48.Reduction
