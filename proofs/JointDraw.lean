import RetunedTrial

/-! Joint experiment over all transformed targets. One rank draw contributes
an entire vector, exactly as when the same rank is used for every target. -/
namespace Stage49.Sampling
open Stage47 Stage48.Reduction Stage48.Retune SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

structure Law (α : Type) where
  ev : (α → ℝ) → ℝ
  const : ∀ c, ev (fun _ => c) = c
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → ev f ≤ ev g
  add : ∀ f g, ev (fun x => f x + g x) = ev f + ev g

namespace Law
variable {α β ι : Type}

def certain (a : α) : Law α where
  ev f := f a
  const _ := rfl
  mono h := h a
  add _ _ := rfl

def bind (p : Law α) (q : α → Law β) : Law β where
  ev f := p.ev (fun a => (q a).ev f)
  const c := by simp only [Law.const]
  mono h := p.mono (fun a => (q a).mono h)
  add f g := by simp only [Law.add]

def uniform (s : Finset α) (hs : s.Nonempty) : Law α where
  ev f := (∑ a ∈ s, f a) / s.card
  const c := by
    have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hc.ne']
  mono h := div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)
  add _ _ := by rw [sum_add_distrib,add_div]

theorem finite_sum (p : Law α) (I : Finset ι) (f : ι → α → ℝ) :
    p.ev (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, p.ev (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [p.const]
  | @insert i I hi ih =>
    simp only [sum_insert hi,p.add,ih]

def indicator (E : Prop) : ℝ := if E then 1 else 0

theorem indicator_nonneg (E : Prop) : 0 ≤ indicator E := by
  unfold indicator
  split <;> norm_num

theorem union [Fintype ι] (p : Law α) (e : ι → α → Prop) :
    p.ev (fun a => indicator (∃ i, e i a)) ≤
      ∑ i, p.ev (fun a => indicator (e i a)) := by
  rw [← finite_sum p univ (fun i a => indicator (e i a))]
  apply p.mono
  intro a
  by_cases h : ∃ i, e i a
  · obtain ⟨i,hi⟩ := h
    exact le_trans (by simp [indicator,hi,show ∃ i, e i a from ⟨i,hi⟩])
      (single_le_sum (f:=fun j => indicator (e j a))
        (fun _ _ => indicator_nonneg _) (mem_univ i))
  · simp only [indicator,h,if_false]
    exact sum_nonneg (fun _ _ => indicator_nonneg _)

/-- Expose an independent column for each pattern. -/
def columns [DecidableEq ι] (p : ι → Law α) (base : ι → α) :
    List ι → Law (ι → α)
  | [] => certain base
  | j::js => (p j).bind (fun a =>
      (columns p base js).bind (fun v => certain (Function.update v j a)))

theorem marginal [DecidableEq ι] (p : ι → Law α) (base : ι → α) (l : List ι)
    {i : ι} (hi : i ∈ l) (f : α → ℝ) :
    (columns p base l).ev (fun v => f (v i)) = (p i).ev f := by
  induction l with
  | nil => simp at hi
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp only [columns,bind,certain,Function.update_self,Law.const]
    · have hm := ih ((List.mem_cons.mp hi).resolve_left h)
      simp only [columns,bind,certain,Function.update_of_ne h,hm,Law.const]
end Law

variable {P n T J N : ℕ} [NeZero P] {M : Type}

def vectors (S : Finset M) (hS : S.Nonempty) (pay : M → Fin T → ℂ) :
    ℕ → (Fin T → ℂ) → Law (Fin T → ℂ)
  | 0, z => Law.certain z
  | l+1, z => (Law.uniform S hS).bind (fun m => vectors S hS pay l (z + pay m))

theorem vector_marginal (S : Finset M) (hS : S.Nonempty) (pay : M → Fin T → ℂ)
    (N : ℕ) (z : Fin T → ℂ) (i : Fin T) (f : ℂ → ℝ) :
    (vectors S hS pay N z).ev (fun v => f (v i)) = draw S (fun m => pay m i) f N (z i) := by
  induction N generalizing z with
  | zero => rfl
  | succ N ih =>
    simp only [vectors,Law.bind,Law.uniform,ih,draw,Pi.add_apply]

def one (s : Pattern) (t : Trial P n M) (ρ : Fin T → Fin P) (N : ℕ) :
    Law (Fin T → ℂ) :=
  if h : sampled true s ∧ t.labels.indices.Nonempty then
    (vectors t.labels.indices h.2 (fun m i => t.pay (ρ i) m) N 0).bind
      (fun v => Law.certain (fun i => v i / (N:ℂ)))
  else
    Law.certain (fun i => ∑ m ∈ t.labels.indices, t.part (ρ i) (t.labels.key m))

def joint (s : Fin J → Pattern) (t : Fin J → Trial P n M) (ρ : Fin T → Fin P) (N : ℕ) :=
  Law.columns (fun j => one (s j) (t j) ρ N) 0 univ.toList

theorem tail_event (z v : ℂ) (hN : 0 < N) {δ : ℝ} (hd : 0 < δ) :
    δ < ‖z/(N:ℂ) - v‖ ↔ (N:ℝ)^2*δ^2 < ‖z - (N:ℂ)*v‖^2 := by
  have hn : 0 < (N:ℝ) := by positivity
  have he : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show z/(N:ℂ) - v = (z-(N:ℂ)*v)/(N:ℂ) by field_simp,
    norm_div,Complex.norm_natCast,lt_div_iff₀ hn,mul_comm δ,← mul_pow]
  exact (sq_lt_sq₀ (by positivity) (by positivity)).symm

theorem joint_marginal (s : Fin J → Pattern) (t : Fin J → Trial P n M)
    (ρ : Fin T → Fin P) (hN : 0 < N) (i : Fin T) (j : Fin J)
    {δ : ℝ} (hd : 0 < δ) :
    (joint s t ρ N).ev (fun a => Law.indicator
      (valid true (s j) (t j) ∧ δ < ‖a j i - (t j).value (ρ i)‖)) =
        loss (s j) (ρ i) N δ (t j) := by
  let f := fun v : Fin T → ℂ =>
    Law.indicator (valid true (s j) (t j) ∧ δ < ‖v i - (t j).value (ρ i)‖)
  rw [joint,Law.marginal _ _ _ (i:=j) (by simp) f]
  by_cases hg : valid true (s j) (t j)
  · unfold one
    split
    · rename_i h
      have h' := vector_marginal (t j).labels.indices h.2
        (fun m k => (t j).pay (ρ k) m) N 0 i (fun z =>
          if (N:ℝ)^2 * δ^2 < ‖z - (N:ℂ)*(t j).value (ρ i)‖^2 then 1 else 0)
      simpa only [Law.bind,Law.certain,f,Law.indicator,hg,true_and,tail_event _ _ hN hd,
        loss,h.1,h.2,if_true,Pi.zero_apply] using h'
    · rename_i h
      simp [Law.certain,f,Law.indicator,hg,direct_sum _ _ _ hg,
        not_lt.mpr hd.le,loss,h]
  · simp [f,Law.indicator,hg,Law.const,loss]

#print axioms Law.marginal
#print axioms vector_marginal
#print axioms joint_marginal
end
end Stage49.Sampling
