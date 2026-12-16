import JointDraw
import Decision

/-! Guarded failure probability for the actual sum of the estimates.
Both direct and sampled patterns use the same stronger count event. -/
namespace Stage49.Sampling
open scoped Fin.NatCast
open Stage47 Stage48.Reduction Stage48.Retune SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {P n T J U N g : ℕ} [NeZero P] {M : Type}

structure Honest (c : Fin n → ℕ) (x : Phase P n) (s : Fin J → Pattern)
    (a : Fin J → Trial P n M) : Prop where
  good : ∀ j, valid true (s j) (a j)
  unique : ∃ f : Fin P → Fin J, ∀ j k, (a j).eligible k ↔ f k = j
  freq : ∀ j, (a j).freq = vector c x

/-- The common guard follows from the aggregate match cap, individual
coverage of designated blocks, and the deterministic score interface. -/
theorem joined_honest (c : Fin n → ℕ) (x : Phase P n) (s : Fin J → Pattern)
    (H B : Fin J → ℕ) (hi lo : Fin J → Pass g)
    (f : Fin P → Fin J) (t : Fin P → Fin n → Pattern) (block : Fin n → Fin g)
    (hn : 0 < n) (hb : ∀ j, 0 < B j) (hP : ∀ j, P ≤ H j*B j)
    (assign : ∀ k, s (f k) = pattern block (t k))
    (eval : ∀ k i, |(t k i).D - (scores (vector c x k i)).D| ≤ err ∧
      |(t k i).A - (scores (vector c x k i)).A| ≤ err ∧
      |(t k i).E - (scores (vector c x k i)).E| ≤ err)
    (hcount : ∀ j, (joined P (H j) (B j) (hi j) (lo j)).indices.card ≤
      ceiling true (s j) n)
    (hpass : ∀ k b, (shared (hi (f k)) (lo (f k)) (digits (B (f k)) k) b).Nonempty) :
    Honest c x s (fun j => ⟨joined P (H j) (B j) (hi j) (lo j),
      fun k => f k = j,vector c x⟩) := by
  refine ⟨?_,⟨f,fun _ _ => Iff.rfl⟩,fun _ => rfl⟩
  intro j
  refine ⟨hcount j,?_⟩
  intro k hk
  change f k = j at hk
  subst j
  refine ⟨?_,covered _ _ k (hb _) (hP _) (hpass k)⟩
  rw [assign k]
  exact rounded_fit _ _ _ hn (fun i => (eval k i).1)
    (fun i => (eval k i).2.1) (fun i => (eval k i).2.2)

def deviations (s : Fin J → Pattern) (a : Fin J → Trial P n M)
    (ρ : Fin T → Fin P) (v : Fin J → Fin T → ℂ) :=
  ∃ i j, valid true (s j) (a j) ∧ (1/16)/(J:ℝ) < ‖v j i - (a j).value (ρ i)‖

theorem deviations_bound (s : Fin J → Pattern) (a : Fin J → Trial P n M)
    (ρ : Fin T → Fin P) (hN : 0 < N) (hJ : 0 < J) :
    (joint s a ρ N).ev (fun v => Law.indicator (deviations s a ρ v)) ≤
      ∑ i, ∑ j, loss (s j) (ρ i) N ((1/16)/(J:ℝ)) (a j) := by
  let e := fun i j (v : Fin J → Fin T → ℂ) =>
    valid true (s j) (a j) ∧ (1/16)/(J:ℝ) < ‖v j i - (a j).value (ρ i)‖
  let p := joint s a ρ N
  apply (p.union (fun i v => ∃ j, e i j v)).trans
  apply sum_le_sum
  intro i _
  apply (p.union (e i)).trans
  exact sum_le_sum (fun j _ => (joint_marginal s a ρ hN i j (by positivity)).le)

theorem checksums {c : Fin n → ℕ} {x : Phase P n} {s : Fin J → Pattern}
    {a : Fin J → Trial P n M} (h : Honest c x s a) (t : Fin T → ℕ)
    (hJ : 0 < J) (v : Fin J → Fin T → ℂ)
    (hv : ¬ deviations s a (fun i => (t i:Fin P)) v) (i : Fin T) :
    ‖(∑ j, v j i) - fourier c x (t i)‖ ≤ 1/16 := by
  obtain ⟨f,hf⟩ := h.unique
  have eq : (∑ j, (a j).value (t i:Fin P)) = fourier c x (t i) :=
    partition_sum _ f _ _ hf h.freq
  rw [← eq,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin J, (1/16)/(J:ℝ) :=
      sum_le_sum (fun j _ => le_of_not_gt (fun h' => hv ⟨i,j,h.good j,h'⟩))
    _ = _ := by
      have hJ' : (J:ℝ) ≠ 0 := by positivity
      rw [sum_const,card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hJ']

def trials (a : Fin J → Plan P n M) (x : Phase P n) := fun j => (a j).trial x

theorem integrated (s : Fin J → Pattern) (a : Fin U → Fin J → Plan P n M)
    (ρ : Fin T → Fin P) (hJ : 0 < J) (hU : 0 < U) (hP : 36 ≤ P)
    (hp : unitWeight (size true*n-2) ≤ P) (hN : unitWeight (time true*n) ≤ (N:ℝ)) :
    circleMean (fun u => circleMean (fun x =>
      (joint s (trials (a u) x) ρ N).ev (fun v =>
        Law.indicator (deviations s (trials (a u) x) ρ v)))) ≤
      256 * (T:ℝ) * (J:ℝ)^3 * tailBound n := by
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
  apply le_trans _ (all_errors s a ρ hJ hU hP hp hN)
  unfold circleMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  simp only [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (fun x _ => deviations_bound s (trials (a u) x) ρ
    (by exact_mod_cast hn) hJ)).trans_eq
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

#print axioms joined_honest
#print axioms deviations_bound
#print axioms checksums
#print axioms integrated
end
end Stage49.Sampling
