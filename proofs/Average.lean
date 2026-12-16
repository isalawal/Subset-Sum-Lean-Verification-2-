import Matches

/-! Integrate the actual N-draw MSE. In the random-table variant the
conditional distribution over table states may depend on the phases. -/
namespace Stage48.Reduction
open Stage47 SubsetSumTransfer Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000

variable {P n N : ℕ} [NeZero P] {M T : Type} [Fintype T]

theorem phase_mono {f g : Phase P n → ℝ} (h : ∀ x, f x ≤ g x) :
    circleMean f ≤ circleMean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

omit [NeZero P] in
theorem mean_div (f : Phase P n → ℝ) (c : ℝ) :
    circleMean (fun x => f x / c) = circleMean f / c := by
  unfold circleMean
  rw [← sum_div,div_right_comm]

theorem fixed_tables (s : Pattern) (a : Plan P n M) (ρ : Fin P)
    (hs : s.sampled) (hn : 14 ≤ n) (hp : unitWeight (η*n-2) ≤ P)
    (hN : unitWeight (τ*n) ≤ (N:ℝ)) :
    circleMean (fun x => guarded s (a.trial x) ρ N) ≤ decay n := by
  have h : 0 < (N:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
  refine le_trans ?_ (checksum s a ρ _ hs hn hp hN)
  rw [← mean_div]
  exact phase_mono (fun x => guarded_bound s _ ρ N (by exact_mod_cast h))

/-- T describes the finite table state before drawing match indices. -/
structure Tables (P n : ℕ) (M T : Type) [Fintype T] where
  d : Fin P → Phase P n
  labels : Phase P n → T → Matches P M
  eligible : Phase P n → T → Fin P → Prop
  mass : Phase P n → T → ℝ
  pos : ∀ x z, 0 ≤ mass x z
  normalized : ∀ x, ∑ z, mass x z = 1

def Tables.trial (a : Tables P n M T) (x : Phase P n) (z : T) : Trial P n M :=
  ⟨a.labels x z, a.eligible x z, fun k i => a.d k i + x i⟩

def Tables.mean (a : Tables P n M T) (f : Trial P n M → ℝ) (x : Phase P n) :=
  ∑ z, a.mass x z * f (a.trial x z)

def Tables.Y (a : Tables P n M T) (s : Pattern) (ρ k : Fin P) :=
  a.mean (term s ρ k)

theorem Tables.bound (a : Tables P n M T) (s : Pattern) (ρ k : Fin P) (x : Phase P n)
    (hs : s.sampled) :
    a.Y s ρ k x ≤ budget n s.high * ∏ i, circleWeight s.high (a.d k i + x i) := by
  let c := budget n s.high * ∏ i, circleWeight s.high (a.d k i + x i)
  calc
    _ ≤ ∑ z, a.mass x z * c := sum_le_sum (fun z _ =>
      mul_le_mul_of_nonneg_left (pointwise s ρ k (a.trial x z) hs) (a.pos x z))
    _ = c := by rw [← sum_mul,a.normalized,one_mul]

theorem random_tables (s : Pattern) (a : Tables P n M T) (ρ : Fin P)
    (hs : s.sampled) (hn : 14 ≤ n) (hp : unitWeight (η*n-2) ≤ P)
    (hN : unitWeight (τ*n) ≤ (N:ℝ)) :
    circleMean (a.mean (fun t => guarded s t ρ N)) ≤ decay n := by
  have h : 0 < (N:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
  refine le_trans ?_ (Spec.checksum_decay P s.high n hn a.d (a.Y s ρ) N hp hN
    (fun k x => a.bound s ρ k x hs))
  rw [← mean_div]
  apply phase_mono
  intro x
  simp only [Tables.mean,Tables.Y]
  rw [sum_comm]
  rw [sum_div]
  simp only [← mul_sum,mul_div_assoc]
  exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
    (guarded_bound s _ ρ N (by exact_mod_cast h)) (a.pos x z))

/-- Markov applied directly to the finite draw recursion. -/
theorem draw_markov (S : Finset M) (X : M → ℂ) (F : ℂ → ℝ) (c : ℝ)
    (hF : ∀ z, 0 ≤ F z) (hc : 0 < c) (N : ℕ) (u : ℂ) :
    draw S X (fun z => if c < F z then 1 else 0) N u ≤ draw S X F N u / c := by
  induction N generalizing u with
  | zero =>
    rw [draw,draw]
    split
    · exact (one_le_div hc).mpr (by assumption : c < F u).le
    · exact div_nonneg (hF _) hc.le
  | succ N ih =>
    rw [draw,draw,div_right_comm,sum_div S _ c]
    exact div_le_div_of_nonneg_right (sum_le_sum fun m _ => ih _) (by positivity)

/-- On Good, a direct pattern has no sampling error. The empty branch is
also exact there by empty. Count only large errors on a good trial. -/
def miss (s : Pattern) (ρ : Fin P) (N : ℕ) (δ : ℝ) (t : Trial P n M) :=
  if s.sampled ∧ Good s t ∧ t.labels.indices.Nonempty then
    draw t.labels.indices (t.pay ρ)
      (fun z => if (N:ℝ)^2 * δ^2 < ‖z - (N:ℂ)*t.value ρ‖^2 then 1 else 0) N 0
  else 0

theorem miss_bound (s : Pattern) (ρ : Fin P) (N : ℕ) (hN : 0 < N)
    (δ : ℝ) (hd : 0 < δ) (t : Trial P n M) :
    miss s ρ N δ t ≤ guarded s t ρ N / δ^2 := by
  unfold miss
  split
  · rename_i h
    rw [guarded, if_pos h.2.1, mse,if_pos h.2.2, div_div]
    exact draw_markov _ _ _ _ (fun _ => sq_nonneg _) (by positivity) _ _
  · apply div_nonneg _ (sq_nonneg _)
    unfold guarded
    split
    · unfold mse
      split
      · apply div_nonneg _ (sq_nonneg _)
        suffices h : ∀ l z, 0 ≤ draw t.labels.indices (t.pay ρ)
            (fun w => ‖w - (N:ℂ)*t.value ρ‖^2) l z from h N 0
        intro l
        induction l with
        | zero => intro z; rw [draw]; exact sq_nonneg _
        | succ l ih =>
          intro z
          rw [draw]
          exact div_nonneg (sum_nonneg (fun _ _ => ih _)) (by positivity)
      · exact sq_nonneg _
    · exact le_rfl

theorem one_target (s : Pattern) (a : Tables P n M T) (ρ : Fin P) (δ : ℝ)
    (hd : 0 < δ) (hn : 14 ≤ n) (hp : unitWeight (η*n-2) ≤ P)
    (hN : unitWeight (τ*n) ≤ (N:ℝ)) :
    circleMean (a.mean (miss s ρ N δ)) ≤ decay n / δ^2 := by
  by_cases hs : s.sampled
  · have h : 0 < (N:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
    refine le_trans ?_ (div_le_div_of_nonneg_right (random_tables s a ρ hs hn hp hN)
      (sq_nonneg δ))
    rw [← mean_div]
    apply phase_mono
    intro x
    simp only [Tables.mean,sum_div,mul_div_assoc]
    exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
      (miss_bound s ρ N (by exact_mod_cast h) δ hd _) (a.pos x z))
  · simp [circleMean,Tables.mean,miss,hs]
    exact div_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Sum of the guarded marginal error probabilities, hence a union budget
even when different targets use the same matches. Repetitions in ρ count.
A joint distribution realizing these marginals is not needed for the sum. -/
theorem all_targets {Q B : ℕ} (s : Fin Q → Pattern) (a : Fin Q → Tables P n M T)
    (ρ : Fin B → Fin P) (δ : ℝ) (hd : 0 < δ) (hQ : 0 < Q)
    (hn : 14 ≤ n) (hp : unitWeight (η*n-2) ≤ P)
    (hN : unitWeight (τ*n) ≤ (N:ℝ)) :
    (∑ b, ∑ i, circleMean ((a i).mean (miss (s i) (ρ b) N (δ/Q)))) ≤
      B * (Q:ℝ)^3 * decay n / δ^2 := by
  have hq : 0 < (Q:ℝ) := by positivity
  calc
    _ ≤ ∑ _b : Fin B, ∑ _i : Fin Q, decay n / (δ / Q)^2 :=
      sum_le_sum fun b _ => sum_le_sum fun i _ =>
        one_target _ _ _ _ (by positivity) hn hp hN
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

omit [NeZero P] in
/-- Overlapping predicates can double-count. This formulation requires
exactly one chosen pattern per frequency via a selector function. -/
theorem partition_sum {Q : ℕ} (a : Fin Q → Trial P n M)
    (assign : Fin P → Fin Q) (hf : Fin P → Phase P n) (ρ : Fin P)
    (ha : ∀ i k, (a i).eligible k ↔ assign k = i)
    (hx : ∀ i, (a i).freq = hf) :
    (∑ i, (a i).value ρ) = ∑ k, J ρ k (hf k) / P := by
  simp only [Trial.value,Trial.portion,ha,hx]
  rw [sum_comm]
  simp

#print axioms fixed_tables
#print axioms random_tables
#print axioms miss_bound
#print axioms all_targets
#print axioms partition_sum
end
end Stage48.Reduction
