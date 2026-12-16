import Consumer

/-!
Guarded second moment for one sampled checksum pattern. No prior distribution
on the tables is imposed. The phase measure in this file is the original
uniform product law on Fin n → Fin P.
-/
namespace Stage48.Reduction
open Stage47 Stage46 SubsetSumTransfer Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

structure Pattern where
  D : ℝ
  A : ℝ
  E : ℝ

def Γ := 2*τ - η
def Pattern.U (s : Pattern) := s.A + s.E - s.D
def Pattern.W (s : Pattern) := 2*s.D - (s.A + s.E)
def Pattern.high (s : Pattern) := decide (Γ < s.W)
-- Stage47.α denotes the fixed ratio a, distinct from the probability s.rate.
def Pattern.rate (s : Pattern) := if Γ < s.W then Γ / s.W else 1
def Pattern.sampled (s : Pattern) := s.rate * s.U < Δ
def Pattern.limit (s : Pattern) (n : ℕ) :=
  unitWeight ((η - s.rate * s.U + 18*eps)*n)

variable {P n : ℕ} [NeZero P]
abbrev Phase (P n : ℕ) := Fin n → Fin P

def scores (x : Fin P) : Pattern :=
  let r : Fin P → ℝ := fieldAt rCoeffs
  let s : Fin P → ℝ := fieldAt sCoeffs
  let z := filterK r s x
  ⟨score z z / lambda₂, score z (fun j => filterF r κ (x+j)) / lambda₂,
   score z (filterG s κ) / lambda₂⟩

def R (b : Bool) (x : Fin P) :=
  if b then q*(α*(scores x).W-(scores x).U) else p*(Δ-(scores x).U)

def lam (x : Fin P) := 2 + 2*Real.cos (angleAt x)

theorem circle_split (b : Bool) (x : Fin P) :
    circleWeight b x = lam x * unitWeight (R b x) := rfl

def Fits (s : Pattern) (x : Phase P n) : Prop :=
  s.D * n - ∑ i, (scores (x i)).D ≤ eps*n ∧
  (∑ i, (scores (x i)).A) - s.A * n ≤ eps*n ∧
  (∑ i, (scores (x i)).E) - s.E * n ≤ eps*n

theorem fit_consequences (s : Pattern) (x : Phase P n) (h : Fits s x) :
    ((∑ i, (scores (x i)).U) - s.U * n ≤ 3*eps*n) ∧
    (s.W * n - ∑ i, (scores (x i)).W ≤ 4*eps*n) := by
  obtain ⟨hd,ha,he⟩ := h
  unfold Pattern.U Pattern.W
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  constructor <;> linarith only [hd,ha,he]

theorem rate_high (s : Pattern) (h : Γ < s.W) :
    0 < s.rate ∧ s.rate ≤ 1 ∧ s.rate * (α*s.W) = Δ := by
  have hg : 0 < Γ := by norm_num [Γ,τ,η]
  have hw := hg.trans h
  have ha : α = Δ/Γ := rfl
  rw [Pattern.rate,if_pos h,ha]
  refine ⟨div_pos hg hw, (div_le_one hw).2 h.le, ?_⟩
  field_simp; ring

/-- Applied only on the sampled branch. No ordering or sign restrictions
on the three pattern entries beyond the stated inequalities are needed. -/
theorem exponent (s : Pattern) (x : Phase P n) (hs : s.sampled) (hx : Fits s x) :
    (η - s.rate * s.U + 18*eps)*n ≤
      (η - Δ + (18+loss s.high)*eps)*n + ∑ i, R s.high (x i) := by
  obtain ⟨hu,hw⟩ := fit_consequences s x hx
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold Pattern.sampled at hs
  by_cases h : Γ < s.W
  · obtain ⟨ha,ha1,he⟩ := rate_high s h
    have hq : s.rate ≤ q := ha1.trans (by norm_num [q])
    have hgap : 0 ≤ α*s.W - s.U := by
      apply sub_nonneg.mpr
      exact le_of_mul_le_mul_left (hs.le.trans he.ge) ha
    have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hgap) hn
    have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ q*α by norm_num [q,α,Δ,τ,η])
    have h3 := mul_le_mul_of_nonneg_left hu (show 0 ≤ q by norm_num [q])
    have h4 := congrArg (fun t : ℝ => t*n) he
    dsimp only at h4
    simp only [Pattern.high,decide_eq_true h,loss,R,if_true,← mul_sum,sum_sub_distrib]
    linarith only [h1,h2,h3,h4]
  · have ha : s.rate = 1 := if_neg h
    rw [ha,one_mul] at hs
    have h1 := mul_nonneg (mul_nonneg (show 0 ≤ p-1 by norm_num [p])
      (sub_nonneg.mpr hs.le)) hn
    have h2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ p by norm_num [p])
    simp only [ha,Pattern.high,decide_eq_false h,loss,R,Bool.false_eq_true,if_false,
      ← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [h1,h2]

theorem low_counterexample :
    ∃ s : Pattern, s.W = 0 ∧ Δ < s.U ∧ ¬ s.sampled ∧
      -Δ + p*(Δ-s.U) < -(s.rate*s.U) := by
  refine ⟨⟨1,1,1⟩, ?_⟩
  norm_num [Pattern.W,Pattern.U,Pattern.rate,Pattern.sampled,Γ,τ,η,Δ,p]

def char (x : Fin P) := Complex.exp ((angleAt x : ℂ)*Complex.I)
def J (ρ k : Fin P) (x : Phase P n) :=
  char (-(k*ρ)) * ∏ i, (1 + char (x i))

omit [NeZero P] in
theorem norm_char (x : Fin P) : ‖char x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [NeZero P] in
theorem norm_factor (x : Fin P) : ‖1+char x‖^2 = lam x := by
  rw [Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm,← Complex.sq_norm,norm_char]
  simp [lam,char,Complex.exp_ofReal_mul_I_re]
  ring

theorem norm_J (ρ k : Fin P) (x : Phase P n) :
    ‖J ρ k x‖^2 = ∏ i, lam (x i) := by
  rw [J,norm_mul,norm_char,one_mul,norm_prod,← prod_pow]
  exact prod_congr rfl (fun i _ => norm_factor _)

theorem exponential_product (f : Fin n → ℝ) :
    (∏ i, unitWeight (f i)) = unitWeight (∑ i, f i) := by
  unfold unitWeight
  rw [mul_sum,Real.exp_sum]

theorem limit_le (s : Pattern) (x : Phase P n) (hs : s.sampled) (hx : Fits s x) :
    s.limit n ≤ budget n s.high * ∏ i, unitWeight (R s.high (x i)) := by
  rw [exponential_product (fun i => R s.high (x i))]
  unfold Pattern.limit budget unitWeight
  rw [← Real.exp_add,← mul_add,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (exponent s x hs hx) lambda_pos.le

theorem envelope (s : Pattern) (ρ k : Fin P) (x : Phase P n) (L : ℕ) (hs : s.sampled)
    (hx : Fits s x) (hl : L ≤ s.limit n) :
    (L:ℝ) * ‖J ρ k x‖^2 ≤ budget n s.high * ∏ i, circleWeight s.high (x i) := by
  refine (mul_le_mul_of_nonneg_right (hl.trans (limit_le s x hs hx)) (sq_nonneg _)).trans_eq ?_
  rw [norm_J]
  simp only [circle_split,prod_mul_distrib]
  ring

theorem rhs_nonneg (b : Bool) (x : Phase P n) :
    0 ≤ budget n b * ∏ i, circleWeight b (x i) := by
  apply mul_nonneg (Real.exp_pos _).le
  apply prod_nonneg
  intro i _
  rw [circle_split,← norm_factor]
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- Distinct indices name distinct matches, including repeats of the same
frequency. Out-of-range digit pairs have key none and count toward L. -/
structure Matches (P : ℕ) (M : Type) where
  indices : Finset M
  key : M → Option (Fin P)

variable {M : Type}

def Matches.mu (t : Matches P M) (k : Fin P) :=
  (t.indices.filter (fun m => t.key m = some k)).card

structure Trial (P n : ℕ) (M : Type) where
  labels : Matches P M
  eligible : Fin P → Prop
  freq : Fin P → Phase P n

def Good (s : Pattern) (t : Trial P n M) : Prop :=
  t.labels.indices.card ≤ s.limit n ∧
  ∀ k, t.eligible k → Fits s (t.freq k) ∧ 0 < t.labels.mu k

def term (s : Pattern) (ρ k : Fin P) (t : Trial P n M) :=
  if Good s t ∧ t.eligible k
  then (t.labels.indices.card : ℝ) * ‖J ρ k (t.freq k)‖^2 else 0

theorem pointwise (s : Pattern) (ρ k : Fin P) (t : Trial P n M) (hs : s.sampled) :
    term s ρ k t ≤ budget n s.high * ∏ i, circleWeight s.high (t.freq k i) := by
  unfold term
  split
  · rename_i h
    exact envelope s ρ k _ _ hs (h.1.2 k h.2).1 h.1.1
  · exact rhs_nonneg _ _

/-- For each phase vector the label set and pattern assignment may vary. -/
structure Plan (P n : ℕ) (M : Type) where
  d : Fin P → Phase P n
  labels : Phase P n → Matches P M
  eligible : Phase P n → Fin P → Prop

def Plan.trial (a : Plan P n M) (x : Phase P n) : Trial P n M :=
  ⟨a.labels x, a.eligible x, fun k i => a.d k i + x i⟩

def Y (s : Pattern) (a : Plan P n M) (ρ k : Fin P) (x : Phase P n) :=
  term s ρ k (a.trial x)

def decay (n : ℕ) := unitWeight (2-(4059522351/5000000000000000)*n)

theorem checksum (s : Pattern) (a : Plan P n M) (ρ : Fin P) (N : ℝ)
    (hs : s.sampled) (hn : 14 ≤ n) (hp : unitWeight (η*n-2) ≤ P)
    (hN : unitWeight (τ*n) ≤ N) :
    circleMean (fun x => ∑ k, Y s a ρ k x) / (N*(P:ℝ)^2) ≤ decay n :=
  Spec.checksum_decay P s.high n hn a.d (Y s a ρ) N hp hN
    (fun k x => pointwise s ρ k (a.trial x) hs)

#print axioms low_counterexample
#print axioms norm_J
#print axioms pointwise
#print axioms checksum
end
end Stage48.Reduction
