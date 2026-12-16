import Retune
namespace Stage48.Retune
open Stage47 Stage46 SubsetSumTransfer Finset Stage48.Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def upper (j : Bool) (s : Pattern) := decide (pivot j < s.W)
def rate (j : Bool) (s : Pattern) := if pivot j < s.W then pivot j / s.W else 1
def sampled (j : Bool) (s : Pattern) := rate j s * s.U < gap j
def ceiling (j : Bool) (s : Pattern) (n : ℕ) :=
  unitWeight ((size j - rate j s * s.U + 18*eps)*n)
def allowance (j : Bool) (n : ℕ) := unitWeight ((time j + 50*eps)*n)

variable {P n : ℕ} [NeZero P] {M : Type}
theorem exponents (j : Bool) (s : Pattern) (x : Phase P n)
    (hs : sampled j s) (hx : Fits s x) :
    (size j - rate j s * s.U + 18*eps)*n ≤
      (time j + 50*eps)*n + ∑ i, power j (upper j s) (x i) := by
  obtain ⟨hu,hw⟩ := fit_consequences s x hx
  obtain ⟨_,_,_,_,_,_,hq,hc,ha,hg⟩ := parameters j
  have hn : 0 ≤ (n : ℝ) := by positivity
  have he : 0 ≤ eps := by norm_num [eps]
  have hq' : 0 ≤ slope j := by linarith
  have hd : size j - time j = gap j := rfl
  unfold sampled at hs
  by_cases h : pivot j < s.W
  · have hw' := hg.trans h
    have hr : 0 < rate j s := by rw [rate,if_pos h]; exact div_pos hg hw'
    have hl : rate j s ≤ slope j := by
      rw [rate,if_pos h]; exact ((div_le_one hw').mpr h.le).trans hq
    have eq : rate j s * (tilt j*s.W) = gap j := by
      rw [rate,if_pos h,tilt]
      field_simp
      ring
    have ht := le_of_mul_le_mul_left (hs.le.trans eq.ge) hr
    have a := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)) hn
    have b := mul_le_mul_of_nonneg_left hw (mul_nonneg hq' ha.le)
    have c := mul_le_mul_of_nonneg_left hu hq'
    have d := mul_le_mul_of_nonneg_right hc (mul_nonneg he hn)
    simp only [upper,decide_eq_true h,power,if_true,← mul_sum,sum_sub_distrib]
    linarith only [a,b,c,d,congrArg (· * (n:ℝ)) eq,congrArg (· * (n:ℝ)) hd]
  · have hr : rate j s = 1 := if_neg h
    rw [hr,one_mul] at hs
    have a := mul_nonneg (mul_nonneg (show 0 ≤ p-1 by norm_num [p])
      (sub_nonneg.mpr hs.le)) hn
    have b := mul_le_mul_of_nonneg_left hu (show 0 ≤ p by norm_num [p])
    have c := mul_le_mul_of_nonneg_right (show 3*p ≤ 32 by norm_num [p]) (mul_nonneg he hn)
    simp only [hr,upper,decide_eq_false h,power,Bool.false_eq_true,if_false,← mul_sum,
      sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [a,b,c,congrArg (· * (n:ℝ)) hd]

def valid (j : Bool) (s : Pattern) (t : Trial P n M) :=
  t.labels.indices.card ≤ ceiling j s n ∧
  ∀ k, t.eligible k → Fits s (t.freq k) ∧ 0 < t.labels.mu k

def observe (j : Bool) (s : Pattern) (a : Plan P n M) (ρ k : Fin P) (x : Phase P n) :=
  if valid j s (a.trial x) ∧ a.eligible x k
  then ((a.labels x).indices.card : ℝ) * ‖J ρ k (fun i => a.d k i + x i)‖^2 else 0

theorem nn (j b : Bool) (x : Fin P) : 0 ≤ weight j b x := by
  rw [weight,← norm_factor]
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem pointwise (j : Bool) (s : Pattern) (a : Plan P n M) (ρ k : Fin P)
    (x : Phase P n) (hs : sampled j s) :
    observe j s a ρ k x ≤ allowance j n * ∏ i, weight j (upper j s) (a.d k i + x i) := by
  unfold observe
  split
  · rename_i h
    let y : Phase P n := fun i => a.d k i + x i
    have hx : Fits s y := (h.1.2 k h.2).1
    have e : ceiling j s n ≤ allowance j n * ∏ i, unitWeight (power j (upper j s) (y i)) := by
      rw [exponential_product (fun i => power j (upper j s) (y i))]
      unfold ceiling allowance unitWeight
      rw [← Real.exp_add,← mul_add,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (exponents j s y hs hx) lambda_pos.le
    have hl : ((a.labels x).indices.card : ℝ) ≤ ceiling j s n := h.1.1
    refine (mul_le_mul_of_nonneg_right (hl.trans e) (sq_nonneg _)).trans_eq ?_
    rw [norm_J]
    simp only [weight,prod_mul_distrib,y]
    ring
  · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg (fun _ _ => nn _ _ _))

/-- Same unconditioned phases as v65. Ineligible frequencies and plans failing the
    guard receive zero. The probability of guard failure needs a separate proof. -/
theorem decay (j : Bool) (s : Pattern) (a : Plan P n M) (ρ : Fin P) (N : ℝ)
    (hs : sampled j s) (hP : 36 ≤ P) (hp : unitWeight (size j*n-2) ≤ P)
    (hN : unitWeight (time j*n) ≤ N) :
    circleMean (fun x => ∑ k, observe j s a ρ k x) / (N*(P:ℝ)^2) ≤
      unitWeight (2-19/2000000*n) := by
  have hp' := lt_of_lt_of_le (Real.exp_pos _) hp
  have hn' := lt_of_lt_of_le (Real.exp_pos _) hN
  have r := checksum_mean n (weight j (upper j s)) a.d (observe j s a ρ)
    (allowance j n) N hn' (fun k x => pointwise j s a ρ k x hs)
  simp only [Fintype.card_fin] at r
  have hm : 0 ≤ circleMean (weight (P:=P) j (upper j s)) :=
    div_nonneg (sum_nonneg (fun x _ => nn _ _ x)) (Nat.cast_nonneg _)
  apply r.trans
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hm (cap _ _ hP).le n) (Real.exp_pos _).le) (mul_pos hn' hp').le)
  rw [div_le_iff₀ (mul_pos hn' hp')]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul hN hp (Real.exp_pos _).le hn'.le) (Real.exp_pos _).le)
  unfold rawCap eps unitWeight
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

#print axioms exponents
#print axioms pointwise
#print axioms decay
end
end Stage48.Retune
