import SeriesBridge51

/-! Finite unconditional expectation kernel of the frozen table pass
predicate. No conditioning on coverage, acceptance, separation or caps.
This module does not identify the actual tape with this finite seed law. -/
namespace GateB.Numerics
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def finiteMean {G : Type*} [Fintype G] (f : G→ℝ) :=
  (∑ x, f x)/(Fintype.card G:ℝ)

theorem finiteMean_shift {G : Type*} [Fintype G] [AddCommGroup G] (f : G→ℝ) (a : G) :
    finiteMean (fun x=>f (x+a))=finiteMean f := by
  unfold finiteMean
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _=>rfl)

theorem finiteMean_sub {G : Type*} [Fintype G] [AddCommGroup G] (f : G→ℝ) (a : G) :
    finiteMean (fun x=>f (a-x))=finiteMean f := by
  unfold finiteMean
  congr 1
  exact Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _=>rfl)

theorem finiteMean_mul_const {G : Type*} [Fintype G] (f : G→ℝ) (a : ℝ) :
    finiteMean (fun x=>f x*a)=finiteMean f*a := by
  unfold finiteMean
  rw [←sum_mul]
  ring

theorem finiteMean_const {G : Type*} [Fintype G] [Nonempty G] (a : ℝ) :
    finiteMean (fun _ : G=>a)=a := by
  have hp : (Fintype.card G:ℝ)≠0 := by positivity
  simp [finiteMean,hp]

/-- Both exact active factors have mean 1 under the single *shared*
residue and independent uniform base phase. The proof uses the
translated phase bijection, not independence of high and low digits. -/
theorem active_joint_mean {G : Type*} [Fintype G] [AddCommGroup G]
    (F L : G→ℝ) (u v : G) (hf : finiteMean F=1) (hl : finiteMean L=1) :
    finiteMean (fun theta=>finiteMean (fun x=>F (x+u-theta)*L (v-theta)))=1 := by
  have e (theta : G) : finiteMean (fun x=>F (x+u-theta)*L (v-theta))=L (v-theta) := by
    simp_rw [sub_eq_add_neg,add_assoc]
    rw [finiteMean_mul_const,finiteMean_shift,hf,one_mul]
  simp_rw [e]
  rw [finiteMean_sub,hl]

/-- The residue draw is retained even when activation is false. -/
theorem activation_joint_mean {G : Type*} [Fintype G] [AddCommGroup G] [Nonempty G]
    (D a : ℕ) (hD : 0<D) (F L : G→ℝ) (u v : G)
    (hf : finiteMean F=1) (hl : finiteMean L=1) :
    finiteMean (fun j : Fin D=>finiteMean (fun theta=>finiteMean (fun x=>
      if j.val<a then F (x+u-theta)*L (v-theta) else 1)))=1 := by
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  have e (j : Fin D) : finiteMean (fun theta=>finiteMean (fun x=>
      if j.val<a then F (x+u-theta)*L (v-theta) else 1))=1 := by
    by_cases h : j.val<a
    · simpa only [h,if_true] using active_joint_mean F L u v hf hl
    · simp only [h,if_false,finiteMean_const]
  simp_rw [e]
  exact finiteMean_const 1

/-- Uniform Markov on the full finite seed space, not a restricted law. -/
theorem finite_pass_bound {G : Type*} [Fintype G] [Nonempty G]
    (w : G→ℝ) (E : G→Prop) (c : ℝ) (hc : 0<c)
    (hw : ∀ z, 0≤w z) (hm : finiteMean w=1)
    (hp : ∀ z, E z→c≤w z) :
    finiteMean (fun z=>if E z then (1:ℝ) else 0)≤1/c := by
  have h : ∀ z, (if E z then (1:ℝ) else 0)≤w z/c := by
    intro z
    by_cases e : E z
    · simp only [e,if_true,le_div_iff₀ hc,one_mul]
      exact hp z e
    · simp only [e,if_false]
      exact div_nonneg (hw z) hc.le
  have q : finiteMean (fun z=>if E z then (1:ℝ) else 0)≤finiteMean (fun z=>w z/c) := by
    unfold finiteMean
    exact div_le_div_of_nonneg_right (sum_le_sum (fun z _=>h z)) (by positivity)
  refine q.trans_eq ?_
  simp_rw [div_eq_mul_inv]
  rw [finiteMean_mul_const,hm,one_mul]

/-- From the actual per-coordinate tolerance to the passing score's
one-sided threshold. This is used before any truncation of entries. -/
theorem pass_score_lower (n : ℕ) (s t : Fin n→ℝ) (a : ℝ)
    (h : ∀ i, |s i-t i|≤1/2^40)
    (hp : a-3*(n:ℝ)/100000000≤∑ i,s i) :
    a-4*(n:ℝ)/100000000≤∑ i,t i := by
  have e : ∀ i, s i≤t i+1/2^40 := fun i=>by
    have h' := (abs_le.mp (h i)).2
    linarith
  have q := sum_le_sum (s:=univ) (fun i _=>e i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at q
  have nn : (0:ℝ)≤n := by positivity
  norm_num at q
  linarith


/-- Full finite product of one-coordinate seed laws. This is a product
over coordinates of a fixed row tuple, not over different tuples. -/
theorem product_seed_mean {I : Type*} [Fintype I] {G : I→Type*}
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    (w : ∀ i, G i→ℝ) (h : ∀ i, finiteMean (w i)=1) :
    finiteMean (fun z : ∀ i, G i=>∏ i, w i (z i))=1 := by
  have e (i : I) : (∑ z, w i z)=(Fintype.card (G i):ℝ) := by
    have hi := h i
    unfold finiteMean at hi
    exact (div_eq_iff (by positivity : (Fintype.card (G i):ℝ)≠0)).mp hi |>.trans (one_mul _)
  unfold finiteMean
  rw [←Fintype.prod_sum,Fintype.card_pi]
  simp_rw [e,Nat.cast_prod]
  exact div_self (by positivity)

/-- Linearity charges every potential emitted entry or joined rank,
including multiplicities. No mutual independence across entries. -/
theorem finite_count_bound {G I : Type*} [Fintype G] [Nonempty G] [Fintype I]
    (E : I→G→Prop) (b : ℝ)
    (h : ∀ i, finiteMean (fun z=>if E i z then (1:ℝ) else 0)≤b) :
    finiteMean (fun z=>∑ i, if E i z then (1:ℝ) else 0)≤Fintype.card I*b := by
  unfold finiteMean
  rw [sum_comm,Finset.sum_div]
  exact (sum_le_sum (fun i _=>h i)).trans_eq (by simp [mul_comm])

#print axioms product_seed_mean
#print axioms finite_count_bound
#print axioms finiteMean_shift
#print axioms finiteMean_sub
#print axioms finiteMean_mul_const
#print axioms finiteMean_const
#print axioms active_joint_mean
#print axioms activation_joint_mean
#print axioms finite_pass_bound
#print axioms pass_score_lower
end
end GateB.Numerics
