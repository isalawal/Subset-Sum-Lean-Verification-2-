import RiskRefine51
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact bank law and the unconditional work transport. Physical order
is target-major, carry-major, trial-major. Every accepted prime and
every dyadic shift is retained, including clipped shifts. The per-cell
cost premise is historical Overflow50.single and the charge premise is
FrozenWork50.charged; neither is silently assumed to have been ported.
This module does not implement tables or the machine. -/
namespace Stage51.Probability.BankTransport
open Stage48 Stage49.Randomness Stage51.Probability Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

abbrev Draw := Nat × Nat

def drawMean (L : Nat) (f : Draw → ℝ) : ℝ :=
  (∑ p ∈ highPrimes (2^L), ∑ y ∈ range (2*2^L), f (p,y)) /
    ((primeCount L:ℝ)*(2*2^L:Nat))

def bankMean (L : Nat) : Nat → (List Draw → ℝ) → ℝ
  | 0,f => f []
  | q+1,f => drawMean L (fun d => bankMean L q (fun ds => f (d::ds)))

theorem prime_count_pos {L : Nat} (hL : 20≤L) : 0<primeCount L := by
  have h := prime_density_port L hL
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,Nat.mul_zero] at h
  exact (Nat.not_le_of_gt (Nat.pow_pos (by decide))) h

theorem draw_mono (L : Nat) (f g : Draw → ℝ) (h : ∀ d, f d≤g d) :
    drawMean L f≤drawMean L g := by
  unfold drawMean
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun p _ => sum_le_sum fun y _ => h (p,y)) (by positivity)

theorem draw_const {L : Nat} (hL : 20≤L) (a : ℝ) :
    drawMean L (fun _ => a)=a := by
  have h := prime_count_pos hL
  unfold drawMean
  simp only [sum_const,card_range,nsmul_eq_mul,←exact_prime_count]
  have hp : (0:ℝ)<primeCount L := by exact_mod_cast h
  field_simp

theorem draw_add (L : Nat) (f g : Draw → ℝ) :
    drawMean L (fun d => f d+g d)=drawMean L f+drawMean L g := by
  simp only [drawMean,sum_add_distrib,add_div]

theorem draw_scale (L : Nat) (a : ℝ) (f : Draw → ℝ) :
    drawMean L (fun d => a*f d)=a*drawMean L f := by
  simp only [drawMean,←Finset.mul_sum,mul_div_assoc]

theorem bank_mono (L q : Nat) (f g : List Draw → ℝ) (h : ∀ ds, f ds≤g ds) :
    bankMean L q f≤bankMean L q g := by
  induction q generalizing f g with
  | zero => exact h []
  | succ q ih =>
    rw [bankMean,bankMean]
    exact draw_mono _ _ _ (fun d => ih _ _ (fun ds => h (d::ds)))

theorem bank_const {L : Nat} (hL : 20≤L) (q : Nat) (a : ℝ) :
    bankMean L q (fun _ => a)=a := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [bankMean,ih,draw_const hL]

theorem bank_add (L q : Nat) (f g : List Draw → ℝ) :
    bankMean L q (fun ds => f ds+g ds)=bankMean L q f+bankMean L q g := by
  induction q generalizing f g with
  | zero => rfl
  | succ q ih => simp only [bankMean,ih,draw_add]

theorem bank_scale (L q : Nat) (a : ℝ) (f : List Draw → ℝ) :
    bankMean L q (fun ds => a*f ds)=a*bankMean L q f := by
  induction q generalizing f with
  | zero => rfl
  | succ q ih => simp only [bankMean,ih,draw_scale]

/-- Exact expectation of the actual alias-first finite bank plan. This
is not a probability conditioned on useful or successful shifts. -/
theorem bank_real (n L q : Nat) (K : List Draw → FinitePlan) :
    (bankPlan n L q K).idealReal=bankMean L q (fun ds => (K ds).idealReal) := by
  induction q generalizing K with
  | zero => rfl
  | succ q ih =>
    rw [bankPlan,prime_real,bankMean,drawMean]
    simp only [FinitePlan.idealReal,ih,←sum_div,div_div]
    rw [mul_comm (primeCount L:ℝ)]

/-- Lexicographic index is exactly target, carry, then trial, as in
witness.py; this is the equivalence for the historical Bank function. -/
def flatIndex (T C Q : Nat) : (Fin T × Fin C) × Fin Q ≃ Fin (T*C*Q) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin Q))).trans finProdFinEquiv

theorem flat_index_val {T C Q : Nat} (i : Fin T) (j : Fin C) (k : Fin Q) :
    (flatIndex T C Q ((i,j),k)).val=(i.val*C+j.val)*Q+k.val := by
  simp [flatIndex,finProdFinEquiv]
  ring

theorem bank_cell {L q : Nat} (hL : 20≤L) (i : Fin q) (f : Draw → ℝ) :
    bankMean L q (fun ds => f (ds.getD i.val (0,0)))=drawMean L f := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [bankMean,Fin.val_zero,List.getD_cons_zero]
      simp only [bank_const hL]
    · simp only [bankMean,Fin.val_succ,List.getD_cons_succ]
      rw [show (fun d : Draw => bankMean L q
        (fun ds => f (ds.getD i.val (0,0)))) = fun _ => drawMean L f by
          funext d; exact ih i]
      exact draw_const hL _

theorem bank_sum {α : Type} {L : Nat} (hL : 20≤L) (q : Nat) (S : Finset α)
    (f : α → List Draw → ℝ) :
    bankMean L q (fun ds => ∑ j∈S,f j ds)=∑ j∈S,bankMean L q (f j) := by
  induction S using Finset.induction_on with
  | empty => simp [bank_const hL]
  | @insert i S hi ih =>
    simp only [sum_insert hi,bank_add,ih]

def spent {q : Nat} (cost : Nat → Fin q → Draw → Nat) (P : Nat) (ds : List Draw) :=
  ∑ i : Fin q, cost P i (ds.getD i.val (0,0))

theorem spent_mean {L q : Nat} (hL : 20≤L) (cost : Nat → Fin q → Draw → Nat) (P : Nat) :
    bankMean L q (fun ds => (spent cost P ds:ℝ)) =
      ∑ i : Fin q, drawMean L (fun d => (cost P i d:ℝ)) := by
  unfold spent
  simp only [Nat.cast_sum]
  rw [bank_sum hL]
  exact sum_congr rfl fun i _ => bank_cell hL i (fun d => (cost P i d:ℝ))

def overflow {q : Nat} (cost : Nat → Fin q → Draw → Nat) (cut P : Nat) (ds : List Draw) :=
  decide (cut≤spent cost P ds)

theorem overflow_bound {L q cut : Nat} (hL : 20≤L) (hc : 0<cut)
    (cost : Nat → Fin q → Draw → Nat) (P : Nat) :
    (bankMean L q (fun ds => if overflow cost cut P ds then (1:ℝ) else 0)) ≤
      (∑ i : Fin q, drawMean L (fun d => (cost P i d:ℝ)))/cut := by
  have he : (0:ℝ)<cut := by exact_mod_cast hc
  have h := bank_mono L q (fun ds => if overflow cost cut P ds then (1:ℝ) else 0)
    (fun ds => (cut:ℝ)⁻¹*(spent cost P ds:ℝ)) (fun ds => by
      unfold overflow
      by_cases h : cut≤spent cost P ds
      · simp only [h,decide_true,if_true]
        rw [mul_comm,←div_eq_mul_inv]
        exact (one_le_div he).mpr (by exact_mod_cast h)
      · simp only [h,decide_false,if_false]
        positivity)
  rw [bank_scale,spent_mean hL,mul_comm,←div_eq_mul_inv] at h
  exact h

def primaryMean (H : Nat) (f : Nat → ℝ) :=
  (∑ P∈highPrimes (2^H), f P)/primeCount H

/-- Actual unconditioned primary work allowance, in terms of the
historical per-slot cost. This includes every primary, even separation
failures. The indicator is the actual bank prefix overflow event. -/
def workAt {q : Nat} (n L cut : Nat) (cost : Nat → Fin q → Draw → Nat) (P : Nat) :=
  ((n:ℝ)+1)*bankMean L q (fun ds => if overflow cost cut P ds then 1 else 0)

theorem work_nonneg {n L q cut : Nat} (hL : 20≤L)
    (cost : Nat → Fin q → Draw → Nat) (P : Nat) :
    0≤workAt n L cut cost P := by
  unfold workAt
  apply mul_nonneg (by positivity)
  calc
    0 = bankMean L q (fun _ => 0) := (bank_const hL q 0).symm
    _ ≤ _ := bank_mono _ _ _ _ (fun ds => by split <;> norm_num)

/-- Unconditioned Markov transfer of the historical Overflow50.single
integer bound. The all-slot cost is the sum over the actual flattened
bank. The frozen budget is the historical FrozenWork50.charged inequality.
No table-accuracy assumption appears in this work transfer. -/
theorem unconditioned_work {n H L q cut factor : Nat} (hH : 20≤H) (hL : 20≤L)
    (hc : 0<cut) (cost : Nat → Fin q → Draw → Nat)
    (hcell : ∀ i : Fin q, 2^H*(∑ P∈highPrimes (2^H),∑ p∈highPrimes (2^L),
      ∑ y∈range (2*2^L),cost P i (p,y)) ≤
      (highPrimes (2^L)).card*((highPrimes (2^H)).card*factor))
    (hbudget : 1024*(n+1)*q*factor ≤ 2^H*(2*2^L)*cut) :
    primaryMean H (workAt n L cut cost) ≤ 1/1024 := by
  have hpH : (0:ℝ)<primeCount H := by exact_mod_cast prime_count_pos hH
  have hpL : (0:ℝ)<primeCount L := by exact_mod_cast prime_count_pos hL
  have hcut : (0:ℝ)<cut := by exact_mod_cast hc
  let R := highPrimes (2^H)
  let S := highPrimes (2^L)
  let D : ℝ := (2:ℝ)^H*((2*2^L:Nat):ℝ)
  have hD : 0<D := by unfold D; positivity
  have slot (i : Fin q) : primaryMean H (fun P => drawMean L (fun d => (cost P i d:ℝ))) ≤
      (factor:ℝ)/D := by
    have hi := hcell i
    rw [←exact_prime_count,←exact_prime_count] at hi
    have e : (2:ℝ)^H*(∑ P∈R,∑ p∈S,∑ y∈range (2*2^L),(cost P i (p,y):ℝ)) ≤
      (primeCount L:ℝ)*(primeCount H*factor) := by exact_mod_cast hi
    unfold primaryMean drawMean D
    rw [←sum_div,div_div]
    change (∑ P∈R,∑ p∈S,∑ y∈range (2*2^L),(cost P i (p,y):ℝ)) /
      ((primeCount L:ℝ)*((2*2^L:Nat):ℝ)*primeCount H) ≤ _
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right e (show 0≤((2*2^L:Nat):ℝ) by positivity)]
  have upper : primaryMean H (workAt n L cut cost) ≤
      ((n:ℝ)+1)*((q:ℝ)*((factor:ℝ)/D))/cut := by
    unfold primaryMean workAt
    have h := sum_le_sum (s := R) (fun P _ =>
      mul_le_mul_of_nonneg_left (overflow_bound hL hc cost P) (show 0≤(n:ℝ)+1 by positivity))
    apply le_trans (div_le_div_of_nonneg_right h hpH.le)
    rw [←mul_sum,←sum_div,sum_comm,Finset.sum_div]
    have he : ((n:ℝ)+1)*(∑ i : Fin q,
        (∑ P ∈ R, drawMean L (fun d => (cost P i d:ℝ)))/cut)/primeCount H =
        ((n:ℝ)+1)*(∑ i : Fin q, primaryMean H (fun P => drawMean L (fun d => (cost P i d:ℝ))))/cut := by
      unfold primaryMean
      rw [←sum_div,←sum_div]
      field_simp <;> rfl
    rw [he]
    have hh := sum_le_sum (s := (univ:Finset (Fin q))) (fun i _ => slot i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hcut.le
  apply upper.trans
  have hb : (1024:ℝ)*((n:ℝ)+1)*q*factor ≤ D*cut := by
    unfold D
    exact_mod_cast hbudget
  apply (div_le_iff₀ hcut).mpr
  apply (le_of_mul_le_mul_right _ hD)
  field_simp
  nlinarith only [hb]

#print axioms bank_real
#print axioms flat_index_val
#print axioms bank_cell
#print axioms spent_mean
#print axioms overflow_bound
#print axioms unconditioned_work
end
end Stage51.Probability.BankTransport
