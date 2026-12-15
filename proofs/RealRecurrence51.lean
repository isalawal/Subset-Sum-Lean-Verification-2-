import IntegerScore51
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Uniform error induction for the *existing* integer Taylor and atanh
recurrences. The exact real recurrence uses the same stored argument;
transcendental truncation and angle perturbation are separate. -/
namespace GateB.Numerics
open Finset
noncomputable section

theorem floor_real (a d : Int) (hd : 0 < d) :
    |((a/d : Int) : ℝ) - (a:ℝ)/(d:ℝ)| ≤ 1 := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1,h2⟩ := floor_residual a d hd
  have h1' : 0 ≤ (a:ℝ) - ((a/d:Int):ℝ)*(d:ℝ) := by exact_mod_cast h1
  have h2' : (a:ℝ) - ((a/d:Int):ℝ)*(d:ℝ) < (d:ℝ) := by exact_mod_cast h2
  have hl : (a:ℝ)/(d:ℝ) ≤ ((a/d:Int):ℝ)+1 :=
    (div_le_iff₀ dp).mpr (by linarith)
  have hu : ((a/d:Int):ℝ) ≤ (a:ℝ)/(d:ℝ) :=
    (le_div_iff₀ dp).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def budget (j : ℕ) : ℕ :=
  if j < 14 then [0,1,5,13,24,35,42,43,39,32,24,17,11,7][j]! else 64

theorem budget_le (j : ℕ) : budget j ≤ 64 := by
  by_cases h : j < 14
  · interval_cases j <;> decide
  · simp [budget,h]

theorem budget_step (j : ℕ) :
    7 * budget j + (j+1) ≤ budget (j+1)*(j+1) := by
  by_cases h : j < 14
  · interval_cases j <;> decide
  · have h' : ¬ j+1 < 14 := by omega
    simp [budget,h,h']
    omega

def idealTerm (scale t : Int) : ℕ → ℝ
  | 0 => scale
  | j+1 => idealTerm scale t j * ((t:ℝ)/(scale:ℝ)) / ((j:ℝ)+1)

theorem taylor_real_error (scale t : Int) (hs : 0 < scale)
    (ht : |(t:ℝ)/(scale:ℝ)| ≤ 7) (j : ℕ) :
    |(taylorTerm scale t j : ℝ)-idealTerm scale t j| ≤ budget j := by
  induction j with
  | zero => norm_num [taylorTerm,idealTerm,budget]
  | succ j ih =>
    have sp : (0:ℝ) < scale := by exact_mod_cast hs
    have jp : (0:ℝ) < (j:ℝ)+1 := by positivity
    have hd : 0 < scale * Int.ofNat (j+1) :=
      Int.mul_pos hs (Int.natCast_pos.mpr (Nat.succ_pos j))
    have f := floor_real (taylorTerm scale t j*t) _ hd
    have e : ((taylorTerm scale t j*t:Int):ℝ) /
        ((scale*Int.ofNat (j+1):Int):ℝ) =
        (taylorTerm scale t j:ℝ)*((t:ℝ)/(scale:ℝ))/((j:ℝ)+1) := by
      have hj : ((Int.ofNat (j+1) : Int) : ℝ) = (j:ℝ)+1 := by
        change (((j+1 : ℕ) : ℤ) : ℝ) = (j:ℝ)+1
        push_cast <;> rfl
      push_cast
      rw [hj]
      field_simp [sp.ne',jp.ne'] <;> ring
    rw [e] at f
    change |(taylorTerm scale t (j+1):ℝ) -
      (taylorTerm scale t j:ℝ)*((t:ℝ)/(scale:ℝ))/((j:ℝ)+1)| ≤ 1 at f
    have hmul := mul_le_mul ih ht (abs_nonneg _) (by positivity : (0:ℝ) ≤ budget j)
    have step : 7*(budget j:ℝ)+((j:ℝ)+1) ≤
        (budget (j+1):ℝ)*((j:ℝ)+1) := by
      exact_mod_cast budget_step j
    rw [idealTerm]
    calc
      _ ≤ |(taylorTerm scale t (j+1):ℝ) -
          (taylorTerm scale t j:ℝ)*((t:ℝ)/(scale:ℝ))/((j:ℝ)+1)| +
          |((taylorTerm scale t j:ℝ)-idealTerm scale t j)*
             ((t:ℝ)/(scale:ℝ))/((j:ℝ)+1)| := by
        convert abs_add_le ((taylorTerm scale t (j+1):ℝ) -
          (taylorTerm scale t j:ℝ)*((t:ℝ)/(scale:ℝ))/((j:ℝ)+1))
          (((taylorTerm scale t j:ℝ)-idealTerm scale t j)*
             ((t:ℝ)/(scale:ℝ))/((j:ℝ)+1)) using 1 <;> ring
      _ ≤ 1 + (7*(budget j:ℝ))/((j:ℝ)+1) := by
        rw [abs_div,abs_mul,abs_of_pos jp]
        exact add_le_add f (div_le_div_of_nonneg_right
          (by simpa [mul_comm] using hmul) jp.le)
      _ ≤ _ := by
        rw [show (1:ℝ) + (7*(budget j:ℝ))/((j:ℝ)+1) =
          (7*(budget j:ℝ)+((j:ℝ)+1))/((j:ℝ)+1) by
          field_simp [jp.ne'] <;> ring]
        exact (div_le_iff₀ jp).mpr step

theorem taylor_sum_error (scale t : Int) (hs : 0 < scale)
    (ht : |(t:ℝ)/(scale:ℝ)| ≤ 7) (N : ℕ) :
    |(∑ j ∈ range N, (taylorTerm scale t j:ℝ)) -
      ∑ j ∈ range N, idealTerm scale t j| ≤ 64*(N:ℝ) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range N, (64:ℝ) := by
      apply sum_le_sum
      intro j _
      exact (taylor_real_error scale t hs ht j).trans (by exact_mod_cast budget_le j)
    _ = _ := by simp [mul_comm]

def idealLog (scale z : Int) : ℕ → ℝ
  | 0 => z
  | j+1 => idealLog scale z j * ((z:ℝ)/(scale:ℝ))^2

theorem log_real_error (scale z : Int) (hs : 0 < scale)
    (hz : |(z:ℝ)/(scale:ℝ)| ≤ 1/3) (j : ℕ) :
    |(logTerm scale z j:ℝ)-idealLog scale z j| ≤ 2 := by
  induction j with
  | zero => simp [logTerm,idealLog]
  | succ j ih =>
    have sp : (0:ℝ) < scale := by exact_mod_cast hs
    have hd := Int.mul_pos hs hs
    have f := floor_real (logTerm scale z j*z*z) (scale*scale) hd
    have e : ((logTerm scale z j*z*z:Int):ℝ) / ((scale*scale:Int):ℝ) =
        (logTerm scale z j:ℝ)*((z:ℝ)/(scale:ℝ))^2 := by
      push_cast
      field_simp [sp.ne']
      <;> ring
    rw [e] at f
    change |(logTerm scale z (j+1):ℝ)-(logTerm scale z j:ℝ)*
      ((z:ℝ)/(scale:ℝ))^2| ≤ 1 at f
    have hsq : |((z:ℝ)/(scale:ℝ))^2| ≤ 1/9 := by
      rw [abs_pow]
      nlinarith [abs_nonneg ((z:ℝ)/(scale:ℝ))]
    rw [idealLog]
    calc
      _ ≤ |(logTerm scale z (j+1):ℝ)-(logTerm scale z j:ℝ)*
          ((z:ℝ)/(scale:ℝ))^2| +
          |((logTerm scale z j:ℝ)-idealLog scale z j)*((z:ℝ)/(scale:ℝ))^2| := by
        convert abs_add_le ((logTerm scale z (j+1):ℝ)-(logTerm scale z j:ℝ)*
          ((z:ℝ)/(scale:ℝ))^2)
          (((logTerm scale z j:ℝ)-idealLog scale z j)*((z:ℝ)/(scale:ℝ))^2) using 1 <;> ring
      _ ≤ 2 := by
        rw [abs_mul]
        have := mul_le_mul ih hsq (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
        linarith

theorem five_tolerance_transfer (a b c d : Fin 5 → ℝ)
    (h1 : ∀ i, |a i-b i| ≤ 1/2^41)
    (h2 : ∀ i, |b i-c i| ≤ 1/2^114)
    (h3 : ∀ i, |c i-d i| ≤ 1/2^115) :
    ∀ i, |a i-d i| < 1/2^40 := by
  intro i
  have h : |a i-d i| ≤ |a i-b i|+|b i-c i|+|c i-d i| := by
    have h' := abs_add_le (a i-b i) (b i-c i)
    have h'' := abs_add_le (a i-b i+(b i-c i)) (c i-d i)
    rw [show a i-b i+(b i-c i)+(c i-d i)=a i-d i by ring] at h''
    linarith
  linarith [h1 i,h2 i,h3 i,show (1:ℝ)/2^41+1/2^114+1/2^115 < 1/2^40 by norm_num]

#print axioms floor_real
#print axioms budget_step
#print axioms taylor_real_error
#print axioms taylor_sum_error
#print axioms log_real_error
#print axioms five_tolerance_transfer
end
end GateB.Numerics
