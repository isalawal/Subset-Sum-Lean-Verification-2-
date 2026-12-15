import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Stage46
open Finset
set_option maxHeartbeats 800000

/-- Only the tail need be decreasing. The first two cosine terms can
    increase even within the argument range used by the evaluator. -/
theorem even_tail (f : ℕ → ℝ) (s : ℝ) (k : ℕ)
    (hs : HasSum (fun j => (-1)^j * f j) s)
    (dec : ∀ j, 2*k ≤ j → f (j+1) ≤ f j) :
    |s - ∑ j ∈ range (2*k), (-1)^j * f j| ≤ f (2*k) := by
  have ht := (hasSum_nat_add_iff' (2*k)).mpr hs
  have h : HasSum (fun j => (-1)^j * f (j+2*k)) (s - ∑ j ∈ range (2*k), (-1)^j * f j) := by
    simpa only [pow_add,show (-1:ℝ)^(2*k) = 1 by simp,mul_one] using ht
  have anti : Antitone (fun j => f (j+2*k)) := by
    apply antitone_nat_of_succ_le
    intro j
    simpa only [Nat.succ_add] using dec (j+2*k) (by omega)
  have hl := anti.alternating_series_le_tendsto h.tendsto_sum_nat 0
  have hu := anti.tendsto_le_alternating_series h.tendsto_sum_nat 0
  rw [abs_of_nonneg (by simpa using hl)]
  simpa using hu

theorem atan_enclosure (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    |Real.arctan x - ∑ j ∈ range 100, (-1)^j * x^(2*j+1) / ↑(2*j+1 : ℕ)| ≤
      x^201 / (201:ℝ) := by
  let f (j : ℕ) := x^(2*j+1) / ↑(2*j+1 : ℕ)
  have hs : HasSum (fun j => (-1)^j * f j) (Real.arctan x) := by
    simpa only [f,mul_div_assoc] using Real.hasSum_arctan (by
      rw [Real.norm_eq_abs,abs_of_nonneg hx]; exact hu : ‖x‖ < 1)
  have dec (j : ℕ) (_ : 2*50 ≤ j) : f (j+1) ≤ f j := by
    unfold f
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hu.le (show 2*j+1 ≤ 2*(j+1)+1 by omega))
      (by positivity) (by exact_mod_cast (show 2*j+1 ≤ 2*(j+1)+1 by omega))
  simpa only [f,mul_div_assoc, show 2*50 = 100 by rfl, show 2*100+1 = 201 by rfl,
    Nat.cast_ofNat] using even_tail f _ 50 hs dec

def trigTerm (x : ℝ) (d j : ℕ) := x^(2*j+d) / (2*j+d).factorial

private theorem step (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2) (d j : ℕ)
    (hj : 2*20 ≤ j) : trigTerm x d (j+1) ≤ trigTerm x d j := by
  unfold trigTerm
  rw [show 2*(j+1)+d = (2*j+d)+1+1 by omega]
  generalize hm : 2*j+d = m
  have hl : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  rw [Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : x*x ≤ ((m:ℝ)+1+1)*(m+1) :=
    mul_le_mul (by linarith) (by linarith) hx (by positivity)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m.factorial)) (pow_nonneg hx m)

theorem cos_enclosure (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2) :
    |Real.cos x - ∑ j ∈ range 40, (-1)^j * trigTerm x 0 j| ≤
      (2:ℝ)^80 / (80:ℕ).factorial := by
  have hs : HasSum (fun j => (-1)^j * trigTerm x 0 j) (Real.cos x) := by
    simpa only [trigTerm,Nat.add_zero,mul_div_assoc] using Real.hasSum_cos x
  exact (even_tail _ _ 20 hs (step x hx hu 0)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hu 80) (by positivity))

theorem sin_enclosure (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2) :
    |Real.sin x - ∑ j ∈ range 40, (-1)^j * trigTerm x 1 j| ≤
      (2:ℝ)^81 / (81:ℕ).factorial := by
  have hs : HasSum (fun j => (-1)^j * trigTerm x 1 j) (Real.sin x) := by
    simpa only [trigTerm,mul_div_assoc] using Real.hasSum_sin x
  exact (even_tail _ _ 20 hs (step x hx hu 1)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hu 81) (by positivity))

#print axioms even_tail
#print axioms atan_enclosure
#print axioms cos_enclosure
#print axioms sin_enclosure
end Stage46
