import Trace

namespace Stage47
open Stage46
set_option maxHeartbeats 800000
def raw (a i : ℕ) := guess a i 0 100000000000000000000000000
def inputCheck (a : List ℤ) (n ct st f w z i : ℕ) :=
  let v := polyBox a n ct st i
  let y := ex (mul lambdab v)
  fits y (raw f i) && fits (mul y (add v (whole 4))) (raw w i) &&
    fits (ex (mul lambdab (mul κb v))) (raw z i)
noncomputable def unitWeight (x : ℝ) := Real.exp (lambda₂*x)
noncomputable def value (a : List ℤ) (n i : ℕ) := trigR a (node n i)
structure Samples (a : List ℤ) (n f w z : ℕ) : Prop where
  basic : ∀ i < n, Holds (raw f i) (unitWeight (value a n i))
  high : ∀ i < n, Holds (raw w i) (unitWeight (value a n i) * (value a n i + 4))
  norm : ∀ i < n, Holds (raw z i) (unitWeight (κ * value a n i))

theorem inputs_ok {n ct st f w z : ℕ} {a : List ℤ} (hn : 0 < n)
    (ht : AtAll n (tabCheck n ct st))
    (e : AtAll n (inputCheck a n ct st f w z)) : Samples a n f w z := by
  have v (i : ℕ) := polyBox_ok a hn ht i
  have y (i : ℕ) := ex_ok (mul_ok lambda_ok (v i))
  have eq (i : ℕ) (hi : i < n) := e i hi
  unfold inputCheck at eq
  simp only [Bool.and_eq_true] at eq
  constructor
  · intro i hi
    exact (fits_ok (y i) (eq i hi).1.1).2
  · intro i hi
    have h : Holds (whole 4) 4 := by simpa using whole_ok 4
    exact (fits_ok (mul_ok (y i) (add_ok (v i) h)) (eq i hi).1.2).2
  · intro i hi
    exact (fits_ok (ex_ok (mul_ok lambda_ok (mul_ok κ_ok (v i)))) (eq i hi).2).2
#print axioms inputs_ok
end Stage47
