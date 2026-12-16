import Average

/-! Exact Fourier reduction with indexed subsets, repeated weights and
arbitrary target, for every positive modulus (composites included). -/
namespace Stage48.Reduction
open Stage47 Stage46 Finset
noncomputable section
set_option maxHeartbeats 1400000

variable {P n : ℕ} [NeZero P]

theorem char_zero : char (0 : Fin P) = 1 := by
  simp [char,angleAt,node]

theorem char_add (x y : Fin P) : char (x+y) = char x * char y := by
  unfold char angleAt
  rw [Fin.val_add,← Complex.exp_add,← add_mul,← Complex.ofReal_add,← node_add,
    node_period (NeZero.pos P) (x.val + y.val),Complex.ofReal_add,add_mul,Complex.exp_add]
  have h := Complex.exp_nat_mul_two_pi_mul_I ((x.val + y.val)/P)
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,T,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc _ (2 * (Real.pi:ℂ)),h,mul_one]

theorem char_ne (x : Fin P) (hx : x ≠ 0) : char x ≠ 1 := by
  intro h
  have he := congrArg Complex.re h
  rw [char,Complex.exp_ofReal_mul_I_re,Complex.one_re] at he
  obtain ⟨z,hz⟩ := (Real.cos_eq_one_iff _).mp he
  have ht : 0 < T := by unfold T; positivity
  have hp : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  have hx0 : (0:ℝ) < x.val := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun hz => hx (Fin.ext hz)))
  have hx1 : (x.val:ℝ) < P := by exact_mod_cast x.isLt
  have h1 : 0 < angleAt x := div_pos (mul_pos ht hx0) hp
  have h2 : angleAt x < T := (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left hx1 ht)
  rw [← hz] at h1 h2
  have hn : (0:ℝ) < z := (pos_of_mul_pos_left h1 ht.le)
  have hm : (z:ℝ) < 1 := lt_of_mul_lt_mul_right (h2.trans_eq (one_mul T).symm) ht.le
  have hzn : 0 < z := by exact_mod_cast hn
  have hzm : z < 1 := by exact_mod_cast hm
  omega

theorem char_sum (S : Finset (Fin n)) (b : Fin n → Fin P) :
    (∏ i ∈ S, char (b i)) = char (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simp [char_zero]
  | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,char_add,ih]

theorem orthogonal (u : Fin P) :
    (∑ k : Fin P, char (k*u)) = if u = 0 then (P:ℂ) else 0 := by
  by_cases h : u = 0
  · simp [h,char_zero]
  · rw [if_neg h]
    have he : char u * (∑ k, char (k*u)) = ∑ k, char (k*u) := by
      rw [mul_sum]
      apply Fintype.sum_equiv (Equiv.addLeft 1)
      intro k
      rw [← char_add]
      simp [add_mul]
    exact (mul_eq_zero.mp (show (char u - 1) * (∑ k, char (k*u)) = 0 by
      rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr (char_ne u h))

open scoped Fin.NatCast

def weight (c : Fin n → ℕ) (S : Finset (Fin n)) := ∑ i ∈ S, c i
def phase (x : Phase P n) (S : Finset (Fin n)) := char (∑ i ∈ S, x i)

def vector (c : Fin n → ℕ) (x : Phase P n) (k : Fin P) : Phase P n :=
  fun i => k * (c i : Fin P) + x i

def fourier (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) :=
  ∑ k, J (t:Fin P) k (vector c x k) / P

def aliases (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset,
    if (weight c S : Fin P) = (t:Fin P) ∧ weight c S ≠ t then phase x S else 0

def truth (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, if weight c S = t then phase x S else 0

open scoped Fin.CommRing in
theorem expand_J (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) (k : Fin P) :
    J (t:Fin P) k (vector c x k) =
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        char (k * ((weight c S : Fin P) - (t:Fin P))) * phase x S := by
  rw [J,prod_one_add,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [char_sum,phase,← char_add,← char_add]
  apply congrArg char
  simp only [vector,weight,Nat.cast_sum,sum_add_distrib,← mul_sum]
  first | ring | (rw [mul_sub, sub_eq_add_neg] <;> abel)

theorem modular (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) :
    fourier c x t =
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        if (weight c S : Fin P) = (t:Fin P) then phase x S else 0 := by
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  unfold fourier
  simp only [expand_J,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_div,← sum_mul,orthogonal]
  simp only [sub_eq_zero]
  split <;> simp [hp]

theorem cancel (c : Fin n → ℕ) (x : Phase P n) (t : ℕ) :
    fourier c x t - aliases c x t = truth c x t := by
  rw [modular,aliases,truth,← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases he : weight c S = t
  · simp [he]
  · by_cases hm : (weight c S:Fin P) = (t:Fin P) <;> simp [hm,he]

/-- The sum over selected pattern values is exactly the quantity whose
aliases must be removed. -/
theorem aggregated_cancel {M : Type} {Q : ℕ} (a : Fin Q → Trial P n M)
    (assign : Fin P → Fin Q) (c : Fin n → ℕ) (x : Phase P n) (t : ℕ)
    (ha : ∀ i k, (a i).eligible k ↔ assign k = i)
    (hx : ∀ i, (a i).freq = vector c x) :
    (∑ i, (a i).value (t:Fin P)) - aliases c x t = truth c x t := by
  rw [partition_sum a assign (vector c x) _ ha hx]
  exact cancel c x t

#print axioms orthogonal
#print axioms expand_J
#print axioms modular
#print axioms cancel
#print axioms aggregated_cancel
end
end Stage48.Reduction
