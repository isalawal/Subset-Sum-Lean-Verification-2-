/-! Identical divisor test and dyadic candidate definitions for both compilers. -/
namespace Stage49.Randomness

def rootCap (L : Nat) := 2^((L+2)/2)
def candidate (L z : Nat) := 2^L+1+z

def checkFrom (c d : Nat) : Nat → Bool
  | 0 => decide (c/d < d)
  | k+1 => if c/d < d then true else
    if c%d=0 then false else checkFrom c (d+1) k

def primeTest (L z : Nat) := checkFrom (candidate L z) 2 (rootCap L)

theorem cap_sq (L : Nat) : 2*2^L ≤ rootCap L * rootCap L := by
  unfold rootCap
  rw [← Nat.pow_add, Nat.mul_comm 2 (2^L), ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem candidate_room {L z : Nat} (hz : z < 2^L) :
    candidate L z < (2+rootCap L)*(2+rootCap L) := by
  have := cap_sq L
  unfold candidate
  rw [Nat.add_mul,Nat.mul_add (rootCap L)]
  omega

theorem checkFrom_ok (c d k : Nat) (hd : 0 < d) (hb : c < (d+k)*(d+k)) :
    checkFrom c d k = true ↔ ∀ x, d ≤ x → x*x ≤ c → c%x ≠ 0 := by
  induction k generalizing d with
  | zero =>
    have h : c/d < d := (Nat.div_lt_iff_lt_mul hd).mpr hb
    rw [checkFrom,decide_eq_true_eq]
    exact ⟨fun _ x hx hc => False.elim (Nat.not_le.mpr hb (Nat.le_trans (Nat.mul_le_mul hx hx) hc)),
      fun _ => h⟩
  | succ k ih =>
    rw [checkFrom]
    by_cases h : c/d < d
    · have h' := (Nat.div_lt_iff_lt_mul hd).mp h
      constructor
      · intro _ x hx hc
        exact False.elim (Nat.not_le.mpr h' (Nat.le_trans (Nat.mul_le_mul hx hx) hc))
      · intro _; simp [h]
    · have h' : d*d ≤ c := Nat.le_of_not_lt (fun e => h ((Nat.div_lt_iff_lt_mul hd).mpr e))
      have hf := ih (d+1) (by omega) (by rw [show d+1+k=d+(k+1) by omega]; exact hb)
      by_cases he : c%d=0
      · have hn : ¬(∀ x, d ≤ x → x*x ≤ c → c%x ≠ 0) := fun e => e d (Nat.le_refl _) h' he
        simp [h,he,hn]
      · simp only [h,he,↓reduceIte,hf]
        constructor
        · intro hall x hx hc
          by_cases hx' : x = d
          · exact hx' ▸ he
          · exact hall x (by omega) hc
        · exact fun hall x hx => hall x (by omega)

theorem primeTest_ok {L z : Nat} (hz : z < 2^L) :
    primeTest L z = true ↔
      ∀ x, 2 ≤ x → x*x ≤ candidate L z → candidate L z % x ≠ 0 :=
  checkFrom_ok _ _ _ (by decide) (candidate_room hz)

#print axioms primeTest_ok
end Stage49.Randomness
