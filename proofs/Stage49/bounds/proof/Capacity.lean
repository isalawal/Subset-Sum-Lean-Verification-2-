import Stage49.bounds.proof.Timer
import Stage48.bounds.proof.Absorb

/-! Quantitative slack at the guard boundary and the bit-cost observation
in the heterogeneous Fourier note. The exact power comparisons are over Nat.
These arithmetic results do not prove an instruction count for a missing body. -/
namespace Stage49.Bounds
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BigOSpeedrun.SubsetSum SpeedrunDraft
open Stage48.Bounds (overhead rootSearch root_spec n_lt_exp overhead_absorb cutoff overhead_mono)

def symmetric (n : Nat) := (4871482*n+9999999)/10000000

theorem rates :
    (4871482 : Rat)/10000000 < 1213/2490 ∧
    (1213 : Rat)/2490 < 487149/1000000 ∧
    (487149 : Rat)/1000000 < 76147/156250 := by decide +kernel

/-- Quantitative refinement of the old loose overhead cutoff. The proof
only needs (2a)^10 ≤ n^3 for a·(floor(n^.7)+1) ≤ n. -/
theorem sublinear {n : Nat} (hn : 2^256 ≤ n) : 1000000000000000 * overhead n ≤ n := by
  have h : 2000000000000000^10 ≤ n^3 :=
    Nat.le_trans (by decide +kernel : 2000000000000000^10 ≤ (2^256)^3)
      (Nat.pow_le_pow_left hn 3)
  have he : (2000000000000000 * rootSearch n n)^10 ≤ n^10 := by
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul h (root_spec n).1) (Nat.le_of_eq (Nat.pow_add n 3 7).symm)
  have hh := (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp he
  unfold overhead
  omega

/-- The logarithmic loss on a guarded input is at most one extra bit. -/
theorem guarded_width {n b : Nat} (hg : guarded n b) :
    n+b+2 ≤ 2^(n/100000000+1) := by
  obtain ⟨hn,hb⟩ := hg
  have hs := sublinear hn
  have he := Nat.lt_of_lt_of_le (n_lt_exp (n := n) (by omega))
    (stage_pow_mono (show overhead n ≤ n/100000000 by omega))
  rw [Nat.pow_succ]
  omega

/-- The 1213/2490 timer allows an explicit 39 powers of n+b+2 as well as
the displayed fixed polynomial and rounded sublinear costs. -/
theorem clock_capacity {n b : Nat} (hg : guarded n b) :
    n^1000 * (n+b+2)^39 * 2^(symmetric n + 1000*overhead n + 1000) ≤ ticks n := by
  have hn := hg.1
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt (n_lt_exp (n := n) (by omega))) 1000
  have hwidth := Nat.pow_le_pow_left (guarded_width hg) 39
  rw [← Nat.pow_mul] at hpow hwidth
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow hwidth))
  rw [← Nat.pow_add,← Nat.pow_add]
  apply stage_pow_mono
  clear hpow hwidth
  have := sublinear hn
  unfold symmetric
  omega

/-- This simultaneously covers the 102g patterns, 17g rows and fixed
polynomial allowances in the finite comparison. -/
theorem finite_overhead {n : Nat} (hn : 2^256 ≤ n) :
    n^1000 * 2^(1000*overhead n + 1000) < 2^(n/10000000000) := by
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt (n_lt_exp (n := n) (by omega))) 1000
  rw [← Nat.pow_mul] at hpow
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hpow)
  rw [← Nat.pow_add]
  have := sublinear hn
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- A degree 40 loss in b would overshoot this clock at the top of the
guard. The witness b = 2^(floor(n/10^8)-1) stays strictly on the fast side. -/
theorem degree40_fails {n : Nat} (hn : 2^256 ≤ n) :
    ∃ b : Nat, guarded n b ∧ ticks n < b^40 * 2^(symmetric n) := by
  refine ⟨2^(n/100000000-1), ⟨hn, Nat.pow_lt_pow_right (by decide) (by omega)⟩, ?_⟩
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold symmetric; omega)

/-- The high-bit observation, after raising the sides to 10^6. -/
theorem high_bits {n b : Nat} (hb : 2^(n/100000000) ≤ b) :
    2^(500000*n) ≤ (2^1285100 * b^1285100)^1000000 * 2^(487149*n) := by
  have h := Nat.pow_le_pow_left hb 1285100
  rw [← Nat.pow_mul] at h
  have h' := Nat.mul_le_mul_left (2^1285100) h
  rw [← Nat.pow_add] at h'
  have h'' := Nat.pow_le_pow_left h' 1000000
  rw [← Nat.pow_mul] at h''
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h'')
  rw [← Nat.pow_add]
  exact stage_pow_mono (by omega)

/-- One additional bit of constant covers the ceiling on the half split. -/
theorem high_bits_rounded {n b : Nat} (hb : 2^(n/100000000) ≤ b) :
    (2^(n-n/2))^1000000 ≤ (2^1285101 * b^1285100)^1000000 * 2^(487149*n) := by
  have h := Nat.pow_le_pow_left hb 1285100
  rw [← Nat.pow_mul] at h
  have h' := Nat.mul_le_mul_left (2^1285101) h
  rw [← Nat.pow_add] at h'
  have h'' := Nat.pow_le_pow_left h' 1000000
  rw [← Nat.pow_mul] at h''
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h'')
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact stage_pow_mono (by omega)

/-- In a large-bit fallback the extra floor term is paid from the binary
input length. It vanishes on the other two branches. -/
def extra (n b : Nat) := if 2^(n/100000000) ≤ b then n/100000000 else 0

theorem extra_charge (n b : Nat) : 2^extra n b ≤ n+b+2 := by
  unfold extra
  split
  · omega
  · rw [Nat.pow_zero]; omega

/-- This constant is allowed to be very large. It depends only on A. -/
def loss (A : Nat) :=
  2^256 + 1285101 + A*overhead (cutoff (100000000*A))

def costBits (A n b : Nat) :=
  if guarded n b then symmetric n + A*overhead n else n-n/2

private theorem uniform_power (A n b : Nat) :
    costBits A n b * 1000000 ≤
      (loss A + extra n b * 1285100)*1000000 + 487149*n := by
  unfold costBits loss
  split
  · unfold symmetric
    by_cases hn : cutoff (100000000*A) ≤ n
    · have h := overhead_absorb (100000000*A) n hn
      rw [Nat.mul_assoc] at h
      omega
    · have h := Nat.mul_le_mul_left A (overhead_mono (Nat.le_of_not_ge hn))
      omega
  · rename_i h
    unfold guarded at h
    unfold extra
    split <;> omega

/-- Uniform, over arbitrary b and all n. This captures a whole family of
guarded *budgets*, charging a polynomial in input length for both branches. -/
theorem bit_cost (K D A : Nat) : ∃ C : Nat, ∀ n b : Nat,
    (K * (n+b+2)^D * 2^(costBits A n b))^1000000 ≤
      (C * (n+b+2)^(D+1285100))^1000000 * 2^(487149*n) := by
  refine ⟨K * 2^loss A, ?_⟩
  intro n b
  have h := stage_pow_mono (uniform_power A n b)
  rw [Nat.pow_mul, Nat.pow_add, Nat.pow_mul 2 (loss A + extra n b * 1285100),
      Nat.pow_add, Nat.pow_mul 2 (extra n b) 1285100] at h
  have hw := Nat.pow_le_pow_left (extra_charge n b) 1285100
  let p := K * (n+b+2)^D
  have hr : p * (2^loss A * (2^extra n b)^1285100) ≤
      K * 2^loss A * (n+b+2)^(D+1285100) := by
    apply Nat.le_trans (Nat.mul_le_mul_left p (Nat.mul_le_mul_left (2^loss A) hw))
    rw [Nat.pow_add]
    unfold p
    have perm (u v w z : Nat) : u*v*(w*z) = u*w*(v*z) := by ac_rfl
    exact Nat.le_of_eq (perm K ((n+b+2)^D) (2^loss A) ((n+b+2)^1285100))
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left (p^1000000) h)
  rw [←Nat.mul_assoc,←Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)

#print axioms rates
#print axioms sublinear
#print axioms guarded_width
#print axioms clock_capacity
#print axioms finite_overhead
#print axioms degree40_fails
#print axioms high_bits
#print axioms high_bits_rounded
#print axioms bit_cost
end Stage49.Bounds
