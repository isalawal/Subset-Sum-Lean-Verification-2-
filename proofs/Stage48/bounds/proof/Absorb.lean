import Submission.Statement

/-!
Strict exponent absorption using only natural powers and the official rational BigO.
The proof does not assume an unquantified asymptotic relation.
-/
namespace Stage48.Bounds
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 900000

/-- Descending search truncated at k. This is a mathematical definition of
the rounded overhead and gives a finite search on input n. -/
def rootSearch (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if (k+1)^10 ≤ n^7 then k+1 else rootSearch n k

theorem rootSearch_spec (n k : Nat) :
    rootSearch n k ^ 10 ≤ n^7 ∧
    ∀ j ≤ k, j^10 ≤ n^7 → j ≤ rootSearch n k := by
  induction k with
  | zero => simp [rootSearch]
  | succ k ih =>
    rw [rootSearch]
    split
    · exact ⟨by assumption, fun _ h _ => h⟩
    · rename_i h
      refine ⟨ih.1, fun j hj hp => ih.2 j ?_ hp⟩
      by_cases hj' : j = k+1
      · subst j
        contradiction
      · omega

/-- One plus the floor of n^(7/10), covering the ceiling at exact powers too. -/
def overhead (n : Nat) : Nat := rootSearch n n + 1

theorem root_spec (n : Nat) : rootSearch n n ^ 10 ≤ n^7 ∧ n^7 < overhead n ^ 10 := by
  have hs := rootSearch_spec n n
  refine ⟨hs.1, ?_⟩
  by_cases h : overhead n ^ 10 ≤ n^7
  · have hn : n^7 ≤ n^10 := by
      by_cases hz : n = 0
      · simp [hz]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have he := hs.2 (overhead n)
      ((Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp (Nat.le_trans h hn)) h
    unfold overhead at he
    omega
  · omega

theorem overhead_mono {n m : Nat} (h : n ≤ m) : overhead n ≤ overhead m := by
  have h1 := (root_spec n).1
  have h2 := (root_spec m).2
  have h3 := Nat.pow_le_pow_left h 7
  have hs : rootSearch n n < overhead m := by
    by_cases hl : overhead m ≤ rootSearch n n
    · have := Nat.pow_le_pow_left hl 10
      omega
    · omega
  exact hs

theorem sqrt_fits {s n : Nat} (h : s^2 ≤ n) : s + 1 ≤ overhead n := by
  have hn : n^5 ≤ n^7 := by
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hp : s^10 ≤ n^7 := by
    rw [show 10 = 2*5 by decide, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left h 5) hn
  have ht := (root_spec n).2
  by_cases hl : overhead n ≤ s
  · have := Nat.pow_le_pow_left hl 10
    omega
  · omega

private theorem square_le_pow (k : Nat) (hk : 6 ≤ k) : (k+1)^2 ≤ 2^k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc]
    rw [Nat.pow_succ 2]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add,
      Nat.mul_one] at ih ⊢
    omega

theorem n_lt_exp {n : Nat} (hn : 64 ≤ n) : n < 2^overhead n := by
  have hp : n ≠ 0 := by omega
  have h6 : 6 ≤ n.log2 := by
    by_cases hl : n.log2 < 6
    · have ht : n < 64 := (Nat.log2_lt hp).mp hl
      omega
    · omega
  have h := sqrt_fits (Nat.le_trans (square_le_pow _ h6) (Nat.log2_self_le hp))
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

/-- A constructive, intentionally loose cutoff. -/
def cutoff (a : Nat) : Nat := 64 + 2*a + (2*a)^10

theorem overhead_absorb (a n : Nat) (h : cutoff a ≤ n) : a * overhead n ≤ n := by
  unfold cutoff at h
  have h₁ : ((2*a)*rootSearch n n)^10 ≤ n^10 := by
    rw [Nat.mul_pow]
    calc
      _ ≤ n*n^7 := Nat.mul_le_mul (by omega) (root_spec n).1
      _ = n^8 := by rw [Nat.mul_comm, Nat.pow_succ n 7]
      _ ≤ n^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have hh := (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp h₁
  rw [Nat.mul_assoc] at hh
  unfold overhead
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Ceil of the historical threshold T n. -/
def base (n : Nat) : Nat := (4873407528*n + 9999999999) / 10000000000

/-- All parameters are fixed before the polynomial-bit exponent c is specified. -/
structure Budget where
  K : Nat
  D : Nat
  A : Nat
  n₀ : Nat

def fast (p : Budget) (n b : Nat) : Nat :=
  p.K * (n+b+2)^p.D * 2^(base n + p.A * overhead n)

def slow (p : Budget) (n b : Nat) : Nat :=
  p.K * (n+b+2)^p.D * 2^(n-n/2)

/-- Exact source guard G₀ ceil(log₂(b+1)) ≤ n, plus the uniform cutoff. -/
def guarded (p : Budget) (n b : Nat) : Prop :=
  p.n₀ ≤ n ∧ b < 2^(n/100000000)

instance (p : Budget) (n b : Nat) : Decidable (guarded p n b) := by
  unfold guarded
  infer_instance

theorem guard_log {b n : Nat} (hb : 0 < b) :
    b < 2^(n/100000000) ↔ 100000000*(b.log2+1) ≤ n := by
  rw [← Nat.log2_lt (by omega), Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by decide),
      Nat.mul_comm]

/-- The analysis envelope can depend on c. Its guard is checked on the largest b.
When that guard fails, smaller b can still take the fast branch. -/
def time (p : Budget) (c n : Nat) : Nat :=
  if guarded p n (n^c) then fast p n (n^c)
  else max (fast p n (n^c)) (slow p n (n^c))

theorem time_le (p : Budget) {b c n : Nat} (hb : b ≤ n^c) :
    (if guarded p n b then fast p n b else slow p n b) ≤ time p c n := by
  have hf : fast p n b ≤ fast p n (n^c) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hs : slow p n b ≤ slow p n (n^c) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  unfold time
  split <;> split
  · exact hf
  · omega
  · unfold guarded at *
    omega
  · omega

theorem fast_exp (p : Budget) {n b l : Nat} (hl : n+b+2 ≤ 2^l) :
    fast p n b ≤ 2^(p.K + l*p.D + base n + p.A * overhead n) := by
  unfold fast
  rw [Nat.add_assoc (p.K + l * p.D), Nat.pow_add 2 (p.K + l * p.D),
    Nat.pow_add 2 p.K, Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left hl _))

theorem poly_width (c : Nat) {n : Nat} (hn : 64 ≤ n) :
    n + n^c + 2 ≤ 2^((c+3)*overhead n) := by
  let r := overhead n
  have hr : 1 ≤ r := by unfold r overhead; omega
  have h := n_lt_exp hn
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt h) c
  rw [← Nat.pow_mul, Nat.mul_comm (overhead n) c] at hpow
  let j := (c+1)*r
  have h1 : n ≤ 2^j := Nat.le_trans (Nat.le_of_lt h)
    (Nat.pow_le_pow_right (by decide) (by unfold j r; rw [Nat.add_mul, Nat.one_mul]; omega))
  have h2 : n^c ≤ 2^j := Nat.le_trans hpow
    (Nat.pow_le_pow_right (by decide) (by unfold j r; rw [Nat.add_mul]; omega))
  have he : j+2 ≤ (c+3)*overhead n := by
    unfold j r at *
    rw [Nat.add_mul, Nat.add_mul]
    omega
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [Nat.pow_add, show 2^2 = 4 by decide]
  omega

theorem eventually_guarded (p : Budget) (c n : Nat)
    (hn : p.n₀ + cutoff (100000000*(c+1)) ≤ n) : guarded p n (n^c) := by
  have h := overhead_absorb (100000000*(c+1)) n (by omega)
  have he := n_lt_exp (n := n) (by unfold cutoff at hn; omega)
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt he) c
  rw [← Nat.pow_mul, Nat.mul_comm (overhead n) c] at hpow
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at h
  refine ⟨by omega, Nat.lt_of_le_of_lt hpow (Nat.pow_lt_pow_right (by decide) ?_)⟩
  have hp : 1 ≤ overhead n := by unfold overhead; omega
  omega

/-- Gap in common denominator 10¹⁰ is 472. Reserving only 1/10⁸
for *all* overhead still suffices. -/
theorem official_power {t u n : Nat} (ht : t ≤ 2^(base n + u))
    (hu : 100000000*(u+1) ≤ n) : t^156250 ≤ 2^(76147*n) := by
  have h : (base n + u) * 156250 ≤ 76147*n := by unfold base; omega
  exact Nat.le_trans (Nat.pow_le_pow_left ht _)
    (Nat.le_trans (Nat.le_of_eq (Nat.pow_mul 2 (base n + u) 156250).symm)
      (Nat.pow_le_pow_right (by decide) h))

def coeff (p : Budget) (c : Nat) : Nat := p.K + (c+3)*p.D + p.A + 1

def threshold (p : Budget) (c : Nat) : Nat :=
  p.n₀ + cutoff (100000000*(c+1)) + cutoff (100000000*coeff p c)

theorem eventually_power (p : Budget) (c n : Nat) (hn : threshold p c ≤ n) :
    time p c n ^ 156250 ≤ 2^(76147*n) := by
  unfold threshold at hn
  have hg := eventually_guarded p c n (by omega)
  unfold time
  rw [ite_eq_left hg]
  have hsize := fast_exp p (poly_width c (n := n) (by unfold cutoff at hn; omega))
  have hh := overhead_absorb (100000000*coeff p c) n (by omega)
  unfold coeff at hh
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.one_mul, Nat.mul_assoc (c+3), Nat.mul_comm p.D, ← Nat.mul_assoc (c+3)] at hh
  have hr : 1 ≤ overhead n := by unfold overhead; omega
  have hk : p.K ≤ p.K * overhead n := by simpa using Nat.mul_le_mul_left p.K hr
  exact official_power (u := p.K + (c + 3) * overhead n * p.D + p.A * overhead n)
    (Nat.le_trans hsize (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)

private theorem finite_bound (f : Nat → Nat) (N : Nat) :
    ∃ K, 1 ≤ K ∧ ∀ n < N, f n ≤ K := by
  induction N with
  | zero => exact ⟨1, by decide, by omega⟩
  | succ N ih =>
    obtain ⟨K, hk, h⟩ := ih
    refine ⟨max K (f N), by omega, ?_⟩
    intro n hn
    by_cases he : n = N
    · rw [he]
      omega
    · have := h n (by omega)
      omega

/-- Unconditional official BigO for the whole guarded envelope. -/
theorem time_bigO (p : Budget) (c : Nat) :
    BigO (time p c) ((76147 : Rat) / 156250) := by
  have hd : ((76147 : Rat) / 156250).den = 156250 := by decide +kernel
  have hp : ((76147 : Rat) / 156250).num.toNat = 76147 := by decide +kernel
  unfold BigO
  rw [hd, hp]
  obtain ⟨K, hk, h⟩ := finite_bound (fun n => time p c n ^ 156250) (threshold p c)
  refine ⟨K, ?_⟩
  intro n _
  by_cases hs : n < threshold p c
  · exact Nat.le_trans (h n hs) (by
      simpa using Nat.mul_le_mul_left K (Nat.pow_pos (n := 76147*n) (by decide : 0 < 2)))
  · exact Nat.le_trans (eventually_power p c n (by omega)) (by
      simpa using Nat.mul_le_mul_right (2^(76147*n)) hk)

#print axioms root_spec
#print axioms sqrt_fits
#print axioms n_lt_exp
#print axioms overhead_absorb
#print axioms guard_log
#print axioms time_le
#print axioms eventually_guarded
#print axioms official_power
#print axioms eventually_power
#print axioms time_bigO
end Stage48.Bounds
