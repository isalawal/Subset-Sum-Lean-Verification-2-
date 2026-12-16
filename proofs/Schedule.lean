import Words

/-! Frozen symmetric decision schedule. No suffix repetitions included. -/
namespace Stage49.Randomness
open Stage48.Randomness BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1800000
variable {n b m q T J Z N g L A H M : Nat}

def tieLog (n : Nat) := Nat.log2 (12*n-1)+1
def targets (n : Nat) := 1+n*2^(tieLog n)
def coreSize (n : Nat) := 487*n/1000
def digits (n : Nat) := (487148*n+999999)/1000000
def listBits (n : Nat) := (4871482*n+9999999)/10000000
def primary (n : Nat) := 515766*n/1000000
def secondary (n : Nat) := 286202*n/10000000
def attempts (n L : Nat) := 2*(L+1)*(n^2/3)
def calls (n T q : Nat) := 1 + T*(n+1)*(n^12*q)

/-- The maximal branch accounts for tie words, the split, phases, all
    prime proposals and shifts, independently seeded labels, and match ranks.
    Overcharge one shift at the primary search and a sample bank per target. -/
def schedule (n T q J Z N : Nat) :=
  2*n + 2*coreSize n + calls n T q*(n^3+1) + 2*n*J*Z + T*J*N

theorem tie_range (hn : 1 ≤ n) :
    12*n ≤ 2^tieLog n ∧ 2^tieLog n < 24*n ∧ targets n ≤ 25*n^2 := by
  have ha := Nat.lt_log2_self (n := 12*n-1)
  have hb := Nat.log2_self_le (n := 12*n-1) (by omega)
  unfold tieLog targets
  unfold tieLog
  rw [Nat.pow_succ] at ha ⊢
  have hc := Nat.mul_le_mul_left n (show 2^(12*n-1).log2*2 ≤ 24*n by omega)
  rw [Nat.mul_left_comm n 24, ← Nat.pow_two] at hc
  have hp : 0 < n^2 := Nat.pow_pos hn
  omega

theorem frozen_primes (hn : 1024 ≤ n) :
    20 ≤ primary n ∧ primary n ≤ 3*n/5 ∧ 20 ≤ secondary n ∧ secondary n+1 ≤ n := by
  unfold primary secondary
  omega

theorem attempt_cap (hn : 2 ≤ n) (hL : L ≤ n) : attempts n L ≤ n^3 := by
  unfold attempts
  calc
    _ ≤ (3*n)*(n^2/3) := Nat.mul_le_mul_right _ (by omega)
    _ = n*(3*(n^2/3)) := by ac_rfl
    _ ≤ n*n^2 := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = n^3 := by rw [Nat.pow_succ n 2, Nat.mul_comm]

theorem table_size (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) :
    102*g ≤ n/8 ∧ 17*g ≤ n/8 := by
  have hlo : 2^20 ≤ n := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn
  by_cases h : 1024 ≤ g-1
  · have hh := Nat.mul_le_mul_right (g-1) h
    rw [Nat.pow_two] at hg
    omega
  · omega

theorem enlarge_q (hn : 1024 ≤ n) (hq : q ≤ 2^((n+1)/2-digits n)) :
    n^4*q ≤ 2^(n/2+1) := by
  have hp := Nat.mul_le_mul (Nat.pow_le_pow_left (n_small hn) 4) hq
  rw [← Nat.pow_mul,← Nat.pow_add] at hp
  exact Nat.le_trans hp (Nat.pow_le_pow_right (by decide) (by unfold digits; omega))

theorem count_calls (n T q : Nat) : calls n T q = primeCalls n T (n^4*q) := by
  unfold calls primeCalls
  rw [show 12=8+4 by decide,Nat.pow_add]
  ac_rfl

theorem schedule_le (n T q J Z N : Nat) :
    schedule n T q J Z N ≤ words n T (n^4*q) J Z N := by
  have hs : 2*coreSize n ≤ n := by unfold coreSize; omega
  have hc : 1 ≤ calls n T q := by unfold calls; omega
  have hv := Nat.le_mul_of_pos_left n hc
  unfold schedule words
  rw [← count_calls, show n^3+(n+1) = n^3+1+n by omega,
    Nat.mul_add (calls n T q) (n^3+1)]
  omega

theorem schedule_cap (hn : 2^256 ≤ n) (hg : (g-1)^2 < n)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*g)) (hZ : Z ≤ 2^(17*g)) :
    schedule n (targets n) q J Z (2^digits n) ≤ 2^n ∧
      calls n (targets n) q ≤ 2^n := by
  have h : 1024 ≤ n := Nat.le_trans (show 2^10 ≤ 2^256 from
    Nat.pow_le_pow_right (by decide) (by decide)) hn
  have ht := (tie_range (show 1 ≤ n by omega)).2.2
  have hr := enlarge_q h hq
  obtain ⟨ha,hb⟩ := table_size hn hg
  constructor
  · apply Nat.le_trans (schedule_le ..)
    exact words_cap h ht hr
      (Nat.le_trans hJ (Nat.pow_le_pow_right (by decide) ha))
      (Nat.le_trans hZ (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) (by unfold digits; omega))
  · rw [count_calls]
    exact Nat.le_trans (call_cap h ht hr) (Nat.pow_le_pow_right (by decide) (by omega))

theorem schedule_bias (hn : 1024 ≤ n) (hH : H ≤ 2^n) (hM : M ≤ 2^(2*n))
    (hA : A ≤ 2^n) (b : Nat) :
    2048*H*M ≤ 2^wordLength n b ∧ 2048*A ≤ 2^(n^2/3) := by
  have h0 : 2048 = (2:Nat)^11 := by decide
  rw [h0]
  constructor
  · have h := Nat.mul_le_mul (Nat.mul_le_mul_left (2^11) hH) hM
    rw [← Nat.pow_add,← Nat.pow_add] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by unfold wordLength; omega))
  · have h := Nat.mul_le_mul_left (2^11) hA
    rw [← Nat.pow_add] at h
    have hh := Nat.mul_le_mul_right n hn
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_two]; omega))

/-- The clipped activation fraction uses W measured in units of 1/(n 2^28).
    Even the loose historical denominator constant fits. -/
theorem activation_cap (hn : 1024 ≤ n) :
    64*10^10*2^28*n ≤ 2^(2*n) := by
  have h := Nat.mul_le_mul (show 64*10^10*2^28 ≤ (2:Nat)^68 by decide) (n_small hn)
  rw [← Nat.pow_add] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

theorem rank_cap {h l : Nat}
    (hh : h ≤ 2^listBits n) (hl : l ≤ 2^listBits n) : h*l ≤ 2^(2*n) := by
  have hc : 2^listBits n ≤ 2^n := Nat.pow_le_pow_right (by decide) (by unfold listBits; omega)
  exact list_cap (Nat.le_trans hh hc) (Nat.le_trans hl hc) (Nat.le_refl _)

theorem menu_room (hn : 1 ≤ n) (b : Nat) : 2^(2*n) < 2^wordLength n b :=
  Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

#print axioms tie_range
#print axioms frozen_primes
#print axioms attempt_cap
#print axioms table_size
#print axioms enlarge_q
#print axioms schedule_cap
#print axioms schedule_bias
#print axioms activation_cap
#print axioms rank_cap
#print axioms menu_room
end Stage49.Randomness
