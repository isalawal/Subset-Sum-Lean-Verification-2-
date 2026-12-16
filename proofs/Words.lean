import Coupling

/-! A concrete, phase-independent random word budget. -/
namespace Stage48.Randomness
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1400000

/-- T transformed targets, n+1 carries, n^8 q trials per pair, one primary
    prime. Empty groups, inactive labels and direct patterns may consume fewer. -/
def primeCalls (n T q : Nat) := 1 + T*(n+1)*(n^8*q)

/-- Conservative upper accounting:
    n tie words, n phases, at most n^3 proposals per prime,
    ≤n flip words and one residue per alias trial, at most R tables per block
    (the sum of the block lengths is n), two words per label, and N match
    ranks per target and pattern. The primary prime is overcharged n+1. -/
def words (n T q Q R N : Nat) :=
  2*n + primeCalls n T q*(n^3 + (n+1)) + 2*n*Q*R + T*Q*N

private theorem small_poly (j : Nat) (hj : 16 ≤ j) :
    64*(j+1) ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 15
    · subst j; decide
    · rw [Nat.pow_succ]; have := ih (by omega); omega

theorem n_small {n : Nat} (hn : 1024 ≤ n) : n ≤ 2^(n/64) :=
  Nat.le_trans (by omega) (small_poly (n/64) (by omega))

private theorem power_pad {a n : Nat} {x : Nat} (h : x ≤ 2^a) (ha : a+2 ≤ n) :
    4*x ≤ 2^n := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [Nat.pow_add,show 2^2 = (4:Nat) by decide] at hh
  omega

theorem call_cap {n T q : Nat} (hn : 1024 ≤ n)
    (hT : T ≤ 25*n^2) (hq : q ≤ 2^(n/2+1)) :
    primeCalls n T q ≤ 2^(8 + 11*(n/64) + n/2) := by
  let j := n/64
  have hj : n ≤ 2^j := n_small hn
  have hs : n+1 ≤ 2^(j+1) := by rw [Nat.pow_succ]; omega
  have ht : T ≤ 2^(5+2*j) := by
    rw [Nat.pow_add,Nat.mul_comm 2 j, Nat.pow_mul]
    exact Nat.le_trans hT (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hj _))
  have h8 : n^8 ≤ 2^(j*8) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hj _
  have h := Nat.mul_le_mul (Nat.mul_le_mul ht hs) (Nat.mul_le_mul h8 hq)
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at h
  have he : 8 + 11*(n/64) + n/2 =
      ((5+2*j+(j+1)) + (j*8+(n/2+1)))+1 := by unfold j; omega
  rw [he,Nat.pow_succ]
  unfold primeCalls
  have hp : 0 < 2^((5+2*j+(j+1)) + (j*8+(n/2+1))) := Nat.pow_pos (by decide)
  omega

theorem words_cap {n T q Q R N : Nat} (hn : 1024 ≤ n)
    (hT : T ≤ 25*n^2) (hq : q ≤ 2^(n/2+1))
    (hQ : Q ≤ 2^(n/8)) (hR : R ≤ 2^(n/8)) (hN : N ≤ 2^(n/2+1)) :
    words n T q Q R N ≤ 2^n := by
  let j := n/64
  have hj : n ≤ 2^j := n_small hn
  have hs : 2*n ≤ 2^(j+1) := by rw [Nat.pow_succ]; omega
  have h1 := power_pad (n := n) hs (by unfold j; omega)
  have h3 : n^3 ≤ 2^(j*3) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hj _
  have hv : n+1 ≤ 2^(j*3) :=
    Nat.le_trans (Nat.le_trans (by omega : n+1 ≤ 2*n) hs)
      (Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  have he : n^3+(n+1) ≤ 2^(j*3+1) := by rw [Nat.pow_succ 2 (j*3)]; omega
  have h2 := Nat.mul_le_mul (call_cap hn hT hq) he
  rw [← Nat.pow_add] at h2
  have ha := power_pad (n := n) h2 (by unfold j; omega)
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hQ) hR
  rw [← Nat.pow_add, ← Nat.pow_add] at h4
  have hb := power_pad (n := n) h4 (by unfold j; omega)
  have ht : T ≤ 2^(5+2*j) := by
    rw [Nat.pow_add,Nat.mul_comm 2 j, Nat.pow_mul]
    exact Nat.le_trans hT (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hj _))
  have h5 := Nat.mul_le_mul (Nat.mul_le_mul ht hQ) hN
  rw [← Nat.pow_add, ← Nat.pow_add] at h5
  have hc := power_pad (n := n) h5 (by unfold j; omega)
  unfold words
  omega

theorem exhaustion_cap {n T q : Nat} (hn : 1024 ≤ n)
    (hT : T ≤ 25*n^2) (hq : q ≤ 2^(n/2+1)) :
    12 * primeCalls n T q ≤ 2^(n^2/3) := by
  have h := call_cap hn hT hq
  have h4 := Nat.mul_le_mul (show 12 ≤ (2:Nat)^4 by decide) h
  rw [← Nat.pow_add] at h4
  exact Nat.le_trans h4 (Nat.pow_le_pow_right (by decide)
    (by have hh := Nat.mul_le_mul_right n hn; rw [Nat.pow_two]; omega))

theorem list_cap {h l L n : Nat} (hh : h ≤ 2^n) (hl : l ≤ 2^n)
    (hL : L ≤ h*l) : L ≤ 2^(2*n) := by
  rw [Nat.two_mul, Nat.pow_add]
  exact Nat.le_trans hL (Nat.mul_le_mul hh hl)

#print axioms n_small
#print axioms call_cap
#print axioms words_cap
#print axioms exhaustion_cap
#print axioms list_cap
end Stage48.Randomness
