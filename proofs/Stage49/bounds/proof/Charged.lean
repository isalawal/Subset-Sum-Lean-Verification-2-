import Stage49.bounds.proof.Capacity
import Schedule
import PrimeCode

/-! Charge the Stage 49 symmetric schedule and the concrete prime routine to the
actual initialized clock. The list allowances are counters for a proposed
bounded implementation. They still require instruction refinement and success. -/
namespace Stage49.Bounds
open SpeedrunDraft Stage49.Randomness
open Stage48.Bounds (overhead n_lt_exp)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem product {x y j k : Nat} (hx : x ≤ 2^j) (hy : y ≤ 2^k) :
    x*y ≤ 2^(j+k) := by rw [Nat.pow_add]; exact Nat.mul_le_mul hx hy

private theorem widen {x j k : Nat} (hx : x ≤ 2^j) (h : j ≤ k) : x ≤ 2^k :=
  Nat.le_trans hx (stage_pow_mono h)

private theorem small_power {x j : Nat} (hx : x ≤ 2^j) (d : Nat) :
    x^d ≤ 2^(j*d) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hx _

private theorem plus_one {x j : Nat} (hx : x ≤ 2^j) : x+1 ≤ 2^(j+1) := by
  rw [Nat.pow_succ]
  have := stage_pow_pos j
  omega

private theorem r_le {n : Nat} (hn : 2^256 ≤ n) : 6 ≤ overhead n := by
  have h := n_lt_exp (n := n) (by omega)
  by_cases hr : overhead n ≤ 6
  · have hh : 2^overhead n ≤ 64 := stage_pow_mono hr
    omega
  · omega

/-- Number of distinct repeated prime calls, allowing the primary call too. -/
theorem call_bound {n q : Nat} (hn : 2^256 ≤ n) (hq : q ≤ 2^((n+1)/2-digits n)) :
    calls n (targets n) q ≤ 2^((n+1)/2-digits n + 18*overhead n) := by
  have hr := r_le hn
  have he := Nat.le_of_lt (n_lt_exp (n := n) (by omega))
  have hT := Nat.le_trans (tie_range (n := n) (by omega)).2.2
    (product (by decide : 25 ≤ 2^5) (small_power he 2))
  have h := product (product hT (plus_one he)) (product (small_power he 12) hq)
  rw [calls,Nat.add_comm]
  exact widen (plus_one h) (by omega)

/-- Charge the real capped trial division horizon, including unsuccessful runs. -/
theorem prime_charge {n L : Nat} (hn : 2^256 ≤ n) (hL : L ≤ n) :
    primeBudget L (attempts n L) ≤ 2^((L+2)/2+3*overhead n+6) := by
  have he := Nat.le_of_lt (n_lt_exp (n := n) (by omega))
  have hk := Nat.le_trans (attempt_cap (by omega : 2 ≤ n) hL) (small_power he 3)
  have h1 : 12+6*rootCap L ≤ 2^((L+2)/2+5) := by
    have hpos := stage_pow_pos ((L+2)/2)
    rw [Nat.pow_add,show 2^5 = 32 by decide]
    unfold rootCap
    omega
  have hh := product h1 hk
  unfold primeBudget
  rw [show (L+2)/2+3*overhead n+6 = (L+2)/2+5 + overhead n*3+1 by omega,
      Nat.pow_succ 2 ((L+2)/2+5+overhead n*3)]
  have hh2 : 2 ≤ 2^((L+2)/2+5+overhead n*3) :=
    stage_pow_mono (show 1 ≤ _ by omega)
  omega

/-- Budget a primary search and a secondary search per slot. The spare
secondary call is deliberate. -/
def searches (n q : Nat) :=
  primeBudget (primary n) (attempts n (primary n)) +
  calls n (targets n) q * primeBudget (secondary n) (attempts n (secondary n))

theorem searches_fit {n q : Nat} (hn : 2^256 ≤ n) (hq : q ≤ 2^((n+1)/2-digits n)) :
    searches n q ≤ 2^(symmetric n+23*overhead n) := by
  have hr := r_le hn
  have he := prime_charge hn (show primary n ≤ n by unfold primary; omega)
  have hf := prime_charge hn (show secondary n ≤ n by unfold secondary; omega)
  have ht := product (call_bound hn hq) hf
  let e := symmetric n + 22*overhead n
  have h0 := widen he (k := e) (by unfold e primary symmetric; omega)
  have h1 := widen ht (k := e) (by unfold e secondary digits symmetric; omega)
  apply widen (j := e+1) _ (by unfold e; omega)
  rw [Nat.pow_succ]
  unfold searches
  omega

/-- Common denominator n, all shifted targets and n¹² q trials included.
This counts random words even when a candidate or match is rejected. -/
theorem words_fit {n q J Z : Nat} (hn : 2^256 ≤ n)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*overhead n)) (hZ : Z ≤ 2^(17*overhead n)) :
    schedule n (targets n) q J Z (2^digits n) ≤ 2^(symmetric n + 123*overhead n) := by
  have hr := r_le hn
  have he := Nat.le_of_lt (n_lt_exp (n := n) (by omega))
  have hT := Nat.le_trans (tie_range (n := n) (by omega)).2.2
    (product (by decide : 25 ≤ 2^5) (small_power he 2))
  let e := symmetric n + 121*overhead n
  have h0 : 2*n + 2*coreSize n ≤ 2^e := by
    apply widen (j := overhead n+2) _ (by unfold e; omega)
    rw [Nat.pow_add,show 2^2=4 by decide]
    unfold coreSize
    omega
  have h1 := widen (product (call_bound hn hq) (plus_one (small_power he 3)))
    (k := e) (by unfold e symmetric digits; omega)
  have h2 := widen (product (product (product (by decide : 2 ≤ 2^1) he) hJ) hZ)
    (k := e) (by unfold e; omega)
  have h3 := widen (product (product hT hJ) (Nat.le_refl (2^digits n)))
    (k := e) (by unfold e digits symmetric; omega)
  apply widen (j := e+2) _ (by unfold e; omega)
  rw [Nat.pow_add, show 2^2=4 by decide]
  unfold schedule
  omega

/-- Per-pattern list and rank allowance. With a=2^symmetric this budgets
16a padded digits, 2a list emissions and a direct plus a sampled loop of
length a per target. Each pass may inspect all entries of each block. -/
def checksumSlots (n J Z : Nat) :=
  (18+2*targets n)*J*2^symmetric n*((n+1)*(Z+1))

theorem checksum_fit {n J Z : Nat} (hn : 2^256 ≤ n)
    (hJ : J ≤ 2^(102*overhead n)) (hZ : Z ≤ 2^(17*overhead n)) :
    checksumSlots n J Z ≤ 2^(symmetric n+125*overhead n) := by
  have hr := r_le hn
  have he := Nat.le_of_lt (n_lt_exp (n := n) (by omega))
  have hT := Nat.le_trans (tie_range (n := n) (by omega)).2.2
    (product (by decide : 25 ≤ 2^5) (small_power he 2))
  have h : 18+2*targets n ≤ 2^(5+overhead n*2+2) := by
    have hm : 2^5 ≤ 2^(5+overhead n*2) := stage_pow_mono (by omega)
    rw [Nat.pow_add 2 (5+overhead n*2),show 2^2=4 by decide]
    omega
  exact widen (product (product (product h hJ) (Nat.le_refl (2^symmetric n)))
    (product (plus_one he) (plus_one hZ))) (by omega)

/-- The schedule double charges several items, for example proposal words
are included both separately and in the fixed prime routine. The fifth
term allows a full alias cap per target and carry. -/
def slots (n q J Z : Nat) :=
  schedule n (targets n) q J Z (2^digits n) + searches n q +
  (11*(2*coreSize n)+2) + checksumSlots n J Z + targets n*(n+1)*2^digits n

theorem slots_fit {n q J Z : Nat} (hn : 2^256 ≤ n) (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*overhead n)) (hZ : Z ≤ 2^(17*overhead n)) :
    slots n q J Z ≤ 2^(symmetric n + 126*overhead n) := by
  let e := symmetric n+125*overhead n
  have hr := r_le hn
  have he := Nat.le_of_lt (n_lt_exp (n := n) (by omega))
  have hT := Nat.le_trans (tie_range (n := n) (by omega)).2.2
    (product (by decide : 25 ≤ 2^5) (small_power he 2))
  have h1 := widen (words_fit hn hq hJ hZ) (k := e) (by unfold e; omega)
  have h2 := widen (searches_fit hn hq) (k := e) (by unfold e; omega)
  have h3 : 11*(2*coreSize n)+2 ≤ 2^e := by
    apply widen (j := overhead n+4) _ (by unfold e; omega)
    rw [Nat.pow_add,show 2^4=16 by decide]
    unfold coreSize
    omega
  have h4 : checksumSlots n J Z ≤ 2^e := checksum_fit hn hJ hZ
  have h5 := widen (product (product hT (plus_one he)) (Nat.le_refl (2^digits n)))
    (k := e) (by unfold e digits symmetric; omega)
  apply widen (j := e+3) _ (by unfold e; omega)
  rw [Nat.pow_add,show 2^3=8 by decide]
  unfold slots
  omega

theorem schedule_charged {n b q J Z : Nat} (hg : guarded n b)
    (hq : q ≤ 2^((n+1)/2-digits n))
    (hJ : J ≤ 2^(102*overhead n)) (hZ : Z ≤ 2^(17*overhead n)) :
    n^1000 * (n+b+2)^39 * slots n q J Z ≤ ticks n :=
  Nat.le_trans (Nat.mul_le_mul_left _ (widen (slots_fit hg.1 hq hJ hZ)
    (k := symmetric n+1000*overhead n+1000) (by omega))) (clock_capacity hg)

#print axioms call_bound
#print axioms prime_charge
#print axioms searches_fit
#print axioms words_fit
#print axioms checksum_fit
#print axioms slots_fit
#print axioms schedule_charged
end Stage49.Bounds
