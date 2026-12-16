import Phases

/-! Bounded rejection with a history-dependent continuation and explicit
    exhaustion. This can implement a prime search with a dyadic proposal. -/
namespace Stage48.Randomness
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1000000
variable {B M D H p w t n P d R a b k A : Nat} {v : Bool} {T : Tree}

theorem Law.pad (h : Law B M D v T H p) (k : Nat) :
    Law B M D v T (H+k) p := by
  induction h with
  | stop => exact Law.stop _ _
  | @ask H d p next q hd hM _ avg ih =>
    rw [Nat.succ_add]
    exact Law.ask hd hM ih avg

/-- A decision procedure for membership in the desired subfamily. -/
def keep (d : Nat) (g : Nat → Bool) (u : Nat → Nat) : Nat :=
  total d (fun i => if g i then u i else 0)

def good (d : Nat) (g : Nat → Bool) := keep d g (fun _ => 1)

def bad (d : Nat) (g : Nat → Bool) := total d (fun i => if g i then 0 else 1)

theorem partition (d : Nat) (g : Nat → Bool) : bad d g + good d g = d := by
  rw [bad,good,keep,← total_add]
  have h : (fun i => (if g i then 0 else 1) + (if g i then 1 else 0)) =
      fun _ : Nat => 1 := by funext i; split <;> rfl
  rw [h,total_const,Nat.mul_one]

theorem keep_const (d : Nat) (g : Nat → Bool) (x : Nat) :
    keep d g (fun _ => x) = x*good d g := by
  unfold good keep
  rw [← total_scale]
  exact totals fun i _ => by split <;> simp

theorem keep_le {g : Nat → Bool} {u : Nat → Nat}
    (h : ∀ i, i < d → g i = true → u i ≤ D) :
    keep d g u ≤ good d g * D := by
  rw [Nat.mul_comm,← keep_const]
  apply total_mono
  intro i hi
  split
  · exact h i hi ‹_›
  · exact Nat.le_refl _

theorem keep_add {g : Nat → Bool} {u s : Nat → Nat} {C : Nat}
    (h : ∀ i, i < d → g i = true → R*u i ≤ R*s i + C) :
    R * keep d g u ≤ R * keep d g s + good d g * C := by
  rw [Nat.mul_comm (good d g), ← keep_const]
  unfold keep
  rw [← total_scale,← total_scale,← total_add]
  apply total_mono
  intro i hi
  split
  · exact h i hi ‹_›
  · simp

/-- Test up to k fresh proposals. Return false on exhaustion. -/
def retry (d : Nat) (g : Nat → Bool) (next : Nat → Tree) : Nat → Tree
  | 0 => .stop false
  | k+1 => .ask d (fun i => if g i then next i else retry d g next k)

/-- Numerator at denominator d^k*D when a proposals fail, the sum over good
    continuation numerators is S, and the fallback has numerator f over D. -/
def pay (d a S f : Nat) : Nat → Nat
  | 0 => f
  | k+1 => d^k*S + a*pay d a S f k

theorem retry_law {g : Nat → Bool} {next : Nat → Tree} {q : Nat → Nat}
    (hd : 0 < d) (hM : B%d ≤ M)
    (kids : ∀ i, i < d → g i = true → Law B M D v (next i) H (q i)) (k : Nat) :
    Law B M (d^k * D) v (retry d g next k) (H+k)
      (pay d (bad d g) (keep d g q) (if false = v then D else 0) k) := by
  induction k with
  | zero =>
    rw [retry,pay,Nat.pow_zero,Nat.one_mul]
    exact Law.stop _ _
  | succ k ih =>
    let z := pay d (bad d g) (keep d g q) (if false = v then D else 0) k
    have ha : d^k * keep d g q + bad d g * z =
        total d (fun i => if g i then d^k * q i else z) := by
      unfold keep bad
      rw [Nat.mul_comm (total d (fun i => if g i then 0 else 1)) z,
        ← total_scale,← total_scale,← total_add]
      exact totals fun i _ => by split <;> simp
    rw [retry,pay,ha,Nat.pow_succ,Nat.mul_comm (d^k) d, Nat.mul_assoc, ← Nat.add_assoc]
    apply Law.menu hd hM
    intro i hi
    split
    · exact ((kids i hi ‹_›).pad k).scale _
    · exact ih

/-- First success samples the good symbols uniformly, before any conditioning
    on future outcomes. With rejection probability a/d, all the discrepancy
    is an explicit mixture weight (a/d)^k on exhaustion. -/
theorem pay_split (hd : a+b = d) (S f k : Nat) :
    b * pay d a S f k + a^k*S = d^k*S + b*a^k*f := by
  induction k with
  | zero => simp [pay, Nat.add_comm]
  | succ k ih =>
    rw [pay,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = b*(d^k*S) + a*(b*pay d a S f k + a^k*S) := by
        rw [Nat.mul_add, Nat.mul_add a]; ac_rfl
      _ = _ := by
        rw [ih,Nat.mul_add,← Nat.add_assoc,← Nat.add_mul, Nat.add_comm b a, hd]; ac_rfl

/-- Elementary independent amplification, in the official toolchain. -/
theorem linear_bound (a b l : Nat) :
    a^l*((a+b)+l*b) ≤ (a+b)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h : a*((a+b)+(l+1)*b) ≤ (a+b)*((a+b)+l*b) := by
      apply Nat.le_trans (Nat.le_add_right _ ((l+1)*b*b))
      exact Nat.le_of_eq (by grind)
    calc
      _ = a^l*(a*((a+b)+(l+1)*b)) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ a^l*((a+b)*((a+b)+l*b)) := Nat.mul_le_mul_left _ h
      _ = (a^l*((a+b)+l*b))*(a+b) := by ac_rfl
      _ ≤ _ := by rw [Nat.pow_succ (a+b) (l+1)]; exact Nat.mul_le_mul_right _ ih

theorem amplify {r : Nat} (hd : 0 < d) (hab : a+b = d)
    (hr : d ≤ r*b) (L : Nat) : 2^L * a^(r*L) ≤ d^(r*L) := by
  have hl := linear_bound a b r
  rw [hab,Nat.pow_succ] at hl
  have h : 2 * a^r ≤ d^r := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = a^r*(d+d) := by rw [Nat.mul_add]; grind
      _ ≤ a^r*(d+r*b) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hr _)
      _ ≤ _ := hl
  rw [Nat.pow_mul,Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h _

/-- Actual official miss probability when trying an arbitrary dyadic menu,
    including the unused random words when acceptance occurred early. -/
theorem dyadic_miss {L r : Nat} (hL : L ≤ w) (g : Nat → Bool)
    (hg : 2^L ≤ r*good (2^L) g) (s : Nat) (ht : r*s ≤ t) :
    2^s * hits w t false (retry (2^L) g (fun _ => .stop true) (r*s)) ≤ (2^w)^t := by
  have hd : 0 < 2^L := Nat.pow_pos (by decide)
  have hM : 2^w%2^L ≤ 0 := Nat.le_of_eq (dyadic_draw hL)
  have h := retry_law (D := 1) (H := 0) (v := false) (g := g) (q := fun _ => 0)
    (next := fun _ => .stop true) hd hM (fun _ _ _ => Law.stop _ _) (r*s)
  have he (j : Nat) : pay (2^L) (bad (2^L) g) (keep (2^L) g (fun _ => 0)) 1 j =
      bad (2^L) g ^ j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pay,ih,keep_const,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,
        Nat.pow_succ,Nat.mul_comm]
  simp only [Nat.zero_add,Nat.mul_one,↓reduceIte,he] at h
  have heq := h.exact ht
  have hb := amplify hd (partition _ _) hg s
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hd (n := r*s))
  calc
    _ = 2^s * ((2^L)^(r*s) * hits w t false
          (retry (2^L) g (fun _ => .stop true) (r*s))) := by ac_rfl
    _ = (2^s * bad (2^L) g ^ (r*s)) * (2^w)^t := by rw [heq]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hb

#print axioms retry_law
#print axioms pay_split
#print axioms amplify
#print axioms dyadic_miss
end Stage48.Randomness
