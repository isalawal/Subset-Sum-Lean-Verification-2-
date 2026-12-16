import Tape

/-! Adaptive moduli, integer probabilities and a total-variation bound.
    B = word space, M = maximum leftover (B % d), D = common probability
    denominator, v = event of interest, H = word budget, p = success numerator. -/
namespace Stage48.Randomness
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1000000

/-- Ideal probability p/D is the average of its continuation probabilities,
    with no divisibility required of B and no restriction on adaptive stopping.
    The exact integer D is only proof data. No program computes it. -/
inductive Law (B M D : Nat) (v : Bool) : Tree → Nat → Nat → Prop
  | stop (b : Bool) (H : Nat) :
      Law B M D v (.stop b) H (if b = v then D else 0)
  | ask {H d p : Nat} {next : Nat → Tree} {q : Nat → Nat}
      (hd : 0 < d) (hM : B%d ≤ M)
      (kids : ∀ i, i < d → Law B M D v (next i) H (q i))
      (avg : d*p = total d q) :
      Law B M D v (.ask d next) (H+1) p

variable {B M D H p w t : Nat} {v : Bool} {T : Tree}

theorem Law.bound (h : Law B M D v T H p) : p ≤ D := by
  induction h with
  | stop => split <;> omega
  | @ask H d p next q hd _ _ avg ih =>
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [avg, ← total_const]
    exact total_mono ih

theorem Law.negative (h : Law B M D v T H p) : Law B M D (!v) T H (D-p) := by
  induction h with
  | stop b H =>
    have he : D - (if b = v then D else 0) = if b = !v then D else 0 := by
      cases b <;> cases v <;> simp
    rw [he]
    exact Law.stop _ _
  | @ask H d p next q hd hM kids avg ih =>
    have hp := (Law.ask hd hM kids avg).bound
    refine Law.ask hd hM ih ?_
    apply Nat.add_right_cancel (m := d*p)
    rw [← Nat.mul_add,Nat.sub_add_cancel hp,avg,← total_add, ← total_const]
    exact totals fun i hi => (Nat.sub_add_cancel (kids i hi).bound).symm

theorem Law.scale (h : Law B M D v T H p) (c : Nat) :
    Law B M (c*D) v T H (c*p) := by
  induction h with
  | stop b H =>
    have he : c * (if b = v then D else 0) = if b = v then c*D else 0 := by
      split <;> simp
    rw [he]
    exact Law.stop _ _
  | @ask H d p next q hd hM _ avg ih =>
    refine Law.ask hd hM ih ?_
    rw [total_scale, ← avg]
    ac_rfl

/-- Budget and bias can be checked without probabilistic premises. A menu
    bound K gives a finite universal common multiple for the analogue of Law. -/
inductive Budget (B M K : Nat) : Tree → Nat → Prop
  | stop (b : Bool) (H : Nat) : Budget B M K (.stop b) H
  | ask {H d : Nat} {next : Nat → Tree}
      (hd : 0 < d) (hK : d ≤ K) (hM : B%d ≤ M)
      (kids : ∀ i, i < d → Budget B M K (next i) H) :
      Budget B M K (.ask d next) (H+1)

def mult : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*mult k

theorem mult_pos (K : Nat) : 0 < mult K := by
  induction K with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem mult_dvd {d K : Nat} (hd : 0 < d) (hK : d ≤ K) : d ∣ mult K := by
  induction K with
  | zero => omega
  | succ k ih =>
    rw [mult]
    by_cases h : d = k+1
    · rw [h]
      exact Nat.dvd_mul_right ..
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left ..)

def ideal (A : Nat) (v : Bool) : Tree → Nat → Nat
  | .stop b, H => if b = v then A^H else 0
  | .ask _ _, 0 => 0
  | .ask d next, H+1 => A/d * total d (fun i => ideal A v (next i) H)

/-- A canonical certificate always exists. The only premise about the tree
    is boundedness. The recursion computes the exact independent uniform law. -/
theorem Budget.ideal_law {K : Nat} (h : Budget B M K T H) (v : Bool) :
    Law B M (mult K ^ H) v T H (ideal (mult K) v T H) := by
  induction h with
  | stop => rw [ideal]; exact Law.stop _ _
  | @ask H d next hd hK hM _ ih =>
    rw [ideal,Nat.pow_succ,Nat.mul_comm (mult K ^ H)]
    refine Law.ask hd hM (fun i hi => (ih i hi).scale (mult K)) ?_
    rw [total_scale,← Nat.mul_assoc, Nat.mul_div_cancel' (mult_dvd hd hK)]

/-- A single adaptive coupling step, cleared of all denominators. -/
private theorem extend {d r S N C : Nat} (hM : B%d ≤ M)
    (hp : p ≤ D) (avg : d*p = S)
    (h : B*N*S ≤ D*B*C + d*(H*M*D*N)) :
    B*(N*B)*p ≤ D*B*(B/d*C+r) + (H+1)*M*D*(N*B) := by
  have hq : B/d * d ≤ B := Nat.div_mul_le_self _ _
  have hq' := Nat.mul_le_mul_right (H*M*D*N) hq
  have hrem := Nat.mul_le_mul_right (B*N) (Nat.mul_le_mul hM hp)
  have hexact : B/d * d + B%d = B := by rw [Nat.mul_comm, Nat.div_add_mod]
  calc
    B*(N*B)*p = (B/d*d + B%d)*(B*N)*p := by rw [hexact]; ac_rfl
    _ = B/d * (B*N*S) + B%d * p * (B*N) := by rw [← avg,Nat.add_mul,Nat.add_mul]; ac_rfl
    _ ≤ B/d * (D*B*C+d*(H*M*D*N)) + M * D * (B*N) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) hrem
    _ = (B/d * (D*B*C) + (B/d*d)*(H*M*D*N)) + M*D*(B*N) := by
      rw [Nat.mul_add, Nat.mul_assoc (B/d) d]
    _ ≤ (B/d * (D*B*C) + B*(H*M*D*N)) + M*D*(B*N) :=
      Nat.add_le_add_right (Nat.add_le_add_left hq' _) _
    _ = D*B*(B/d*C) + (H+1)*M*D*(N*B) := by
      rw [Nat.add_mul H 1, Nat.one_mul, Nat.add_mul, Nat.add_mul]; ac_rfl
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ r)) _

/-- Any Boolean event loses at most H*M/B relative to its ideal probability.
    The inductive argument keeps all unused digits in the official count. -/
theorem Law.lower (h : Law (2^w) M D v T H p) (ht : H ≤ t) :
    2^w * (2^w)^t * p ≤ D * 2^w * hits w t v T + H*M*D*(2^w)^t := by
  induction h generalizing t with
  | stop b H =>
    rw [hits_stop]
    split
    · apply Nat.le_trans _ (Nat.le_add_right _ _)
      exact Nat.le_of_eq (by ac_rfl)
    · simp
  | @ask H d p next q hd hM kids avg ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hs := total_mono (fun i hi => ih i hi (t := t) (by omega))
      rw [total_scale, total_add,total_scale,total_const] at hs
      rw [hits_mod w t hd, Nat.pow_succ]
      exact extend hM (Law.ask hd hM kids avg).bound avg hs

theorem hits_partition (w t : Nat) (v : Bool) (T : Tree) :
    hits w t v T + hits w t (!v) T = (2^w)^t := by
  unfold hits
  rw [official_count,official_count,← total_add, Nat.pow_mul]
  calc
    _ = total ((2^w)^t) (fun _ => 1) := by
      apply totals
      intro i _
      cases v <;> cases he : T.read (tape w i) <;> simp
    _ = _ := by rw [total_const,Nat.mul_one]

theorem Law.upper (h : Law (2^w) M D v T H p) (ht : H ≤ t) :
    D * 2^w * hits w t v T ≤ 2^w * (2^w)^t * p + H*M*D*(2^w)^t := by
  have hn := h.negative.lower ht
  have ha := congrArg (fun x => D * 2^w * x) (hits_partition w t v T)
  have hb := congrArg (fun x => 2^w * (2^w)^t * x) (Nat.sub_add_cancel h.bound)
  rw [Nat.mul_add] at ha hb
  rw [show 2^w * (2^w)^t * D = D * 2^w * (2^w)^t by ac_rfl] at hb
  omega

/-- Exact independence when every chosen menu divides the word space. -/
theorem Law.exact (h : Law (2^w) 0 D v T H p) (ht : H ≤ t) :
    D * hits w t v T = (2^w)^t * p := by
  have hl := h.lower ht
  have hu := h.upper ht
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at hl hu
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := w))
  calc
    _ = D * 2^w * hits w t v T := by ac_rfl
    _ = 2^w * (2^w)^t * p := Nat.le_antisymm hu hl
    _ = _ := by ac_rfl

#print axioms Law.bound
#print axioms Law.negative
#print axioms Budget.ideal_law
#print axioms Law.lower
#print axioms Law.upper
#print axioms Law.exact
end Stage48.Randomness
