import Retry

namespace Stage48.Randomness
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1400000
variable {B M D H p w t n P d R a b k A : Nat} {v : Bool} {T : Tree}

/-- One-sided event guarantee. p/D is an ideal lower bound before capping
    rejection samplers. A/R bounds the error from at most A such calls.
    The denominator D may be enlarged by any positive factor for bookkeeping.
    Law is for each bounded *proposal* drawn uniformly. The later word-level
    comparison adds H*M/B once at the root. -/
def Approx (B M R A D : Nat) (v : Bool) (T : Tree) (H p : Nat) : Prop :=
  ∃ e, Law B M D v T H e ∧ R*p ≤ R*e + A*D

theorem Law.approx (h : Law B M D v T H p) (R A : Nat) : Approx B M R A D v T H p :=
  ⟨p, h, Nat.le_add_right _ _⟩

theorem Approx.scale (h : Approx B M R A D v T H p) (c : Nat) :
    Approx B M R A (c*D) v T H (c*p) := by
  obtain ⟨e,he,hc⟩ := h
  refine ⟨c*e,he.scale c,?_⟩
  have h' := Nat.mul_le_mul_left c hc
  rw [Nat.mul_add] at h'
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h' (Nat.le_of_eq (by ac_rfl)))

theorem Approx.pad (h : Approx B M R A D v T H p) (l : Nat) {A' : Nat} (ha : A ≤ A') :
    Approx B M R A' D v T (H+l) p := by
  obtain ⟨e,he,hc⟩ := h
  exact ⟨e,he.pad l,Nat.le_trans hc (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)⟩

/-- Any ordinary menu, including a history-dependent one. -/
theorem Approx.menu {next : Nat → Tree} {u : Nat → Nat}
    (hd : 0 < d) (hM : B%d ≤ M)
    (kids : ∀ i, i < d → Approx B M R A D v (next i) H (u i)) :
    Approx B M R A (d*D) v (.ask d next) (H+1) (total d u) := by
  let s := fun i => if hi : i < d then Classical.choose (kids i hi) else 0
  have hs (i : Nat) (hi : i < d) :
      Law B M D v (next i) H (s i) ∧ R*u i ≤ R*s i + A*D := by
    simp only [s,dite_eq_left hi]
    exact Classical.choose_spec (kids i hi)
  refine ⟨total d s,Law.menu hd hM (fun i hi => (hs i hi).1),?_⟩
  have h := total_mono (fun i hi => (hs i hi).2)
  rw [total_scale,total_add,total_scale,total_const,Nat.mul_left_comm d A] at h
  exact h

private theorem combine {U S f : Nat}
    (hpart : a+b=d) (hbad : R*a^k ≤ d^k)
    (hS : S ≤ b*D) (hU : R*U ≤ R*S+b*(A*D)) :
    R*(d^k*U) ≤ R*(b*pay d a S f k) + (A+1)*(b*(d^k*D)) := by
  have hfail : R*(a^k*S) ≤ b*(d^k*D) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul hbad hS) (Nat.le_of_eq (by ac_rfl))
  have hsum : d^k*S ≤ b*pay d a S f k + a^k*S := by
    rw [pay_split hpart]
    exact Nat.le_add_right _ _
  calc
    R*(d^k*U) = d^k*(R*U) := by ac_rfl
    _ ≤ d^k*(R*S + b*(A*D)) := Nat.mul_le_mul_left _ hU
    _ = R*(d^k*S) + A*(b*(d^k*D)) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ R*(b*pay d a S f k+a^k*S) + A*(b*(d^k*D)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _
    _ ≤ (R*(b*pay d a S f k)+b*(d^k*D)) + A*(b*(d^k*D)) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.add_le_add_left hfail _) _
    _ = _ := by rw [Nat.succ_mul]; ac_rfl

/-- A capped sampler can nest arbitrarily among ordinary and capped choices.
    The ideal operation chooses among g's successes, with equal weights.
    The continuation and its resource use may depend on which symbol won. -/
theorem Approx.capped {g : Nat → Bool} {next : Nat → Tree} {u : Nat → Nat}
    (hd : 0 < d) (hM : B%d ≤ M) (hbad : R * bad d g ^ k ≤ d^k)
    (kids : ∀ i, i < d → g i = true → Approx B M R A D v (next i) H (u i)) :
    Approx B M R (A+1) (good d g * (d^k*D)) v (retry d g next k)
      (H+k) (d^k * keep d g u) := by
  let s := fun i => if hi : i < d ∧ g i = true then
      Classical.choose (kids i hi.1 hi.2) else 0
  have hs (i : Nat) (hi : i < d) (hg : g i = true) :
      Law B M D v (next i) H (s i) ∧ R*u i ≤ R*s i + A*D := by
    simp only [s,dite_eq_left (show i < d ∧ g i = true from ⟨hi,hg⟩)]
    exact Classical.choose_spec (kids i hi hg)
  have h := retry_law hd hM (fun i hi hg => (hs i hi hg).1) k
  exact ⟨_, h.scale (good d g), combine (partition _ _) hbad
    (keep_le (fun i hi hg => (hs i hi hg).1.bound))
    (keep_add (fun i hi hg => (hs i hi hg).2))⟩

/-- Prime-specialized form. Symbols z encode 2^L+1+z. The only number-theory
    premise concerns the count of primes in the dyadic interval. -/
theorem Approx.prime {L s : Nat} {g : Nat → Bool} {next : Nat → Tree} {u : Nat → Nat}
    (hL : L ≤ w) (hg : 2^L ≤ 2*(L+1)*good (2^L) g)
    (kids : ∀ i, i < 2^L → g i = true → Approx (2^w) M (2^s) A D v (next i) H (u i)) :
    let k := 2*(L+1)*s
    Approx (2^w) M (2^s) (A+1) (good (2^L) g * ((2^L)^k*D)) v (retry (2^L) g next k)
      (H+k) ((2^L)^k * keep (2^L) g u) := by
  have hd : 0 < 2^L := Nat.pow_pos (by decide)
  exact Approx.capped hd (by rw [dyadic_draw hL]; omega)
    (amplify hd (partition _ _) hg s) kids

/-- A single failure ledger. Ideal mistakes cost at most 1/6, all adaptive
    capped samplers together at most 1/12, and word remainders at most 1/12. -/
theorem Approx.correct (P : List Instr) (x : Instance n) (T : Tree) (t : Nat)
    (hRun : ∀ ρ, run P x ρ t = some (T.read ρ))
    (v : Bool) (hv : v = true ↔ x.yes) (ht : H ≤ t) (hD : 0 < D)
    (h : Approx (2^wordLength n x.bits) M R A D v T H p)
    (hgood : 5*D ≤ 6*p) (hR : 0 < R) (hcalls : 12*A ≤ R)
    (hcap : 12*H*M ≤ 2^wordLength n x.bits) :
    Correct P x := by
  obtain ⟨e,he,hc⟩ := h
  refine Stage48.Randomness.correct P x T t hRun v hv ht hD he ?_ hcap
  have ha := Nat.mul_le_mul_right D hcalls
  have hb := Nat.mul_le_mul_left R hgood
  rw [Nat.mul_assoc] at ha
  rw [Nat.mul_left_comm R 5, Nat.mul_left_comm R 6] at hb
  apply Nat.le_of_mul_le_mul_left _ hR
  rw [Nat.mul_left_comm R 3, Nat.mul_left_comm R 4]
  omega

#print axioms Approx.scale
#print axioms Approx.pad
#print axioms Approx.menu
#print axioms Approx.capped
#print axioms Approx.prime
#print axioms Approx.correct
end Stage48.Randomness
