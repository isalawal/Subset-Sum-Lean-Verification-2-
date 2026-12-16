import ReferenceOrder51
import FiniteLaw51

/-! Exact adaptive composition. The finite plan is a separate ideal semantic
object; no success probability is assumed by its resource certificate.
The physical tree uses precisely the historical Tree/retry semantics. -/
namespace Stage51.Probability
open Stage48.Randomness Stage49.Randomness Stage49.Machine Stage49.Bounds
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 2200000

def FinitePlan.tape : FinitePlan → Tree
  | .leaf b => .stop b
  | .menu d next => .ask d (fun i => (next i).tape)
  | .capped d g k next => retry d g (fun i => (next i).tape) k

/-- Word depth and worst-path retry-call count, including all rejecting
paths. The density premise here is the exact exhaustion inequality. -/
inductive Fits (W M R : Nat) : FinitePlan → Nat → Nat → Prop
  | leaf (b : Bool) (H A : Nat) : Fits W M R (.leaf b) H A
  | menu {H A d : Nat} {next : Nat → FinitePlan}
      (hd : 0 < d) (hm : W%d ≤ M)
      (kids : ∀ i, i < d → Fits W M R (next i) H A) :
      Fits W M R (.menu d next) (H+1) A
  | capped {H A d k : Nat} {g : Nat → Bool} {next : Nat → FinitePlan}
      (hd : 0 < d) (hm : W%d ≤ M) (hg : 0 < good d g)
      (he : R * bad d g ^ k ≤ d^k)
      (kids : ∀ i, i < d → g i = true → Fits W M R (next i) H A) :
      Fits W M R (.capped d g k next) (H+k) (A+1)
  | pad {P : FinitePlan} {H A H' A' : Nat}
      (h : Fits W M R P H A) (hh : H ≤ H') (ha : A ≤ A') :
      Fits W M R P H' A'

/-- Align both ideal masses and actual proposal-tree certificates using
the same denominator. Unreachable children contribute factor 1. -/
private theorem aligned {W M R H A d : Nat}
    {g : Nat → Bool} {next : Nat → FinitePlan}
    (kids : ∀ i, i < d → g i = true → ∃ D p,
      ExactMass (next i) D p ∧ Approx W M R A D true (next i).tape H p) :
    ∃ (C : Nat) (f : Nat → Nat), 0 < C ∧ ∀ i, i < d → g i = true →
      ExactMass (next i) C (f i) ∧ Approx W M R A C true (next i).tape H (f i) := by
  classical
  let data (i : Nat) : Nat × Nat :=
    if h : i < d ∧ g i = true then
      ⟨Classical.choose (kids i h.1 h.2),
        Classical.choose (Classical.choose_spec (kids i h.1 h.2))⟩
    else (1,0)
  have raw (i : Nat) (hi : i < d) (hg : g i = true) :
      ExactMass (next i) (data i).1 (data i).2 ∧
        Approx W M R A (data i).1 true (next i).tape H (data i).2 := by
    simp only [data,dite_eq_left (show i < d ∧ g i = true from ⟨hi,hg⟩)]
    exact Classical.choose_spec (Classical.choose_spec (kids i hi hg))
  let D := fun i => (data i).1
  let C := denProduct D d
  have hc : 0 < C := by
    apply denProduct_pos
    intro i hi
    by_cases hg : g i = true
    · exact (raw i hi hg).1.pos
    · simp [D,data,hg]
  let f := fun i => C / D i * (data i).2
  refine ⟨C,f,hc,?_⟩
  intro i hi hg
  have he : C / D i * D i = C :=
    Nat.div_mul_cancel (denProduct_dvd D hi)
  have hs : 0 < C / D i := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at he
    exact (Nat.ne_of_gt hc) he.symm
  obtain ⟨hm,ha⟩ := raw i hi hg
  have hm' := hm.scale (C / D i) hs
  have ha' := ha.scale (C / D i)
  change ExactMass (next i) (C / D i * D i) (f i) at hm'
  change Approx W M R A (C / D i * D i) true (next i).tape H (f i) at ha'
  rw [he] at hm' ha'
  exact ⟨hm',ha'⟩

/-- Full structural induction over an adaptive ideal plan. This constructs
the exact Law witness (through Approx), not a premise of the conclusion. -/
theorem Fits.compose {W M R : Nat} {P : FinitePlan} {H A : Nat}
    (h : Fits W M R P H A) :
    ∃ D p, ExactMass P D p ∧ Approx W M R A D true P.tape H p := by
  induction h with
  | leaf b H A =>
    refine ⟨1,if b then 1 else 0,ExactMass.leaf b 1 (by decide),?_⟩
    cases b <;> exact (Law.stop _ H).approx R A
  | @menu H A d next hd hm kids ih =>
    obtain ⟨C,f,hC,hf⟩ := aligned (g := fun _ => true) (fun i hi _ => ih i hi)
    exact ⟨d*C,total d f,ExactMass.menu hd hC (fun i hi => (hf i hi rfl).1),
      Approx.menu hd hm (fun i hi => (hf i hi rfl).2)⟩
  | @capped H A d k g next hd hm hg he kids ih =>
    obtain ⟨C,f,hC,hf⟩ := aligned (g := g) ih
    have mass := ExactMass.capped (k := k) hg hC (fun i hi hgi => (hf i hi hgi).1)
    have mass' := mass.scale (d^k) (Nat.pow_pos hd)
    change ExactMass (.capped d g k next) (d^k*(good d g*C)) (d^k*keep d g f) at mass'
    rw [Nat.mul_left_comm (d^k) (good d g) C] at mass'
    exact ⟨good d g*(d^k*C),d^k*keep d g f,mass',
      Approx.capped hd hm he (fun i hi hgi => (hf i hi hgi).2)⟩
  | pad _ hh ha ih =>
    obtain ⟨D,p,hm,he⟩ := ih
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hh
    rw [hl]
    exact ⟨D,p,hm,he.pad l ha⟩

/-- Final proof interface: the historical ideal-count margin and the SAME
concrete machine's successful traces are still obligations. No independent
per-input executable or unproved probability certificate is selected. -/
theorem success_of_finite_plan {n H A M R : Nat} {x : Instance n}
    (P : List Instr) (m : Memory x) (Q : FinitePlan)
    (fits : Fits (2^wordLength n x.bits) M R Q H A)
    (hH : H ≤ ticks n) (hM : M ≤ 2^(2*(n+x.bits)))
    (hR : 0 < R) (hcalls : 1024*A ≤ R)
    (ideal : ∀ D p, ExactMass Q D p → 2795*D ≤ 3072*p)
    (found : ∀ ρ, Q.tape.read ρ = true → Found P x m ρ) :
    Success P x m := by
  obtain ⟨D,p,hm,ha⟩ := fits.compose
  exact success_from_approx P m Q.tape hH hM hm.pos hR hcalls (ideal D p hm) ha found

/-- The frozen prime count is exactly the local acceptance count.
This is the common number-theoretic premise, not a new prime family. -/
def PrimeDensityPremise : Prop :=
  ∀ L, 20 ≤ L → 2^L ≤ 2*(L+1)*primeCount L

theorem frozen_prime_density (h : PrimeDensityPremise) {n : Nat} (hn : 1024 ≤ n) :
    2^primary n ≤ 2*(primary n+1)*primeCount (primary n) ∧
    2^secondary n ≤ 2*(secondary n+1)*primeCount (secondary n) :=
  ⟨h _ (frozen_primes hn).1,h _ (frozen_primes hn).2.2.1⟩

/-- With the exact density premise, every physical capped prime draw has
the needed Fits certificate. This charges its actual attempts, not a
uniform direct prime draw on the physical tape. -/
theorem prime_fits (density : PrimeDensityPremise) {n L w M H A : Nat}
    (hl : 20 ≤ L) (hw : L ≤ w) (K : Nat → FinitePlan)
    (hk : ∀ z, z < 2^L → primeTest L z = true →
      Fits (2^w) M (2^(n^2/3)) (K (candidate L z)) H A) :
    Fits (2^w) M (2^(n^2/3))
      (.capped (2^L) (primeTest L) (attempts n L) (fun z => K (candidate L z)))
      (H+attempts n L) (A+1) := by
  have hd : 0 < 2^L := Nat.pow_pos (by decide)
  have hg := density L hl
  change 2^L ≤ 2*(L+1)*good (2^L) (primeTest L) at hg
  have hp : 0 < good (2^L) (primeTest L) := by
    by_cases h : good (2^L) (primeTest L) = 0
    · rw [h,Nat.mul_zero] at hg
      omega
    · omega
  exact Fits.capped hd (by rw [dyadic_draw hw]; omega) hp
    (amplify hd (partition _ _) hg (n^2/3)) hk

#print axioms Fits.compose
#print axioms success_of_finite_plan
#print axioms frozen_prime_density
#print axioms prime_fits
end Stage51.Probability
