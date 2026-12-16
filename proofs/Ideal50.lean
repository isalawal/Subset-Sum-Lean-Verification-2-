import Menu50
import Decode50

/-! Exact prefix integration for the shared-probe ideal experiment.
Surviving obligations are charges for work and actual table guards and
the numerical/instruction refinement, not an ideal success hypothesis. -/
namespace Stage50.Shared
open Stage47 Stage48 Stage48.Reduction Stage48.Retune Stage49 Stage49.Physical
open Stage49.Probe Stage49.Sampling Stage49.Randomness Stage49.Frozen
open SubsetSumTransfer SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500

variable {n m k B b g l : ℕ} {c : Fin n → ℕ}

def slow (c : Fin n → ℕ) (u : Ties n B) (m k : ℕ) (A : Physical.Mask) :=
  counts (instanceOf (encode c u) 0 m k A) * 2^((n+1)/2-m) ≤ 2^(Frozen.digits n)

def route (t : ℕ) (hn : 2^256 ≤ n) (d : Family c B m k)
    (u : Ties n B) (A : Physical.Mask) : Law (Leaf n B) :=
  if slow c u m k A then Law.certain (.inl (direct c u t))
  else (Law.uniform _ (primaries hn)).bind (onPrime t hn d u A)

def afterTies (t : ℕ) (hn : 2^256 ≤ n) (d : Family c B m k)
    (u : Ties n B) : Law (Leaf n B) :=
  (Law.uniform _ (cuts m)).bind (route t hn d u)

def full [NeZero B] (t : ℕ) (hn : 2^256 ≤ n) (d : Family c B m k) : Law (Leaf n B) :=
  (avg (Ties n B)).bind (afterTies t hn d)

/-- Only needed when the support shortcut was missed. -/
def Local (hn : 2^256 ≤ n) (d : Family c B m k) (g l : ℕ) (u : Ties n B) :=
  ∀ A ∈ exactLayer (2*m) m, A ∉ Join.bad n m (weights c u) →
    ¬slow c u m k A → Limits hn d u A g l

theorem over_cuts (t : ℕ) (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (hB : B ≤ 24*n)
    (hv : ∀ i, c i ≤ 2^b) (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (d : Family c B m k) (u : Ties n B)
    (hi : Isolated c u t) (lim : Local hn d g l u) :
    risk c t (afterTies t hn d u) ≤ 7/1024 := by
  let E := fun A => A ∈ Join.bad n m (weights c u)
  let f := fun A => risk c t (route t hn d u A)
  have bound (A : Physical.Mask) (ha : A ∈ exactLayer (2*m) m) (hs : ¬E A) :
      f A ≤ 6/1024 + 0 := by
    simp only [f,route,add_zero]
    split
    · obtain ⟨S,hh,_⟩ := hi
      have he : (direct c u t).Nonempty := by
        rw [direct_exact]
        exact ⟨S,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
      simp only [risk,Law.certain,Law.indicator,fail,he,not_true_eq_false,if_false]
      norm_num
    · rename_i h
      exact over_primes t hn hb hm hk hB hv hg hg' hl d u A hi ha hs (lim A ha hs h)
  apply (exception _ (cuts m) E f (fun _ => 0) (6/1024) (by norm_num)
    (fun A _ => risk_one c t _) (fun _ _ => le_rfl) bound).trans
  rw [Law.const,add_zero]
  exact (add_le_add_right (cut_loss hn m (weights c u)) _).trans (by norm_num)

/-- Common finite law. The coverage and work premises only apply on the
relevant route, after the split and before any primary-prime draw. -/
theorem ideal [NeZero B] (t : ℕ) (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (hB : B ≤ 24*n) (hB' : 12*n ≤ B)
    (hv : ∀ i, c i ≤ 2^b) (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (d : Family c B m k) (hy : Yes c t) (lim : ∀ u, Isolated c u t → Local hn d g l u) :
    risk c t (full t hn d) ≤ 1/12 + 7/1024 := by
  let E := fun u : Ties n B => ¬Isolated c u t
  let f := fun u => risk c t (afterTies t hn d u)
  have bound (u) (_ : u ∈ univ) (he : ¬E u) : f u ≤ 7/1024 + 0 := by
    have hi : Isolated c u t := not_not.mp he
    rw [add_zero]
    exact over_cuts t hn hb hm hk hB hv hg hg' hl d u hi (lim u hi)
  apply (exception univ univ_nonempty E f (fun _ => 0) (7/1024) (by norm_num)
    (fun _ _ => risk_one c t _) (fun _ _ => le_rfl) bound).trans
  rw [Law.const,add_zero]
  exact add_le_add_right (isolation hy hB') _

/-- This loss is before any real-tape coupling. -/
theorem majority [NeZero B] (t : ℕ) (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (hB : B ≤ 24*n) (hB' : 12*n ≤ B)
    (hv : ∀ i, c i ≤ 2^b) (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (d : Family c B m k) (hy : Yes c t) (lim : ∀ u, Isolated c u t → Local hn d g l u) :
    3/4 ≤ (full t hn d).ev (fun y => Law.indicator (¬fail c t y)) := by
  let p := full t hn d
  have h := ideal t hn hb hm hk hB hB' hv hg hg' hl d hy lim
  have eq : p.ev (fun y => Law.indicator (¬fail c t y)) + risk c t p = 1 := by
    unfold risk
    rw [← p.add,← p.const 1]
    congr 1
    ext y
    by_cases e : fail c t y <;> simp [Law.indicator,e]
  change 3/4 ≤ p.ev _
  change risk c t p ≤ _ at h
  linarith only [h,eq]

theorem output_hit (c : Fin n → ℕ) (t : ℕ) (y : Output n (radix n B))
    (h : ¬fail c t (.inr y : Leaf n B)) (d : Wire.Signal n (radix n B))
    (hd : admissible y (Wire.evaluate d)) : Wire.hit c t d :=
  Wire.recovered c t y (fun e => h (Or.inl e)) d hd

/-- The periodic integer implementation is covered by the very same event. -/
theorem output_wrapped (c : Fin n → ℕ) (t : ℕ) (y : Output n (radix n B))
    (h : ¬fail c t (.inr y : Leaf n B)) (d : Wire.Signal n (radix n B))
    (hd : admissible y (Wire.evaluate d)) : Wire.hit c t (Wire.wrap d) :=
  by_contra (fun e => h (Or.inr (Or.inr ⟨d,hd,e⟩)))

#print axioms over_cuts
#print axioms ideal
#print axioms majority
#print axioms output_hit
#print axioms output_wrapped
end
end Stage50.Shared
