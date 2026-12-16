import Coupling

namespace Stage49.Randomness
open Stage48.Randomness BigOSpeedrun.SubsetSum
set_option maxHeartbeats 1600000
variable {w m s d B M D R A H : Nat} {v : Bool}

theorem two_bins (s d x y : Nat) (hs : s ≤ d) :
    total d (fun i => if i < s then x else y) = s*x + (d-s)*y := by
  conv => lhs; arg 1; rw [← Nat.add_sub_of_le hs]
  rw [total_append]
  have hl : total s (fun i => if i < s then x else y) = s*x := by
    rw [← total_const]
    exact totals fun i hi => ite_eq_left hi
  rw [hl,← total_const (d-s)]
  exact congrArg (fun z => s*x+z) (totals (n := d-s)
    (f := fun i => if i+s < s then x else y) (g := fun _ => y)
    (fun i _ => ite_eq_right (by omega)))

/-- Fisher–Yates assigns items in input order to a uniform remaining slot.
    Only the side of that slot is observed. Place all s left slots first. -/
def shuffle : Nat → Nat → (List Bool → Tree) → Tree
  | 0, _, K => K []
  | d+1, s, K => .ask (d+1) (fun i =>
      if i < s then shuffle d (s-1) (fun u => K (true::u))
      else shuffle d s (fun u => K (false::u)))

/-- Operational mask from exactly d official words starting at cursor r. -/
def splitMask (ρ : Nat → BitVec w) : Nat → Nat → Nat → List Bool
  | 0, _, _ => []
  | d+1, s, r =>
    if (ρ r).toNat % (d+1) < s then true :: splitMask ρ d (s-1) (r+1)
    else false :: splitMask ρ d s (r+1)

theorem read_shuffle (ρ : Nat → BitVec w) (d s r : Nat) (K : List Bool → Tree) :
    (shuffle d s K).read (fun i => ρ (r+i)) =
      (K (splitMask ρ d s r)).read (fun i => ρ (r+d+i)) := by
  induction d generalizing s r K with
  | zero => rfl
  | succ d ih =>
    rw [shuffle,Tree.read,splitMask]
    simp only [Nat.add_zero,show (fun i => ρ (r+(i+1))) = (fun i => ρ (r+1+i)) by
      funext i; rw [show r+(i+1) = r+1+i by omega],show r+(d+1) = r+1+d by omega]
    split <;> apply ih

theorem split_counts (ρ : Nat → BitVec w) (r : Nat) (hs : s ≤ d) :
    (splitMask ρ d s r).length = d ∧ (splitMask ρ d s r).count true = s := by
  induction d generalizing s r with
  | zero => simp [splitMask,show s = 0 by omega]
  | succ d ih =>
    rw [splitMask]
    have : (ρ r).toNat % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos d)
    split
    · obtain ⟨hl,hc⟩ := ih (s:=s-1) (r+1) (by omega)
      simp [hl,hc]; omega
    · obtain ⟨hl,hc⟩ := ih (s:=s) (r+1) (by omega)
      simp [hl,hc]

/-- Plain sum over all length d Boolean vectors with exactly s ones. -/
def subsetSum : Nat → Nat → (List Bool → Nat) → Nat
  | 0, s, f => if s=0 then f [] else 0
  | d+1, s, f =>
    (if s = 0 then 0 else subsetSum d (s-1) (fun u => f (true::u))) +
      subsetSum d s (fun u => f (false::u))

theorem empty_layer (h : d < s) (f : List Bool → Nat) :
    subsetSum d s f = 0 := by
  induction d generalizing s f with
  | zero => simp [subsetSum,show s ≠ 0 by omega]
  | succ d ih =>
    rw [subsetSum,ih (s:=s) (by omega),ih (s:=s-1) (by omega)]
    simp

theorem subset_zero (f : List Bool → Nat) (h : ∀ u, f u = 0) :
    subsetSum d s f = 0 := by
  induction d generalizing s f with
  | zero => simp [subsetSum,h]
  | succ d ih =>
    rw [subsetSum, ih _ (fun u => h (true::u)), ih _ (fun u => h (false::u))]
    simp

theorem singleton (u : List Bool) (hu : u.length = d) (hs : u.count true = s) :
    subsetSum d s (fun z => if z = u then 1 else 0) = 1 := by
  subst d s
  induction u with
  | nil => rfl
  | cons b u ih =>
    have hz (a b : Nat) : subsetSum a b (fun _ => 0) = 0 := subset_zero _ (fun _ => rfl)
    cases b <;> simp [subsetSum, hz, ih]

theorem next_mult (k : Nat) : mult (k+1) = (k+1)*mult k := rfl

/-- No divisibility premise is needed. The factors count permutations
    within each side of the exposed split. -/
def mix (d s : Nat) (f : List Bool → Nat) :=
  mult s * mult (d-s) * subsetSum d s f

theorem mix_succ (hs : s ≤ d+1) (f : List Bool → Nat) :
    mix (d+1) s f = s * mix d (s-1) (fun u => f (true::u)) +
      (d+1-s) * mix d s (fun u => f (false::u)) := by
  unfold mix
  rw [subsetSum, Nat.mul_add]
  congr 1
  · by_cases h : s=0
    · simp [h]
    · rw [ite_eq_right h, show d-(s-1) = d+1-s by omega]
      have hm : mult s = s*mult (s-1) := by cases s <;> simp [mult] at *
      rw [hm]; ac_rfl
  · by_cases h : s=d+1
    · subst s
      rw [empty_layer (Nat.lt_succ_self d)]
      simp
    · rw [show d+1-s = d-s+1 by omega,next_mult (d-s)]
      ac_rfl

/-- An adaptive continuation is permitted after exposing the split.
    The ideal mass is the *uniform* sum over masks, not over a biased
    per-slot sampler. No condition on subsequent primes or caps is imposed. -/
theorem shuffle_law (hs : s ≤ d) (hm : d ≤ M)
    (K : List Bool → Tree) (f : List Bool → Nat)
    (hk : ∀ u, u.length = d → u.count true = s → Approx B M R A D v (K u) H (f u)) :
    Approx B M R A (mult d*D) v (shuffle d s K) (H+d) (mix d s f) := by
  induction d generalizing s K f with
  | zero =>
    have h : s=0 := by omega
    subst s
    simp [mix,mult,shuffle,subsetSum]
    exact hk [] rfl rfl
  | succ d ih =>
    rw [shuffle, mix_succ hs, ← two_bins _ _ _ _ hs, next_mult d,
      Nat.mul_assoc, ← Nat.add_assoc H]
    apply Approx.menu (Nat.succ_pos _) (Nat.le_trans
      (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))) hm)
    intro i hi
    split
    · apply ih (by omega) (by omega)
      intro u hu hc
      apply hk
      · simp [hu]
      · simp [hc]; omega
    · apply ih (by omega) (by omega)
      intro u hu hc
      apply hk <;> simp [hu,hc]

#print axioms read_shuffle
#print axioms split_counts
#print axioms singleton
#print axioms mix_succ
#print axioms shuffle_law
end Stage49.Randomness
