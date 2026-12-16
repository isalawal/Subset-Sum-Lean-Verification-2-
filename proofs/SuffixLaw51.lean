import OpeningLaw51
import PrimeCode

/-! Conditional finite-tape components in the exact physical order.
All products of probability denominators are ghost proof data.
No change to the executable, schedule, guard, or official model. -/
namespace Stage51.Probability
open Stage48.Randomness Stage49.Randomness
set_option maxHeartbeats 1800000

/-- Normalize differently sized continuations to the same denominator
and pad their word/call budgets without drawing any extra words. -/
theorem normalize_approx {W M R a A d D h H p : Nat} {v : Bool} {T : Tree}
    (e : Approx W M R a d v T h p) (hd : d ∣ D)
    (hh : h ≤ H) (ha : a ≤ A) :
    ∃ p', Approx W M R A D v T H p' ∧ d*p' = D*p := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨c*p,?_,?_⟩
  · rw [hc,Nat.mul_comm d c,hl]
    exact (e.scale c).pad l ha
  · rw [hc,Nat.mul_assoc]

def denProduct (D : Nat → Nat) : Nat → Nat
  | 0 => 1
  | d+1 => denProduct D d * D d

theorem denProduct_pos (D : Nat → Nat) (d : Nat)
    (h : ∀ i, i < d → 0 < D i) : 0 < denProduct D d := by
  induction d with
  | zero => exact Nat.zero_lt_succ 0
  | succ d ih =>
    exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h d (by omega))

theorem denProduct_dvd (D : Nat → Nat) {i d : Nat} (hi : i < d) :
    D i ∣ denProduct D d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [denProduct]
    by_cases e : i = d
    · rw [e]; exact Nat.dvd_mul_left .. 
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right ..)

/-- Adaptive menus need not have the same continuation denominators, or
the same number of consumed words. The probability equality is exact. -/
theorem common_menu {W M R A H d : Nat} {v : Bool} {next : Nat → Tree}
    (hd : 0 < d) (hM : W%d ≤ M)
    (D p h a : Nat → Nat)
    (kids : ∀ i, i < d → Approx W M R (a i) (D i) v (next i) (h i) (p i))
    (hdepth : ∀ i, i < d → h i ≤ H) (hcalls : ∀ i, i < d → a i ≤ A) :
    ∃ f : Nat → Nat, (∀ i, i < d → D i*f i = denProduct D d*p i) ∧
      Approx W M R A (d*denProduct D d) v (.ask d next) (H+1) (total d f) := by
  have hn (i : Nat) (hi : i < d) := normalize_approx (kids i hi)
    (denProduct_dvd D hi) (hdepth i hi) (hcalls i hi)
  let f := fun i => if hi : i < d then Classical.choose (hn i hi) else 0
  have hf (i : Nat) (hi : i < d) :
      Approx W M R A (denProduct D d) v (next i) H (f i) ∧
        D i*f i = denProduct D d*p i := by
    simp only [f,dif_pos hi]
    exact Classical.choose_spec (hn i hi)
  exact ⟨f,fun i hi => (hf i hi).2,Approx.menu hd hM (fun i hi => (hf i hi).1)⟩

/-- The same denominator construction works for adaptive capped sampling.
Only good continuations have to be certified. On exhaustion retry rejects. -/
theorem common_retry {W M R A H d k : Nat} {v : Bool}
    {next : Nat → Tree} {g : Nat → Bool}
    (hd : 0 < d) (hM : W%d ≤ M) (hbad : R * bad d g ^ k ≤ d^k)
    (D p h a : Nat → Nat)
    (kids : ∀ i, i < d → g i = true →
      Approx W M R (a i) (D i) v (next i) (h i) (p i))
    (hdepth : ∀ i, i < d → g i = true → h i ≤ H)
    (hcalls : ∀ i, i < d → g i = true → a i ≤ A) :
    ∃ f : Nat → Nat, (∀ i, i < d → g i = true →
      D i*f i = denProduct D d*p i) ∧
      Approx W M R (A+1) (good d g*(d^k*denProduct D d)) v
        (retry d g next k) (H+k) (d^k*keep d g f) := by
  have hn (i : Nat) (hi : i < d) (hg : g i = true) := normalize_approx (kids i hi hg)
    (denProduct_dvd D hi) (hdepth i hi hg) (hcalls i hi hg)
  let f := fun i => if hi : i < d ∧ g i = true then Classical.choose (hn i hi.1 hi.2) else 0
  have hf (i : Nat) (hi : i < d) (hg : g i = true) :
      Approx W M R A (denProduct D d) v (next i) H (f i) ∧
        D i*f i = denProduct D d*p i := by
    simp only [f,dif_pos (show i < d ∧ g i = true from ⟨hi,hg⟩)]
    exact Classical.choose_spec (hn i hi hg)
  exact ⟨f,fun i hi hg => (hf i hi hg).2,
    Approx.capped hd hM hbad (fun i hi hg => (hf i hi hg).1)⟩

/-- A label ALWAYS consumes both the activation and residue words.
P is the inactive sentinel, distinct from the P active residues. -/
def labelTree (den num P : Nat) (K : Nat → Tree) : Tree :=
  .ask den (fun i => .ask P (fun y => K (if i < num then y else P)))

theorem label_read {w : Nat} (ρ : Nat → BitVec w) (den num P r : Nat)
    (K : Nat → Tree) :
    (labelTree den num P K).read (fun i => ρ (r+i)) =
      (K (if (ρ r).toNat%den < num then (ρ (r+1)).toNat%P else P)).read
        (fun i => ρ (r+2+i)) := by
  simp only [labelTree,Tree.read,Nat.add_zero]
  congr 1
  funext i
  rw [show r+(i+1+1) = r+2+i by omega]

theorem label_law {W M R A D H den num P : Nat} {v : Bool}
    (hd : 0 < den) (hp : 0 < P) (hm : W%den ≤ M) (hm' : W%P ≤ M)
    (K : Nat → Tree) (f : Nat → Nat)
    (hk : ∀ y, y ≤ P → Approx W M R A D v (K y) H (f y)) :
    Approx W M R A (den*(P*D)) v (labelTree den num P K) (H+1+1)
      (total den (fun i => total P (fun y => f (if i < num then y else P)))) := by
  unfold labelTree
  apply Approx.menu hd hm
  intro i _
  apply Approx.menu hp hm'
  intro y hy
  apply hk
  split <;> omega

theorem label_mass {den num P : Nat} (h : num ≤ den) (f : Nat → Nat) :
    total den (fun i => total P (fun y => f (if i < num then y else P))) =
      num*total P f + (den-num)*(P*f P) := by
  conv => lhs; rw [show den = num+(den-num) by omega,total_append]
  have h1 : total num (fun i => total P (fun y => f (if i < num then y else P))) =
      total num (fun _ => total P f) := by
    apply totals
    intro i hi
    simp only [if_pos hi]
  have h2 : total (den-num) (fun i => total P (fun y => f (if i+num < num then y else P))) =
      total (den-num) (fun _ => P*f P) := by
    apply totals
    intro i _
    simp only [if_neg (show ¬i+num < num by omega),total_const]
  rw [h1,h2,total_const,total_const]

/-- A successful retry advances by exactly the proposals actually tested;
an exhausted sampler never enters its continuation. -/
def firstGood {w : Nat} (ρ : Nat → BitVec w) (d : Nat) (g : Nat → Bool) :
    Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | k+1, r =>
    let i := (ρ r).toNat%d
    if g i then some (i,r+1) else firstGood ρ d g k (r+1)

theorem retry_read {w : Nat} (ρ : Nat → BitVec w) (d : Nat) (g : Nat → Bool)
    (K : Nat → Tree) (k r : Nat) :
    (retry d g K k).read (fun i => ρ (r+i)) =
      match firstGood ρ d g k r with
      | none => false
      | some (i,s) => (K i).read (fun j => ρ (s+j)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [retry,Tree.read,firstGood]
    simp only [Nat.add_zero,show (fun i => ρ (r+(i+1))) = (fun i => ρ (r+1+i)) by
      funext i; rw [show r+(i+1)=r+1+i by omega]]
    by_cases he : g ((ρ r).toNat%d) = true
    · simp only [if_pos he]
    · simp only [if_neg he]
      exact ih (r+1)

/-- Actual alias trial = bounded prime search, then one dyadic shift.
No shift is read if prime search exhausts. -/
def aliasTrialTree (L k : Nat) (K : Nat → Nat → Tree) : Tree :=
  primeTree L k (fun p => .ask (2^(L+1)) (K p))

theorem aliasTrial_read {w : Nat} (ρ : Nat → BitVec w) (L k r : Nat)
    (K : Nat → Nat → Tree) :
    (aliasTrialTree L k K).read (fun i => ρ (r+i)) =
      match firstGood ρ (2^L) (primeTest L) k r with
      | none => false
      | some (z,s) =>
        (K (candidate L z) ((ρ s).toNat%2^(L+1))).read (fun j => ρ (s+1+j)) := by
  unfold aliasTrialTree primeTree
  rw [retry_read]
  cases h : firstGood ρ (2^L) (primeTest L) k r with
  | none => rfl
  | some a =>
    rcases a with ⟨z,s⟩
    change (K (candidate L z) ((ρ s).toNat%2^(L+1))).read
      (fun i => ρ (s+(i+1))) =
        (K (candidate L z) ((ρ s).toNat%2^(L+1))).read
          (fun i => ρ (s+1+i))
    have he : (fun i => ρ (s+(i+1))) = (fun i => ρ (s+1+i)) := by
      funext i
      rw [show s+(i+1)=s+1+i by omega]
    rw [he]

/-- Empty and direct patterns use zero random rank words. Sampled patterns
use exactly the requested number of ranks, each in the full match menu.
A rejected/invalid match can have zero payoff, not a resampled rank. -/
def residues (P : Nat) : Nat → (List Nat → Tree) → Tree
  | 0,K => K []
  | n+1,K => .ask P (fun i => residues P n (fun u => K (i::u)))

def residueList {w : Nat} (ρ : Nat → BitVec w) (P : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,r => (ρ r).toNat%P :: residueList ρ P n (r+1)

theorem residues_read {w : Nat} (ρ : Nat → BitVec w) (P n r : Nat)
    (K : List Nat → Tree) :
    (residues P n K).read (fun i => ρ (r+i)) =
      (K (residueList ρ P n r)).read (fun i => ρ (r+n+i)) := by
  induction n generalizing r K with
  | zero => rfl
  | succ n ih =>
    rw [residues,Tree.read,residueList]
    simp only [Nat.add_zero,show (fun i => ρ (r+(i+1))) = (fun i => ρ (r+1+i)) by
      funext i; rw [show r+(i+1)=r+1+i by omega],show r+(n+1)=r+1+n by omega]
    exact ih _ _

def rankTree (P samples : Nat) (direct : Bool) (K : List Nat → Tree) : Tree :=
  if P=0 then K [] else if direct then K (List.range P) else residues P samples K

theorem rank_read {w : Nat} (ρ : Nat → BitVec w) (P samples r : Nat) (direct : Bool)
    (K : List Nat → Tree) :
    (rankTree P samples direct K).read (fun i => ρ (r+i)) =
      if P=0 then (K []).read (fun i => ρ (r+i))
      else if direct then (K (List.range P)).read (fun i => ρ (r+i))
      else (K (residueList ρ P samples r)).read (fun i => ρ (r+samples+i)) := by
  unfold rankTree
  split
  · rfl
  · split
    · rfl
    · exact residues_read ρ P samples r K

/-- Reordering an independent alias bank against label seed and its
conditional rank menu. Rank normalization weights depend on the seed,
not the bank. This is exact numerator arithmetic, not unconditional
independence between translated probes or between seed and rank. -/
theorem bank_label_rank_swap (B U : Nat) (size scale : Nat → Nat)
    (f : Nat → Nat → Nat → Nat) :
    total B (fun a => total U (fun u => scale u*total (size u) (f a u))) =
      total U (fun u => scale u*total (size u) (fun j => total B (fun a => f a u j))) := by
  rw [total_swap B U]
  apply totals
  intro u _
  rw [total_scale B (scale u) (fun a => total (size u) (f a u)),total_swap B (size u)]

#print axioms normalize_approx
#print axioms denProduct_pos
#print axioms denProduct_dvd
#print axioms common_menu
#print axioms common_retry
#print axioms label_read
#print axioms label_law
#print axioms label_mass
#print axioms retry_read
#print axioms aliasTrial_read
#print axioms residues_read
#print axioms rank_read
#print axioms bank_label_rank_swap
end Stage51.Probability
