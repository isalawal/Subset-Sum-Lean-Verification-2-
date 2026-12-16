import ProbabilityBridge51
import Stage49.ram.proof.Prefix

/-! Gate C: the opening consumes exactly the tie words and balanced-cut
words already used by Path.enter. No independent re-draw of either. -/
namespace Stage51.Probability
open Stage48.Randomness Stage49.Randomness Stage49.RAM Stage49.Ties
set_option maxHeartbeats 1800000

/-- The physical ceiling search uses exactly the frozen tie alphabet. -/
theorem ceiling_exact {n N : Nat} (hn : 1 ≤ n) (h : Ceiling n N) :
    N = 2^tieLog n := by
  obtain ⟨hlo,_,k,rfl,hmin⟩ := h
  have hr := (tie_range hn).1
  have ha : 2^k ≤ 2^tieLog n := by
    by_cases hk : k ≤ tieLog n
    · exact Nat.pow_le_pow_right (by decide) hk
    · have hh := hmin (tieLog n) (by omega)
      omega
  have hb : 2^tieLog n ≤ 2^k := by
    by_cases hk : tieLog n ≤ k
    · exact Nat.pow_le_pow_right (by decide) hk
    · have hk' : k ≤ Nat.log2 (12*n-1) := by unfold tieLog at hk; omega
      have hh := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk')
        (Nat.log2_self_le (n := 12*n-1) (by omega))
      omega
  exact Nat.le_antisymm ha hb

/-- Ties use menu B, returning the actual values 1,...,B. -/
def tieMenus (B : Nat) : Nat → (List Nat → Tree) → Tree
  | 0, K => K []
  | n+1, K => .ask B (fun i => tieMenus B n (fun u => K ((i+1)::u)))

def tieList {w : Nat} (ρ : Nat → BitVec w) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, r => ((ρ r).toNat%B+1)::tieList ρ B n (r+1)

theorem read_ties {w : Nat} (ρ : Nat → BitVec w) (B n r : Nat)
    (K : List Nat → Tree) :
    (tieMenus B n K).read (fun i => ρ (r+i)) =
      (K (tieList ρ B n r)).read (fun i => ρ (r+n+i)) := by
  induction n generalizing r K with
  | zero => rfl
  | succ n ih =>
    rw [tieMenus,Tree.read,tieList]
    simp only [Nat.add_zero,show (fun i => ρ (r+(i+1))) = (fun i => ρ (r+1+i)) by
      funext i; rw [show r+(i+1) = r+1+i by omega],
      show r+(n+1) = r+1+n by omega]
    exact ih _ _

theorem tieList_get {w : Nat} (ρ : Nat → BitVec w) (B n r i : Nat)
    (hi : i < n) :
    (tieList ρ B n r).getD i 0 = tie ρ r B i := by
  induction n generalizing r i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [tieList,tie]
    | succ i =>
      simpa [tieList,tie,show r+1+i = r+(i+1) by omega] using
        (ih (r+1) i (by omega))

def tieSum (B : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | n+1, f => total B (fun i => tieSum B n (fun u => f ((i+1)::u)))

theorem tie_law {W M R A D H B n : Nat} {v : Bool}
    (hB : 0 < B) (hM : W%B ≤ M)
    (K : List Nat → Tree) (f : List Nat → Nat)
    (hk : ∀ u, u.length = n → (∀ a ∈ u, 1 ≤ a ∧ a ≤ B) →
      Approx W M R A D v (K u) H (f u)) :
    Approx W M R A (B^n*D) v (tieMenus B n K) (H+n) (tieSum B n f) := by
  induction n generalizing K f with
  | zero =>
    simp only [tieMenus,tieSum,Nat.pow_zero,Nat.one_mul,Nat.add_zero]
    exact hk [] rfl (by simp)
  | succ n ih =>
    rw [tieMenus,tieSum,Nat.pow_succ,Nat.mul_comm (B^n) B,Nat.mul_assoc,←Nat.add_assoc]
    apply Approx.menu hB hM
    intro i hi
    apply ih
    intro u hu hr
    apply hk
    · simp [hu]
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with ha | ha
      · subst a; omega
      · exact hr a ha

def openingTree (n B : Nat) (K : List Nat → List Bool → Tree) :=
  tieMenus B n (fun u => shuffle (2*middle n) (middle n) (K u))

/-- Physical read order: n tie words, then exactly 2*middle n cut words.
The continuation starts at the cursor established by Path.enter. -/
theorem read_opening {w : Nat} (ρ : Nat → BitVec w) (n B r : Nat)
    (K : List Nat → List Bool → Tree) :
    (openingTree n B K).read (fun i => ρ (r+i)) =
      (K (tieList ρ B n r) (splitMask ρ (2*middle n) (middle n) (r+n))).read
        (fun i => ρ (r+n+2*middle n+i)) := by
  rw [openingTree,read_ties]
  exact read_shuffle ρ _ _ _ _

/-- Full prefix law with a conditional suffix. Balanced mask mass is the
existing factorial-weighted uniform layer sum. The ties are not redrawn. -/
theorem opening_law {W M R A D H B n : Nat} {v : Bool}
    (hB : 0 < B) (hM : W%B ≤ M) (hcut : 2*middle n ≤ M)
    (K : List Nat → List Bool → Tree) (f : List Nat → List Bool → Nat)
    (hk : ∀ u, u.length = n → (∀ a ∈ u, 1 ≤ a ∧ a ≤ B) →
      ∀ a, a.length = 2*middle n → a.count true = middle n →
        Approx W M R A D v (K u a) H (f u a)) :
    Approx W M R A (B^n*(mult (2*middle n)*D)) v (openingTree n B K)
      (H+2*middle n+n) (tieSum B n (fun u => mix (2*middle n) (middle n) (f u))) := by
  unfold openingTree
  apply tie_law hB hM
  intro u hu hr
  exact shuffle_law (by omega) hcut (K u) (f u) (hk u hu hr)

#print axioms ceiling_exact
#print axioms read_ties
#print axioms tieList_get
#print axioms tie_law
#print axioms read_opening
#print axioms opening_law
end Stage51.Probability
