import Occupancy44
import Profile

namespace Stage48.Join
open Stage48.Frontier Stage48.Bounds SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
set_option maxHeartbeats 2200000

def bad (n m : ℕ) (w : ℕ → ℤ) :=
  exceptional (exactLayer (2*m) m) (support w) (fun i => support w (opposite m i)) n

theorem bad_bound (n m : ℕ) (w : ℕ → ℤ) :
    n^2 * (bad n m w).card ≤ 2 * (exactLayer (2*m) m).card :=
  exceptional_bound _ _ _ _ (sum_opposite m w)

variable {n m k L q P : ℕ} {A : Finset ℕ} {w : ℕ → ℤ}

/-- After the good split, the signing F may depend on the target subset.
    The reduced signed weights v must preserve distinctions within this layer. -/
theorem offsets (F : Finset ℕ) (v : ℕ → ℤ)
    (ha : A ∈ exactLayer (2*m) m) (hk : 196*k ≤ m)
    (hg : A ∉ bad n m w) (hq : 2^m ≤ q * max (support w A) (support w (opposite m A)))
    (href : ∀ X ∈ choices m k A, ∀ Y ∈ choices m k A,
      sumWeight v X = sumWeight v Y → sumWeight (signed w F) X = sumWeight (signed w F) Y) :
    m.choose k^2 ≤ n^2*(2*m+1)*(m+1)*q*((choices m k A).image (sumWeight v)).card := by
  have hj := joint_layer (2*m) (2*k) (signed w F) (by omega) _ (choices_sub m k ha)
  rw [choices_card m k ha] at hj
  have h := profile_hit ha hg (central m) (Zlower m w F) hj (balanced m k (by omega)) hq
  exact h.trans (Nat.mul_le_mul_left _ (image_card_le_of_refinement _ _ _ href))

/-- Exact integer occupancy summed over primes. The dyadic implementation
    draws y from [0,2·2^L), discarding y≥p as a failed trial. -/
def residues (L : ℕ) (V : Finset ℤ) :=
  ∑ p ∈ highPrimes (2^L), (V.image (fun z => z % (p : ℤ))).card
def pairs (L : ℕ) := 2 * 2^L * (highPrimes (2^L)).card

theorem occupancy (V : Finset ℤ) (N D : ℕ) (hn : 32 ≤ n)
    (hl : 20 ≤ L) (hp : P ≤ 2^(3*n/5+1))
    (hv : ∀ z ∈ V, z.natAbs ≤ n*P)
    (hb : 2^L ≤ N) (hc : V.card ≤ N) (hd : N ≤ D * V.card) :
    pairs L ≤ (2*(1+3*n)*D)*residues L V := by
  let T := highPrimes (2^L)
  let f := fun (p : ℕ) (z : ℤ) => z % (p : ℤ)
  have he : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 2^L*pairCount T f x y ≤ 3*n*T.card := by
    intro x hx y hy hne
    apply dyadic_collision hl x y hne
    rw [sub_eq_add_neg]
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_neg]
    apply lt_of_le_of_lt (Nat.add_le_add (hv x hx) (hv y hy))
    simpa only [two_mul,add_mul] using key_envelope hn hp
  have hm := pair_collision_hit T V f _ _ N hb hc he
  have hn' := lt_of_lt_of_le (show 0 < 2^L by positivity) hb
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤ pairs L * (D*V.card) := Nat.mul_le_mul_left _ hd
    _ = (2*D)*(2^L*T.card*V.card) := by unfold pairs T; ring
    _ ≤ (2*D)*((1+3*n)*N*residues L V) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

def keys (m k : ℕ) (A : Finset ℕ) (v : ℕ → ℤ) :=
  (choices m k A).image (sumWeight v)

theorem hit (F : Finset ℕ) (v : ℕ → ℤ) (hn : 32 ≤ n) (hm : 2*m < n)
    (ha : A ∈ exactLayer (2*m) m) (hk : 196*k ≤ m) (hg : A ∉ bad n m w)
    (hq : 2^m ≤ q * max (support w A) (support w (opposite m A)))
    (href : ∀ X ∈ choices m k A, ∀ Y ∈ choices m k A,
      sumWeight v X = sumWeight v Y → sumWeight (signed w F) X = sumWeight (signed w F) Y)
    (hl : 20 ≤ L) (hb : 2^L ≤ m.choose k^2) (hp : P ≤ 2^(3*n/5+1))
    (hv : ∀ i, (v i).natAbs ≤ P) :
    pairs L ≤ (n^6*q)*residues L (keys m k A v) := by
  have hsize : (keys m k A v).card ≤ m.choose k^2 :=
    card_image_le.trans_eq (choices_card m k ha)
  have hval : ∀ z ∈ keys m k A v, z.natAbs ≤ n*P := by
    intro z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    have h := (mem_powersetCard.mp (choices_sub m k ha hx)).2
    exact signed_key _ _ (by omega) (fun i _ => hv i)
  refine (occupancy _ _ _ hn hl hp hval hb hsize (offsets F v ha hk hg hq href)).trans ?_
  apply Nat.mul_le_mul_right
  calc
    _ ≤ n^2*(n^2*n*n*q) :=
      Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))
    _ = _ := by ring

#print axioms bad_bound
#print axioms offsets
#print axioms occupancy
#print axioms hit
end Stage48.Join

namespace Stage48.Join
open Finset SubsetSumAudit
set_option maxHeartbeats 2000000

theorem residues_le (L : ℕ) (V : Finset ℤ) : residues L V ≤ pairs L := by
  let T := highPrimes (2^L)
  have bound (p : ℕ) (hp : p ∈ T) :
      (V.image (fun z => z % (p : ℤ))).card ≤ 2*2^L := by
    have h := mem_high.mp hp
    have he : V.image (fun z => z % (p : ℤ)) ⊆ (Finset.range p).image (fun u : ℕ => (u:ℤ)) := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      have hpos : (0:ℤ) < p := by exact_mod_cast h.1.pos
      have hu := Int.emod_nonneg x hpos.ne'
      have ht := Int.emod_lt_of_pos x hpos
      exact mem_image.mpr ⟨(x % (p:ℤ)).toNat, mem_range.mpr (by omega), by omega⟩
    exact (card_le_card he).trans (card_image_le.trans (by rw [card_range]; exact h.2.2))
  exact (sum_le_sum bound).trans_eq (by simp [pairs,T,mul_comm])

theorem miss (L n q : ℕ) (V : Finset ℤ) (hl : 20 ≤ L)
    (hh : pairs L ≤ (n^6*q)*residues L V) :
    2^(n^6) * (pairs L - residues L V)^(n^12*q) ≤ (pairs L)^(n^12*q) := by
  have hpos : 0 < (highPrimes (2^L)).card := by
    by_contra! h
    have e := dyadic_count L hl
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at e
    exact not_le.mpr (show 0 < 2^L by positivity) e
  have hp : 0 < pairs L := by unfold pairs; positivity
  have hs := Nat.sub_add_cancel (residues_le L V)
  have hm := failure_power_amplify (pairs L - residues L V) (residues L V) (n^6*q)
    (n^6) (by rwa [hs]) (by rwa [hs])
  rwa [hs,show n^6*q*n^6=n^12*q by ring] at hm

#print axioms residues_le
#print axioms miss
end Stage48.Join
