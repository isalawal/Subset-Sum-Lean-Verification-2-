import ShatteringBridge
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/-! Stage 5A draft: pointwise fibre injection and weighted collision budget.
All counts use ordinary Finsets and natural numbers. Not locally compiled. -/
open scoped BigOperators
namespace SmallLayer
namespace Cube

abbrev MaskPair := Finset ℕ × Finset ℕ

def collisionPairs (U : Finset ℕ) (w : ℕ → ℤ) : Finset MaskPair :=
  (U.powerset ×ˢ U.powerset).filter (fun P => tagged w P.1 = tagged w P.2)

noncomputable def relationPairs (U : Finset ℕ) (w : ℕ → ℤ) : Finset MaskPair := by
  classical
  exact (collisionPairs U w).filter (fun P => Disjoint P.1 P.2)

def differencePair (P : MaskPair) : MaskPair := (P.1 \ P.2, P.2 \ P.1)

theorem mem_collisionPairs {U : Finset ℕ} {w : ℕ → ℤ} {P : MaskPair} :
    P ∈ collisionPairs U w ↔ P.1 ⊆ U ∧ P.2 ⊆ U ∧ tagged w P.1 = tagged w P.2 := by
  simp only [collisionPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  tauto

theorem mem_relationPairs {U : Finset ℕ} {w : ℕ → ℤ} {P : MaskPair} :
    P ∈ relationPairs U w ↔ P.1 ⊆ U ∧ P.2 ⊆ U ∧
      tagged w P.1 = tagged w P.2 ∧ Disjoint P.1 P.2 := by
  classical
  simp only [relationPairs, Finset.mem_filter, mem_collisionPairs]
  tauto

/-- Tagged addition cancels an identical outside part. -/
theorem tagged_cancel_union (w : ℕ → ℤ) (C A B : Finset ℕ)
    (hA : Disjoint C A) (hB : Disjoint C B)
    (he : tagged w (C ∪ A) = tagged w (C ∪ B)) : tagged w A = tagged w B := by
  rw [tagged_union w C A hA, tagged_union w C B hB] at he
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change C.card + A.card = C.card + B.card at hc
  change sumWeight w C + sumWeight w A = sumWeight w C + sumWeight w B at hs
  apply Prod.ext
  · change A.card = B.card
    omega
  · change sumWeight w A = sumWeight w B
    omega

/-- Outside coordinates determine a mask uniquely inside a tagged fibre. -/
theorem outside_inj (n : ℕ) (w : ℕ → ℤ) (J X Y : Finset ℕ)
    (hJ : J ∈ independentSets n w)
    (he : tagged w X = tagged w Y) (ho : X \ J = Y \ J) : X = Y := by
  have hx := trace_split X J (J ∩ X) rfl
  have hy := trace_split Y J (J ∩ Y) rfl
  have ha : J ∩ X ⊆ J := fun i hi => (Finset.mem_inter.mp hi).1
  have hb : J ∩ Y ⊆ J := fun i hi => (Finset.mem_inter.mp hi).1
  have hda := trace_disjoint X J (J ∩ X) ha
  have hdb := trace_disjoint Y J (J ∩ Y) hb
  have htag : tagged w ((X \ J) ∪ (J ∩ X)) = tagged w ((X \ J) ∪ (J ∩ Y)) := by
    rw [hx, ho, hy]
    exact he
  rw [← ho] at hdb
  have ht := tagged_cancel_union w (X \ J) (J ∩ X) (J ∩ Y) hda hdb htag
  have htrace := (mem_independentSets.mp hJ).2 _ ha _ hb ht
  calc
    X = (X \ J) ∪ (J ∩ X) := hx.symm
    _ = (Y \ J) ∪ (J ∩ Y) := by rw [ho, htrace]
    _ = Y := hy

/-- Count all ordered collision pairs by an injection into two powersets. -/
theorem collision_card_le_deletion (n : ℕ) (w : ℕ → ℤ) (U J : Finset ℕ)
    (hJ : J ∈ independentSets n w) (hJU : J ⊆ U) :
    (collisionPairs U w).card ≤ 2^U.card * 2^((U \ J).card) := by
  classical
  let g : MaskPair → MaskPair := fun P => (P.1, P.2 \ J)
  have hm : ∀ P ∈ collisionPairs U w, g P ∈ U.powerset ×ˢ (U \ J).powerset := by
    intro P hP
    obtain ⟨hX,hY,_⟩ := mem_collisionPairs.mp hP
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_powerset.mpr hX, Finset.mem_powerset.mpr ?_⟩
    intro i hi
    obtain ⟨hiY,hiJ⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hY hiY,hiJ⟩
  have hi : Set.InjOn g (↑(collisionPairs U w) : Set MaskPair) := by
    intro P hP Q hQ he
    have he' : (P.1, P.2 \ J) = (Q.1, Q.2 \ J) := he
    have h1 : P.1 = Q.1 := (Prod.mk.inj he').1
    have h2 : P.2 \ J = Q.2 \ J := (Prod.mk.inj he').2
    have ht : tagged w P.2 = tagged w Q.2 := by
      calc
        tagged w P.2 = tagged w P.1 := (mem_collisionPairs.mp hP).2.2.symm
        _ = tagged w Q.1 := congrArg (tagged w) h1
        _ = tagged w Q.2 := (mem_collisionPairs.mp hQ).2.2
    exact Prod.ext h1 (outside_inj n w J P.2 Q.2 hJ ht h2)
  have h := Finset.card_le_card_of_injOn g hm hi
  simpa only [Finset.card_product, Finset.card_powerset] using h

/-- Minimize over actual deletion witnesses; the empty set is always available. -/
theorem collision_card_le_min (n : ℕ) (w : ℕ → ℤ) (U : Finset ℕ) :
    (collisionPairs U w).card ≤ 2^U.card * deletionWeight (independentSets n w) U := by
  classical
  let F := independentSets n w
  have hn : (deletionWeights F U).Nonempty := by
    refine ⟨2^((U \ (∅ : Finset ℕ)).card), Finset.mem_image.mpr ?_⟩
    exact ⟨∅, Finset.mem_filter.mpr ⟨independent_empty n w,Finset.empty_subset U⟩,rfl⟩
  have hm : deletionWeight F U ∈ deletionWeights F U := by
    rw [deletionWeight, dif_pos hn]
    exact Finset.min'_mem _ hn
  obtain ⟨J,hJ,he⟩ := Finset.mem_image.mp hm
  obtain ⟨hJI,hJU⟩ := Finset.mem_filter.mp hJ
  change (collisionPairs U w).card ≤ 2^U.card * deletionWeight F U
  rw [← he]
  exact collision_card_le_deletion n w U J hJI hJU

/-- A difference pair is a disjoint equal-tag relation on the same restriction. -/
theorem difference_mem_relation (U : Finset ℕ) (w : ℕ → ℤ) (P : MaskPair)
    (hP : P ∈ collisionPairs U w) : differencePair P ∈ relationPairs U w := by
  obtain ⟨hX,hY,he⟩ := mem_collisionPairs.mp hP
  let C := P.1 ∩ P.2
  have hx : C ∪ (P.1 \ P.2) = P.1 := by
    ext i; simp only [C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hy : C ∪ (P.2 \ P.1) = P.2 := by
    ext i; simp only [C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hda : Disjoint C (P.1 \ P.2) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).2
  have hdb : Disjoint C (P.2 \ P.1) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).1
  have htag : tagged w (C ∪ (P.1 \ P.2)) = tagged w (C ∪ (P.2 \ P.1)) := by
    rw [hx,hy]
    exact he
  refine mem_relationPairs.mpr ⟨?_,?_,tagged_cancel_union w C _ _ hda hdb htag,?_⟩
  · exact fun i hi => hX (Finset.mem_sdiff.mp hi).1
  · exact fun i hi => hY (Finset.mem_sdiff.mp hi).1
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1

theorem intersection_recovers (P : MaskPair) :
    (P.1 \ P.2) ∪ (P.1 ∩ P.2) = P.1 ∧
    (P.2 \ P.1) ∪ (P.1 ∩ P.2) = P.2 := by
  constructor <;> ext i <;> simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] <;> tauto

/-- Weighted restriction count (integer numerator of expected fibre size). -/
def weightedCollisions (n : ℕ) (w : ℕ → ℤ) : ℕ :=
  ∑ U ∈ cubeSets n, 4^(n-U.card)*(collisionPairs U w).card

theorem weighted_collision_le_moment (n : ℕ) (w : ℕ → ℤ) :
    weightedCollisions n w ≤
      2^n * (∑ U ∈ cubeSets n, 2^(n-U.card)*deletionWeight (independentSets n w) U) := by
  rw [weightedCollisions, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  have hc := cubeSets_card_le hU
  have h := Nat.mul_le_mul_left (4^(n-U.card)) (collision_card_le_min n w U)
  have he : 4^(n-U.card)*2^U.card = 2^n*2^(n-U.card) := by
    have hexp : 2*(n-U.card)+U.card = n+(n-U.card) := by omega
    calc
      _ = 2^(2*(n-U.card)+U.card) := by rw [pow_add,pow_mul]; norm_num
      _ = _ := by rw [hexp,pow_add]
  calc
    _ ≤ 4^(n-U.card)*(2^U.card*deletionWeight (independentSets n w) U) := h
    _ = _ := by rw [← mul_assoc,he,mul_assoc]

/-- Global bound on the weighted restriction count using the independent family. -/
theorem independent_weighted_budget (n : ℕ) (w : ℕ → ℤ) :
    (independentSets n w).card * weightedCollisions n w ≤ 2^n*6^n := by
  have h := hereditary_finset_budget n (independentSets n w)
    (independent_subset_cube n w) (independent_down n w)
  calc
    _ ≤ (independentSets n w).card * (2^n *
        ∑ U ∈ cubeSets n, 2^(n-U.card)*deletionWeight (independentSets n w) U) :=
      Nat.mul_le_mul_left _ (weighted_collision_le_moment n w)
    _ = 2^n*((independentSets n w).card *
        ∑ U ∈ cubeSets n, 2^(n-U.card)*deletionWeight (independentSets n w) U) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem tagged_weighted_budget (n : ℕ) (w : ℕ → ℤ) :
    (taggedSupport n w).card * weightedCollisions n w ≤ 2^n*6^n := by
  exact (Nat.mul_le_mul_right _ (tagged_card_le_independent n w)).trans
    (independent_weighted_budget n w)

#print axioms mem_collisionPairs
#print axioms mem_relationPairs
#print axioms tagged_cancel_union
#print axioms outside_inj
#print axioms collision_card_le_deletion
#print axioms collision_card_le_min
#print axioms difference_mem_relation
#print axioms intersection_recovers
#print axioms weighted_collision_le_moment
#print axioms independent_weighted_budget
#print axioms tagged_weighted_budget
end Cube
end SmallLayer
