import SpectrumBridge
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Stage 6A: exact fixed-layer collision count and binomial transfer.
Draft for external Lean 4.19.0 / Mathlib v4.19.0 verification. -/
open scoped BigOperators
namespace SmallLayer
namespace Cube

noncomputable def layerPairs (U : Finset ℕ) (w : ℕ → ℤ) (k : ℕ) : Finset MaskPair :=
  (collisionPairs U w).filter (fun P => P.1.card = k)

noncomputable def layerRelations (U : Finset ℕ) (w : ℕ → ℤ) (k : ℕ) : Finset MaskPair :=
  (relationPairs U w).filter (fun R => R.1.card ≤ k)

def exactLayer (n k : ℕ) : Finset (Finset ℕ) := (Finset.range n).powersetCard k

def layerSupport (n k : ℕ) (w : ℕ → ℤ) : Finset ℤ := (exactLayer n k).image (sumWeight w)

theorem layer_difference_mem (U : Finset ℕ) (w : ℕ → ℤ) (k : ℕ) (P : MaskPair)
    (hP : P ∈ layerPairs U w k) : differencePair P ∈ layerRelations U w k := by
  obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hP
  apply Finset.mem_filter.mpr
  refine ⟨difference_mem_relation U w P hp, ?_⟩
  change (P.1 \ P.2).card ≤ k
  rw [← hk]
  exact Finset.card_le_card (fun i hi => (Finset.mem_sdiff.mp hi).1)

theorem layer_relation_fibre_card (U : Finset ℕ) (w : ℕ → ℤ) (k : ℕ) (R : MaskPair)
    (hR : R ∈ layerRelations U w k) :
    ((layerPairs U w k).filter (fun P => differencePair P = R)).card =
      ((U \ (R.1 ∪ R.2)).card).choose (k-R.1.card) := by
  classical
  obtain ⟨hR,hr⟩ := Finset.mem_filter.mp hR
  let F := (layerPairs U w k).filter (fun P => differencePair P = R)
  let g : MaskPair → Finset ℕ := fun P => P.1 ∩ P.2
  have hi : Set.InjOn g (↑F : Set MaskPair) := by
    intro P hP Q hQ he
    have hp : differencePair P = R := (Finset.mem_filter.mp (show P ∈ F from hP)).2
    have hq : differencePair Q = R := (Finset.mem_filter.mp (show Q ∈ F from hQ)).2
    have h1 := congrArg Prod.fst (hp.trans hq.symm)
    have h2 := congrArg Prod.snd (hp.trans hq.symm)
    change P.1 \ P.2 = Q.1 \ Q.2 at h1
    change P.2 \ P.1 = Q.2 \ Q.1 at h2
    change P.1 ∩ P.2 = Q.1 ∩ Q.2 at he
    apply Prod.ext
    · calc
        P.1 = (P.1 \ P.2) ∪ (P.1 ∩ P.2) := (intersection_recovers P).1.symm
        _ = (Q.1 \ Q.2) ∪ (Q.1 ∩ Q.2) := by rw [h1,he]
        _ = Q.1 := (intersection_recovers Q).1
    · calc
        P.2 = (P.2 \ P.1) ∪ (P.1 ∩ P.2) := (intersection_recovers P).2.symm
        _ = (Q.2 \ Q.1) ∪ (Q.1 ∩ Q.2) := by rw [h2,he]
        _ = Q.2 := (intersection_recovers Q).2
  have him : F.image g = (U \ (R.1 ∪ R.2)).powersetCard (k-R.1.card) := by
    ext C
    constructor
    · intro hC
      obtain ⟨P,hP,hPC⟩ := Finset.mem_image.mp hC
      obtain ⟨hP',he⟩ := Finset.mem_filter.mp (show P ∈ F from hP)
      obtain ⟨hP',hk⟩ := Finset.mem_filter.mp hP'
      obtain ⟨hX,hY,_⟩ := mem_collisionPairs.mp hP'
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro i hi
        rw [← hPC] at hi
        change i ∈ P.1 ∩ P.2 at hi
        obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hi
        rw [← he]
        exact Finset.mem_sdiff.mpr ⟨hX hx, by
          change i ∉ (P.1 \ P.2) ∪ (P.2 \ P.1)
          simp [Finset.mem_union, Finset.mem_sdiff, hx, hy]⟩
      · have hsub : P.1 ∩ P.2 ⊆ P.1 := fun i hi => (Finset.mem_inter.mp hi).1
        have hdiff : P.1 \ (P.1 ∩ P.2) = P.1 \ P.2 := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hc := Finset.card_sdiff hsub
        rw [hdiff] at hc
        have hA := congrArg Prod.fst he
        change P.1 \ P.2 = R.1 at hA
        rw [hA, hk] at hc
        have hle := Finset.card_le_card hsub
        change g P = C at hPC
        change P.1 ∩ P.2 = C at hPC
        rw [hPC] at hc hle
        omega
    · intro hC
      obtain ⟨hCs,hCcard⟩ := Finset.mem_powersetCard.mp hC
      obtain ⟨ha,hb,he,hd⟩ := mem_relationPairs.mp hR
      let P : MaskPair := (R.1 ∪ C,R.2 ∪ C)
      have hC1 : Disjoint R.1 C := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact (Finset.mem_sdiff.mp (hCs hj)).2 (Finset.mem_union.mpr (Or.inl hi))
      have hC2 : Disjoint R.2 C := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact (Finset.mem_sdiff.mp (hCs hj)).2 (Finset.mem_union.mpr (Or.inr hi))
      have hPC : g P = C := by
        ext i
        have h0 : i ∈ R.1 → i ∉ R.2 := fun hi hj => Finset.disjoint_left.mp hd hi hj
        change i ∈ (R.1 ∪ C) ∩ (R.2 ∪ C) ↔ i ∈ C
        simp only [Finset.mem_union, Finset.mem_inter]
        tauto
      have hdiff : differencePair P = R := by
        apply Prod.ext
        · ext i
          have h0 : i ∈ R.1 → i ∉ R.2 := fun hi hj => Finset.disjoint_left.mp hd hi hj
          have h1 : i ∈ R.1 → i ∉ C := fun hi hj => Finset.disjoint_left.mp hC1 hi hj
          have h2 : i ∈ R.2 → i ∉ C := fun hi hj => Finset.disjoint_left.mp hC2 hi hj
          change i ∈ (R.1 ∪ C) \ (R.2 ∪ C) ↔ i ∈ R.1
          simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
        · ext i
          have h0 : i ∈ R.1 → i ∉ R.2 := fun hi hj => Finset.disjoint_left.mp hd hi hj
          have h1 : i ∈ R.1 → i ∉ C := fun hi hj => Finset.disjoint_left.mp hC1 hi hj
          have h2 : i ∈ R.2 → i ∉ C := fun hi hj => Finset.disjoint_left.mp hC2 hi hj
          change i ∈ (R.2 ∪ C) \ (R.1 ∪ C) ↔ i ∈ R.2
          simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have ht : tagged w P.1 = tagged w P.2 := by
        have hc := congrArg Prod.fst he
        have hs := congrArg Prod.snd he
        change tagged w (R.1 ∪ C) = tagged w (R.2 ∪ C)
        rw [tagged_union w _ _ hC1, tagged_union w _ _ hC2]
        change R.1.card = R.2.card at hc
        change sumWeight w R.1 = sumWeight w R.2 at hs
        rw [hc,hs]
      have hsub : C ⊆ U := fun i hi => (Finset.mem_sdiff.mp (hCs hi)).1
      have hp : P ∈ collisionPairs U w := mem_collisionPairs.mpr
        ⟨Finset.union_subset ha hsub,Finset.union_subset hb hsub,ht⟩
      have hk : P.1.card = k := by
        change (R.1 ∪ C).card = k
        rw [Finset.card_union_of_disjoint hC1,hCcard]
        omega
      exact Finset.mem_image.mpr ⟨P,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,hk⟩,hdiff⟩,hPC⟩
  change F.card = _
  rw [← Finset.card_image_of_injOn hi, him, Finset.card_powersetCard]


theorem layer_relation_count (U : Finset ℕ) (w : ℕ → ℤ) (k : ℕ) :
    (layerPairs U w k).card =
      ∑ R ∈ layerRelations U w k, ((U \ (R.1 ∪ R.2)).card).choose (k-R.1.card) := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := layerPairs U w k)
    (t := layerRelations U w k) (g := differencePair)
    (fun P hP => layer_difference_mem U w k P hP) (fun _ => (1 : ℕ))
  have he : (∑ R ∈ layerRelations U w k, ∑ _P ∈ (layerPairs U w k).filter
      (fun P => differencePair P = R), (1 : ℕ)) =
      ∑ R ∈ layerRelations U w k, ((U \ (R.1 ∪ R.2)).card).choose (k-R.1.card) := by
    apply Finset.sum_congr rfl
    intro R hR
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using layer_relation_fibre_card U w k R hR
  rw [he] at h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h.symm

/-- One-step monotonicity in the upper binomial index. -/
theorem choose_upper_step (n k : ℕ) : n.choose k ≤ (n+1).choose k := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.choose_succ_succ']; omega

/-- Count masks containing one specified coordinate. -/
theorem choose_incidence (n k : ℕ) :
    (n+1)*n.choose k = (k+1)*(n+1).choose (k+1) := by
  have h := Nat.choose_succ_right_eq n k
  rw [Nat.choose_succ_succ]
  by_cases hk : k ≤ n
  · have he : (n-k)+(k+1) = n+1 := by omega
    calc
      (n+1)*n.choose k = ((n-k)+(k+1))*n.choose k := by rw [he]
      _ = (k+1)*(n.choose k+n.choose (k+1)) := by
        have h' : (k+1)*n.choose (k+1) = (n-k)*n.choose k := by simpa [mul_comm] using h
        rw [mul_add, h']; ring
  · have h1 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : n.choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1,h2]

/-- Fix one selected and one unselected coordinate; lose at least a factor 36. -/
theorem choose_sparse_step (n k : ℕ) (h : 36*(k+1) ≤ n+2) :
    36*n.choose k ≤ (n+2).choose (k+1) := by
  have h1 := Nat.mul_le_mul_left 36 (choose_upper_step n k)
  have h2 := Nat.mul_le_mul_right ((n+1).choose k) h
  have he := choose_incidence (n+1) k
  have hh : (k+1)*(36*((n+1).choose k)) ≤ (k+1)*((n+2).choose (k+1)) := by
    calc
      _ = (36*(k+1))*((n+1).choose k) := by ring
      _ ≤ (n+2)*((n+1).choose k) := h2
      _ = _ := he
  have h3 : 36*((n+1).choose k) ≤ (n+2).choose (k+1) := by
    by_contra hn
    have ht : (n+2).choose (k+1) < 36*((n+1).choose k) := by omega
    have hx := Nat.mul_lt_mul_of_pos_left ht (show 0 < k+1 by omega)
    omega
  exact h1.trans h3

/-- Denominator-free swap probability bound at k/n ≤ 1/36. -/
theorem choose_sparse_relation (n k r : ℕ) (hk : 36*k ≤ n) (hr : r ≤ k) :
    36^r*(n-2*r).choose (k-r) ≤ n.choose k := by
  induction r generalizing n k with
  | zero => simp
  | succ r ih =>
      have hn : 2 ≤ n := by omega
      have hp : 1 ≤ k := by omega
      have hsub : 36*(k-1) ≤ n-2 := by omega
      have hrec := ih (n-2) (k-1) hsub (by omega)
      have hs := choose_sparse_step (n-2) (k-1) (by omega)
      have he1 : n-2*(r+1) = n-2-2*r := by omega
      have he2 : k-(r+1) = k-1-r := by omega
      have he3 : n-2+2 = n := by omega
      have he4 : k-1+1 = k := by omega
      rw [he3,he4] at hs
      rw [he1,he2,pow_succ]
      calc
        _ = 36*(36^r*(n-2-2*r).choose (k-1-r)) := by ring
        _ ≤ 36*(n-2).choose (k-1) := Nat.mul_le_mul_left _ hrec
        _ ≤ _ := hs

/-- Relate one fixed-layer fiber to its exact six-state spectrum weight. -/
theorem layer_term_le_spectral (n k : ℕ) (w : ℕ → ℤ) (hk : 36*k ≤ n)
    (R : MaskPair) (hR : R ∈ layerRelations (Finset.range n) w k) :
    6^n * ((Finset.range n \ (R.1 ∪ R.2)).card).choose (k-R.1.card) ≤
      n.choose k * 6^(n-(R.1 ∪ R.2).card) := by
  obtain ⟨hR,hr⟩ := Finset.mem_filter.mp hR
  obtain ⟨ha,hb,ht,hd⟩ := mem_relationPairs.mp hR
  have hc : R.1.card = R.2.card := congrArg Prod.fst ht
  have hu : R.1 ∪ R.2 ⊆ Finset.range n := Finset.union_subset ha hb
  have huc : (R.1 ∪ R.2).card ≤ n := by simpa using Finset.card_le_card hu
  have hD : (R.1 ∪ R.2).card = 2*R.1.card := by
    rw [Finset.card_union_of_disjoint hd]; omega
  have hC := Finset.card_sdiff hu
  rw [Finset.card_range,hD] at hC
  have hpow : (6:ℕ)^n = 6^(n-2*R.1.card)*36^R.1.card := by
    have he : n-2*R.1.card+2*R.1.card = n := by omega
    calc
      _ = 6^(n-2*R.1.card+2*R.1.card) := by rw [he]
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [hC,hD,hpow]
  calc
    _ = 6^(n-2*R.1.card)*(36^R.1.card*(n-2*R.1.card).choose (k-R.1.card)) := by ring
    _ ≤ 6^(n-2*R.1.card)*n.choose k := Nat.mul_le_mul_left _ (choose_sparse_relation n k _ hk hr)
    _ = _ := by ring

/-- Fixed-layer energy is bounded by the same spectrum. -/
theorem layer_spectral_transfer (n k : ℕ) (w : ℕ → ℤ) (hk : 36*k ≤ n) :
    6^n * (layerPairs (Finset.range n) w k).card ≤ n.choose k * spectralNumerator n w := by
  classical
  rw [layer_relation_count, Finset.mul_sum, spectralNumerator, Finset.mul_sum]
  calc
    _ ≤ ∑ R ∈ layerRelations (Finset.range n) w k,
      n.choose k * 6^(n-(R.1 ∪ R.2).card) := by
        apply Finset.sum_le_sum
        intro R hR
        exact layer_term_le_spectral n k w hk R hR
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro R hR hn; exact Nat.zero_le _

#print axioms layer_difference_mem
#print axioms layer_relation_fibre_card
#print axioms layer_relation_count
#print axioms choose_upper_step
#print axioms choose_incidence
#print axioms choose_sparse_step
#print axioms choose_sparse_relation
#print axioms layer_term_le_spectral
#print axioms layer_spectral_transfer
end Cube
end SmallLayer
