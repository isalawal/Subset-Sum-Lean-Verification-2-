import CollisionBridge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

/-! Stage 5B draft: exact finite weighted collision identity.
No probability, asymptotic estimates, or new assumptions. Not locally compiled. -/
open scoped BigOperators
namespace SmallLayer
namespace Cube

/-- With prescribed disjoint differences, the common intersection is the only choice. -/
theorem relation_fibre_card (U : Finset ℕ) (w : ℕ → ℤ) (R : MaskPair)
    (hR : R ∈ relationPairs U w) :
    ((collisionPairs U w).filter (fun P => differencePair P = R)).card =
      2^((U \ (R.1 ∪ R.2)).card) := by
  classical
  let F := (collisionPairs U w).filter (fun P => differencePair P = R)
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
  have him : F.image g = (U \ (R.1 ∪ R.2)).powerset := by
    ext C
    constructor
    · intro hC
      obtain ⟨P,hP,hPC⟩ := Finset.mem_image.mp hC
      obtain ⟨hP',he⟩ := Finset.mem_filter.mp (show P ∈ F from hP)
      obtain ⟨hX,hY,_⟩ := mem_collisionPairs.mp hP'
      apply Finset.mem_powerset.mpr
      intro i hi
      rw [← hPC] at hi
      change i ∈ P.1 ∩ P.2 at hi
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hi
      rw [← he]
      exact Finset.mem_sdiff.mpr ⟨hX hx, by
        change i ∉ (P.1 \ P.2) ∪ (P.2 \ P.1)
        simp [Finset.mem_union, Finset.mem_sdiff, hx, hy]⟩
    · intro hC
      have hCs := Finset.mem_powerset.mp hC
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
      exact Finset.mem_image.mpr ⟨P,Finset.mem_filter.mpr ⟨hp,hdiff⟩,hPC⟩
  change F.card = _
  rw [← Finset.card_image_of_injOn hi, him, Finset.card_powerset]

/-- Exact ordered collision spectrum within each restriction. -/
theorem collision_relation_count (U : Finset ℕ) (w : ℕ → ℤ) :
    (collisionPairs U w).card =
      ∑ R ∈ relationPairs U w, 2^((U \ (R.1 ∪ R.2)).card) := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := collisionPairs U w)
    (t := relationPairs U w) (g := differencePair)
    (fun P hP => difference_mem_relation U w P hP) (fun _ => (1 : ℕ))
  have he : (∑ R ∈ relationPairs U w, ∑ _P ∈ (collisionPairs U w).filter
      (fun P => differencePair P = R), (1 : ℕ)) =
      ∑ R ∈ relationPairs U w, 2^((U \ (R.1 ∪ R.2)).card) := by
    apply Finset.sum_congr rfl
    intro R hR
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using relation_fibre_card U w R hR
  rw [he] at h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h.symm

/-- Weighted supersets of a fixed required set: a free coordinate contributes 2+1. -/
theorem weighted_supersets : ∀ n : ℕ, ∀ D ∈ cubeSets n,
    (∑ U ∈ cubeSets n, if D ⊆ U then 2^(n-U.card) else 0) = 3^(n-D.card) := by
  classical
  intro n
  induction n with
  | zero =>
      intro D hD
      have hc : cubeSets 0 = {∅} := by simp [cubeSets]
      rw [hc, Finset.mem_singleton] at hD
      subst D
      rw [hc, Finset.sum_singleton]
      simp
  | succ n ih =>
      intro D hD
      rw [sum_cubeSets_succ]
      rw [cubeSets_succ, Finset.mem_union] at hD
      rcases hD with hD | hD
      · have hDn := cubeSets_not_mem hD
        have hDcard := cubeSets_card_le hD
        have hlo : (∑ U ∈ cubeSets n, if D ⊆ U then 2^(n+1-U.card) else 0) =
            2 * ∑ U ∈ cubeSets n, if D ⊆ U then 2^(n-U.card) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro U hU
          have hc := cubeSets_card_le hU
          have he : n+1-U.card = (n-U.card)+1 := by omega
          by_cases hh : D ⊆ U <;> simp [hh,he,pow_succ,mul_comm]
        have hup : (∑ U ∈ cubeSets n, if D ⊆ insert n U then 2^(n+1-(insert n U).card) else 0) =
            ∑ U ∈ cubeSets n, if D ⊆ U then 2^(n-U.card) else 0 := by
          apply Finset.sum_congr rfl
          intro U hU
          have hc : (insert n U).card = U.card+1 := Finset.card_insert_of_not_mem (cubeSets_not_mem hU)
          have hs : D ⊆ insert n U ↔ D ⊆ U := by
            constructor
            · intro h i hi
              rcases Finset.mem_insert.mp (h hi) with he | he
              · exact False.elim (hDn (he ▸ hi))
              · exact he
            · intro h i hi; exact Finset.mem_insert_of_mem (h hi)
          have hx : n+1-(insert n U).card = n-U.card := by rw [hc]; omega
          simp only [hx,hs]
        rw [hlo,hup,ih D hD]
        have he : n+1-D.card = (n-D.card)+1 := by omega
        rw [he,pow_succ]
        ring
      · obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hD
        have hEn := cubeSets_not_mem hE
        have hlo : (∑ U ∈ cubeSets n, if insert n E ⊆ U then 2^(n+1-U.card) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro U hU
          have hn : ¬ insert n E ⊆ U := fun h => cubeSets_not_mem hU (h (Finset.mem_insert_self n E))
          simp [hn]
        have hup : (∑ U ∈ cubeSets n, if insert n E ⊆ insert n U then 2^(n+1-(insert n U).card) else 0) =
            ∑ U ∈ cubeSets n, if E ⊆ U then 2^(n-U.card) else 0 := by
          apply Finset.sum_congr rfl
          intro U hU
          have hc : (insert n U).card = U.card+1 := Finset.card_insert_of_not_mem (cubeSets_not_mem hU)
          have hs : insert n E ⊆ insert n U ↔ E ⊆ U := by
            constructor
            · intro h i hi
              rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hi)) with he | he
              · exact False.elim (hEn (he ▸ hi))
              · exact he
            · intro h i hi
              rcases Finset.mem_insert.mp hi with he | he
              · subst i; exact Finset.mem_insert_self n U
              · exact Finset.mem_insert_of_mem (h he)
          have hx : n+1-(insert n U).card = n-U.card := by rw [hc]; omega
          simp only [hx,hs]
        rw [hlo,hup,zero_add,ih E hE,Finset.card_insert_of_not_mem hEn]
        have hx : n+1-(E.card+1) = n-E.card := by omega
        rw [hx]

/-- Six-state weighted restriction identity for a fixed difference support. -/
theorem weighted_extension (n : ℕ) (D : Finset ℕ) (hD : D ∈ cubeSets n) :
    (∑ U ∈ cubeSets n, if D ⊆ U then 4^(n-U.card)*2^((U \ D).card) else 0) =
      6^(n-D.card) := by
  classical
  have he : (∑ U ∈ cubeSets n, if D ⊆ U then 4^(n-U.card)*2^((U \ D).card) else 0) =
      2^(n-D.card) * ∑ U ∈ cubeSets n, if D ⊆ U then 2^(n-U.card) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hU
    by_cases h : D ⊆ U
    · have huc := cubeSets_card_le hU
      have hdu := Finset.card_le_card h
      have hcd : (U \ D).card = U.card-D.card := Finset.card_sdiff h
      have hexp : 2*(n-U.card)+(U.card-D.card) = (n-D.card)+(n-U.card) := by omega
      simp only [if_pos h, hcd]
      calc
        4^(n-U.card)*2^(U.card-D.card) = 2^(2*(n-U.card)+(U.card-D.card)) := by
          rw [pow_add,pow_mul]; norm_num
        _ = 2^(n-D.card)*2^(n-U.card) := by rw [hexp,pow_add]
    · simp [h]
  rw [he, weighted_supersets n D hD, ← mul_pow]
  norm_num

/-- Relations in a restriction are exactly the global relations supported inside it. -/
theorem relation_restrict (n : ℕ) (w : ℕ → ℤ) (U : Finset ℕ) (hU : U ∈ cubeSets n) :
    relationPairs U w = (relationPairs (Finset.range n) w).filter
      (fun R => R.1 ∪ R.2 ⊆ U) := by
  classical
  have hUr : U ⊆ Finset.range n := Finset.mem_powerset.mp hU
  ext R
  simp only [Finset.mem_filter,mem_relationPairs]
  constructor
  · rintro ⟨ha,hb,he,hd⟩
    exact ⟨⟨ha.trans hUr,hb.trans hUr,he,hd⟩,Finset.union_subset ha hb⟩
  · rintro ⟨⟨_,_,he,hd⟩,hs⟩
    exact ⟨fun i hi => hs (Finset.mem_union.mpr (Or.inl hi)),
      fun i hi => hs (Finset.mem_union.mpr (Or.inr hi)),he,hd⟩

/-- Integer numerator of the balanced collision polynomial at 1/36, denominator 6^n. -/
noncomputable def spectralNumerator (n : ℕ) (w : ℕ → ℤ) : ℕ :=
  ∑ R ∈ relationPairs (Finset.range n) w, 6^(n-(R.1 ∪ R.2).card)

theorem weighted_collision_identity (n : ℕ) (w : ℕ → ℤ) :
    weightedCollisions n w = spectralNumerator n w := by
  classical
  unfold weightedCollisions
  let Rels := relationPairs (Finset.range n) w
  have he : (∑ U ∈ cubeSets n, 4^(n-U.card)*(collisionPairs U w).card) =
      ∑ U ∈ cubeSets n, ∑ R ∈ Rels,
        if R.1 ∪ R.2 ⊆ U then 4^(n-U.card)*2^((U \ (R.1 ∪ R.2)).card) else 0 := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [collision_relation_count U w, relation_restrict n w U hU, Finset.mul_sum]
    change (∑ R ∈ Rels.filter (fun R => R.1 ∪ R.2 ⊆ U),
      4^(n-U.card)*2^((U \ (R.1 ∪ R.2)).card)) = _
    rw [Finset.sum_filter]
  rw [he, Finset.sum_comm]
  unfold spectralNumerator
  apply Finset.sum_congr rfl
  intro R hR
  obtain ⟨ha,hb,_,_⟩ := mem_relationPairs.mp hR
  exact weighted_extension n _ (Finset.mem_powerset.mpr (Finset.union_subset ha hb))

/-- Stage 5 endpoint, stronger with the independent family than with tagged support. -/
theorem independent_spectral_budget (n : ℕ) (w : ℕ → ℤ) :
    (independentSets n w).card * spectralNumerator n w ≤ 2^n*6^n := by
  rw [← weighted_collision_identity]
  exact independent_weighted_budget n w

theorem tagged_spectral_budget (n : ℕ) (w : ℕ → ℤ) :
    (taggedSupport n w).card * spectralNumerator n w ≤ 2^n*6^n := by
  rw [← weighted_collision_identity]
  exact tagged_weighted_budget n w

#print axioms relation_fibre_card
#print axioms collision_relation_count
#print axioms weighted_supersets
#print axioms weighted_extension
#print axioms relation_restrict
#print axioms weighted_collision_identity
#print axioms independent_spectral_budget
#print axioms tagged_spectral_budget
end Cube
end SmallLayer
