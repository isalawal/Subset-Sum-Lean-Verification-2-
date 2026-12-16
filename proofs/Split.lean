import Joint
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central

open SmallLayer.Cube Finset
open scoped Classical
namespace Stage48.Frontier

def signed (w : ℕ → ℤ) (F : Finset ℕ) (i : ℕ) := if i ∈ F then -w i else w i

theorem toggle (w : ℕ → ℤ) (F R X : Finset ℕ) (hx : X ⊆ R) :
    ∃ Y ⊆ R, sumWeight (signed w F) Y + sumWeight w (F ∩ R) = sumWeight w X := by
  let J := F ∩ R
  have hj : J ⊆ R := inter_subset_right
  refine ⟨(X \ J) ∪ (J \ X),union_subset (sdiff_subset.trans hx) (sdiff_subset.trans hj),?_⟩
  have hd : Disjoint (X \ J) (J \ X) :=
    disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi).2 (mem_sdiff.mp hi').1
  have h1 : sumWeight (signed w F) (X \ J) = sumWeight w (X \ J) := by
    apply sum_congr rfl
    intro i hi
    have hm := mem_sdiff.mp hi
    have hn : i ∉ F := fun h => hm.2 (mem_inter.mpr ⟨h,hx hm.1⟩)
    simp [signed,hn]
  have h2 : sumWeight (signed w F) (J \ X) = -sumWeight w (J \ X) := by
    unfold sumWeight
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hm := (mem_inter.mp (mem_sdiff.mp hi).1).1
    simp [signed,hm]
  have h3 : sumWeight w (J \ X) + sumWeight w X =
      sumWeight w (X \ J) + sumWeight w J := by
    unfold sumWeight
    rw [←sum_union disjoint_sdiff_self_left,←sum_union disjoint_sdiff_self_left]
    have h : (J \ X) ∪ X = (X \ J) ∪ J := by
      ext i
      simp only [mem_union,mem_sdiff]
      tauto
    rw [h]
  have h4 : sumWeight (signed w F) ((X \ J) ∪ (J \ X)) =
      sumWeight (signed w F) (X \ J) + sumWeight (signed w F) (J \ X) := sum_union hd
  rw [h4,h1,h2]
  change sumWeight w (X \ J) + -sumWeight w (J \ X) + sumWeight w J = _
  omega

theorem support_flip (w : ℕ → ℤ) (F R : Finset ℕ) :
    support w R = support (signed w F) R := by
  have le : ∀ v, support v R ≤ support (signed v F) R := by
    intro v
    let shift := fun z => z + sumWeight v (F ∩ R)
    have sub : R.powerset.image (sumWeight v) ⊆
        (R.powerset.image (sumWeight (signed v F))).image shift := by
      intro z hz
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨Y,hy,he⟩ := toggle v F R X (mem_powerset.mp hx)
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨Y,mem_powerset.mpr hy,rfl⟩,he⟩
    exact (card_le_card sub).trans card_image_le
  have h : signed (signed w F) F = w := by
    funext i
    by_cases hi : i ∈ F <;> simp [signed,hi]
  exact le_antisymm (le w) (by simpa [h] using le (signed w F))

theorem Zlower (m : ℕ) (w : ℕ → ℤ) (F : Finset ℕ) :
    2^m * (∑ U ∈ exactLayer (2*m) m, support w U) ≤
      averageNumerator (2*m) (signed w F) := by
  rw [mul_sum]
  have sub : exactLayer (2*m) m ⊆ cubeSets (2*m) :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  unfold averageNumerator
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro U hu
  rw [(mem_powersetCard.mp hu).2,show 2*m-m=m by omega,support_flip w F]

theorem central (m : ℕ) :
    2^(2*m) ≤ (2*m+1)*(exactLayer (2*m) m).card := by
  rw [exact_layer_card,pow_mul,show 2^2=4 by rfl]
  simpa only [Nat.centralBinom_eq_two_mul_choose] using
    (Nat.four_pow_le_two_mul_add_one_mul_centralBinom m)

theorem balanced_ratio (m : ℕ) : ∀ k : ℕ, k ≤ m →
    (2*m).choose (2*k) ≤ (2*k+1)*m.choose k^2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hr : 0 < m-k := by omega
    have h1 := Nat.choose_succ_right_eq (2*m) (2*k)
    have h2 := Nat.choose_succ_right_eq (2*m) (2*k+1)
    have h3 := Nat.choose_succ_right_eq m k
    rw [show 2*m-2*k=2*(m-k) by omega] at h1
    rw [show 2*m-(2*k+1)=2*(m-k)-1 by omega] at h2
    rw [show 2*(k+1)=2*k+1+1 by omega]
    apply le_of_mul_le_mul_right _ (show 0 < (2*k+1+1)*(2*k+1) by positivity)
    calc
      _ = (2*m).choose (2*k) * (2*(m-k)*(2*(m-k)-1)) := by
        rw [←mul_assoc,h2,mul_right_comm,h1,mul_assoc]
      _ ≤ ((2*k+1)*m.choose k^2) * (2*(m-k)*(2*(m-k))) :=
        Nat.mul_le_mul (ih (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = (2*k+1)*4*(m.choose k*(m-k))^2 := by ring
      _ = (2*k+1+1)*m.choose (k+1)^2*((2*k+1+1)*(2*k+1)) := by rw [←h3]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem balanced (m k : ℕ) (h : 2*k ≤ m) :
    (2*m).choose (2*k) ≤ (m+1)*m.choose k^2 :=
  (balanced_ratio m k (by omega)).trans (Nat.mul_le_mul_right _ (by omega))


def opposite (m : ℕ) (A : Finset ℕ) := range (2*m) \ A

theorem opposite_mem (m : ℕ) {A : Finset ℕ} (ha : A ∈ exactLayer (2*m) m) :
    opposite m A ∈ exactLayer (2*m) m := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  apply mem_powersetCard.mpr
  exact ⟨sdiff_subset,by rw [opposite,Finset.card_sdiff_of_subset hs,card_range,hc]; omega⟩

theorem opposite_twice (m : ℕ) {A : Finset ℕ} (ha : A ∈ exactLayer (2*m) m) :
    opposite m (opposite m A) = A := by
  ext i
  have hi : i ∈ A → i ∈ range (2*m) := fun h => (mem_powersetCard.mp ha).1 h
  simp only [opposite,mem_sdiff]
  tauto

theorem sum_opposite (m : ℕ) (w : ℕ → ℤ) :
    (∑ A ∈ exactLayer (2*m) m, support w (opposite m A)) =
      ∑ A ∈ exactLayer (2*m) m, support w A := by
  apply Finset.sum_bij (fun A _ => opposite m A)
  · exact fun _ h => opposite_mem m h
  · intro A ha B hb h
    exact (opposite_twice m ha).symm.trans ((congrArg (opposite m) h).trans (opposite_twice m hb))
  · exact fun A ha => ⟨opposite m A,opposite_mem m ha,opposite_twice m ha⟩
  · exact fun _ _ => rfl

def choices (m k : ℕ) (A : Finset ℕ) :=
  ((A.powersetCard k) ×ˢ ((opposite m A).powersetCard k)).image (fun p => p.1 ∪ p.2)

theorem choices_card (m k : ℕ) {A : Finset ℕ} (ha : A ∈ exactLayer (2*m) m) :
    (choices m k A).card = m.choose k^2 := by
  have hi : Set.InjOn (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2)
      (↑(A.powersetCard k ×ˢ (opposite m A).powersetCard k) : Set (Finset ℕ × Finset ℕ)) := by
    intro p hp q hq he
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨hl',hr'⟩ := mem_product.mp hq
    have hp1 := (mem_powersetCard.mp hl).1
    have hp2 := (mem_powersetCard.mp hr).1
    have hq1 := (mem_powersetCard.mp hl').1
    have hq2 := (mem_powersetCard.mp hr').1
    change p.1 ∪ p.2 = q.1 ∪ q.2 at he
    apply Prod.ext <;> ext i <;>
      have ht : i ∈ p.1 ∪ p.2 ↔ i ∈ q.1 ∪ q.2 := by rw [he]
    all_goals
      have h1 : i ∈ p.1 → i ∈ A := fun h => hp1 h
      have h2 : i ∈ p.2 → i ∉ A := fun h => (mem_sdiff.mp (hp2 h)).2
      have h3 : i ∈ q.1 → i ∈ A := fun h => hq1 h
      have h4 : i ∈ q.2 → i ∉ A := fun h => (mem_sdiff.mp (hq2 h)).2
      simp only [mem_union] at ht
      clear * - ht h1 h2 h3 h4
      tauto
  rw [choices,card_image_of_injOn hi,card_product,card_powersetCard,card_powersetCard,
    (mem_powersetCard.mp ha).2,(mem_powersetCard.mp (opposite_mem m ha)).2,sq]

theorem choices_sub (m k : ℕ) {A : Finset ℕ} (ha : A ∈ exactLayer (2*m) m) :
    choices m k A ⊆ exactLayer (2*m) (2*k) := by
  intro U hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  obtain ⟨hp1,hc1⟩ := mem_powersetCard.mp hl
  obtain ⟨hp2,hc2⟩ := mem_powersetCard.mp hr
  have hd : Disjoint p.1 p.2 := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hp2 h2)).2 (hp1 h1)
  apply mem_powersetCard.mpr
  exact ⟨union_subset (hp1.trans (mem_powersetCard.mp ha).1) (hp2.trans sdiff_subset),
    by rw [card_union_of_disjoint hd,hc1,hc2,two_mul]⟩

#print axioms Stage48.Frontier.support_flip
#print axioms Stage48.Frontier.Zlower
#print axioms Stage48.Frontier.central
#print axioms Stage48.Frontier.balanced
#print axioms Stage48.Frontier.sum_opposite
#print axioms Stage48.Frontier.choices_card
#print axioms Stage48.Frontier.choices_sub
end Stage48.Frontier
