import Hit
namespace Stage48.Join
open Stage48.Frontier Stage48.Bounds SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
set_option maxHeartbeats 2400000

variable {w : ℕ → ℤ} {m n k P L q : ℕ} {A : Finset ℕ}

def separate (m k : ℕ) (w : ℕ → ℤ) (P : ℕ) : Prop :=
  ∀ R ∈ exactLayer (2*m) (4*k), ∀ X ⊆ R, ∀ Y ⊆ R,
    sumWeight w X % (P:ℤ) = sumWeight w Y % (P:ℤ) → sumWeight w X = sumWeight w Y

def reduce (w : ℕ → ℤ) (F : Finset ℕ) (P : ℕ) (i : ℕ) : ℤ :=
  signed (fun j => w j % (P:ℤ)) F i

theorem restore (F : Finset ℕ) (R X Y : Finset ℕ) (hX : X ⊆ R) (hY : Y ⊆ R)
    (hR : R ∈ exactLayer (2*m) (4*k)) (hs : separate m k w P)
    (he : sumWeight (reduce w F P) X = sumWeight (reduce w F P) Y) :
    sumWeight (signed w F) X = sumWeight (signed w F) Y := by
  have eq (Z : Finset ℕ) : sumWeight (signed w F) Z % (P:ℤ) =
      sumWeight (reduce w F P) Z % (P:ℤ) := by
    unfold sumWeight
    rw [sum_int_mod Z _ (signed w F),sum_int_mod Z _ (reduce w F P)]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ F
    · simp only [reduce,signed,if_pos h,Int.neg_emod_eq_sub_emod,Int.sub_emod_emod]
    · simp [reduce,signed,h]
  have inv : signed (signed w F) F = w := by
    funext i
    by_cases h : i ∈ F <;> simp [signed,h]
  obtain ⟨U,hu,hux⟩ := toggle (signed w F) F R X hX
  obtain ⟨V,hv,hvy⟩ := toggle (signed w F) F R Y hY
  rw [inv] at hux hvy
  have e : sumWeight (signed w F) X % (P:ℤ) = sumWeight (signed w F) Y % (P:ℤ) := by
    rw [eq X,eq Y,he]
  have d : sumWeight w U % (P:ℤ) = sumWeight w V % (P:ℤ) := by
    rw [eq_sub_of_add_eq hux,eq_sub_of_add_eq hvy,
      Int.sub_emod,Int.sub_emod _ (sumWeight (signed w F) _),e]
  have := hs R hR U hu V hv d
  omega

theorem refinement (F : Finset ℕ) (ha : A ∈ exactLayer (2*m) m) (hk : 196*k ≤ m)
    (hs : separate m k w P) (X : Finset ℕ) (hx : X ∈ choices m k A)
    (Y : Finset ℕ) (hy : Y ∈ choices m k A)
    (he : sumWeight (reduce w F P) X = sumWeight (reduce w F P) Y) :
    sumWeight (signed w F) X = sumWeight (signed w F) Y := by
  obtain ⟨xa,xb⟩ := mem_powersetCard.mp (choices_sub m k ha hx)
  obtain ⟨ya,yb⟩ := mem_powersetCard.mp (choices_sub m k ha hy)
  have hxy : (X ∪ Y).card ≤ 4*k := (card_union_le X Y).trans (by omega)
  obtain ⟨R,hu,hv,hr⟩ := exists_subsuperset_card_eq (union_subset xa ya) hxy (by rw [card_range]; omega)
  exact restore F R X Y (subset_union_left.trans hu) (subset_union_right.trans hu)
    (mem_powersetCard.mpr ⟨hv,hr⟩) hs he

#print axioms restore
#print axioms refinement
end Stage48.Join

namespace Stage48.Join
open Stage48.Frontier SmallLayer.Cube SubsetSumAudit Finset
open scoped Classical
set_option maxHeartbeats 2600000
variable {w : ℕ → ℤ} {m n k P L q B : ℕ} {A : Finset ℕ}

/-- A deliberately loose 4^(4k) factor buys simultaneous validity for
    all sign vectors. No union over the exponentially many signings. -/
theorem bad_primary (hl : 20 ≤ L)
    (hw : ∀ X ⊆ range (2*m), ∀ Y ⊆ range (2*m),
        (sumWeight w X - sumWeight w Y).natAbs < 2^B) :
    let T := highPrimes (2^L)
    2^L * (T.filter (fun p => ¬separate m k w p)).card ≤
      (2*m).choose (4*k) * (2^(4*k) * (2^(4*k) * (3*B*T.card))) := by
  intro T
  let badXY := fun X Y => T.filter (fun p : ℕ =>
    sumWeight w X ≠ sumWeight w Y ∧ sumWeight w X % (p:ℤ) = sumWeight w Y % (p:ℤ))
  let U := fun R : Finset ℕ => R.powerset.biUnion (fun X => R.powerset.biUnion (badXY X))
  have sub : T.filter (fun p => ¬separate m k w p) ⊆ (exactLayer (2*m) (4*k)).biUnion U := by
    intro p hp
    obtain ⟨ht,h⟩ := mem_filter.mp hp
    unfold separate at h
    push_neg at h
    obtain ⟨R,hr,X,hx,Y,hy,he,hn⟩ := h
    exact mem_biUnion.mpr ⟨R,hr,mem_biUnion.mpr ⟨X,mem_powerset.mpr hx,
      mem_biUnion.mpr ⟨Y,mem_powerset.mpr hy,mem_filter.mpr ⟨ht,hn,he⟩⟩⟩⟩
  have pair (X Y : Finset ℕ) (hx : X ⊆ range (2*m)) (hy : Y ⊆ range (2*m)) :
      2^L * (badXY X Y).card ≤ 3*B*T.card := by
    by_cases h : sumWeight w X = sumWeight w Y
    · simp [badXY,h]
    exact le_trans (Nat.mul_le_mul_left _ (card_le_card (fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩)))
      (dyadic_collision hl _ _ h (hw X hx Y hy))
  have bound (R : Finset ℕ) (hr : R ∈ exactLayer (2*m) (4*k)) :
      2^L * (U R).card ≤ 2^(4*k)*(2^(4*k)*(3*B*T.card)) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hr
    have card : R.powerset.card = 2^(4*k) := by rw [card_powerset,hc]
    unfold U
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mul_sum]
    apply le_trans (b := ∑ _ ∈ R.powerset, 2^(4*k)*(3*B*T.card)) _ (by simp [card])
    apply sum_le_sum
    intro X hx
    apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
    rw [mul_sum]
    apply le_trans (b := ∑ _ ∈ R.powerset, 3*B*T.card) _ (by simp [card])
    exact sum_le_sum (fun Y hy => pair X Y ((mem_powerset.mp hx).trans hs) ((mem_powerset.mp hy).trans hs))
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
  rw [mul_sum]
  exact (sum_le_sum bound).trans_eq (by simp [exact_layer_card])

theorem full_miss (F : Finset ℕ) (hn : 32 ≤ n) (hm : 2*m < n)
    (ha : A ∈ exactLayer (2*m) m) (hk : 196*k ≤ m) (hg : A ∉ bad n m w)
    (hq : 2^m ≤ q * max (support w A) (support w (opposite m A)))
    (hs : separate m k w P) (hl : 20 ≤ L) (hb : 2^L ≤ m.choose k^2)
    (hp : P ≤ 2^(3*n/5+1)) (hp0 : 0 < P) :
    2^(n^6) * (pairs L - residues L (keys m k A (reduce w F P)))^(n^12*q)
      ≤ (pairs L)^(n^12*q) := by
  apply miss L n q _ hl
  apply hit F _ hn hm ha hk hg hq (refinement F ha hk hs) hl hb hp
  intro i
  have hpos : (0:ℤ) < P := by exact_mod_cast hp0
  have u := Int.emod_nonneg (w i) hpos.ne'
  have t := Int.emod_lt_of_pos (w i) hpos
  unfold reduce signed
  split <;> dsimp <;> omega

#print axioms bad_primary
#print axioms full_miss
end Stage48.Join
