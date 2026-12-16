import Slots

/-! Overcount both physical streams, with all signed shift indices kept.
The codes are independent of the primary prime. -/
namespace Stage49.Physical
open Stage48 Stage48.Frontier SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

abbrev Shift := Mask × Mask
abbrev Code := ℤ × ℕ
abbrev Row := Key × Key × Shift
abbrev Index := Code × Code × Shift

def shifts (S : Mask) (k : ℕ) : Finset Shift :=
  (S.powersetCard k).biUnion fun U => ({U}:Finset Mask) ×ˢ U.powerset

def codes (w : ℕ → ℤ) (S : Mask) : Finset Code :=
  S.powerset.image (sumWeight w) ×ˢ range (S.card+1)
def decode (P : ℕ) (a : Code) : Key := (a.1,a.1 % (P:ℤ) + (P:ℤ)*a.2)

structure Side where
  w : ℕ → ℤ
  core : Mask
  tail : Mask
  other : Mask
  k : ℕ

def Side.rows (s : Side) (P : ℕ) : Finset Row :=
  masks s.w P s.core ×ˢ masks s.w P s.tail ×ˢ shifts s.other s.k
def Side.indices (s : Side) : Finset Index :=
  codes s.w s.core ×ˢ codes s.w s.tail ×ˢ shifts s.other s.k
def Side.cost (s : Side) : ℕ :=
  support s.w s.core * (s.core.card+1) * (support s.w s.tail * (s.tail.card+1) *
    (s.other.card.choose s.k * 2^s.k))

def raw (P : ℕ) (i : Index) : Row := (decode P i.1,decode P i.2.1,i.2.2)
def total (w : ℕ → ℤ) (P : ℕ) (a : Row) : Key :=
  a.1 + a.2.1 + sparse w P a.2.2.1 a.2.2.2
def integer (w : ℕ → ℤ) (i : Index) : ℤ :=
  i.1.1 + i.2.1.1 + sumWeight (signed w i.2.2.2) i.2.2.1

variable {P p k : ℕ} {S : Mask} {w : ℕ → ℤ} {a : Key}

theorem shifts_bound (S : Mask) (k : ℕ) :
    (shifts S k).card ≤ S.card.choose k * 2^k := by
  apply card_biUnion_le.trans
  calc
    _ = ∑ _ ∈ S.powersetCard k, 2^k := by
      apply sum_congr rfl
      intro U hu
      rw [card_product,card_singleton,one_mul,card_powerset,(mem_powersetCard.mp hu).2]
    _ ≤ _ := by rw [sum_const,smul_eq_mul,card_powersetCard]

theorem key_mod (w : ℕ → ℤ) (P : ℕ) (S : Mask) :
    (key w P S).1 ≡ (key w P S).2 [ZMOD (P:ℤ)] :=
  sum_int_mod S _ w

theorem sparse_mod (w : ℕ → ℤ) (P : ℕ) (U D : Mask) :
    (sparse w P U D).1 ≡ (sparse w P U D).2 [ZMOD (P:ℤ)] := by
  unfold Int.ModEq sparse sumWeight
  dsimp only
  rw [sum_int_mod U _ (signed w D),sum_int_mod U _ (signed (lift w P) D)]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ D
  · simp only [lift,signed,if_pos h,Int.neg_emod_eq_sub_emod,Int.sub_emod_emod]
  · simp [lift,signed,h]

theorem decode_mod (P : ℕ) (a : Code) :
    (decode P a).1 ≡ (decode P a).2 [ZMOD (P:ℤ)] :=
  ((Int.add_mul_emod_self_left _ _ _).trans (Int.emod_emod _ _)).symm

theorem raw_mod (w : ℕ → ℤ) (P : ℕ) (i : Index) :
    integer w i ≡ (total w P (raw P i)).2 [ZMOD (P:ℤ)] :=
  ((decode_mod P i.1).add (decode_mod P i.2.1)).add (sparse_mod w P i.2.2.1 i.2.2.2)

theorem has_code (hp : 0 < P) (ha : a ∈ masks w P S) :
    ∃ i ∈ codes w S, decode P i = a := by
  obtain ⟨hb,hc⟩ := lift_bound hp ha
  have hp' : 0 < (P:ℤ) := by omega
  have h0 := Int.ediv_nonneg hb hp'.le
  have hd : a.2 < ((S.card:ℤ)+1)*P := by
    rw [mul_sub,mul_one] at hc
    rw [add_mul,one_mul]
    omega
  have h1 := (Int.ediv_lt_iff_lt_mul hp').mpr hd
  obtain ⟨I,hi,rfl⟩ := mem_image.mp ha
  refine ⟨((key w P I).1,((key w P I).2 / (P:ℤ)).toNat),
    mem_product.mpr ⟨mem_image.mpr ⟨_,hi,rfl⟩,mem_range.mpr (by omega)⟩,Prod.ext rfl ?_⟩
  have hm : (key w P I).1 % (P:ℤ) = (key w P I).2 % (P:ℤ) := key_mod _ _ _
  simp only [decode,Int.toNat_of_nonneg h0,hm,Int.emod_add_mul_ediv]

theorem raw_covers (s : Side) (hp : 0 < P) : s.rows P ⊆ s.indices.image (raw P) := by
  rintro ⟨a,b,h⟩ hr
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  obtain ⟨hb,hh⟩ := mem_product.mp hb
  obtain ⟨i,hi,e⟩ := has_code hp ha
  obtain ⟨j,hj,f⟩ := has_code hp hb
  exact mem_image.mpr ⟨(i,j,h),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hh⟩⟩,
    by simp [raw,e,f]⟩

theorem cost_bound (s : Side) : s.indices.card ≤ s.cost := by
  simp only [Side.indices,Side.cost,codes,card_product,card_range,support]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (shifts_bound _ _))

theorem rows_bound (s : Side) (hp : 0 < P) : (s.rows P).card ≤ s.cost :=
  (card_le_card (raw_covers s hp)).trans (card_image_le.trans (cost_bound s))

/-- Count emitted records before any correction or dictionary reductions.
The required y for a left record is its second key mod p, and for a right
record it is the complement mod p. This lemma allows either function. -/
theorem records (s : Side) (hp : 0 < P) (p D : ℕ) (required : Row → ℤ) :
    (∑ y ∈ range D, ((s.rows P).filter
      (fun a => y < p ∧ required a % (p:ℤ) = y)).card) ≤ s.cost := by
  apply le_trans _ (rows_bound s hp)
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ s.rows P, 1 := by
      apply sum_le_sum
      intro i _
      rw [← card_filter]
      apply card_le_one.mpr
      intro a ha b hb
      exact_mod_cast ((mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2)
    _ = _ := by simp

#print axioms shifts_bound
#print axioms raw_mod
#print axioms has_code
#print axioms rows_bound
#print axioms records
end
end Stage49.Physical
