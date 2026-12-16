import Sparse
import Mathlib.Data.Fintype.BigOperators

/-! Physical symmetric join on signed integer and lifted-residue keys. -/
namespace Stage49.Physical
open Stage48 Stage48.Frontier Stage48.Join SmallLayer.Cube Finset
open scoped Classical
set_option maxHeartbeats 1800000

abbrev Mask := Finset ℕ
abbrev Key := ℤ × ℤ

def lift (w : ℕ → ℤ) (P : ℕ) := fun i => w i % (P:ℤ)
def key (w : ℕ → ℤ) (P : ℕ) (I : Mask) : Key := (sumWeight w I,sumWeight (lift w P) I)
def sparse (w : ℕ → ℤ) (P : ℕ) (U D : Mask) : Key :=
  (sumWeight (signed w D) U,sumWeight (signed (lift w P) D) U)

def masks (w : ℕ → ℤ) (P : ℕ) (S : Mask) := S.powerset.image (key w P)
def offsetsOn (w : ℕ → ℤ) (P k : ℕ) (S : Mask) :=
  (S.powersetCard k).biUnion fun U => U.powerset.image (sparse w P U)

def toggle (I U : Mask) := (I \ U) ∪ (U \ I)

/-- Choose signs + on the included coordinates and - on the excluded ones.
The same shift works for both components, even after lifting residues. -/
theorem recover_scalar (w : ℕ → ℤ) (I U : Mask) :
    sumWeight w (toggle I U) + sumWeight (signed w (U \ I)) U = sumWeight w I := by
  have hd : Disjoint (I \ U) (U \ I) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hu : (U \ I) ∪ (I ∩ U) = U := by ext; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have hu' : Disjoint (U \ I) (I ∩ U) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').1
  have hs : sumWeight (signed w (U \ I)) U =
      -sumWeight w (U \ I) + sumWeight w (I ∩ U) := by
    have eq := sum_union (f := signed w (U \ I)) hu'
    rw [hu] at eq
    unfold sumWeight
    rw [eq,← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun i hi => if_pos hi
    · exact sum_congr rfl fun i hi => if_neg ((disjoint_left.mp hu'.symm) hi)
  have hi : sumWeight w (I \ U) + sumWeight w (I ∩ U) = sumWeight w I := by
    have eq := sum_sdiff (f := w) (show I ∩ U ⊆ I from inter_subset_left)
    have hh : I \ (I ∩ U) = I \ U := by ext; simp only [mem_sdiff,mem_inter]; tauto
    rw [hh] at eq; exact eq
  have he : sumWeight w (toggle I U) = sumWeight w (I \ U) + sumWeight w (U \ I) :=
    sum_union hd
  rw [he,hs]; omega

theorem recover (w : ℕ → ℤ) (P : ℕ) (I U : Mask) :
    key w P (toggle I U) + sparse w P U (U \ I) = key w P I :=
  Prod.ext (recover_scalar w I U) (recover_scalar (lift w P) I U)

variable {w : ℕ → ℤ} {m k P n q L : ℕ} {A B R S I J U V : Mask}

theorem shifted (w : ℕ → ℤ) (P : ℕ) (hi : I ⊆ A) (hu : U ∈ A.powersetCard k) :
    key w P (toggle I U) ∈ masks w P A ∧ sparse w P U (U \ I) ∈ offsetsOn w P k A := by
  refine ⟨mem_image.mpr ⟨_,mem_powerset.mpr ?_,rfl⟩,?_⟩
  · exact union_subset (sdiff_subset.trans hi)
      (sdiff_subset.trans (mem_powersetCard.mp hu).1)
  · exact mem_biUnion.mpr ⟨_,hu,mem_image.mpr ⟨_,mem_powerset.mpr sdiff_subset,rfl⟩⟩

/-- The minus on the A offset is essential. F is the fixed set of
negative coordinates of the *left displacement*. -/
def negs (I J B : Mask) := I ∪ (B \ J)

theorem offset (w : ℕ → ℤ) (P : ℕ) (hd : Disjoint A B)
    (hi : I ⊆ A) (hu : U ⊆ A) (hv : V ⊆ B) (J : Mask) :
    sumWeight (reduce w (negs I J B) P) (U ∪ V) =
      (sparse w P V (V \ J)).2 - (sparse w P U (U \ I)).2 := by
  let f := reduce w (negs I J B) P
  have hl : sumWeight f U = -(sparse w P U (U \ I)).2 := by
    change (∑ i ∈ U, f i) = -∑ i ∈ U, signed (lift w P) (U \ I) i
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hx
    have h : i ∉ B := disjoint_left.mp hd (hu hx)
    by_cases ht : i ∈ I <;> simp [f,reduce,signed,lift,negs,h,hx,ht]
  have hr : sumWeight f V = (sparse w P V (V \ J)).2 := by
    apply sum_congr rfl
    intro i hx
    have h : i ∉ I := fun he => disjoint_left.mp hd (hi he) (hv hx)
    simp [f,reduce,signed,lift,negs,h,hx,hv hx]
  have hs : sumWeight f (U ∪ V) = sumWeight f U + sumWeight f V :=
    sum_union (Disjoint.mono hu hv hd)
  rw [hs,hl,hr]; omega

structure Name where
  a : Key
  b : Key
  l : Key
  r : Key
  deriving DecidableEq

def Name.total (d : Name) := d.a + d.b + d.l + d.r

structure Problem where
  w : ℕ → ℤ
  m : ℕ
  k : ℕ
  P : ℕ
  A : Mask
  left : Mask
  right : Mask
  target : ℤ
  carry : ℤ

def Problem.coreB (z : Problem) := opposite z.m z.A

def Present (z : Problem) (d : Name) :=
  d.a ∈ masks z.w z.P z.A ∧ d.b ∈ masks z.w z.P z.coreB ∧
  d.l ∈ masks z.w z.P z.left ∧ d.r ∈ masks z.w z.P z.right

def ExactAlias (z : Problem) (d : Name) :=
  Present z d ∧ d.total.2 = z.carry ∧ d.total.1 ≠ z.target

/-- These are the two physical residue tests, the unreduced complementary
interval and the exact-integer skip. The second residue test is redundant
mathematically and needed by the enumerator. -/
def Visit (z : Problem) (p y : ℕ) (l r : Key) :=
  y < p ∧ l.2 % (p:ℤ) = y ∧ r.2 % (p:ℤ) = (z.carry - y) % (p:ℤ) ∧
  (l+r).2 = z.carry ∧ (l+r).1 ≠ z.target

/-- A name can be found iff there are shifted core keys, opposite
offsets and matching records, and both corrected keys exist. -/
def Found (z : Problem) (d : Name) (p y : ℕ) :=
  ∃ a' ∈ masks z.w z.P z.A, ∃ b' ∈ masks z.w z.P z.coreB,
  ∃ X ∈ offsetsOn z.w z.P z.k z.A, ∃ Y ∈ offsetsOn z.w z.P z.k z.coreB,
    d.l ∈ masks z.w z.P z.left ∧ d.r ∈ masks z.w z.P z.right ∧
    Visit z p y (a' + d.l + Y) (b' + d.r + X) ∧
    a'+X = d.a ∧ b'+Y = d.b ∧
    d.a ∈ masks z.w z.P z.A ∧ d.b ∈ masks z.w z.P z.coreB

theorem corrected (d : Name) {a' b' X Y : Key} (ha : a'+X=d.a) (hb : b'+Y=d.b) :
    a' + d.l + Y + (b' + d.r + X) = d.total := by
  unfold Name.total
  rw [← ha,← hb]
  ac_rfl

theorem sound {z : Problem} {d : Name} {p y : ℕ} (h : Found z d p y) : ExactAlias z d := by
  obtain ⟨_,_,_,_,_,_,_,_,hl,hr,hv,ha,hb,ea,eb⟩ := h
  obtain ⟨_,_,_,hc,hs⟩ := hv
  rw [corrected d ha hb] at hc hs
  exact ⟨⟨ea,eb,hl,hr⟩,hc,hs⟩

theorem visit {z : Problem} {d : Name} (h : ExactAlias z d)
    {a' b' X Y : Key} (ha : a'+X=d.a) (hb : b'+Y=d.b)
    {p y : ℕ} (hy : y < p) (he : (a'+d.l+Y).2 % (p:ℤ) = y) :
    Visit z p y (a'+d.l+Y) (b'+d.r+X) := by
  obtain ⟨_,hc,hs⟩ := h
  rw [← corrected d ha hb] at hc hs
  refine ⟨hy,he,?_,hc,hs⟩
  change (a'+d.l+Y).2 + (b'+d.r+X).2 = _ at hc
  rw [← he,← hc,Int.sub_emod,Int.emod_emod,← Int.sub_emod,add_sub_cancel_left]

theorem discover {z : Problem} {d : Name} (h : ExactAlias z d)
    (hi : I ⊆ z.A) (hj : J ⊆ z.coreB)
    (ha : key z.w z.P I = d.a) (hb : key z.w z.P J = d.b)
    {p y : ℕ} (hy : y < p)
    (hit : ∃ u ∈ keys z.m z.k z.A (reduce z.w (negs I J z.coreB) z.P),
      (d.a.2 + d.l.2 + u) % (p:ℤ) = y) : Found z d p y := by
  obtain ⟨u,hm,he⟩ := hit
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hm
  obtain ⟨⟨U,V⟩,hUV,rfl⟩ := mem_image.mp ht
  obtain ⟨hu,hv⟩ := mem_product.mp hUV
  obtain ⟨ha',hx⟩ := shifted z.w z.P hi hu
  obtain ⟨hb',hy'⟩ := shifted z.w z.P hj hv
  have hau := (recover z.w z.P I U).trans ha
  have hbv := (recover z.w z.P J V).trans hb
  refine ⟨_,ha',_,hb',_,hx,_,hy',h.1.2.2.1,h.1.2.2.2,visit h hau hbv hy ?_,
    hau,hbv,h.1.1,h.1.2.1⟩
  have hd : Disjoint z.A z.coreB := disjoint_sdiff_self_right
  dsimp only at he
  rw [offset (U:=U) (V:=V) z.w z.P hd hi (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1 J] at he
  have hsum := congrArg Prod.snd hau
  simp only [Prod.snd_add] at hsum ⊢
  rw [← he]
  congr 1
  omega

#print axioms recover
#print axioms offset
#print axioms sound
#print axioms discover
end Stage49.Physical
