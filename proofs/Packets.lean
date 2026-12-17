import Slots
import Grouping

/-! The exact complex packet sum on the actually recovered dictionary.
The underlying split uses the first 2m indices as the two cores. -/
namespace Stage49.Physical
open Finset Stage48 SmallLayer.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

variable {n P m k q L Q T C : ℕ} {z : Problem}
abbrev FSet (n : ℕ) := Reduction.Mask n

def finite (n : ℕ) (S : Mask) : FSet n := univ.filter (fun i => i.val ∈ S)
def liftKey (a : Reduction.Key) : Key := (a.1,a.2)
def classKey (a b l r : Reduction.Key) : Name :=
  ⟨liftKey a,liftKey b,liftKey l,liftKey r⟩

def instanceOf (c : Fin n → ℕ) (P m k : ℕ) (A : Mask) : Problem :=
  ⟨fun i => if h : i < n then (c ⟨i,h⟩:ℤ) else 0,m,k,P,A,
    Ico (2*m) (n/2 + m),Ico (n/2+m) n,0,0⟩

theorem sizes (c : Fin n → ℕ) (P k : ℕ) {A : Mask}
    (hm : 2*m ≤ n) (ha : A ∈ exactLayer (2*m) m) :
    Width (instanceOf c P m k A) n := by
  have h1 := (mem_powersetCard.mp ha).2
  have h2 := (mem_powersetCard.mp (Frontier.opposite_mem m ha)).2
  simp only [Width,Problem.coreB,instanceOf,Nat.card_Ico,h1,h2]
  omega

theorem blocks (c : Fin n → ℕ) (P k : ℕ) {A : Mask}
    (hm : 2*m ≤ n) (ha : A ∈ exactLayer (2*m) m) :
    let f := finite n
    let z := instanceOf c P m k A
    f z.A ∪ (f z.coreB ∪ (f z.left ∪ f z.right)) = univ ∧
    Disjoint (f z.A) (f z.coreB ∪ (f z.left ∪ f z.right)) ∧
    Disjoint (f z.coreB) (f z.left ∪ f z.right) ∧ Disjoint (f z.left) (f z.right) := by
  have h (i : Fin n) (hi : i.val ∈ A) := mem_range.mp ((mem_powersetCard.mp ha).1 hi)
  simp only [finite,Problem.coreB,instanceOf,Frontier.opposite,disjoint_left]
  refine ⟨?_,?_,?_,?_⟩
  · ext i
    simp only [mem_union,mem_filter,mem_univ,true_and,mem_sdiff,mem_range,mem_Ico,iff_true]
    by_cases hi : i.val ∈ A
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    by_cases hj : i.val < 2*m
    · exact Or.inr (Or.inl ⟨hj,hi⟩)
    right; right
    by_cases ht : i.val < n/2 + m
    · exact Or.inl ⟨by omega,ht⟩
    · exact Or.inr ⟨by omega,i.isLt⟩
  all_goals
    intro i hx hy
    simp only [mem_union,mem_filter,mem_univ,true_and,mem_sdiff,mem_range,mem_Ico] at hx hy
  · have hx' : i.val ∈ A := (Finset.mem_filter.mp hx).2
    have hh := h i hx'
    rcases hy with ⟨_,hne⟩ | ht | ht
    · exact hne hx'
    all_goals omega
  all_goals omega

theorem converted (w : ℕ → ℤ) (c : Fin n → ℕ) (P : ℕ)
    (hw : ∀ i : Fin n, w i.val = (c i:ℤ)) (S : FSet n) :
    key w P (S.image Fin.val) = liftKey (Reduction.key P c S) := by
  unfold key liftKey Reduction.key Reduction.weight sumWeight
  rw [sum_image (g:=Fin.val) (fun _ _ _ _ he => Fin.val_injective he),sum_image (g:=Fin.val) (fun _ _ _ _ he => Fin.val_injective he)]
  simp [lift,hw,Int.natCast_emod]

theorem occupied (w : ℕ → ℤ) (c : Fin n → ℕ) (P : ℕ)
    (hw : ∀ i : Fin n, w i.val = (c i:ℤ)) (A : Mask) (a : Reduction.Key)
    (ha : a ∈ Reduction.support P c (finite n A)) :
    liftKey a ∈ masks w P A := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨_,mem_powerset.mpr ?_,converted _ _ _ hw S⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp ((mem_powerset.mp hS) hj)).2

theorem marked (z : Problem) (t : ℕ) (a b l r : Reduction.Key)
    (h : Present z (classKey a b l r)) :
    (if AliasAt z t (classKey a b l r) then (1:ℂ) else 0) =
      Reduction.tag z.P t (a+(b+(l+r))) := by
  have eq : (classKey a b l r).total = liftKey (a+(b+(l+r))) := by
    ext <;> simp [Name.total,classKey,liftKey,add_assoc]
  simp only [AliasAt,h,eq,true_and,liftKey,Reduction.tag,ne_eq,← Int.natCast_emod,Int.ofNat_inj]

/-- Products use all members of each occupied key, weighted by their own
phase. Iteration over the support in this specification defines the
sum and is unnecessary for a sparse dictionary implementation. -/
def evaluate [NeZero P] (z : Problem) (c : Fin n → ℕ) (x : Reduction.Phase P n)
    (D : Finset Name) : ℂ :=
  ∑ a ∈ Reduction.support P c (finite n z.A), Reduction.packet c x (finite n z.A) a *
    ∑ b ∈ Reduction.support P c (finite n z.coreB), Reduction.packet c x (finite n z.coreB) b *
      ∑ l ∈ Reduction.support P c (finite n z.left), Reduction.packet c x (finite n z.left) l *
        ∑ r ∈ Reduction.support P c (finite n z.right), Reduction.packet c x (finite n z.right) r *
          if classKey a b l r ∈ D then 1 else 0

theorem exact_packets [NeZero P] (c : Fin n → ℕ) (x : Reduction.Phase P n)
    (m k : ℕ) (A : Mask) (t : Fin T → ℕ)
    (hm : 2*m ≤ n) (ha : A ∈ exactLayer (2*m) m)
    (a : Bank T C Q) (h : a ∈ banks T C L Q)
    (hf : a ∉ lost (instanceOf c P m k A) (fun i => (t i:ℤ)) C L Q) (i : Fin T) :
    evaluate (instanceOf c P m k A) c x
      (result (instanceOf c P m k A) (fun i => (t i:ℤ)) a i) =
        Reduction.aliases c x (t i) := by
  let z := instanceOf c P m k A
  obtain ⟨hu,hd,he,hl⟩ := blocks c P k hm ha
  rw [complete _ _ _ h hf,Reduction.four_blocks c x _ hu hd he hl,evaluate]
  have hw (i : Fin n) : z.w i.val = (c i:ℤ) := by simp [z,instanceOf]
  apply sum_congr rfl
  intro j hj
  congr 1
  apply sum_congr rfl
  intro b hb
  congr 1
  apply sum_congr rfl
  intro l hl
  congr 1
  apply sum_congr rfl
  intro r hr
  congr 1
  have hm : Present z (classKey j b l r) :=
    ⟨occupied _ _ _ hw _ _ hj,occupied _ _ _ hw _ _ hb,
     occupied _ _ _ hw _ _ hl,occupied _ _ _ hw _ _ hr⟩
  have hc : classKey j b l r ∈ classes z := (class_present _ _).mpr hm
  simp only [mem_filter,show classKey j b l r ∈ classes (instanceOf c P m k A) from hc,true_and]
  exact marked z _ _ _ _ _ hm

/-- Simultaneous exact recovery, uniform in all phases. The bad tapes
depend on the transformed weights and primary prime, not on x. -/
theorem packet_failure [NeZero P] (c : Fin n → ℕ) (m k : ℕ) (A : Mask) (t : Fin T → ℕ)
    (e : Prepared (instanceOf c P m k A) n L q) (hc : n ≤ C) :
    let z := instanceOf c P m k A
    let G := banks T C L (n^12*q)
    2^(n^6) * (G.filter (fun a => ∃ (x : Reduction.Phase P n) (i : Fin T),
      evaluate z c x (result z (fun i => (t i:ℤ)) a i) ≠ Reduction.aliases c x (t i))).card ≤
      (T*2^n)*G.card := by
  intro z G
  apply le_trans _ (simultaneous hc e (sizes c P k e.hm.le e.ha) (fun i => (t i:ℤ)))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  obtain ⟨ha,x,i,he⟩ := mem_filter.mp ha
  by_contra h
  exact he (exact_packets c x m k A t e.hm.le e.ha a ha h i)

#print axioms sizes
#print axioms blocks
#print axioms converted
#print axioms exact_packets
#print axioms packet_failure
end
end Stage49.Physical
