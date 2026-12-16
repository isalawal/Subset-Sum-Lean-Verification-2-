import Physical

/-! Transfer Stage48's offset bound to finite sequences of actual trials.
Every choice includes a secondary prime and the full dyadic y-menu. -/
namespace Stage49.Physical
open Stage48 Stage48.Frontier Stage48.Join SmallLayer.Cube Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev Draw := ℕ × ℕ
def menu (L : ℕ) := highPrimes (2^L) ×ˢ range (2 * 2^L)
def goodDraws (z : Problem) (d : Name) (L : ℕ) :=
  (menu L).filter (fun a => Found z d a.1 a.2)
def tapes (L Q : ℕ) := Fintype.piFinset (fun _ : Fin Q => menu L)
def finds {Q : ℕ} (z : Problem) (d : Name) (a : Fin Q → Draw) :=
  ∃ i, Found z d (a i).1 (a i).2
def failed (z : Problem) (d : Name) (L Q : ℕ) :=
  (tapes L Q).filter (fun a => ¬ finds z d a)

theorem menu_card (L : ℕ) : (menu L).card = pairs L := by
  rw [menu,card_product,card_range,pairs,Nat.mul_comm]

theorem tapes_card (L Q : ℕ) : (tapes L Q).card = (pairs L)^Q := by
  simp [tapes,Fintype.card_piFinset,menu_card]

theorem failed_card (z : Problem) (d : Name) (L Q : ℕ) :
    (failed z d L Q).card = (pairs L - (goodDraws z d L).card)^Q := by
  have he : failed z d L Q =
      Fintype.piFinset (fun _ : Fin Q => menu L \ goodDraws z d L) := by
    ext a
    simp only [failed,mem_filter,tapes,Fintype.mem_piFinset,finds,not_exists,
      mem_sdiff,goodDraws]
    constructor
    · rintro ⟨ha,hb⟩ i
      exact ⟨ha i,fun h => hb i h.2⟩
    · intro h
      exact ⟨fun i => (h i).1,fun i hi => (h i).2 ⟨(h i).1,hi⟩⟩
  have sub : goodDraws z d L ⊆ menu L := filter_subset _ _
  rw [he,Fintype.card_piFinset]
  simp [Finset.card_sdiff_of_subset sub,menu_card]

variable {z : Problem} {d : Name} {L n q : ℕ} {I J : Mask}

def translate (b : ℤ) (p : ℕ) (u : ℤ) : Draw := (p, ((b+u) % (p:ℤ)).toNat)

/-- Representatives are first reduced modulo the actual prime. Translation
is injective there. Dyadic overflow values never enter the lower bound. -/
theorem translated_count (h : ExactAlias z d)
    (hi : I ⊆ z.A) (hj : J ⊆ z.coreB)
    (ha : key z.w z.P I = d.a) (hb : key z.w z.P J = d.b) (L : ℕ) :
    residues L (keys z.m z.k z.A (reduce z.w (negs I J z.coreB) z.P)) ≤
      (goodDraws z d L).card := by
  let V := keys z.m z.k z.A (reduce z.w (negs I J z.coreB) z.P)
  let b := d.a.2 + d.l.2
  let H := goodDraws z d L
  let R := highPrimes (2^L)
  have hcount := sum_card_fiberwise_eq_card_filter H R Prod.fst
  apply le_trans _ ((le_of_eq hcount).trans (card_le_card (filter_subset _ _)))
  apply sum_le_sum
  intro p hp
  have hp' : 0 < (p:ℤ) := by exact_mod_cast (mem_high.mp hp).1.pos
  have htr (u : ℤ) : ((translate b p u).2:ℤ) = (b+u) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  apply card_le_card_of_injOn (translate b p)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    let y := (translate b p (v % p)).2
    have hy : y < p := by
      change (translate b p (v % p)).2 < p
      have ht := htr (v % p)
      have hl := Int.emod_lt_of_pos (b+v % p) hp'
      omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,
      mem_range.mpr (hy.trans_le (mem_high.mp hp).2.2)⟩,
      discover h hi hj ha hb hy ⟨v,hv,?_⟩⟩,rfl⟩
    exact ((htr (v % p)).trans (Int.add_emod_emod _ _ _)).symm
  · intro u hu v hv he
    have eq : (b+u) % (p:ℤ) = (b+v) % p :=
      (htr u).symm.trans ((congrArg (fun a : Draw => (a.2:ℤ)) he).trans (htr v))
    have hmod : u % (p:ℤ) = v % p := Int.ModEq.add_left_cancel (Int.ModEq.refl b) eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    simpa only [Int.emod_emod] using hmod

/-- The core conditions are exactly those of the v66 phase-independent
occupancy theorem. Neither a coverage premise nor a new signing hypothesis
is required. -/
structure Prepared (z : Problem) (n L q : ℕ) : Prop where
  hn : 32 ≤ n
  hm : 2*z.m < n
  ha : z.A ∈ exactLayer (2*z.m) z.m
  hk : 196*z.k ≤ z.m
  split : z.A ∉ bad n z.m z.w
  mult : 2^z.m ≤ q * max (support z.w z.A) (support z.w z.coreB)
  sep : separate z.m z.k z.w z.P
  hl : 20 ≤ L
  entropy : 2^L ≤ z.m.choose z.k ^ 2
  hp : z.P ≤ 2^(3*n/5+1)
  hp0 : 0 < z.P

theorem physical_miss (e : Prepared z n L q) (h : ExactAlias z d) :
    2^(n^6) * (failed z d L (n^12*q)).card ≤ (tapes L (n^12*q)).card := by
  obtain ⟨I,hi,ha⟩ := mem_image.mp h.1.1
  obtain ⟨J,hj,hb⟩ := mem_image.mp h.1.2.1
  have hc := translated_count h (mem_powerset.mp hi) (mem_powerset.mp hj) ha hb L
  rw [failed_card,tapes_card]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left hc _) _)).trans
    (full_miss _ e.hn e.hm e.ha e.hk e.split e.mult e.sep e.hl e.entropy e.hp e.hp0)

/-- The dictionary is the union of discovered names. No incompatible
corrected key or exact integer target contributes, even on a bad tape. -/
def classes (z : Problem) :=
  ((((masks z.w z.P z.A) ×ˢ masks z.w z.P z.coreB) ×ˢ
    ((masks z.w z.P z.left) ×ˢ masks z.w z.P z.right)).image
    fun i => Name.mk i.1.1 i.1.2 i.2.1 i.2.2)
def dictionary {Q : ℕ} (z : Problem) (a : Fin Q → Draw) :=
  (classes z).filter (fun d => finds z d a)

theorem class_present (z : Problem) (d : Name) : d ∈ classes z ↔ Present z d := by
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,l,r⟩,h,rfl⟩ := mem_image.mp h
    simp only [Present,mem_product] at *
    exact ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩
  · rintro ⟨ha,hb,hl,hr⟩
    exact mem_image.mpr ⟨((d.a,d.b),d.l,d.r),
      mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,mem_product.mpr ⟨hl,hr⟩⟩,rfl⟩

theorem clean {Q : ℕ} (z : Problem) (a : Fin Q → Draw)
    (h : d ∈ dictionary z a) : ExactAlias z d := by
  obtain ⟨i,hi⟩ := (mem_filter.mp h).2
  exact sound hi

def incomplete (z : Problem) (L Q : ℕ) :=
  (tapes L Q).filter (fun a => ∃ d, ExactAlias z d ∧ d ∉ dictionary z a)

theorem incomplete_bound (e : Prepared z n L q) :
    2^(n^6) * (incomplete z L (n^12*q)).card ≤
      ((classes z).filter (ExactAlias z)).card * (tapes L (n^12*q)).card := by
  let D := (classes z).filter (ExactAlias z)
  let Q := n^12*q
  have sub : incomplete z L Q ⊆ D.biUnion (fun d => failed z d L Q) := by
    intro a ha
    obtain ⟨ha,d,hd,hf⟩ := mem_filter.mp ha
    have hc := (class_present z d).mpr hd.1
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hc,hd⟩,
      mem_filter.mpr ⟨ha,fun h => hf (mem_filter.mpr ⟨hc,h⟩)⟩⟩
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
  rw [mul_sum]
  apply le_trans (b := ∑ _d ∈ D, (tapes L Q).card)
  · exact sum_le_sum (fun _ hd => physical_miss e (mem_filter.mp hd).2)
  · simp [D,Q]

#print axioms failed_card
#print axioms translated_count
#print axioms physical_miss
#print axioms clean
#print axioms incomplete_bound
end
end Stage49.Physical
