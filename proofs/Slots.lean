import Coverage

namespace Stage49.Physical
open Finset SmallLayer.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {n L Q q T : ℕ} {z : Problem} {d : Name}

def Width (z : Problem) (n : ℕ) :=
  z.A.card + z.coreB.card + z.left.card + z.right.card = n

theorem classes_le (h : Width z n) : (classes z).card ≤ 2^n := by
  have hh (S : Mask) : (masks z.w z.P S).card ≤ 2^S.card :=
    card_image_le.trans_eq (card_powerset S)
  unfold classes
  apply card_image_le.trans
  rw [card_product,card_product,card_product]
  apply (Nat.mul_le_mul (Nat.mul_le_mul (hh _) (hh _)) (Nat.mul_le_mul (hh _) (hh _))).trans_eq
  rw [← pow_add,← pow_add,← pow_add,← Nat.add_assoc,h]

theorem lift_bound {P : ℕ} (hp : 0 < P) {w : ℕ → ℤ} {A : Mask} {a : Key}
    (ha : a ∈ masks w P A) :
    0 ≤ a.2 ∧ a.2 ≤ A.card * ((P:ℤ)-1) := by
  obtain ⟨I,hi,rfl⟩ := mem_image.mp ha
  have hp' : 0 < (P:ℤ) := by omega
  refine ⟨sum_nonneg (fun i _ => Int.emod_nonneg _ hp'.ne'),?_⟩
  have h := sum_le_card_nsmul I (lift w P) ((P:ℤ)-1) (fun i _ => by
    have he := Int.emod_lt_of_pos (w i) hp'; unfold lift; omega)
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (mem_powerset.mp hi))
    (by omega))

theorem total_bound (h : Present z d) (hw : Width z n) (hn : 0 < n) (hp : 0 < z.P) :
    0 ≤ d.total.2 ∧ d.total.2 < (n:ℤ)*z.P := by
  obtain ⟨ha,hb,hl,hr⟩ := h
  obtain ⟨ha0,ha1⟩ := lift_bound hp ha
  obtain ⟨hb0,hb1⟩ := lift_bound hp hb
  obtain ⟨hl0,hl1⟩ := lift_bound hp hl
  obtain ⟨hr0,hr1⟩ := lift_bound hp hr
  simp only [Name.total,Prod.snd_add]
  refine ⟨by omega,?_⟩
  have he := add_le_add (add_le_add (add_le_add ha1 hb1) hl1) hr1
  rw [← add_mul,← add_mul,← add_mul,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,hw] at he
  exact he.trans_lt (mul_lt_mul_of_pos_left (by omega) (by omega))

def AliasAt (z : Problem) (t : ℤ) (d : Name) :=
  Present z d ∧ d.total.2 % z.P = t % z.P ∧ d.total.1 ≠ t

def slot (z : Problem) (t : ℤ) (j : ℕ) : Problem :=
  {z with target := t, carry := t % z.P + (z.P:ℤ)*j}

theorem carry_exists {t : ℤ} (h : AliasAt z t d) (hw : Width z n) (hn : 0 < n)
    (hp : 0 < z.P) : ∃ j : Fin n, ExactAlias (slot z t j) d := by
  obtain ⟨h0,h1⟩ := total_bound h.1 hw hn hp
  have hp' : 0 < (z.P:ℤ) := by omega
  have h2 := Int.ediv_nonneg h0 hp'.le
  have h3 := (Int.ediv_lt_iff_lt_mul hp').mpr h1
  refine ⟨⟨(d.total.2 / z.P).toNat,by omega⟩,h.1,?_,h.2.2⟩
  simp only [slot,Int.toNat_of_nonneg h2,← h.2.1,Int.emod_add_mul_ediv]

theorem in_slot {t : ℤ} {j : ℕ} (h : ExactAlias (slot z t j) d) : AliasAt z t d := by
  refine ⟨h.1,?_,h.2.2⟩
  rw [h.2.1,slot]
  exact (Int.add_mul_emod_self_left _ _ _).trans (Int.emod_emod _ _)

theorem Prepared.slot (e : Prepared z n L q) (t : ℤ) (j : ℕ) :
    Prepared (Physical.slot z t j) n L q :=
  ⟨e.hn,e.hm,e.ha,e.hk,e.split,e.mult,e.sep,e.hl,e.entropy,e.hp,e.hp0⟩

/-- Product projection with any finite index type. This is used only on
the uncapped ideal experiment, where trials can be assigned in advance. -/
theorem one_column {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] (i : ι)
    (A E : Finset α) (d : ℕ) (he : d * E.card ≤ A.card) :
    d * ((Fintype.piFinset (fun _ : ι => A)).filter fun v => v i ∈ E).card ≤
      (Fintype.piFinset (fun _ : ι => A)).card := by
  let f := fun j : ι => if j = i then E else A
  have sub : ((Fintype.piFinset (fun _ : ι => A)).filter fun v => v i ∈ E) ⊆
      Fintype.piFinset f := by
    intro v hv
    obtain ⟨ha,he⟩ := mem_filter.mp hv
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases h : j=i
    · simpa [f,h] using he
    · simpa [f,h] using Fintype.mem_piFinset.mp ha j
  apply (Nat.mul_le_mul_left d (card_le_card sub)).trans
  rw [Fintype.card_piFinset,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun _ => A.card) (mem_univ i),← Nat.mul_assoc]
  apply Nat.mul_le_mul (by simpa [f] using he)
  exact le_of_eq (prod_congr rfl fun j hj => by simp [f,(mem_erase.mp hj).1])

abbrev Bank (T n Q : ℕ) := Fin T × Fin n → Fin Q → Draw
def banks (T n L Q : ℕ) := Fintype.piFinset (fun _ : Fin T × Fin n => tapes L Q)

def result (z : Problem) (t : Fin T → ℤ) (a : Bank T n Q) (i : Fin T) :=
  univ.biUnion (fun j : Fin n => dictionary (slot z (t i) j) (a (i,j)))

theorem no_spurious (z : Problem) (t : Fin T → ℤ) (a : Bank T n Q) (i : Fin T)
    (h : d ∈ result z t a i) : AliasAt z (t i) d := by
  obtain ⟨j,_,he⟩ := mem_biUnion.mp h
  exact in_slot (clean _ _ he)

def lost (z : Problem) (t : Fin T → ℤ) (n L Q : ℕ) :=
  (banks T n L Q).filter (fun a => ∃ i d, AliasAt z (t i) d ∧ d ∉ result z t a i)

theorem complete (z : Problem) (t : Fin T → ℤ) (a : Bank T n Q)
    (ha : a ∈ banks T n L Q) (h : a ∉ lost z t n L Q) (i : Fin T) :
    result z t a i = (classes z).filter (AliasAt z (t i)) := by
  ext d
  constructor
  · intro hm
    have he := no_spurious z t a i hm
    exact mem_filter.mpr ⟨(class_present z d).mpr he.1,he⟩
  · intro hm
    by_contra hn
    exact h (mem_filter.mpr ⟨ha,i,d,(mem_filter.mp hm).2,hn⟩)

/-- Fresh Q-block per target and carry, shared across all requested
classes of that carry. No independence between the classes is used. -/
theorem simultaneous {C : ℕ} (hc : n ≤ C) (e : Prepared z n L q) (hw : Width z n) (t : Fin T → ℤ) :
    2^(n^6) * (lost z t C L (n^12*q)).card ≤
      (T * 2^n) * (banks T C L (n^12*q)).card := by
  let Q := n^12*q
  let D := (univ : Finset (Fin T)) ×ˢ classes z
  let loss := fun r : Fin T × Name => (banks T C L Q).filter
      fun a => AliasAt z (t r.1) r.2 ∧ r.2 ∉ result z t a r.1
  have sub : lost z t C L Q ⊆ D.biUnion loss := by
    intro a ha
    obtain ⟨ha,i,d,hd,hf⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨(i,d),mem_product.mpr ⟨mem_univ _,(class_present z d).mpr hd.1⟩,
      mem_filter.mpr ⟨ha,hd,hf⟩⟩
  have bound (r : Fin T × Name) :
      2^(n^6) * (loss r).card ≤ (banks T C L Q).card := by
    by_cases h : AliasAt z (t r.1) r.2
    · obtain ⟨j0,hj⟩ := carry_exists h hw (by have := e.hn; omega) e.hp0
      let j : Fin C := ⟨j0,j0.isLt.trans_le hc⟩
      let f := failed (slot z (t r.1) j) r.2 L Q
      have incl : loss r ⊆ (banks T C L Q).filter (fun a => a (r.1,j) ∈ f) := by
        intro a ha
        obtain ⟨ha,_,hf⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨ha,mem_filter.mpr ⟨Fintype.mem_piFinset.mp ha _,fun hm => ?_⟩⟩
        exact hf (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr
          ⟨(class_present _ _).mpr hj.1,hm⟩⟩)
      exact (Nat.mul_le_mul_left _ (card_le_card incl)).trans
        (one_column (r.1,j) _ f _ (physical_miss (e.slot (t r.1) j) hj))
    · simp [loss,h]
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun r _ => bound r)).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  simp only [D,card_product,card_fin]
  exact Nat.mul_le_mul_left _ (classes_le hw)

#print axioms classes_le
#print axioms carry_exists
#print axioms one_column
#print axioms complete
#print axioms simultaneous
end
end Stage49.Physical
