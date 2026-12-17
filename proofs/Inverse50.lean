import Stage49.reduction.Frozen

/- Derive the support of the actual correction list from the charged
pre-correction visits. Distinct coordinate signs are kept through lookup. -/
namespace Stage50.Inverse
open Stage49.Physical Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {k T C Q : ℕ} {z : Problem} {A : Mask} {d : Name}

def delta (z : Problem) (s : Shift) := sparse z.w z.P s.1 s.2

theorem choice (a : Key) :
    a ∈ offsetsOn z.w z.P k A ↔ ∃ s ∈ shifts A k, delta z s = a := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact ⟨(u,v),mem_biUnion.mpr ⟨u,hu,mem_product.mpr ⟨mem_singleton_self _,hv⟩⟩,rfl⟩
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    obtain ⟨s,hs,he⟩ := mem_biUnion.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp he
    have he : u = s := mem_singleton.mp hu
    subst s
    exact mem_biUnion.mpr ⟨u,hs,mem_image.mpr ⟨v,hv,rfl⟩⟩

def joined (z : Problem) (p y : ℕ) :=
  ((z.ls.rows z.P) ×ˢ (z.rs.rows z.P)).filter fun e =>
    Visit z p y (total z.w z.P e.1) (total z.w z.P e.2)

def correct (z : Problem) (e : Row × Row) : Name :=
  ⟨e.1.1 + delta z e.2.2.2, e.2.1 + delta z e.1.2.2, e.1.2.1, e.2.2.1⟩

def valid (z : Problem) (e : Row × Row) :=
  (correct z e).a ∈ masks z.w z.P z.A ∧
  (correct z e).b ∈ masks z.w z.P z.coreB

def trial (z : Problem) (p y : ℕ) : List Name :=
  ((joined z p y).filter (valid z)).toList.map (correct z)

theorem bill (z : Problem) (j p y : ℕ) :
    (trial (slot z z.target j) p y).length ≤ (visits z z.P j p y).card := by
  rw [trial,List.length_map,length_toList]
  exact card_filter_le _ _

theorem trial_iff (z : Problem) (p y : ℕ) (d : Name) :
    d ∈ trial z p y ↔ Found z d p y := by
  constructor
  · intro h
    obtain ⟨⟨⟨a,l,Y⟩,b,r,X⟩,h0,he⟩ := List.mem_map.mp h
    subst d
    obtain ⟨h,hk⟩ := mem_filter.mp (mem_toList.mp h0)
    obtain ⟨h,hv⟩ := mem_filter.mp h
    obtain ⟨hl,hr⟩ := mem_product.mp h
    obtain ⟨ha,hl⟩ := mem_product.mp hl
    obtain ⟨hb,hr⟩ := mem_product.mp hr
    obtain ⟨hl,hY⟩ := mem_product.mp hl
    obtain ⟨hr,hX⟩ := mem_product.mp hr
    exact ⟨a,ha,b,hb,delta z X,(choice _).mpr ⟨X,hX,rfl⟩,delta z Y,
      (choice _).mpr ⟨Y,hY,rfl⟩,hl,hr,hv,rfl,rfl,hk⟩
  · rintro ⟨a,ha,b,hb,x,hx,y,hy,hl,hr,hv,ea,eb,hc⟩
    obtain ⟨X,hX,rfl⟩ := (choice (z:=z) _).mp hx
    obtain ⟨Y,hY,rfl⟩ := (choice (z:=z) _).mp hy
    let e : Row × Row := ((a,d.l,Y),(b,d.r,X))
    have he : correct z e = d := by
      simp only [e,correct,ea,eb]
    refine List.mem_map.mpr ⟨e,mem_toList.mpr (mem_filter.mpr ⟨?_,?_⟩),he⟩
    · exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hl,hY⟩⟩,
         mem_product.mpr ⟨hb,mem_product.mpr ⟨hr,hX⟩⟩⟩,hv⟩
    · rw [valid,he]
      exact hc

def stream (z : Problem) (t : Fin T → ℤ) (a : Bank T C Q) (i : Fin T) :=
  (univ : Finset (Fin C)).toList.flatMap fun (j : Fin C) =>
    (univ : Finset (Fin Q)).toList.flatMap fun (l : Fin Q) =>
      trial (slot z (t i) j) (a (i,j) l).1 (a (i,j) l).2

theorem stream_iff (z : Problem) (t : Fin T → ℤ) (a : Bank T C Q) (i : Fin T) (d : Name) :
    d ∈ stream z t a i ↔ d ∈ result z t a i := by
  simp only [stream,List.mem_flatMap,mem_toList,mem_univ,true_and,trial_iff,
    result,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨j,l,h⟩
    refine ⟨j,?_⟩
    have hf : finds (slot z (t i) j) d (a (i,j)) := ⟨l,h⟩
    exact mem_filter.mpr ⟨(class_present _ _).mpr (sound h).1,hf⟩
  · rintro ⟨j,hj⟩
    have hf : finds (slot z (t i) j) d (a (i,j)) := (mem_filter.mp hj).2
    obtain ⟨l,h⟩ := hf
    exact ⟨j,l,h⟩

#print axioms choice
#print axioms bill
#print axioms trial_iff
#print axioms stream_iff
end
end Stage50.Inverse
