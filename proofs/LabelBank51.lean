import AliasPrimary51

/-! Frozen checksum label construction. The two draws always occur,
    including the residue of an inactive token. The physical sentinel
    is P, exactly as symmetric.py labels_for. Flattened row-major
    order for one block, without new randomness or skipped draws. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

def labelFill51 (p : Nat) : List Instr :=
  [.rand 44,.rem 44 44 18,.rand 45,.rem 45 45 40,
   .blt 44 19 (p+6),.add 45 40 83,
   .store 16 45,.add 16 16 82,.blt 16 17 p]

def LabelAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i<9 → P.getD (p+i) .reject=(labelFill51 p).getD i .reject

def labelValue (ρ : Mem w) (D a q r j : Nat) : Nat :=
  if (ρ (r+2*j)).toNat%D<a then (ρ (r+2*j+1)).toNat%q else q

theorem label_token_trace (e : LabelAt P p) (r : Nat)
    (zero : m 83=0) :
    ∃ t≤6, ∃ u, Traced P ρ ⟨p,r,m⟩ t ⟨p+6,r+2,u⟩ ∧
      (u 45).toNat=labelValue ρ (m 18).toNat (m 19).toNat (m 40).toNat r 0 ∧
      (∀ i, i≠44 → i≠45 → u i=m i) := by
  have t1 := Stage50.Opening.draw (ρ:=ρ) (m:=m) (r:=r) (e 0 (by decide)) (by decide)
  have t2 := prep_rem (i:=44) (a:=44) (b:=18) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  let v := wr (wr m 44 (ρ r)) 44 (ρ r%m 18)
  have t2' : Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r+1,v⟩ := t2
  have t3 := Stage50.Opening.draw (ρ:=ρ) (m:=v) (r:=r+1) (e 2 (by decide)) (by decide)
  have t4 := prep_rem (i:=45) (a:=45) (b:=40) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  let z := wr (wr v 45 (ρ (r+1))) 45 (ρ (r+1)%m 40)
  have t4' : Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r+2,z⟩ := t2'.join t4
  have f (i : Nat) (h1:i≠44) (h2:i≠45) : z i=m i := by simp [z,v,wr,h1,h2]
  have cond : z 44<z 19 ↔ (ρ r).toNat%(m 18).toNat<(m 19).toNat := by
    rw [BitVec.lt_def,f 19 (by decide) (by decide)]
    change (ρ r%m 18).toNat < (m 19).toNat ↔ _
    rw [BitVec.toNat_umod]
  have t5 := branch (a:=44) (b:=19) (i:=p+6) t4' (e 4 (by decide)) (by decide) (by decide)
  by_cases on : (ρ r).toNat%(m 18).toNat<(m 19).toNat
  · rw [ite_eq_left (cond.mpr on)] at t5
    refine ⟨5,by decide,z,t5,?_,f⟩
    simp only [labelValue,Nat.mul_zero,Nat.add_zero,if_pos on]
    change (ρ (r+1)%m 40).toNat=_
    rw [BitVec.toNat_umod]
  · rw [ite_eq_right (mt cond.mp on)] at t5
    have t6 := add (i:=45) (a:=40) (b:=83) t5 (e 5 (by decide)) rfl (by decide) (by decide)
    let u := wr z 45 (m 40)
    have t6' : Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r+2,u⟩ := by
      simpa [u,f 40 (by decide) (by decide),f 83 (by decide) (by decide),zero] using t6
    refine ⟨6,by decide,u,t6',?_,?_⟩
    · simp only [labelValue,Nat.mul_zero,Nat.add_zero,if_neg on]; rfl
    · intro i h1 h2; simp only [u,wr,if_neg h2]; exact f i h1 h2

structure LabelInv (ρ m : Mem w) (F n D a q r j : Nat) : Prop where
  safe : 128≤F
  fence : (m 127).toNat≤F
  room : F+n<2^w
  bound : j≤n
  ptr : (m 16).toNat=F+j
  finish : (m 17).toNat=F+n
  denom : (m 18).toNat=D
  active : (m 19).toNat=a
  prime : (m 40).toNat=q
  one : (m 82).toNat=1
  zero : m 83=0
  occupied : ∀ i, i<j → (m (F+i)).toNat=labelValue ρ D a q r i

def LabelFrame (m u : Mem w) (F n : Nat) : Prop :=
  ∀ i, i≠16 → i≠44 → i≠45 → (i<F ∨ F+n≤i) → u i=m i

theorem LabelFrame.trans {u v : Mem w} {F n : Nat}
    (a : LabelFrame m u F n) (b : LabelFrame u v F n) :
    LabelFrame m v F n := fun i h1 h2 h3 h4 => (b i h1 h2 h3 h4).trans (a i h1 h2 h3 h4)

theorem label_iter51 {F n D a q r j : Nat}
    (h : LabelInv ρ m F n D a q r j) (hj : j<n)
    (e : LabelAt P p) :
    ∃ t≤9, ∃ u, Traced P ρ ⟨p,r+2*j,m⟩ t
      ⟨if j+1<n then p else p+9,r+2*(j+1),u⟩ ∧
      LabelInv ρ u F n D a q r (j+1) ∧ LabelFrame m u F n := by
  have hs := h.safe
  have hr := h.room
  obtain ⟨t,ht,v,tv,val,fv⟩ := label_token_trace (m:=m) (ρ:=ρ) e (r+2*j) h.zero
  have vp : (v 16).toNat=F+j := by rw [fv 16 (by decide) (by decide)]; exact h.ptr
  have vf : (v 127).toNat≤F := by rw [fv 127 (by decide) (by decide)]; exact h.fence
  have zval : (v 45).toNat=labelValue ρ D a q r j := by
    rw [val,h.denom,h.active,h.prime]
    simp only [labelValue,Nat.mul_zero,Nat.add_zero]
  have t1 := store (a:=16) (b:=45) (beginTrace P ρ (p+6) (r+2*j+2) v)
    (e 6 (by decide)) (by decide) (by decide) (by rw [vp]; omega) (by rw [vp]; omega)
  let z := wr v (F+j) (v 45)
  have t1' : Traced P ρ ⟨p+6,r+2*j+2,v⟩ 1 ⟨p+7,r+2*j+2,z⟩ := by
    simpa only [vp,z] using t1
  have zp : z 16=v 16 := by simp [z,wr,show 16≠F+j by omega]
  have zo : z 82=v 82 := by simp [z,wr,show 82≠F+j by omega]
  have t2 := add (i:=16) (a:=16) (b:=82) t1' (e 7 (by decide)) rfl (by decide) (by decide)
  let u := wr z 16 (v 16+v 82)
  have t2' : Traced P ρ ⟨p+6,r+2*j+2,v⟩ 2 ⟨p+8,r+2*j+2,u⟩ := by
    simpa only [u,zp,zo] using t2
  have f (i : Nat) (h1:i≠16) (h2:i≠44) (h3:i≠45) (h4:i≠F+j) : u i=m i := by
    simp only [u,z,wr,if_neg h1,if_neg h4]; exact fv i h2 h3
  have vo : (v 82).toNat=1 := by rw [fv 82 (by decide) (by decide)]; exact h.one
  have up : (u 16).toNat=F+(j+1) := by
    simpa [u,wr,Nat.add_assoc] using alloc_add_exact vp vo (by omega)
  have ue : (u 17).toNat=F+n := by rw [f 17 (by decide) (by decide) (by decide) (by omega)]; exact h.finish
  have t3 := branch (a:=16) (b:=17) (i:=p) t2' (e 8 (by decide)) (by decide) (by decide)
  have cond : u 16<u 17 ↔ j+1<n := by rw [BitVec.lt_def,up,ue]; omega
  have tail : Traced P ρ ⟨p+6,r+2*j+2,v⟩ 3
      ⟨if j+1<n then p else p+9,r+2*j+2,u⟩ := by
    by_cases hlt : j+1<n
    · rw [ite_eq_left (cond.mpr hlt)] at t3
      rw [ite_eq_left hlt]; exact t3
    · rw [ite_eq_right (mt cond.mp hlt)] at t3
      rw [ite_eq_right hlt]; exact t3
  refine ⟨t+3,by omega,u,?_,⟨hs,?_,hr,by omega,up,ue,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [show r+2*(j+1)=r+2*j+2 by omega]
    exact tv.join tail
  · rw [f 127 (by decide) (by decide) (by decide) (by omega)]; exact h.fence
  · rw [f 18 (by decide) (by decide) (by decide) (by omega)]; exact h.denom
  · rw [f 19 (by decide) (by decide) (by decide) (by omega)]; exact h.active
  · rw [f 40 (by decide) (by decide) (by decide) (by omega)]; exact h.prime
  · rw [f 82 (by decide) (by decide) (by decide) (by omega)]; exact h.one
  · rw [f 83 (by decide) (by decide) (by decide) (by omega)]; exact h.zero
  · intro i hi
    by_cases eq : i=j
    · subst i
      have same : u (F+j)=v 45 := by simp [u,z,wr,show F+j≠16 by omega]
      rw [same]; exact zval
    · rw [f _ (by omega) (by omega) (by omega) (by omega)]
      exact h.occupied i (by omega)
  · intro i h1 h2 h3 h4; exact f i h1 h2 h3 (by omega)

/-- Complete physical bank fill, not just one draw. Both random words
    per token are retained in the same actual tape law. -/
theorem label_all51 {F n D a q r j : Nat}
    (h : LabelInv ρ m F n D a q r j) (e : LabelAt P p) :
    ∃ t≤9*(n-j), ∃ u, Traced P ρ ⟨if j<n then p else p+9,r+2*j,m⟩ t
      ⟨p+9,r+2*n,u⟩ ∧ LabelInv ρ u F n D a q r n ∧ LabelFrame m u F n := by
  suffices main : ∀ k j (m : Mem w), n-j=k → LabelInv ρ m F n D a q r j →
    ∃ t≤9*k, ∃ u, Traced P ρ ⟨if j<n then p else p+9,r+2*j,m⟩ t
      ⟨p+9,r+2*n,u⟩ ∧ LabelInv ρ u F n D a q r n ∧ LabelFrame m u F n
    from main (n-j) j m rfl h
  intro k
  induction k with
  | zero =>
    intro j m hk h
    have := h.bound
    have eq : j=n := by omega
    subst j
    simp only [Nat.lt_irrefl,↓reduceIte,Nat.mul_zero]
    exact ⟨0,by decide,m,beginTrace _ _ _ _ _,h,fun _ _ _ _ _ => rfl⟩
  | succ k ih =>
    intro j m hk h
    have hj : j<n := by omega
    obtain ⟨t,ht,u,tu,hu,fu⟩ := label_iter51 h hj e
    obtain ⟨s,hs,v,tv,hv,fv⟩ := ih (j+1) u (by omega) hu
    rw [ite_eq_left hj]
    exact ⟨t+s,by omega,v,tu.join tv,hv,fu.trans fv⟩

#print axioms label_token_trace
#print axioms label_iter51
#print axioms label_all51
end Stage51.Composition
