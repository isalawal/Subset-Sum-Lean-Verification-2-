import Saturate50
namespace Stage50.Fix
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {w i j k n K : Nat} {X Y : Int} {m u : Mem w} {P : List Instr} {bs : List Nat}

theorem Signed.stay (h : Signed m i bs K X) (f : ∀ z, i ≤ z → z ≤ i+bs.length → u z=m z) :
    Signed u i bs K X := by
  obtain ⟨d,v⟩ := transport (u:=u) (m:=m) (i:=i) (bs:=bs) (fun z h₁ h₂ => f z h₁ (by omega))
  exact ⟨v.mpr h.1,by rw [read,d,f _ (by omega) (by omega)]; exact h.2⟩

def boot : List Instr :=
  [.one 64,.sub 63 64 64,.sub 65 64 64,.sub 66 64 64,.sub 69 64 64,
   .add 70 64 64,.mul 70 70 70,.add 62 70 70,.add 62 60 62,.mul 70 70 70,.sub 70 70 64]

def scalar (k : Nat) :=
  boot ++ (walk (k+11) ++ (top (k+24) ++ [.add 60 60 64,.add 61 61 64]))

theorem scalar_length (k : Nat) : (scalar k).length = 39 := rfl

private theorem boot_run (ρ : Mem w) (r : Nat) (pos : Placed P k boot)
    (hw : 5 ≤ w) (wi : (m 60).toNat+8 < 2^w) :
    ∃ u, Traced P ρ ⟨k,r,m⟩ 11 ⟨k+11,r,u⟩ ∧ Unit u ∧
      (u 62).toNat=(m 60).toNat+8 ∧ (u 65).toNat=0 ∧ (u 66).toNat=0 ∧
      (u 69).toNat=0 ∧ (u 70).toNat=15 ∧ ∀ z, z<62 ∨ 70<z → u z=m z := by
  have g (a : Nat) (ha : a<11) := pos a ha
  have t := beginTrace P ρ k r m
  have t0 := one t (i:=64) (g 0 (by decide)) rfl
  have t1 := sub t0 (i:=63) (a:=64) (b:=64) (g 1 (by decide)) rfl (by decide) (by decide)
  have t2 := sub t1 (i:=65) (a:=64) (b:=64) (g 2 (by decide)) rfl (by decide) (by decide)
  have t3 := sub t2 (i:=66) (a:=64) (b:=64) (g 3 (by decide)) rfl (by decide) (by decide)
  have t4 := sub t3 (i:=69) (a:=64) (b:=64) (g 4 (by decide)) rfl (by decide) (by decide)
  have t5 := add t4 (i:=70) (a:=64) (b:=64) (g 5 (by decide)) rfl (by decide) (by decide)
  have t6 := mul t5 (i:=70) (a:=70) (b:=70) (g 6 (by decide)) rfl (by decide) (by decide)
  have t7 := add t6 (i:=62) (a:=70) (b:=70) (g 7 (by decide)) rfl (by decide) (by decide)
  have t8 := add t7 (i:=62) (a:=60) (b:=62) (g 8 (by decide)) rfl (by decide) (by decide)
  have t9 := mul t8 (i:=70) (a:=70) (b:=70) (g 9 (by decide)) rfl (by decide) (by decide)
  have t10 := sub t9 (i:=70) (a:=70) (b:=64) (g 10 (by decide)) rfl (by decide) (by decide)
  have cap : 32 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  let d := (1 : BitVec w) + 1
  let q := d*d
  have ho : (1 : BitVec w).toNat=1 := BitVec.toNat_one (by omega)
  have hz : ((1 : BitVec w)-1).toNat=0 := by rw [BitVec.sub_self]; rfl
  have hd : d.toNat=2 := by unfold d; rw [BitVec.toNat_add,ho,Nat.mod_eq_of_lt (by omega)]
  have hq : q.toNat=4 := by unfold q; rw [BitVec.toNat_mul,hd,Nat.mod_eq_of_lt (by omega)]
  have h₈ : (q+q).toNat=8 := by rw [BitVec.toNat_add,hq,Nat.mod_eq_of_lt (by omega)]
  have h₁₆ : (q*q).toNat=16 := by rw [BitVec.toNat_mul,hq,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,t10,⟨hz,ho⟩,?_,hz,hz,hz,?_,?_⟩
  · change (m 60+(q+q)).toNat=_
    rw [BitVec.toNat_add,h₈,Nat.mod_eq_of_lt wi]
  · change (q*q-1).toNat=_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,ho,h₁₆]; decide),h₁₆,ho]
  · intro z hz
    simp only [wr,ite_eq_right (by omega : z≠62),ite_eq_right (by omega : z≠63),
      ite_eq_right (by omega : z≠64),ite_eq_right (by omega : z≠65),
      ite_eq_right (by omega : z≠66),ite_eq_right (by omega : z≠69),
      ite_eq_right (by omega : z≠70)]

/-- One real or imaginary component of a difference. The result remains exact
    even for saturated inputs and maximal high limbs. Both cursors advance
    to the next vector and the random tape stays untouched. -/
theorem scalar_run (ρ : Mem w) (r : Nat) (pos : Placed P k (scalar k))
    (hw : 5 ≤ w) (hn : 1 ≤ n) (hx : (m 60).toNat=i) (hy : (m 61).toNat=j)
    (hi : 128 ≤ i) (hj : 128 ≤ j) (wi : i+9 < 2^w) (wj : j+9 < 2^w)
    (vx : Signed m i (digits n) K X) (vy : Signed m j (digits n) K Y) :
    ∃ t ≤ 106, ∃ u, Traced P ρ ⟨k,r,m⟩ t ⟨k+39,r,u⟩ ∧
    (u 60).toNat=i+9 ∧ (u 61).toNat=j+9 ∧ (u 69).toNat=nibble X Y (digits n).prod ∧
    ∀ z, z<60 ∨ 70<z → u z=m z := by
  have p₀ : Placed P k boot := Placed.fst (Q:=boot) pos
  have p₁ : Placed P (k+11) (walk (k+11)) := pos.snd.fst
  have p₂ : Placed P (k+24) (top (k+24)) := pos.snd.snd.fst
  have p₃ : Placed P (k+37) [.add 60 60 64,.add 61 61 64] := pos.snd.snd.snd
  obtain ⟨b,db,h,he,hx₀,hy₀,h₀,h₁₅,fb⟩ := boot_run ρ r p₀ hw (m:=m) (by omega)
  have xb := vx.stay (u:=b) (fun z hz _ => fb z (by omega))
  have yb := vy.stay (u:=b) (fun z hz _ => fb z (by omega))
  have hl : (digits n).length = 8 := rfl
  obtain ⟨s,hs,c,dc,fc,xi,yj,h₆₅,h₆₆⟩ :=
    walk_run ρ r p₁ h (by rw [fb _ (by omega),hx]) (by rw [fb _ (by omega),hy])
      (by omega) hi hj (by omega) xb.1 yb.1
  rw [hx₀] at h₆₅
  rw [hy₀] at h₆₆
  have hc := h.stay fc
  obtain ⟨t,ht,d,dd,fd,hv⟩ := top_run ρ r p₂ (by omega) (by omega) hc
    (by rw [fc _ (by omega),h₀]) (by rw [h₆₅]; exact borrow_bit (by decide))
    (by rw [h₆₆]; exact borrow_bit (by decide)) (by rw [fc _ (by omega),h₁₅])
  rw [xi,yj,fc _ (by omega),fc _ (by omega),h₆₅,h₆₆,sat_signed xb yb] at hv
  have r₁ := add dd (i:=60) (a:=60) (b:=64) (p₃ 0 (by decide)) rfl (by decide) (by decide)
  have r₂ := add r₁ (i:=61) (a:=61) (b:=64) (p₃ 1 (by decide)) rfl (by decide) (by decide)
  have f : Traced P ρ ⟨k+11,r,b⟩ s ⟨k+24,r,c⟩ := dc
  have g : (d 64).toNat = 1 := (congrArg BitVec.toNat (fd 64 (by omega))).trans hc.one
  rw [hl] at hs xi yj
  refine ⟨_,by omega,_,(db.join f).join r₂,?_,?_,hv,?_⟩
  · change (d 60+d 64).toNat=_
    rw [BitVec.toNat_add,g,fd _ (by omega),xi,Nat.mod_eq_of_lt (by omega)]
  · change (d 61+d 64).toNat=_
    rw [BitVec.toNat_add,g,fd _ (by omega),yj,Nat.mod_eq_of_lt (by omega)]
  · intro z hz
    simp only [wr,ite_eq_right (by omega : z≠60),ite_eq_right (by omega : z≠61)]
    exact (fd _ (by omega)).trans ((fc _ (by omega)).trans (fb _ (by omega)))

#print axioms Signed.stay
#print axioms scalar_run
end Stage50.Fix
