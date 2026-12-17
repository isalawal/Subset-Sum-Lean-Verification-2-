import Borrow50
namespace Stage50.Fix
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {w i j a k r : Nat} {m u : Mem w} {P : List Instr} {bs : List Nat}

def top (k : Nat) : List Instr :=
  [.load 67 60,.load 68 61,.blt 67 68 (k+8),.blt 68 67 (k+5),.blt 63 64 (k+11),
   .sub 69 67 68,.sub 69 69 65,.blt 63 64 (k+11),
   .sub 69 68 67,.sub 69 69 66,.blt 63 64 (k+11),
   .blt 69 70 (k+13),.mul 69 70 64]

def Stable (m u : Mem w) := ∀ z, z<67 ∨ 69<z → u z=m z

variable (ρ : Mem w) (r : Nat)

private theorem clip (pos : Placed P k (top k)) (h : Unit m) (cap : (m 70).toNat = 15) :
    ∃ t ≤ 2, ∃ u, Traced P ρ ⟨k+11,r,m⟩ t ⟨k+13,r,u⟩ ∧
      (u 69).toNat = min 15 (m 69).toNat ∧ Stable m u := by
  have g (a : Nat) (ha : a<13) := pos a ha
  have t := beginTrace P ρ (k+11) r m
  have t1 := branch t (i:=k+13) (a:=69) (b:=70) (g 11 (by decide)) (by decide) (by decide)
  by_cases e : m 69 < m 70
  · rw [ite_eq_left e] at t1
    rw [BitVec.lt_def,cap] at e
    exact ⟨_,by decide,m,t1,(Nat.min_eq_right (by omega)).symm,fun _ _ => rfl⟩
  rw [ite_eq_right e] at t1
  rw [BitVec.lt_def,cap] at e
  have t2 := mul t1 (i:=69) (a:=70) (b:=64) (g 12 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,by decide,_,t2,?_,?_⟩
  · change (m 70*m 64).toNat = _
    rw [BitVec.toNat_mul,h.one,Nat.mul_one,Nat.mod_eq_of_lt (m 70).isLt,cap,Nat.min_eq_left (by omega)]
  · intro z hz; simp [wr,show z ≠ 69 by omega]

private theorem delta (pos : Placed P k (top k))
    (hx : 128 ≤ (m 60).toNat) (hy : 128 ≤ (m 61).toNat) (h : Unit m)
    (e₀ : (m 69).toNat = 0) (b₁ : (m 65).toNat ≤ 1) (b₂ : (m 66).toNat ≤ 1) :
    ∃ t ≤ 7, ∃ u, Traced P ρ ⟨k,r,m⟩ t ⟨k+11,r,u⟩ ∧ Stable m u ∧
      (u 69).toNat = max ((m (m 60).toNat).toNat-(m (m 61).toNat).toNat-(m 65).toNat)
        ((m (m 61).toNat).toNat-(m (m 60).toNat).toNat-(m 66).toNat) := by
  have g (a : Nat) (ha : a<13) := pos a ha
  have t := beginTrace P ρ k r m
  have t0 := load t (i:=67) (a:=60) (g 0 (by decide)) rfl (by decide) (by omega)
  have t1 := load t0 (i:=68) (a:=61) (g 1 (by decide)) rfl (by decide)
    (show (m 61).toNat ≠ 8 by omega)
  let x := m (m 60).toNat
  let y := m (m 61).toNat
  let v := wr (wr m 67 x) 68 y
  have e : wr m 67 x (wr m 67 x 61).toNat = y := by
    change wr m 67 x (m 61).toNat = _
    simp [wr,show (m 61).toNat ≠ 67 by omega,y]
  have t1' : Traced P ρ ⟨k,r,m⟩ 2 ⟨k+2,r,v⟩ := by unfold v; rw [← e]; exact t1
  have t2 := branch t1' (i:=k+8) (a:=67) (b:=68) (g 2 (by decide)) (by decide) (by decide)
  change Traced P ρ _ 3 ⟨if x < y then k+8 else k+3,r,v⟩ at t2
  have fr : Stable m v := by
    intro z hz
    simp only [v,wr,ite_eq_right (by omega : z ≠ 68),ite_eq_right (by omega : z ≠ 67)]
  have keep (a b : BitVec w) : Stable m (wr (wr v 69 a) 69 b) := by
    intro z hz
    simp only [wr,ite_eq_right (by omega : z ≠ 69),fr _ hz]
  have eqv : v 63 < v 64 := h.lt
  by_cases hl : x < y
  · rw [ite_eq_left hl] at t2
    have t3 := sub t2 (i:=69) (a:=68) (b:=67) (g 8 (by decide)) rfl (by decide) (by decide)
    have t4 := sub t3 (i:=69) (a:=69) (b:=66) (g 9 (by decide)) rfl (by decide) (by decide)
    have t5 := branch t4 (i:=k+11) (a:=63) (b:=64) (g 10 (by decide)) (by decide) (by decide)
    change Traced P ρ _ 6 ⟨if v 63 < v 64 then k+11 else k+11,r,_⟩ at t5
    rw [ite_eq_left eqv] at t5
    have hlt : x.toNat < y.toNat := hl
    refine ⟨_,by decide,_,t5,keep _ _,?_⟩
    change (y-x-m 66).toNat = max (x.toNat-y.toNat-_) (y.toNat-x.toNat-_)
    have hu := BitVec.toNat_sub_of_le (show x ≤ y by rw [BitVec.le_def]; omega)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hu]; omega),hu]; omega
  rw [ite_eq_right hl] at t2
  have t3 := branch t2 (i:=k+5) (a:=68) (b:=67) (g 3 (by decide)) (by decide) (by decide)
  change Traced P ρ _ 4 ⟨if y < x then k+5 else k+4,r,v⟩ at t3
  have hnl : ¬x.toNat < y.toNat := hl
  by_cases hg : y < x
  · rw [ite_eq_left hg] at t3
    have t4 := sub t3 (i:=69) (a:=67) (b:=68) (g 5 (by decide)) rfl (by decide) (by decide)
    have t5 := sub t4 (i:=69) (a:=69) (b:=65) (g 6 (by decide)) rfl (by decide) (by decide)
    have t6 := branch t5 (i:=k+11) (a:=63) (b:=64) (g 7 (by decide)) (by decide) (by decide)
    change Traced P ρ _ 7 ⟨if v 63 < v 64 then k+11 else k+8,r,_⟩ at t6
    rw [ite_eq_left eqv] at t6
    have hgt : y.toNat < x.toNat := hg
    refine ⟨_,by decide,_,t6,keep _ _,?_⟩
    change (x-y-m 65).toNat = max (x.toNat-y.toNat-_) (y.toNat-x.toNat-_)
    have hu := BitVec.toNat_sub_of_le (show y ≤ x by rw [BitVec.le_def]; omega)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hu]; omega),hu]; omega
  rw [ite_eq_right hg] at t3
  have t4 := branch t3 (i:=k+11) (a:=63) (b:=64) (g 4 (by decide)) (by decide) (by decide)
  rw [ite_eq_left eqv] at t4
  have hng : ¬y.toNat < x.toNat := hg
  refine ⟨_,by decide,_,t4,fr,?_⟩
  change (m 69).toNat = max (x.toNat-y.toNat-_) (y.toNat-x.toNat-_)
  omega

theorem top_run (pos : Placed P k (top k))
    (hx : 128 ≤ (m 60).toNat) (hy : 128 ≤ (m 61).toNat) (h : Unit m)
    (e₀ : (m 69).toNat = 0) (b₁ : (m 65).toNat ≤ 1) (b₂ : (m 66).toNat ≤ 1)
    (cap : (m 70).toNat = 15) :
    ∃ t ≤ 9, ∃ u, Traced P ρ ⟨k,r,m⟩ t ⟨k+13,r,u⟩ ∧ Stable m u ∧
      (u 69).toNat = sat (m (m 60).toNat).toNat (m (m 61).toNat).toNat
        (m 65).toNat (m 66).toNat := by
  obtain ⟨t,ht,v,d,f,q⟩ := delta ρ r pos hx hy h e₀ b₁ b₂
  have h' : Unit v := ⟨by rw [f _ (by omega),h.zero],by rw [f _ (by omega),h.one]⟩
  obtain ⟨s,hs,u,d',q',f'⟩ := clip ρ r pos h' (by rw [f _ (by omega),cap])
  exact ⟨_,by omega,u,d.join d',fun z hz => (f' z hz).trans (f z hz),by rw [q',q]; rfl⟩

#print axioms top_run
end Stage50.Fix
