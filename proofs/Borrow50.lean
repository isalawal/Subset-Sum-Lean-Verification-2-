import Digits50
namespace Stage50.Fix
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {w i j a k r : Nat} {m u : Mem w} {P Q R : List Instr} {bs : List Nat}

def Placed (P : List Instr) (k : Nat) (Q : List Instr) :=
  ∀ i, i < Q.length → P.getD (k+i) .reject = Q.getD i .reject

theorem Placed.append (pre tail : List Instr) : Placed (pre ++ (Q ++ tail)) pre.length Q := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left hi]

theorem Placed.fst (h : Placed P k (Q ++ R)) : Placed P k Q := by
  intro i hi
  rw [h _ (by rw [List.length_append]; omega)]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem Placed.snd (h : Placed P k (Q ++ R)) : Placed P (k+Q.length) R := by
  intro i hi
  rw [Nat.add_assoc,h _ (by rw [List.length_append]; omega)]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

def pair (k : Nat) : List Instr :=
  [.load 67 60,.load 68 61,.blt 67 68 (k+8),.blt 68 67 (k+5),.blt 63 64 (k+10),
   .sub 65 64 64,.one 66,.blt 63 64 (k+10),.one 65,.sub 66 64 64]

def walk (k : Nat) : List Instr :=
  pair k ++ [.add 60 60 64,.add 61 61 64,.blt 60 62 k]

def Keep (m u : Mem w) :=
  ∀ z, z < 60 ∨ 62 ≤ z ∧ z < 65 ∨ 68 < z → u z = m z

theorem Keep.trans {v : Mem w} (h : Keep m u) (g : Keep u v) : Keep m v :=
  fun z hz => (g z hz).trans (h z hz)

structure Unit (m : Mem w) : Prop where
  zero : (m 63).toNat = 0
  one : (m 64).toNat = 1

theorem Unit.lt (h : Unit m) : m 63 < m 64 := by
  rw [BitVec.lt_def,h.zero,h.one]; decide

theorem Unit.stay (h : Unit m) (f : Keep m u) : Unit u :=
  ⟨by rw [f _ (by omega),h.zero],by rw [f _ (by omega),h.one]⟩

theorem Unit.val (h : Unit m) : (1 : BitVec w).toNat = 1 := by
  have := h.one
  apply BitVec.toNat_one
  cases w <;> simp at * <;> omega

variable (ρ : Mem w) (r : Nat)

theorem pair_run (pos : Placed P k (pair k))
    (hx : 128 ≤ (m 60).toNat) (hy : 128 ≤ (m 61).toNat) (h : Unit m) :
    ∃ t ≤ 7, ∃ u, Traced P ρ ⟨k,r,m⟩ t ⟨k+10,r,u⟩ ∧ Keep m u ∧ u 60 = m 60 ∧ u 61 = m 61 ∧
      (u 65).toNat = borrow (m (m 60).toNat).toNat (m (m 61).toNat).toNat (m 65).toNat ∧
      (u 66).toNat = borrow (m (m 61).toNat).toNat (m (m 60).toNat).toNat (m 66).toNat := by
  have g (a : Nat) (ha : a<10) := pos a ha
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
  have fr : Keep m v := by
    intro z hz
    simp only [v,wr,ite_eq_right (by omega : z ≠ 68),ite_eq_right (by omega : z ≠ 67)]
  have keep (a b : BitVec w) : Keep m (wr (wr v 65 a) 66 b) := by
    intro z hz
    simp only [wr,ite_eq_right (by omega : z ≠ 65),ite_eq_right (by omega : z ≠ 66),fr _ hz]
  have eqv : v 63 < v 64 := h.lt
  have h0 : (v 64-v 64).toNat = 0 := by rw [BitVec.sub_self]; rfl
  by_cases hl : x < y
  · rw [ite_eq_left hl] at t2
    have t3 := one t2 (i:=65) (g 8 (by decide)) rfl
    have t4 := sub t3 (i:=66) (a:=64) (b:=64) (g 9 (by decide)) rfl (by decide) (by decide)
    have hlt : x.toNat < y.toNat := hl
    refine ⟨_,by decide,_,t4,keep _ _,rfl,rfl,?_,?_⟩
    · change (1 : BitVec w).toNat = borrow x.toNat y.toNat _
      rw [borrow,ite_eq_left hlt,h.val]
    · change (v 64-v 64).toNat = borrow y.toNat x.toNat _
      rw [borrow,ite_eq_right (by omega),ite_eq_left hlt,h0]
  rw [ite_eq_right hl] at t2
  have t3 := branch t2 (i:=k+5) (a:=68) (b:=67) (g 3 (by decide)) (by decide) (by decide)
  change Traced P ρ _ 4 ⟨if y < x then k+5 else k+4,r,v⟩ at t3
  have hnl : ¬x.toNat < y.toNat := hl
  by_cases hg : y < x
  · rw [ite_eq_left hg] at t3
    have t4 := sub t3 (i:=65) (a:=64) (b:=64) (g 5 (by decide)) rfl (by decide) (by decide)
    have t5 := one t4 (i:=66) (g 6 (by decide)) rfl
    have t6 := branch t5 (i:=k+10) (a:=63) (b:=64) (g 7 (by decide)) (by decide) (by decide)
    change Traced P ρ _ 7 ⟨if v 63 < v 64 then k+10 else k+8,r,_⟩ at t6
    rw [ite_eq_left eqv] at t6
    have hgt : y.toNat < x.toNat := hg
    refine ⟨_,by decide,_,t6,keep _ _,rfl,rfl,?_,?_⟩
    · change (v 64-v 64).toNat = borrow x.toNat y.toNat _
      rw [borrow,ite_eq_right hnl,ite_eq_left hgt,h0]
    · change (1 : BitVec w).toNat = borrow y.toNat x.toNat _
      rw [borrow,ite_eq_left hgt,h.val]
  rw [ite_eq_right hg] at t3
  have t4 := branch t3 (i:=k+10) (a:=63) (b:=64) (g 4 (by decide)) (by decide) (by decide)
  rw [ite_eq_left eqv] at t4
  have hng : ¬y.toNat < x.toNat := hg
  refine ⟨_,by decide,_,t4,fr,rfl,rfl,?_,?_⟩
  · change (m 65).toNat = borrow x.toNat y.toNat _
    rw [borrow,ite_eq_right hnl,ite_eq_right hng]
  · change (m 66).toNat = borrow y.toNat x.toNat _
    rw [borrow,ite_eq_right hng,ite_eq_right hnl]

def nextPC (k n : Nat) := if n=0 then k+13 else k

theorem walk_run (pos : Placed P k (walk k)) (h : Unit m)
    (hx : (m 60).toNat=i) (hy : (m 61).toNat=j) (he : (m 62).toNat = i+bs.length)
    (hi : 128 ≤ i) (hj : 128 ≤ j) (hw : j+bs.length < 2^w)
    (vx : Valid m i bs) (vy : Valid m j bs) :
    ∃ t ≤ 10*bs.length, ∃ u, Traced P ρ ⟨nextPC k bs.length,r,m⟩ t ⟨k+13,r,u⟩ ∧
      Keep m u ∧ (u 60).toNat=i+bs.length ∧ (u 61).toNat=j+bs.length ∧
      (u 65).toNat = borrow (low m i bs) (low m j bs) (m 65).toNat ∧
      (u 66).toNat = borrow (low m j bs) (low m i bs) (m 66).toNat := by
  induction bs generalizing m i j with
  | nil =>
    exact ⟨0,by simp,_,beginTrace P ρ (k+13) r m,fun _ _ => rfl,hx,hy,rfl,rfl⟩
  | cons d bs ih =>
    rw [List.length_cons] at he hw ⊢
    obtain ⟨t,ht,u,hd,hf,hx',hy',h65,h66⟩ :=
      pair_run ρ r (Placed.fst (Q:=pair k) pos) (by omega) (by omega) h
    have g (a : Nat) (ha : a<13) := pos a ha
    have t1 := add hd (i:=60) (a:=60) (b:=64) (g 10 (by decide)) rfl (by decide) (by decide)
    have t2 := add t1 (i:=61) (a:=61) (b:=64) (g 11 (by decide)) rfl (by decide) (by decide)
    have t3 := branch t2 (i:=k) (a:=60) (b:=62) (g 12 (by decide)) (by decide) (by decide)
    let v := wr (wr u 60 (u 60+u 64)) 61 (u 61+u 64)
    have fr : Keep m v := by
      intro z hz
      simp only [v,wr,ite_eq_right (by omega : z ≠ 60),ite_eq_right (by omega : z ≠ 61),hf _ hz]
    have h64 := (h.stay hf).one
    have pi : (v 60).toNat = i+1 := by
      change (u 60+u 64).toNat = _
      rw [BitVec.toNat_add,hx',hx,h64,Nat.mod_eq_of_lt (by omega)]
    have pj : (v 61).toNat = j+1 := by
      change (u 61+u 64).toNat = _
      rw [BitVec.toNat_add,hy',hy,h64,Nat.mod_eq_of_lt (by omega)]
    have pe : (v 62).toNat = i+1+bs.length := by rw [fr _ (by omega),he]; omega
    have hc : (if v 60 < v 62 then k else k+13) = nextPC k bs.length := by
      simp only [BitVec.lt_def,pi,pe,nextPC]
      split <;> split <;> omega
    change Traced P ρ _ (t+1+1+1) ⟨if v 60 < v 62 then k else k+13,r,v⟩ at t3
    rw [hc] at t3
    obtain ⟨lx,ex⟩ := transport (u:=v) (m:=m) (bs:=bs) (i:=i+1) (fun z hz _ => fr z (by omega))
    obtain ⟨ly,ey⟩ := transport (u:=v) (m:=m) (bs:=bs) (i:=j+1) (fun z hz _ => fr z (by omega))
    obtain ⟨t',ht',out,hn,fo,oi,oj,ho,ho'⟩ :=
      ih (h.stay fr) pi pj pe (by omega) (by omega) (by omega) (ex.mpr vx.2) (ey.mpr vy.2)
    have e65 : (v 65).toNat = borrow (m i).toNat (m j).toNat (m 65).toNat := by
      rw [hx,hy] at h65; exact h65
    have e66 : (v 66).toNat = borrow (m j).toNat (m i).toNat (m 66).toNat := by
      rw [hx,hy] at h66; exact h66
    refine ⟨_,by omega,_,t3.join hn,?_,by omega,by omega,?_,?_⟩
    · exact fr.trans fo
    · rw [ho,lx,ly,e65,borrow_cons (bs:=bs) vx.1 vy.1]
    · rw [ho',lx,ly,e66,borrow_cons (bs:=bs) vy.1 vx.1]

#print axioms pair_run
#print axioms walk_run
end Stage50.Fix
