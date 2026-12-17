import Compact50
/- Concrete scan through a bank of names. The input stream may contain
many repeated visits and repeated zero-valued packets. -/
namespace Stage50.Dictionary
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {w pc r D S U a : Nat} {P : List Instr}
  {m u ρ : Mem w} {l xs : List Nat}

def pass (p : Nat) : List Instr :=
  [.one 82,.sub 83 82 82,.sub 71 82 82,
   .blt 80 81 (p+5),.blt 83 82 (p+23),.load 70 80] ++
  step (p+6) ++ [.add 80 80 82,.blt 83 82 (p+3)]

def Code (P : List Instr) (pc : Nat) : Prop :=
  ∀ i, i < 23 → P.getD (pc+i) .reject = (pass pc).getD i .reject

theorem linked (pre tail : List Instr) :
    Code (pre ++ (pass pre.length ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < (pass pre.length).length from hi)]

theorem inner (e : Code P pc) : At P (pc+6) := by
  intro i hi
  rw [Nat.add_assoc,e _ (by omega)]
  have l : ([Instr.one 82,.sub 83 82 82,.sub 71 82 82,
    .blt 80 81 (pc+5),.blt 83 82 (pc+23),.load 70 80] ++ step (pc+6)).length = 21 := rfl
  simp only [pass,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_append_right (by simp)]
  simp

def Untouched (D S U : Nat) (m u : Mem w) :=
  ∀ i, (i < 70 ∨ 83 < i) → (i < D ∨ S+U ≤ i) → u i = m i

structure Read (m : Mem w) (a D U : Nat) (xs : List Nat) : Prop where
  lo : 128 ≤ a
  hi : a + xs.length ≤ D
  start : (m 80).toNat = a
  finish : (m 81).toNat = a + xs.length
  mem : Loaded m a xs
  small : ∀ x ∈ xs, x < U

structure State (m : Mem w) (a D S U : Nat) (l xs : List Nat) : Prop where
  dict : Dict m D S U l
  spare : D+l.length+xs.length ≤ S
  read : Read m a D U xs
  zero : (m 83).toNat = 0
  one : (m 82).toNat = 1

theorem Dict.outside (h : Dict m D S U l)
    (hf : ∀ i, 71 ≤ i → i ≠ 80 → u i = m i) : Dict u D S U l := by
  have := h.safe
  have := h.space
  refine ⟨h.safe,?_,h.room,?_,?_,?_,h.space,h.keys,?_,?_⟩
  · rw [hf _ (by omega) (by omega)]; exact h.fence
  · rw [hf _ (by omega) (by omega)]; exact h.len
  · rw [hf _ (by omega) (by omega)]; exact h.db
  · rw [hf _ (by omega) (by omega)]; exact h.sb
  · intro i v hi; rw [hf _ (by omega) (by omega)]; exact h.dense _ _ hi
  · intro i v hi; rw [hf _ (by omega) (by omega)]; exact h.index _ _ hi

theorem cycle {k : Nat} (h : State m a D S U l (k::xs)) (e : Code P pc)
    (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 18, ∃ z, Traced P ρ ⟨pc+3,r,m⟩ t ⟨pc+3,r,z⟩ ∧
      State z (a+1) D S U (unique l k) xs ∧ Untouched D S U m z := by
  have ha := h.read.lo
  have hb := h.read.hi
  have hc := h.spare
  have hw := h.dict.room
  have hn := h.read.finish
  have hm := h.read.start
  simp only [List.length_cons] at hb hc hn
  have hk := h.read.small k (by simp)
  have h0 := h.read.mem 0 k (by simp)
  have t0 := beginTrace P ρ (pc+3) r m
  have t1 := branch (a:=80) (b:=81) (i:=pc+5) t0 (e 3 (by decide)) (by decide) (by decide)
  rw [ite_eq_left (show m 80 < m 81 by rw [BitVec.lt_def]; omega)] at t1
  have t2 := load (i:=70) (a:=80) t1 (e 5 (by decide)) rfl (by decide) (by omega)
  let v := wr m 70 (m (m 80).toNat)
  have vh : (v 70).toNat = k := by change (m (m 80).toNat).toNat = _; rw [hm]; exact h0
  have vd : Dict v D S U l := h.dict.outside (fun i hi _ => by simp [v,wr,show i ≠ 70 by omega])
  obtain ⟨t,ht,y,ty,dy,fy⟩ := insert vd hk (by omega) vh (inner e) ρ r
  have ff (i : Nat) (hi : 80 ≤ i) (hb : i < D) : y i = m i := by
    rw [fy i (by omega) (by omega) (by omega) (by omega)]
    simp [v,wr,show i ≠ 70 by omega]
  have ty0 := beginTrace P ρ (pc+21) r y
  have ty1 := add (i:=80) (a:=80) (b:=82) ty0 (e 21 (by decide)) rfl (by decide) (by decide)
  let z := wr y 80 (y 80 + y 82)
  have fz (i : Nat) (hi : i ≠ 80) : z i = y i := by simp [z,wr,hi]
  have zz : (z 83).toNat = 0 := by rw [fz _ (by decide),ff _ (by omega) (by omega),h.zero]
  have zo : (z 82).toNat = 1 := by rw [fz _ (by decide),ff _ (by omega) (by omega),h.one]
  have ty2 := branch (a:=83) (b:=82) (i:=pc+3) ty1 (e 22 (by decide)) (by decide) (by decide)
  rw [ite_eq_left (show z 83 < z 82 by rw [BitVec.lt_def,zz,zo];decide)] at ty2
  refine ⟨2+t+2,by omega,z,(t2.join ty).join ty2,⟨dy.outside (fun i _ hi => fz i hi),?_,
    ⟨by omega,by omega,?_,?_,?_,fun x hx => h.read.small x (by simp [hx])⟩,zz,zo⟩,?_⟩
  · unfold unique
    split
    · omega
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · change (y 80+y 82).toNat = _
    rw [BitVec.toNat_add,ff _ (by omega) (by omega),ff _ (by omega) (by omega),hm,h.one,
        Nat.mod_eq_of_lt (by omega)]
  · rw [fz _ (by decide),ff _ (by omega) (by omega),hn]
    omega
  · intro i x hi
    have := (List.getElem?_eq_some_iff.mp hi).choose
    rw [fz _ (by omega),ff _ (by omega) (by omega),show a+1+i = a+(i+1) by omega]
    exact h.read.mem (i+1) x (by simpa using hi)
  · intro i hi hr
    rw [fz _ (by omega), fy _ (by omega) (by omega) (by omega) (by omega)]
    simp [v,wr,show i ≠ 70 by omega]

theorem scan (h : State m a D S U l xs) (e : Code P pc) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 18*xs.length+2, ∃ z, Traced P ρ ⟨pc+3,r,m⟩ t ⟨pc+23,r,z⟩ ∧
      Dict z D S U (xs.foldl unique l) ∧ Untouched D S U m z := by
  induction xs generalizing a m l with
  | nil =>
    have hm := h.read.start
    have he := h.read.finish
    have t0 := beginTrace P ρ (pc+3) r m
    have t1 := branch (a:=80) (b:=81) (i:=pc+5) t0 (e 3 (by decide)) (by decide) (by decide)
    rw [ite_eq_right (show ¬m 80 < m 81 by rw [BitVec.lt_def,hm,he]; simp)] at t1
    have t2 := branch (a:=83) (b:=82) (i:=pc+23) t1 (e 4 (by decide)) (by decide) (by decide)
    rw [ite_eq_left (show m 83 < m 82 by rw [BitVec.lt_def,h.zero,h.one]; decide)] at t2
    exact ⟨2,by decide,m,t2,h.dict,fun _ _ _ => rfl⟩
  | cons k xs ih =>
    obtain ⟨t,ht,y,ty,hy,fy⟩ := cycle h e ρ r
    obtain ⟨j,hj,z,tz,hz,fz⟩ := ih hy
    rw [List.length_cons]
    exact ⟨t+j,by omega,z,ty.join tz,hz,fun i hi hr => (fz i hi hr).trans (fy i hi hr)⟩

#print axioms linked
#print axioms inner
#print axioms Dict.outside
#print axioms cycle
#print axioms scan
end Stage50.Dictionary
