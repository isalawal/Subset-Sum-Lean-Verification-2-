import Stage49.ram.proof.Recovery
/- A sparse-set dictionary in the protected source language. Emptying
it requires clearing only the length. Back pointers can be arbitrary. -/
namespace Stage50.Dictionary
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch patchState patchOutcome)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {w a b j pc r D S U k : Nat} {P : List Instr} {s : Config w}
  {m ρ : Mem w} {l : List Nat}

theorem store (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .store a b) (ha : a ≠ 8) (hb : b ≠ 8)
    (hg : (m 127).toNat ≤ (m a).toNat) (hn : (m a).toNat ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m (m a).toNat (m b)⟩ := by
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,hg]
  · intro B; rw [e]; simp [allowed,addrOK,patch,ha]
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← move _ _ _ _ hn]; rfl

/-- Dense vector D holds keys. The inverse vector S has one valid slot
per live key. Nothing at all is assumed of its other cells. -/
structure Dict (m : Mem w) (D S U : Nat) (l : List Nat) : Prop where
  safe : 128 ≤ D
  fence : (m 127).toNat ≤ D
  room : S+U < 2^w
  len : (m 71).toNat = l.length
  db : (m 72).toNat = D
  sb : (m 73).toNat = S
  space : D + l.length ≤ S
  keys : ∀ (i v : Nat), l[i]? = some v → v < U
  dense : ∀ (i v : Nat), l[i]? = some v → (m (D+i)).toNat = v
  index : ∀ (i v : Nat), l[i]? = some v → (m (S+v)).toNat = i

def step (p : Nat) : List Instr :=
  [.one 74, .sub 79 74 74, .add 75 73 70, .load 76 75,
   .blt 76 71 (p+6), .blt 79 74 (p+11),
   .add 77 72 76, .load 78 77,
   .blt 78 70 (p+11), .blt 70 78 (p+11), .blt 79 74 (p+15),
   .add 77 72 71, .store 75 71, .store 77 70, .add 71 71 74]

def At (P : List Instr) (p : Nat) :=
  ∀ i, i < 15 → P.getD (p+i) .reject = (step p).getD i .reject

theorem placed (pre tail : List Instr) :
    At (pre ++ (step pre.length ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < (step pre.length).length from hi)]

def Frame (m u : Mem w) := ∀ i, i < 74 ∨ 79 < i → u i = m i

theorem Dict.frame {u : Mem w} (h : Dict m D S U l) (f : Frame m u) :
    Dict u D S U l := by
  have := h.safe
  have := h.space
  refine ⟨h.safe,?_,h.room,?_,?_,?_,h.space,h.keys,?_,?_⟩
  · rw [f _ (by omega)]; exact h.fence
  · rw [f _ (by omega)]; exact h.len
  · rw [f _ (by omega)]; exact h.db
  · rw [f _ (by omega)]; exact h.sb
  · intro i v hv; rw [f _ (by omega)]; exact h.dense i v hv
  · intro i v hv; rw [f _ (by omega)]; exact h.index i v hv

theorem Dict.hit (h : Dict m D S U l) (k : Nat) :
    k ∈ l ↔ (m (S+k)).toNat < l.length ∧ (m (D+(m (S+k)).toNat)).toNat = k := by
  constructor
  · intro he
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    rw [h.index i k hi]
    exact ⟨List.getElem?_eq_some_iff.mp hi |>.choose, h.dense i k hi⟩
  · rintro ⟨hi,hk⟩
    let i := (m (S+k)).toNat
    have hl : l[i]? = some l[i] := List.getElem?_eq_getElem hi
    rw [h.dense _ _ hl] at hk
    exact hk ▸ List.getElem_mem hi

theorem zero_lt_one (h : 0 < w) : (0:BitVec w) < 1 := by
  have ho : (1:BitVec w).toNat = 1 := BitVec.toNat_one (by omega)
  rw [BitVec.lt_def,ho]
  exact Nat.zero_lt_one

theorem probe (h : Dict m D S U l) (hk : k < U) (he : (m 70).toNat = k)
    (e : At P pc) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 10, ∃ u, Traced P ρ ⟨pc,r,m⟩ t
      ⟨if k ∈ l then pc+15 else pc+11,r,u⟩ ∧ Frame m u ∧
      (u 75).toNat = S+k ∧ (u 74).toNat = 1 := by
  have hw := h.room
  have hs := h.safe
  have hd := h.space
  have hw0 : 0 < w := by
    apply Nat.lt_of_not_ge; intro h0
    rw [show w = 0 by omega] at hw
    simp at hw
    omega
  have ho : (1:BitVec w).toNat = 1 := BitVec.toNat_one (by omega)
  have hp : (m 73 + m 70).toNat = S+k := by
    rw [BitVec.toNat_add,h.sb,he,Nat.mod_eq_of_lt (by omega)]
  let p := wr (wr (wr m 74 1) 79 0) 75 (m 73 + m 70)
  let z := wr p 76 (m (S+k))
  have t0 := beginTrace P ρ pc r m
  have t1 := one (i:=74) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=79) (a:=74) (b:=74) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=75) (a:=73) (b:=70) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  change Traced P ρ ⟨pc,r,m⟩ 3 ⟨pc+3,r,wr (wr (wr m 74 1) 79 (1-1)) 75 (m 73 + m 70)⟩ at t3
  rw [BitVec.sub_self] at t3
  have t4 := load (i:=76) (a:=75) t3 (e 3 (by decide)) rfl (by decide)
    (show (m 73 + m 70).toNat ≠ 8 by omega)
  change Traced P ρ ⟨pc,r,m⟩ 4 ⟨pc+4,r,wr p 76 (p (m 73 + m 70).toNat)⟩ at t4
  have fp : Frame m p := by
    intro i hi
    simp [p,wr,show i ≠ 74 by omega,show i ≠ 75 by omega,show i ≠ 79 by omega]
  rw [hp,fp _ (by omega)] at t4
  have fz : Frame m z := by
    intro i hi
    simp [z,wr,show i ≠ 76 by omega,fp i hi]
  have t5 := branch (a:=76) (b:=71) (i:=pc+6) t4 (e 4 (by decide)) (by decide) (by decide)
  change Traced P ρ ⟨pc,r,m⟩ 5 ⟨if m (S+k) < m 71 then pc+6 else pc+5,r,z⟩ at t5
  simp only [BitVec.lt_def,h.len] at t5
  by_cases hv : (m (S+k)).toNat < l.length
  · rw [ite_eq_left hv] at t5
    have ha : (m 72 + m (S+k)).toNat = D + (m (S+k)).toNat := by
      rw [BitVec.toNat_add,h.db,Nat.mod_eq_of_lt (by omega)]
    have t6 := add (i:=77) (a:=72) (b:=76) t5 (e 6 (by decide)) rfl (by decide) (by decide)
    let y := wr z 77 (m 72 + m (S+k))
    have t7 := load (i:=78) (a:=77) t6 (e 7 (by decide)) rfl (by decide)
      (show (m 72 + m (S+k)).toNat ≠ 8 by omega)
    change Traced P ρ ⟨pc,r,m⟩ 7 ⟨pc+8,r,wr y 78 (y (m 72 + m (S+k)).toNat)⟩ at t7
    have fy : Frame m y := by
      intro i hi
      simp [y,wr,show i ≠ 77 by omega,fz i hi]
    rw [ha,fy _ (by omega)] at t7
    let v := m (D + (m (S+k)).toNat)
    let u := wr y 78 v
    have fu : Frame m u := by
      intro i hi
      simp [u,wr,show i ≠ 78 by omega,fy i hi]
    have t8 := branch (a:=78) (b:=70) (i:=pc+11) t7 (e 8 (by decide)) (by decide) (by decide)
    change Traced P ρ ⟨pc,r,m⟩ 8 ⟨if v < m 70 then pc+11 else pc+9,r,u⟩ at t8
    simp only [BitVec.lt_def,he] at t8
    have iff : k ∈ l ↔ v.toNat = k := (h.hit k).trans (and_iff_right hv)
    by_cases hl : v.toNat < k
    · rw [ite_eq_left hl] at t8
      rw [ite_eq_right (mt iff.mp (by omega))]
      exact ⟨8,by decide,u,t8,fu,hp,ho⟩
    rw [ite_eq_right hl] at t8
    have t9 := branch (a:=70) (b:=78) (i:=pc+11) t8 (e 9 (by decide)) (by decide) (by decide)
    change Traced P ρ ⟨pc,r,m⟩ 9 ⟨if m 70 < v then pc+11 else pc+10,r,u⟩ at t9
    simp only [BitVec.lt_def,he] at t9
    by_cases hr : k < v.toNat
    · rw [ite_eq_left hr] at t9
      rw [ite_eq_right (mt iff.mp (by omega))]
      exact ⟨9,by decide,u,t9,fu,hp,ho⟩
    rw [ite_eq_right hr] at t9
    have t10 := branch (a:=79) (b:=74) (i:=pc+15) t9 (e 10 (by decide)) (by decide) (by decide)
    change Traced P ρ ⟨pc,r,m⟩ 10 ⟨if (0:BitVec w) < 1 then pc+15 else pc+11,r,u⟩ at t10
    rw [ite_eq_left (zero_lt_one hw0)] at t10
    rw [ite_eq_left (iff.mpr (by omega))]
    exact ⟨10,by decide,u,t10,fu,hp,ho⟩
  · rw [ite_eq_right hv] at t5
    have t6 := branch (a:=79) (b:=74) (i:=pc+11) t5 (e 5 (by decide)) (by decide) (by decide)
    change Traced P ρ ⟨pc,r,m⟩ 6 ⟨if (0:BitVec w) < 1 then pc+11 else pc+6,r,z⟩ at t6
    rw [ite_eq_left (zero_lt_one hw0)] at t6
    rw [ite_eq_right (fun hx => hv (((h.hit k).mp hx).1))]
    exact ⟨6,by decide,z,t6,fz,hp,ho⟩

#print axioms store
#print axioms placed
#print axioms Dict.frame
#print axioms zero_lt_one
#print axioms Dict.hit
#print axioms probe
end Stage50.Dictionary
