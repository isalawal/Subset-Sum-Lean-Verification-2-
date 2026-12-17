import Move50
/- Stage 51: read-only corrected dictionary lookups for the middle program.
   Reuses the Stage 50 sparse-set invariant `Dict`, its frame lemma and the
   Stage 50 signed-word arithmetic. Nothing here weakens a Stage 50 statement. -/
namespace Stage51.Lookup
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (Dict Frame)
open Stage50.Lifted (word plus fits Source exact_shift Key)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {w pc r D S U k : Nat} {P : List Instr} {m ρ : Mem w} {l : List Nat} {skip : Nat}

/-- Read-only membership test. Key in 70, dictionary registers 71 (length),
72 (dense base) and 73 (inverse base). Found falls out at p+12. Not found goes
to p+11 where the unconditional jump (reg 83 = 0 < reg 74 = 1) leaves for `skip`.
It writes only registers 70..79's scratch cells 74..79. -/
def look (p skip : Nat) : List Instr :=
  [.one 74, .sub 79 74 74, .add 75 73 70, .load 76 75,
   .blt 76 71 (p+6), .blt 79 74 (p+11),
   .add 77 72 76, .load 78 77,
   .blt 78 70 (p+11), .blt 70 78 (p+11), .blt 79 74 (p+12),
   .blt 83 74 skip]

def LookAt (P : List Instr) (p skip : Nat) :=
  ∀ i, i < 12 → P.getD (p+i) .reject = (look p skip).getD i .reject

theorem zero_lt_one' (h : 0 < w) : (0:BitVec w) < 1 := Stage50.Dictionary.zero_lt_one h

theorem lookup (h : Dict m D S U l) (hk : k < U) (he : (m 70).toNat = k)
    (e : LookAt P pc skip) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 10, ∃ u, Traced P ρ ⟨pc,r,m⟩ t
      ⟨if k ∈ l then pc+12 else pc+11,r,u⟩ ∧ Frame m u ∧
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
    have t10 := branch (a:=79) (b:=74) (i:=pc+12) t9 (e 10 (by decide)) (by decide) (by decide)
    change Traced P ρ ⟨pc,r,m⟩ 10 ⟨if (0:BitVec w) < 1 then pc+12 else pc+11,r,u⟩ at t10
    rw [ite_eq_left (zero_lt_one' hw0)] at t10
    rw [ite_eq_left (iff.mpr (by omega))]
    exact ⟨10,by decide,u,t10,fu,hp,ho⟩
  · rw [ite_eq_right hv] at t5
    have t6 := branch (a:=79) (b:=74) (i:=pc+11) t5 (e 5 (by decide)) (by decide) (by decide)
    change Traced P ρ ⟨pc,r,m⟩ 6 ⟨if (0:BitVec w) < 1 then pc+11 else pc+6,r,z⟩ at t6
    rw [ite_eq_left (zero_lt_one' hw0)] at t6
    rw [ite_eq_right (fun hx => hv (((h.hit k).mp hx).1))]
    exact ⟨6,by decide,z,t6,fz,hp,ho⟩


/-- Memory-only part of `Dict`: no claim about registers 71..73. -/
structure Bank (m : Mem w) (D S U : Nat) (l : List Nat) : Prop where
  safe : 128 ≤ D
  fence : (m 127).toNat ≤ D
  room : S+U < 2^w
  space : D + l.length ≤ S
  keys : ∀ (i v : Nat), l[i]? = some v → v < U
  dense : ∀ (i v : Nat), l[i]? = some v → (m (D+i)).toNat = v
  index : ∀ (i v : Nat), l[i]? = some v → (m (S+v)).toNat = i

theorem Bank.dict (h : Bank m D S U l) (hl : (m 71).toNat = l.length)
    (hd : (m 72).toNat = D) (hs : (m 73).toNat = S) : Dict m D S U l :=
  ⟨h.safe,h.fence,h.room,hl,hd,hs,h.space,h.keys,h.dense,h.index⟩

/-- Any change confined to registers 70..102 keeps the bank (cells >= 128 and
the fence register 127 are untouched). -/
theorem Bank.same {u : Mem w} (h : Bank m D S U l)
    (f : ∀ i, (i < 70 ∨ 102 < i) → u i = m i) : Bank u D S U l := by
  have := h.safe
  have := h.space
  refine ⟨h.safe,?_,h.room,h.space,h.keys,?_,?_⟩
  · rw [f _ (by omega)]; exact h.fence
  · intro i v hv; rw [f _ (by omega)]; exact h.dense i v hv
  · intro i v hv; rw [f _ (by omega)]; exact h.index i v hv

/-- Four register loads `70 := x`, `72 := y`, `73 := z`, `71 := v` through the zero in 83. -/
def setup (x y z v : Nat) : List Instr := [.add 70 x 83, .add 72 y 83, .add 73 z 83, .add 71 v 83]

theorem setup_trace {x y z v : Nat} (hx : 74 ≤ x) (hy : 74 ≤ y) (hz : 74 ≤ z) (hv : 74 ≤ v)
    (h0 : m 83 = 0) (e : ∀ i, i < 4 → P.getD (pc+i) .reject = (setup x y z v).getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨pc,r,m⟩ 4 ⟨pc+4,r,u⟩ ∧
      u 70 = m x ∧ u 72 = m y ∧ u 73 = m z ∧ u 71 = m v ∧
      ∀ i, i ≠ 70 → i ≠ 71 → i ≠ 72 → i ≠ 73 → u i = m i := by
  have t0 := beginTrace P ρ pc r m
  have t1 := add (i:=70) (a:=x) (b:=83) t0 (e 0 (by decide)) rfl (by omega) (by decide)
  have t2 := add (i:=72) (a:=y) (b:=83) t1 (e 1 (by decide)) rfl (by omega) (by decide)
  have t3 := add (i:=73) (a:=z) (b:=83) t2 (e 2 (by decide)) rfl (by omega) (by decide)
  have t4 := add (i:=71) (a:=v) (b:=83) t3 (e 3 (by decide)) rfl (by omega) (by decide)
  refine ⟨_,t4,?_,?_,?_,?_,?_⟩
  · simp [wr,h0,show x ≠ 71 by omega,show x ≠ 72 by omega,show x ≠ 73 by omega]
  · simp [wr,h0,show y ≠ 70 by omega,show y ≠ 71 by omega,show y ≠ 73 by omega]
  · simp [wr,h0,show z ≠ 70 by omega,show z ≠ 71 by omega,show z ≠ 72 by omega]
  · simp [wr,h0,show v ≠ 70 by omega,show v ≠ 72 by omega,show v ≠ 73 by omega]
  · intro i h1 h2 h3 h4
    simp [wr,h1,h2,h3,h4]

/-- The two corrected words: a+X into 95 and b+Y into 96 (Move50.fixup). -/
theorem fix_trace {H : Nat} {a b Y X : Key} (hs : Source m H a b Y X)
    (e : ∀ i, i < 4 → P.getD (pc+i) .reject = Stage50.Lifted.fixup.getD i .reject)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨pc,r,m⟩ 4 ⟨pc+4,r,u⟩ ∧
      (u 95).toNat = word H (plus a X) ∧ (u 96).toNat = word H (plus b Y) ∧
      ∀ i, i ≠ 95 → i ≠ 96 → u i = m i := by
  have t := beginTrace P ρ pc r m
  have t1 := add (i:=95) (a:=90) (b:=93) t (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := sub (i:=95) (a:=95) (b:=94) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=96) (a:=91) (b:=92) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := sub (i:=96) (a:=96) (b:=94) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t4,exact_shift hs.room hs.ca hs.right hs.offset hs.ha hs.hx hs.hax,
    exact_shift hs.room hs.cb hs.left hs.offset hs.hb hs.hy hs.hby,?_⟩
  intro i hi hj
  simp [wr,hi,hj]

/-- Corrected words are keys below (2H)^2, so they fit any dictionary universe. -/
theorem word_lt {H : Nat} {x : Key} (h : fits H x) : word H x < (2*H)*(2*H) := Stage50.Lifted.bound h

/-- Exact numerical correspondence: a bank holding the packed words of a
list of signed keys answers membership of a signed key exactly. -/
theorem member_word {H : Nat} {ks : List Key} {x : Key}
    (hks : ∀ y ∈ ks, fits H y) (hx : fits H x) :
    word H x ∈ ks.map (word H) ↔ x ∈ ks := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    have := Stage50.Lifted.injective (hks y hy) hx e
    exact this ▸ hy
  · intro h; exact List.mem_map.mpr ⟨x,h,rfl⟩

def lookup2 (q skip : Nat) : List Instr :=
  Stage50.Lifted.fixup ++ (setup 95 97 98 99 ++ (look (q+8) skip ++
    (setup 96 100 101 102 ++ look (q+24) skip)))

theorem lookup2_length (q skip : Nat) : (lookup2 q skip).length = 36 := rfl

def Code2 (P : List Instr) (q skip : Nat) :=
  ∀ i, i < 36 → P.getD (q+i) .reject = (lookup2 q skip).getD i .reject

/-- The 36-instruction block placed after any prefix and before any suffix. -/
theorem placed2 (pre tail : List Instr) (skip : Nat) :
    Code2 (pre ++ (lookup2 pre.length skip ++ tail)) pre.length skip := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < (lookup2 pre.length skip).length from hi)]

/-- Both corrected lookups. From registers: 90..94 hold the Move50 `Source`, 83 is zero,
97..102 hold (dense base, inverse base, length) of the two dictionaries. The trace
writes only registers 70..79, 95 and 96, never memory, so banks, fence, seal and
cursor are untouched. Not found on either side exits to `skip`. -/
theorem lookup2_trace {H : Nat} {a b Y X : Key} {D1 S1 U1 D2 S2 U2 : Nat} {l1 l2 : List Nat}
    (hs : Source m H a b Y X) (h0 : m 83 = 0)
    (r97 : (m 97).toNat = D1) (r98 : (m 98).toNat = S1) (r99 : (m 99).toNat = l1.length)
    (r100 : (m 100).toNat = D2) (r101 : (m 101).toNat = S2) (r102 : (m 102).toNat = l2.length)
    (b1 : Bank m D1 S1 U1 l1) (b2 : Bank m D2 S2 U2 l2)
    (u1 : (2*H)*(2*H) ≤ U1) (u2 : (2*H)*(2*H) ≤ U2)
    (e : Code2 P pc skip) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 33, ∃ u, Traced P ρ ⟨pc,r,m⟩ t
      ⟨if word H (plus a X) ∈ l1 ∧ word H (plus b Y) ∈ l2 then pc+36 else skip,r,u⟩ ∧
      (u 95).toNat = word H (plus a X) ∧ (u 96).toNat = word H (plus b Y) ∧
      ∀ i, (i < 70 ∨ 79 < i) → i ≠ 95 → i ≠ 96 → u i = m i := by
  have hax := hs.hax
  have hby := hs.hby
  have k1lt : word H (plus a X) < U1 := Nat.lt_of_lt_of_le (word_lt hax) u1
  have k2lt : word H (plus b Y) < U2 := Nat.lt_of_lt_of_le (word_lt hby) u2
  have cfix : ∀ i, i < 4 → P.getD (pc+i) .reject = Stage50.Lifted.fixup.getD i .reject := by
    intro i hi; rw [e i (by omega)]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have cs1 : ∀ i, i < 4 → P.getD ((pc+4)+i) .reject = (setup 95 97 98 99).getD i .reject := by
    intro i hi; rw [Nat.add_assoc, e (4+i) (by omega)]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have cl1 : LookAt P (pc+8) skip := by
    intro i hi; rw [Nat.add_assoc, e (8+i) (by omega)]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have cs2 : ∀ i, i < 4 → P.getD ((pc+20)+i) .reject = (setup 96 100 101 102).getD i .reject := by
    intro i hi; rw [Nat.add_assoc, e (20+i) (by omega)]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have cl2 : LookAt P (pc+24) skip := by
    intro i hi; rw [Nat.add_assoc, e (24+i) (by omega)]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- 1. corrected words
  obtain ⟨m1,t1,h95,h96,f1⟩ := fix_trace hs cfix ρ r
  have z1 : m1 83 = 0 := by rw [f1 83 (by decide) (by decide)]; exact h0
  -- 2. load first dictionary
  obtain ⟨m2,t2,e70,e72,e73,e71,f2⟩ := setup_trace (pc:=pc+4) (m:=m1) (x:=95) (y:=97) (z:=98)
    (v:=99) (by omega) (by omega) (by omega) (by omega) z1 cs1 ρ r
  have g2 (i : Nat) (h1 : i ≠ 70 ∧ i ≠ 71 ∧ i ≠ 72 ∧ i ≠ 73) (h2 : i ≠ 95 ∧ i ≠ 96) :
      m2 i = m i := by
    rw [f2 i h1.1 h1.2.1 h1.2.2.1 h1.2.2.2, f1 i h2.1 h2.2]
  have bk1 : Bank m2 D1 S1 U1 l1 := b1.same (fun i hi => g2 i (by omega) (by omega))
  have d1 : Dict m2 D1 S1 U1 l1 := bk1.dict
    (by rw [e71, f1 99 (by decide) (by decide)]; exact r99)
    (by rw [e72, f1 97 (by decide) (by decide)]; exact r97)
    (by rw [e73, f1 98 (by decide) (by decide)]; exact r98)
  have key1 : (m2 70).toNat = word H (plus a X) := by rw [e70]; exact h95
  obtain ⟨ta,hta,m3,t3,fr3,f74⟩ := Stage51.Lookup.lookup d1 k1lt key1 cl1 ρ r
  have z3 : m3 83 = 0 := by
    rw [fr3 83 (Or.inr (by decide)), g2 83 (by omega) (by omega)]; exact h0
  have j3 : (m3 83) < (m3 74) := by
    rw [BitVec.lt_def, z3, show (m3 74).toNat = 1 from f74.2]; simp
  by_cases c1 : word H (plus a X) ∈ l1
  · rw [ite_eq_left c1, show pc+8+12 = pc+20 by omega] at t3
    -- 3. load second dictionary
    have g3 (i : Nat) (h : (i < 70 ∨ 79 < i) ∧ i ≠ 95 ∧ i ≠ 96) : m3 i = m i := by
      rw [fr3 i (by omega), g2 i (by omega) (by omega)]
    obtain ⟨m4,t4,e70',e72',e73',e71',f4⟩ := setup_trace (pc:=pc+20) (m:=m3) (x:=96) (y:=100)
      (z:=101) (v:=102) (by omega) (by omega) (by omega) (by omega) z3 cs2 ρ r
    have g4 (i : Nat) (h : (i < 70 ∨ 79 < i) ∧ i ≠ 95 ∧ i ≠ 96) : m4 i = m i := by
      rw [f4 i (by omega) (by omega) (by omega) (by omega), g3 i h]
    have bk2 : Bank m4 D2 S2 U2 l2 :=
      b2.same (fun i hi => g4 i ⟨by omega, by omega, by omega⟩)
    have m396 : m3 96 = m1 96 := by
      rw [fr3 96 (Or.inr (by decide)), f2 96 (by omega) (by omega) (by omega) (by omega)]
    have d2 : Dict m4 D2 S2 U2 l2 := bk2.dict
      (by rw [e71', g3 102 ⟨by omega, by omega, by omega⟩]; exact r102)
      (by rw [e72', g3 100 ⟨by omega, by omega, by omega⟩]; exact r100)
      (by rw [e73', g3 101 ⟨by omega, by omega, by omega⟩]; exact r101)
    have key2 : (m4 70).toNat = word H (plus b Y) := by rw [e70', m396]; exact h96
    obtain ⟨tb,htb,m5,t5,fr5,f74'⟩ := Stage51.Lookup.lookup d2 k2lt key2 cl2 ρ r
    have z5 : m5 83 = 0 := by
      rw [fr5 83 (Or.inr (by decide)), f4 83 (by omega) (by omega) (by omega) (by omega)]; exact z3
    have h95' : (m5 95).toNat = word H (plus a X) := by
      rw [fr5 95 (Or.inr (by decide)), f4 95 (by omega) (by omega) (by omega) (by omega),
        fr3 95 (Or.inr (by decide)), f2 95 (by omega) (by omega) (by omega) (by omega)]
      exact h95
    have h96' : (m5 96).toNat = word H (plus b Y) := by
      rw [fr5 96 (Or.inr (by decide)), f4 96 (by omega) (by omega) (by omega) (by omega), m396]
      exact h96
    have gf (i : Nat) (h : (i < 70 ∨ 79 < i) ∧ i ≠ 95 ∧ i ≠ 96) : m5 i = m i := by
      rw [fr5 i (by omega), g4 i h]
    by_cases c2 : word H (plus b Y) ∈ l2
    · rw [ite_eq_left c2, show pc+24+12 = pc+36 by omega] at t5
      refine ⟨4+4+ta+4+tb, by omega, m5, ?_, h95', h96', fun i h h1 h2 => gf i ⟨h,h1,h2⟩⟩
      rw [ite_eq_left ⟨c1,c2⟩]
      exact (((t1.join t2).join t3).join t4).join t5
    · rw [ite_eq_right c2] at t5
      have j5 : (m5 83) < (m5 74) := by
        rw [BitVec.lt_def, z5, show (m5 74).toNat = 1 from f74'.2]; simp
      have t6 := branch (a:=83) (b:=74) (i:=skip) t5 ((cl2 11 (by decide)).trans rfl)
        (by decide) (by decide)
      rw [ite_eq_left j5] at t6
      refine ⟨4+4+ta+4+tb+1, by omega, m5, ?_, h95', h96', fun i h h1 h2 => gf i ⟨h,h1,h2⟩⟩
      rw [ite_eq_right (fun h => c2 h.2)]
      exact (((t1.join t2).join t3).join t4).join t6
  · rw [ite_eq_right c1] at t3
    have t6 := branch (a:=83) (b:=74) (i:=skip) t3 ((cl1 11 (by decide)).trans rfl)
      (by decide) (by decide)
    rw [ite_eq_left j3] at t6
    have h95' : (m3 95).toNat = word H (plus a X) := by
      rw [fr3 95 (Or.inr (by decide)), f2 95 (by omega) (by omega) (by omega) (by omega)]; exact h95
    have h96' : (m3 96).toNat = word H (plus b Y) := by
      rw [fr3 96 (Or.inr (by decide)), f2 96 (by omega) (by omega) (by omega) (by omega)]; exact h96
    refine ⟨4+4+ta+1, by omega, m3, ?_, h95', h96', fun i h h1 h2 => by
      rw [fr3 i (by omega), g2 i (by omega) ⟨h1,h2⟩]⟩
    rw [ite_eq_right (fun h => c1 h.1)]
    exact ((t1.join t2).join t6)

end Stage51.Lookup

#print axioms Stage51.Lookup.lookup
#print axioms Stage51.Lookup.Bank.same
#print axioms Stage51.Lookup.setup_trace
#print axioms Stage51.Lookup.fix_trace
#print axioms Stage51.Lookup.member_word
#print axioms Stage51.Lookup.placed2
#print axioms Stage51.Lookup.lookup2_trace
