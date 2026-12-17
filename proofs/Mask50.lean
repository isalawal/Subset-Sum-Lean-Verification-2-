import ProbeRAM

/-! An embeddable, constant-size protected program. One bank has a pair of
    saturated magnitudes per coordinate, in original index order. -/
namespace Stage50.Mask
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {w : Nat}

def digit (p : Nat × Nat) : Nat := if 14 ≤ p.1 ∨ 14 ≤ p.2 then 1 else 0

def mask : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => digit p + 2*mask l

def Bank (m : Mem w) (a : Nat) (l : List (Nat × Nat)) : Prop :=
  ∀ i p, l[i]? = some p → (m (a+2*i)).toNat = p.1 ∧
    (m (a+2*i+1)).toNat = p.2 ∧ p.1 ≤ 15 ∧ p.2 ≤ 15

def Frame (m z : Mem w) : Prop :=
  ∀ i, i ≠ 2 → i ≠ 27 → (i < 40 ∨ 46 < i) → (i < 50 ∨ 54 < i) → z i = m i

theorem Frame.trans {m v z : Mem w} (h : Frame m v) (g : Frame v z) : Frame m z := by
  intro i a b c d
  rw [g i a b c d, h i a b c d]

theorem Frame.heap {m z : Mem w} (h : Frame m z) (i : Nat) (hi : 128 ≤ i) : z i = m i :=
  h i (by omega) (by omega) (by omega) (by omega)

theorem Bank.keep {m z : Mem w} {a : Nat} {l : List (Nat × Nat)}
    (h : Bank m a l) (ha : 128 ≤ a) (f : Frame m z) : Bank z a l := by
  intro i p he
  rw [f.heap _ (by omega), f.heap _ (by omega)]
  exact h i p he

theorem Bank.rest {m : Mem w} {a : Nat} {l : List (Nat × Nat)} {p : Nat × Nat}
    (h : Bank m a (p::l)) : Bank m (a+2) l := by
  intro i q hi
  rw [show a+2+2*i = a+2*(i+1) by omega]
  exact h (i+1) q (by simpa using hi)

def setup : List Instr :=
  [.one 51, .sub 2 51 51, .one 52, .sub 53 51 51]
def feed : List Instr :=
  [.load 40 50, .add 50 50 51, .load 41 50, .add 50 50 51]
def step (pc : Nat) : List Instr :=
  [.mul 54 52 27, .add 2 2 54, .add 52 52 52, .add 53 53 51, .blt 53 126 (pc+4)]
def code (pc : Nat) : List Instr :=
  setup ++ (feed ++ (Stage49.ProbeRAM.flag ++ step pc))

theorem length (pc : Nat) : (code pc).length = 22 := rfl

private theorem fetch (pre block tail : List Instr) (k : Nat) (hk : k < block.length) :
    (pre ++ (block ++ tail)).getD (pre.length+k) .reject = block.getD k .reject := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

private theorem starting (pre tail : List Instr) (ρ m : Mem w) (r : Nat) (hw : 5 ≤ w) :
    ∃ z, Traced (pre ++ (setup ++ tail)) ρ ⟨pre.length,r,m⟩ 4 ⟨pre.length+4,r,z⟩ ∧
      Frame m z ∧ z 50 = m 50 ∧ (z 2).toNat = 0 ∧ (z 51).toNat = 1 ∧
      (z 52).toNat = 1 ∧ (z 53).toNat = 0 := by
  have t := beginTrace (pre ++ (setup ++ tail)) ρ pre.length r m
  have f := fetch pre setup tail
  have t₁ := one (i:=51) t (f 0 (by decide)) rfl
  have t₂ := sub (i:=2) (a:=51) (b:=51) t₁ (f 1 (by decide)) rfl (by decide) (by decide)
  have t₃ := one (i:=52) t₂ (f 2 (by decide)) rfl
  have t₄ := sub (i:=53) (a:=51) (b:=51) t₃ (f 3 (by decide)) rfl (by decide) (by decide)
  have ho : (1:BitVec w).toNat = 1 := BitVec.toNat_one (by omega)
  refine ⟨_,t₄,?_,rfl,?_,ho,ho,?_⟩
  · intro i hi _ _ h
    simp only [wr,ite_eq_right hi,ite_eq_right (show i ≠ 51 by omega),
      ite_eq_right (show i ≠ 52 by omega),ite_eq_right (show i ≠ 53 by omega)]
  · change ((1:BitVec w)-1).toNat = 0
    rw [BitVec.sub_self]; rfl
  · change ((1:BitVec w)-1).toNat = 0
    rw [BitVec.sub_self]; rfl

private theorem loadPair (pre tail : List Instr) (ρ m : Mem w) (r a : Nat)
    (ha : 128 ≤ a) (hb : a+2 < 2^w) (hc : (m 50).toNat = a) (hd : (m 51).toNat = 1) :
    ∃ z, Traced (pre ++ (feed ++ tail)) ρ ⟨pre.length,r,m⟩ 4 ⟨pre.length+4,r,z⟩ ∧
      z 40 = m a ∧ z 41 = m (a+1) ∧ (z 50).toNat = a+2 ∧
      ∀ i, i ≠ 40 → i ≠ 41 → i ≠ 50 → z i = m i := by
  have h1 : (m 50 + m 51).toNat = a+1 := by
    rw [BitVec.toNat_add,hc,hd,Nat.mod_eq_of_lt (by omega)]
  have t := beginTrace (pre ++ (feed ++ tail)) ρ pre.length r m
  have f := fetch pre feed tail
  have t₁ := load (i:=40) (a:=50) t (f 0 (by decide)) rfl (by decide) (by omega)
  have t₂ := add (i:=50) (a:=50) (b:=51) t₁ (f 1 (by decide)) rfl (by decide) (by decide)
  have t₃ := load (i:=41) (a:=50) t₂ (f 2 (by decide)) rfl (by decide)
    (show (m 50 + m 51).toNat ≠ 8 by omega)
  have t₄ := add (i:=50) (a:=50) (b:=51) t₃ (f 3 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t₄,?_,?_,?_,?_⟩
  · change m (m 50).toNat = m a
    rw [hc]
  · change wr (wr m 40 (m (m 50).toNat)) 50 (m 50+m 51) (m 50+m 51).toNat = m (a+1)
    simp only [h1,wr,ite_eq_right (show a+1 ≠ 40 by omega),ite_eq_right (show a+1 ≠ 50 by omega)]
  · change (m 50+m 51+m 51).toNat = a+2
    rw [BitVec.toNat_add,h1,hd,Nat.mod_eq_of_lt (by omega)]
  · intro i hi hj hk
    simp only [wr,ite_eq_right hi,ite_eq_right hj,ite_eq_right hk]

private theorem hit (pre tail : List Instr) (ρ m : Mem w) (r a : Nat)
    (hw : 5 ≤ w) (ha : 128 ≤ a) (hb : a+2 < 2^w) (hc : (m 50).toNat = a)
    (hd : (m 51).toNat = 1) (p : Nat × Nat) (h₀ : (m a).toNat = p.1)
    (h₁ : (m (a+1)).toNat = p.2) (h₂ : p.1 ≤ 15) (h₃ : p.2 ≤ 15) :
    ∃ z, Traced (pre ++ (feed ++ (Stage49.ProbeRAM.flag ++ tail))) ρ
      ⟨pre.length,r,m⟩ 13 ⟨pre.length+13,r,z⟩ ∧
      (z 27).toNat = digit p ∧ (z 50).toNat = a+2 ∧
      ∀ i, i ≠ 27 → (i < 40 ∨ 46 < i) → i ≠ 50 → z i = m i := by
  obtain ⟨u,t,hu,hv,hc',fr⟩ := loadPair pre (Stage49.ProbeRAM.flag ++ tail) ρ m r a ha hb hc hd
  obtain ⟨z,t',hz,fr'⟩ := Stage49.ProbeRAM.compare (pre ++ feed) tail u ρ r hw
    (by rw [hu,h₀]; exact h₂) (by rw [hv,h₁]; exact h₃)
  rw [List.append_assoc,List.length_append,show feed.length = 4 from rfl] at t'
  rw [hu,hv,h₀,h₁] at hz
  refine ⟨z,t.join t',hz,?_,?_⟩
  · rw [fr' 50 (by decide) (by decide),hc']
  · intro i h j k
    rw [fr' i h (by omega),fr i (by omega) (by omega) k]

private theorem next (pre tail : List Instr) (ρ m : Mem w) (r pc : Nat)
    (ha : (m 2).toNat < (m 52).toNat)
    (hb : (m 52).toNat * 2 < 2^w)
    (hc : (m 53).toNat < (m 126).toNat)
    (hd : (m 51).toNat = 1) (he : (m 27).toNat ≤ 1) :
    ∃ z, Traced (pre ++ (step pc ++ tail)) ρ ⟨pre.length,r,m⟩ 5
      ⟨if (z 53).toNat < (z 126).toNat then pc+4 else pre.length+5,r,z⟩ ∧
      (z 2).toNat = (m 2).toNat + (m 52).toNat * (m 27).toNat ∧
      (z 52).toNat = (m 52).toNat*2 ∧ (z 53).toNat = (m 53).toNat+1 ∧
      ∀ i, i ≠ 2 → (i < 52 ∨ 54 < i) → z i = m i := by
  have t := beginTrace (pre ++ (step pc ++ tail)) ρ pre.length r m
  have f := fetch pre (step pc) tail
  have t₁ := mul (i:=54) (a:=52) (b:=27) t (f 0 (by change 0 < 5; decide)) rfl (by decide) (by decide)
  have t₂ := add (i:=2) (a:=2) (b:=54) t₁ (f 1 (by change 1 < 5; decide)) rfl (by decide) (by decide)
  have t₃ := add (i:=52) (a:=52) (b:=52) t₂ (f 2 (by change 2 < 5; decide)) rfl (by decide) (by decide)
  have t₄ := add (i:=53) (a:=53) (b:=51) t₃ (f 3 (by change 3 < 5; decide)) rfl (by decide) (by decide)
  have t₅ := branch (a:=53) (b:=126) (i:=pc+4) t₄ (f 4 (by change 4 < 5; decide)) (by decide) (by decide)
  simp only [BitVec.lt_def] at t₅
  refine ⟨_,t₅,?_,?_,?_,?_⟩
  · have h : (m 52).toNat * (m 27).toNat ≤ (m 52).toNat :=
      by simpa using Nat.mul_le_mul_left (m 52).toNat he
    change (m 2 + m 52 * m 27).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_mul,Nat.mod_eq_of_lt (show (m 52).toNat * (m 27).toNat < 2^w by omega),Nat.mod_eq_of_lt (by omega)]
  · change (m 52 + m 52).toNat = _
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega),Nat.mul_two]
  · change (m 53 + m 51).toNat = _
    rw [BitVec.toNat_add,hd,Nat.mod_eq_of_lt (by omega)]
  · intro i hi hj
    simp only [wr,ite_eq_right hi,ite_eq_right (show i ≠ 52 by omega),
      ite_eq_right (show i ≠ 53 by omega),ite_eq_right (show i ≠ 54 by omega)]

private structure State (m : Mem w) (a : Nat) (l : List (Nat × Nat)) : Prop where
  low : 128 ≤ a
  room : a + 2*l.length < 2^w
  ptr : (m 50).toNat = a
  one : (m 51).toNat = 1
  bank : Bank m a l
  left : (m 53).toNat + l.length = (m 126).toNat
  less : (m 2).toNat < (m 52).toNat
  cap : (m 52).toNat * 2^l.length < 2^w

def pos (pc remaining : Nat) := if remaining = 0 then pc+22 else pc+4

private theorem round (pre tail : List Instr) (ρ m : Mem w) (r a : Nat)
    (p : Nat × Nat) (l : List (Nat × Nat)) (hw : 5 ≤ w) (h : State m a (p::l)) :
    ∃ z, Traced (pre ++ (code pre.length ++ tail)) ρ ⟨pre.length+4,r,m⟩ 18
        ⟨pos pre.length l.length,r,z⟩ ∧
      State z (a+2) l ∧ (z 2).toNat = (m 2).toNat + (m 52).toNat * digit p ∧
      (z 52).toNat = (m 52).toNat * 2 ∧ Frame m z := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.bank 0 p rfl
  have hr := h.room
  have hl := h.left
  have hx := h.cap
  rw [List.length_cons] at hr hl hx
  rw [Nat.pow_succ,Nat.mul_comm _ 2, ← Nat.mul_assoc] at hx
  have hd : (m 52).toNat * 2 < 2^w := by
    have := Nat.mul_le_mul_left ((m 52).toNat*2) (Nat.one_le_pow l.length 2 (by decide))
    omega
  obtain ⟨u,t,hu,hp,fr⟩ := hit (pre ++ setup) (step pre.length ++ tail) ρ m r a
    hw h.low (by omega) h.ptr h.one p h₀ h₁ h₂ h₃
  have e2 := fr 2 (by decide) (by decide) (by decide)
  have e51 := fr 51 (by decide) (by decide) (by decide)
  have e52 := fr 52 (by decide) (by decide) (by decide)
  have e53 := fr 53 (by decide) (by decide) (by decide)
  have e126 := fr 126 (by decide) (by decide) (by decide)
  let pp := pre ++ (setup ++ (feed ++ Stage49.ProbeRAM.flag))
  have ppLen : pp.length = pre.length+17 := by
    rw [List.length_append]; rfl
  have digit_le : digit p ≤ 1 := by unfold digit; split <;> omega
  obtain ⟨z,t',hm,hb,hs,fr'⟩ := next pp tail ρ u r pre.length
    (by rw [e2,e52]; exact h.less) (by rw [e52]; exact hd)
    (by rw [e53,e126]; omega) (by rw [e51]; exact h.one) (by rw [hu]; exact digit_le)
  rw [e2,e52,hu] at hm
  rw [e52] at hb
  rw [e53] at hs
  have f : Frame m z := by
    intro i hi hj hk hg
    rw [fr' i hi (by omega),fr i hj hk (by omega)]
  have h126 := f 126 (by decide) (by decide) (by decide) (by decide)
  have hloc : (if (z 53).toNat < (z 126).toNat then pre.length+4 else pp.length+5) =
      pos pre.length l.length := by
    rw [hs,h126,ppLen,pos]
    split <;> split <;> omega
  rw [hloc,ppLen] at t'
  simp only [pp,List.append_assoc] at t'
  rw [List.length_append,show setup.length = 4 from rfl,List.append_assoc] at t
  refine ⟨z,?_,?_,hm,hb,f⟩
  · simp only [code,List.append_assoc]
    exact t.join t'
  · refine ⟨by have := h.low; omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · rw [fr' 50 (by decide) (by decide),hp]
    · rw [fr' 51 (by decide) (by decide),e51,h.one]
    · exact h.bank.rest.keep (by have := h.low; omega) f
    · rw [hs,h126]; omega
    · rw [hm,hb]
      have h1 := h.less
      have h2 : (m 52).toNat * digit p ≤ (m 52).toNat := by simpa using Nat.mul_le_mul_left (m 52).toNat digit_le
      omega
    · rw [hb]; exact hx

private theorem loop (pre tail : List Instr) (ρ m : Mem w) (r a : Nat)
    (l : List (Nat × Nat)) (hw : 5 ≤ w) (h : State m a l) :
    ∃ z, Traced (pre ++ (code pre.length ++ tail)) ρ ⟨pos pre.length l.length,r,m⟩
        (18*l.length) ⟨pre.length+22,r,z⟩ ∧
      (z 2).toNat = (m 2).toNat + (m 52).toNat * mask l ∧
      (z 50).toNat = a+2*l.length ∧ Frame m z := by
  induction l generalizing m a with
  | nil =>
    refine ⟨m,beginTrace _ _ _ _ _,by simp [mask],?_,fun _ _ _ _ _ => rfl⟩
    exact h.ptr
  | cons p l ih =>
    obtain ⟨u,t,hu,hm,hb,f⟩ := round pre tail ρ m r a p l hw h
    obtain ⟨z,t',hm',hp,g⟩ := ih u (a+2) hu
    refine ⟨z,?_,?_,?_,f.trans g⟩
    · rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 18,pos,ite_eq_right (by omega)]
      exact t.join t'
    · rw [hm',hm,hb,mask,Nat.mul_add,← Nat.mul_assoc, Nat.add_assoc]
    · rw [hp,List.length_cons]; omega

/-- Exact safe trace, including all loads, comparisons, back-edges and setup.
    The tape cursor is unchanged and the bank itself is read-only. -/
theorem run (pre tail : List Instr) (ρ m : Mem w) (r a : Nat) (l : List (Nat × Nat))
    (hw : 5 ≤ w) (hn : l.length < w) (hp : 0 < l.length) (ha : 128 ≤ a)
    (hb : a+2*l.length < 2^w) (hc : (m 50).toNat = a) (hd : (m 126).toNat = l.length)
    (he : Bank m a l) :
    ∃ z, Traced (pre ++ (code pre.length ++ tail)) ρ ⟨pre.length,r,m⟩
        (4+18*l.length) ⟨pre.length+22,r,z⟩ ∧
      (z 2).toNat = mask l ∧ (z 50).toNat = a+2*l.length ∧ Frame m z := by
  obtain ⟨u,t,f,hu,h₂,h₅₁,h₅₂,h₅₃⟩ := starting pre
    (feed ++ (Stage49.ProbeRAM.flag ++ (step pre.length ++ tail))) ρ m r hw
  have hs : State u a l := by
    refine ⟨ha,hb,hu ▸ hc,h₅₁,he.keep ha f,?_,?_,?_⟩
    · rw [h₅₃, Nat.zero_add, f 126 (by decide) (by decide) (by decide) (by decide),hd]
    · rw [h₂,h₅₂]; decide
    · rw [h₅₂,Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) hn
  obtain ⟨z,t',hm,hp',g⟩ := loop pre tail ρ u r a l hw hs
  rw [pos,ite_eq_right (by omega)] at t'
  refine ⟨z,?_,?_,hp',f.trans g⟩
  · simp only [code,List.append_assoc] at t' ⊢
    exact t.join t'
  · rw [hm,h₂,h₅₂,Nat.zero_add,Nat.one_mul]

theorem Frame.seal {n B : Nat} {x : Instance n} {m z : Memory x}
    (h : Frame m z) (hs : Seal x m B) : Seal x z B := by
  have hn := hs.hn
  refine ⟨hn,?_,?_,?_,hs.image.low,hs.image.high,?_,?_⟩
  · simp only [Stage48.Watchdog.Live,h 8 (by decide) (by decide) (by decide) (by decide),
      h 9 (by decide) (by decide) (by decide) (by decide),
      h 10 (by decide) (by decide) (by decide) (by decide)]
    exact hs.live
  · rw [h 126 (by decide) (by decide) (by decide) (by decide),hs.len]
  · rw [h 127 (by decide) (by decide) (by decide) (by decide),hs.boundary]
  · intro i hi
    rw [h.heap _ (by omega),hs.image.items i hi]
  · rw [h.heap _ (by omega),hs.image.goal]

#print axioms length
#print axioms Frame.trans
#print axioms Frame.heap
#print axioms Bank.keep
#print axioms Bank.rest
#print axioms run
#print axioms Frame.seal
end Stage50.Mask
