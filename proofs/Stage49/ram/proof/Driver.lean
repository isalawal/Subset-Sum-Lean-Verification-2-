import Stage49.ram.proof.Recovery
namespace Stage49.Recovery
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Lock Stage48
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {w n r a t T D : Nat} {m : Mem w} {l : List Nat} (Q : List Instr) (ρ : Mem w)

def start (m : Mem w) : Mem w :=
  let endPtr := m 127 - 1
  let raw := m 127 - m 126
  let m' := wr (wr (wr m 26 1) 25 (1-1)) 20 raw
  let m' := wr (wr m' 20 (raw-1)) 21 endPtr
  wr (wr (wr m' 22 (m endPtr.toNat)) 23 (1-1)) 24 1

def changeMem (m : Mem w) : Mem w :=
  let take := m 26 - m 27
  let cost := m (m 20).toNat * take
  let bit := take * m 24
  let m' := wr (wr (wr m 28 (m (m 20).toNat)) 29 take) 28 cost
  let m' := wr (wr (wr m' 22 (m 22-cost)) 29 bit) 23 (m 23+bit)
  wr (wr m' 24 (m 24+m 24)) 20 (m 20+m 26)

private theorem opening (m : Mem w) (hm : 128 ≤ (m 127 - 1).toNat) :
    Traced (code Q) ρ ⟨0,0,m⟩ 8 ⟨8,0,start m⟩ := by
  have h0 := beginTrace (code Q) ρ 0 0 m
  have h1 := one (i:=26) h0 rfl rfl
  have h2 := sub (i:=25) (a:=26) (b:=26) h1 rfl rfl (by decide) (by decide)
  have h3 := sub (i:=20) (a:=127) (b:=126) h2 rfl rfl (by decide) (by decide)
  have h4 := sub (i:=20) (a:=20) (b:=26) h3 rfl rfl (by decide) (by decide)
  have h5 := sub (i:=21) (a:=127) (b:=26) h4 rfl rfl (by decide) (by decide)
  have h6 := load (i:=22) (a:=21) h5 rfl rfl (by decide)
    (show (m 127-1).toNat ≠ 8 by omega)
  have h7 := sub (i:=23) (a:=26) (b:=26) h6 rfl rfl (by decide) (by decide)
  have h8 := one (i:=24) h7 rfl rfl
  have hf : (wr (wr (wr (wr (wr m 26 1) 25 (1-1)) 20 (m 127-m 126))
      20 (m 127-m 126-1)) 21 (m 127-1)) (m 127-1).toNat = m (m 127-1).toNat := by
    simp only [wr,ite_eq_right (show (m 127-1).toNat ≠ 21 by omega),
      ite_eq_right (show (m 127-1).toNat ≠ 20 by omega),
      ite_eq_right (show (m 127-1).toNat ≠ 25 by omega),
      ite_eq_right (show (m 127-1).toNat ≠ 26 by omega)]
  unfold start
  dsimp only
  rw [← hf]
  exact h8

private theorem advance (m : Mem w) (r : Nat) (hm : 128 ≤ (m 20).toNat) :
    Traced (code Q) ρ ⟨ret Q,r,m⟩ 9
      ⟨if changeMem m 20 < changeMem m 21 then 8 else ret Q+9, r,changeMem m⟩ := by
  have h0 := beginTrace (code Q) ρ (ret Q) r m
  have h1 := load (i:=28) (a:=20) h0 (fetched Q 0) rfl (by decide) (by omega)
  have h2 := sub (i:=29) (a:=26) (b:=27) h1 (fetched Q 1) rfl (by decide) (by decide)
  have h3 := mul (i:=28) (a:=28) (b:=29) h2 (fetched Q 2) rfl (by decide) (by decide)
  have h4 := sub (i:=22) (a:=22) (b:=28) h3 (fetched Q 3) rfl (by decide) (by decide)
  have h5 := mul (i:=29) (a:=29) (b:=24) h4 (fetched Q 4) rfl (by decide) (by decide)
  have h6 := add (i:=23) (a:=23) (b:=29) h5 (fetched Q 5) rfl (by decide) (by decide)
  have h7 := add (i:=24) (a:=24) (b:=24) h6 (fetched Q 6) rfl (by decide) (by decide)
  have h8 := add (i:=20) (a:=20) (b:=26) h7 (fetched Q 7) rfl (by decide) (by decide)
  exact branch (a:=20) (b:=21) (i:=8) h8 (fetched Q 8) (by decide) (by decide)

structure State (m : Mem w) (a t : Nat) (l : List Nat) : Prop where
  low : 128 ≤ a
  ptr : (m 20).toNat = a
  stop : (m 21).toNat = a+l.length
  target : (m 22).toNat = t
  zero : (m 25).toNat = 0
  one : (m 26).toNat = 1
  data : Loaded m a l
  mask : (m 23).toNat < (m 24).toNat
  cap : (m 24).toNat * 2^l.length < 2^w

private theorem State.rest {v : Nat} (h : State m a t (v::l)) :
    Loaded m (a+1) l := by
  intro i v hi
  have he := h.data (i+1) v (by simp only [List.getElem?_cons_succ,hi])
  rw [show a+1+i=a+(i+1) by omega,he]

private theorem State.keep {m' : Mem w} (h : State m a t l)
    (f : ∀ i, (20 ≤ i ∧ i ≤ 26) ∨ 128 ≤ i → m' i = m i) : State m' a t l := by
  refine ⟨h.low,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [f _ (by omega),h.ptr]
  · rw [f _ (by omega),h.stop]
  · rw [f _ (by omega),h.target]
  · rw [f _ (by omega),h.zero]
  · rw [f _ (by omega),h.one]
  · intro i v hi
    rw [f _ (by have := h.low; omega),h.data i v hi]
  · rw [f _ (by omega),f _ (by omega)]; exact h.mask
  · rw [f _ (by omega)]; exact h.cap

def changes (t : Nat) (l : List Nat) := if t ∈ supp l then 0 else 1

private theorem State.advance {v : Nat} (h : State m a t (v::l))
    (yes : t ∈ supp (v::l)) (ok : (m 27).toNat = if t ∈ supp l then 1 else 0) :
    let b := changes t l
    let u := t-v*b
    let z := changeMem m
    State z (a+1) u l ∧ u ∈ supp l ∧
    (z 23).toNat = (m 23).toNat + b*(m 24).toNat ∧
    (z 24).toNat = (m 24).toNat + (m 24).toNat ∧
    u+v*b = t := by
  let k := changes t l
  let c := m 26 - m 27
  let v' := m (m 20).toNat
  let q := c * m 24
  let z := changeMem m
  have hb : k=0 ∨ k=1 := by unfold k changes; split <;> omega
  have hu : t-v*k ∈ supp l ∧ t-v*k+v*k=t := by
    unfold k changes
    by_cases ht : t ∈ supp l
    · simp [ht]
    · obtain ⟨u,hv,e⟩ := ((Stage48.step _ _ _).mp yes).resolve_left ht
      simp only [ite_eq_right ht,Nat.mul_one]
      exact ⟨by rw [show t-v=u by omega]; exact hv,by omega⟩
  have hc : c.toNat = k := by
    unfold c k changes
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,ok,h.one]; split <;> omega),h.one,ok]
    split <;> rfl
  have hv : v'.toNat = v := by
    unfold v'
    rw [h.ptr]
    exact h.data 0 v rfl
  have hw : (v'*c).toNat = v*k := by
    rw [BitVec.toNat_mul,hv,hc,Nat.mod_eq_of_lt]
    have hvw : v < 2^w := hv ▸ v'.isLt
    rcases hb with hb|hb <;> simp [hb, hvw] <;> omega
  have ht : (z 22).toNat = t-v*k := by
    change (m 22-v'*c).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h.target,hw]; omega),h.target,hw]
  have he := h.cap
  rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,← Nat.mul_assoc] at he
  have hg := Nat.mul_le_mul_left ((m 24).toNat*2) (Nat.one_le_pow l.length 2 (by decide))
  have hd : (z 24).toNat = (m 24).toNat + (m 24).toNat := by
    change (m 24+m 24).toNat = _
    rw [scan_nat_add _ _ (by omega)]
  have hq : q.toNat = k*(m 24).toNat := by
    unfold q
    rw [BitVec.toNat_mul,hc,Nat.mod_eq_of_lt]
    rcases hb with hb|hb <;> simp [hb] <;> omega
  have hq' : k*(m 24).toNat ≤ (m 24).toNat := by rcases hb with hb|hb <;> simp [hb]
  have hm : (z 23).toNat = (m 23).toNat + k*(m 24).toNat := by
    change (m 23+q).toNat = _
    rw [scan_nat_add _ _ (by have := h.mask; omega),hq]
  have hs := h.stop
  rw [List.length_cons] at hs
  have lo := h.low
  refine ⟨⟨by omega,?_,?_,ht,h.zero,h.one,?_,?_,?_⟩,hu.1,hm,hd,hu.2⟩
  · change (m 20+m 26).toNat = _
    rw [scan_nat_add _ _ (by rw [h.ptr,h.one]; omega),h.ptr,h.one]
  · change (m 21).toNat = _
    omega
  · intro i x hx
    have eq : z (a+1+i) = m (a+1+i) := by
      simp only [z,changeMem,wr,
        ite_eq_right (show a+1+i ≠ 20 by omega),ite_eq_right (show a+1+i ≠ 24 by omega),
        ite_eq_right (show a+1+i ≠ 23 by omega),ite_eq_right (show a+1+i ≠ 29 by omega),
        ite_eq_right (show a+1+i ≠ 22 by omega),ite_eq_right (show a+1+i ≠ 28 by omega)]
    change (z (a+1+i)).toNat = _
    rw [eq,h.rest i x hx]
  · change (z 23).toNat < (z 24).toNat
    have := h.mask
    omega
  · change (z 24).toNat * 2^l.length < 2^w
    rw [hd,← Nat.mul_two]
    exact he

/-- Only calls on the successful adaptive path. In particular this condition
    does not require a single tape to answer every possible query. -/
def Answers (D : Nat) : List Nat → Nat → Nat → Mem w → Prop
  | [],_,_,_ => True
  | v::l,t,r,m =>
    ∃ j ≤ D, ∃ r' m', Traced (code Q) ρ ⟨8,r,m⟩ j ⟨ret Q,r',m'⟩ ∧
      (m' 27).toNat = (if t ∈ supp l then 1 else 0) ∧
      (∀ i, (20 ≤ i ∧ i ≤ 26) ∨ 128 ≤ i → m' i = m i) ∧
      Answers D l (t-v*changes t l) r' (changeMem m')

theorem all_answers (hQ : Oracle Q w T D n) (h : State m a t l)
    (ht : t ≤ T) (hl : l.length ≤ n) (yes : t ∈ supp l) :
    Answers Q ρ D l t r m := by
  induction l generalizing m a t r with
  | nil => trivial
  | cons v l ih =>
    have hs := h.stop
    rw [List.length_cons] at hs hl
    obtain ⟨j,hj,r',m',hd,hv,hf⟩ := hQ ρ m r a t l h.low ht h.ptr (by omega)
      h.target h.zero h.one h.rest (by omega)
    obtain ⟨hq,hu,_⟩ := (h.keep hf).advance yes hv
    exact ⟨j,hj,r',m',hd,hv,hf, ih hq (by omega) (by omega) hu⟩

def weight : List Nat → Nat → Nat
  | [], _ => 0
  | v::l,z => (if z.testBit 0 then v else 0) + weight l (z/2)

theorem weight_index {n : Nat} (f : Fin n → Nat) (z : Nat) :
    weight (List.ofFn f) z = (List.ofFn fun i => if z.testBit i then f i else 0).sum := by
  induction n generalizing z with
  | zero => simp [weight]
  | succ n ih =>
    simp only [List.ofFn_succ,weight,List.sum_cons,Fin.val_zero,Fin.val_succ,Nat.testBit_succ]
    rw [ih]
    rfl

private theorem loop (h : State m a t l) (yes : t ∈ supp l)
    (ok : Answers Q ρ D l t r m) :
    ∃ j ≤ l.length*(D+9), ∃ r' m' z, weight l z = t ∧
    (m' 2).toNat = (m 23).toNat + (m 24).toNat * z ∧
    Traced (code Q) ρ ⟨loc Q l.length,r,m⟩ (j+1) ⟨ret Q+10,r',m'⟩ := by
  induction l generalizing m a t r with
  | nil =>
    have e : t=0 := by simpa [supp] using yes
    have h0 := beginTrace (code Q) ρ (ret Q+9) r m
    have h1 := add (i:=2) (a:=23) (b:=25) h0 (fetched Q 9) rfl (by decide) (by decide)
    refine ⟨0, Nat.zero_le _,r,_,0,e.symm,?_,h1⟩
    change (m 23+m 25).toNat = _
    rw [BitVec.toNat_add,h.zero,Nat.add_zero,Nat.mod_eq_of_lt (m 23).isLt]
    simp
  | cons v l ih =>
    obtain ⟨j,hj,r',u,hq,hv,hf,next⟩ := ok
    have hs := h.keep hf
    obtain ⟨hz,hy,hm,hb,he⟩ := hs.advance yes hv
    have ha := advance Q ρ u r' (by rw [hs.ptr]; exact hs.low)
    have hl : (if changeMem u 20 < changeMem u 21 then 8 else ret Q+9) = loc Q l.length := by
      simp only [BitVec.lt_def,hz.ptr,hz.stop,loc]
      split <;> split <;> omega
    rw [hl] at ha
    obtain ⟨k,hk,r'',m',z,hw,hz',hd⟩ := ih hz hy next
    refine ⟨j+9+k,by rw [List.length_cons,Nat.succ_mul]; omega,
      r'',m',2*z+changes t l,?_,?_,?_⟩
    · have hz : (2*z+changes t l)/2=z := by unfold changes; split <;> omega
      rw [weight,hz,hw,Nat.testBit_zero]
      unfold changes at *
      by_cases hh : t ∈ supp l
      · simp [hh] at he ⊢
      · simp [hh,Nat.add_mod] at he ⊢; omega
    · rw [hz',hm,hb,hf 23 (by omega),hf 24 (by omega),
        Nat.add_mul,Nat.mul_add _ (2*z),← Nat.mul_assoc, Nat.mul_two,
        Nat.add_mul,Nat.mul_comm (changes t l)]
      omega
    · rw [Nat.add_assoc (j+9) k 1]
      exact (hq.join ha).join hd

open Stage49.Bounds (ticks)
variable {x : Instance n} {u : Memory x}

theorem initialized (hs : Seal x u (ticks n)) :
    State (start u) (128*n) x.t (List.ofFn x.a) ∧ 128 ≤ (u 127-1).toNat := by
  have hn := hs.hn
  have he := hs.boundary
  have ho : (1 : BitVec (wordLength n x.bits)).toNat = 1 :=
    BitVec.toNat_one (by unfold wordLength; omega)
  have ht : (u 127-1).toNat = 128*n+n := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,he,ho]; omega),he,ho]
    omega
  have hp : (u 127-u 126).toNat = 128*n+1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,he,hs.len]; omega),he,hs.len]
    omega
  refine ⟨⟨by omega,?_,?_,?_,?_,ho,?_,?_,?_⟩,by omega⟩
  · change (u 127-u 126-1).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hp,ho]; omega),hp,ho]
    omega
  · rw [List.length_ofFn]; exact ht
  · change (u (u 127-1).toNat).toNat = _
    rw [ht,hs.image.goal]
  · change ((1 : BitVec (wordLength n x.bits))-1).toNat = 0
    rw [BitVec.sub_self]; rfl
  · intro i v hi
    have hk : i < n := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega)] at hi
      contradiction
    have hv : x.a ⟨i,hk⟩ = v := by
      simp only [List.getElem?_eq_getElem (show i < (List.ofFn x.a).length by simpa using hk),
        List.getElem_ofFn,Option.some.injEq] at hi
      exact hi
    simp only [start,wr,
      ite_eq_right (show 128*n+i ≠ 20 by omega),ite_eq_right (show 128*n+i ≠ 21 by omega),
      ite_eq_right (show 128*n+i ≠ 22 by omega),ite_eq_right (show 128*n+i ≠ 23 by omega),
      ite_eq_right (show 128*n+i ≠ 24 by omega),ite_eq_right (show 128*n+i ≠ 25 by omega),
      ite_eq_right (show 128*n+i ≠ 26 by omega)]
    rw [hs.image.items i hk,Stage48.RAM.item,dif_pos hk,hv]
  · change ((1 : BitVec (wordLength n x.bits))-1).toNat < (1 : BitVec (wordLength n x.bits)).toNat
    rw [BitVec.sub_self,ho]; exact Nat.zero_lt_one
  · change (1 : BitVec (wordLength n x.bits)).toNat * _ < _
    rw [ho,Nat.one_mul,List.length_ofFn]
    exact Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

theorem found_answers (σ : Memory x) (hs : Seal x u (ticks n))
    (hy : x.yes) (hD : n*(D+9)+9 < ticks n)
    (hq : Answers Q σ D (List.ofFn x.a) x.t 0 (start u)) :
    Found (code Q) x u σ := by
  obtain ⟨hi,he⟩ := initialized hs
  obtain ⟨j,hj,r',m',z,hz,hm,hd⟩ := loop Q σ hi ((mask_spec _ _).mpr hy) hq
  have hn := hs.hn
  rw [List.length_ofFn] at hj
  rw [List.length_ofFn,loc,ite_eq_right (by omega : ¬n=0)] at hd
  have htr := (opening Q σ u he).join hd
  have h0 : (start u 23).toNat = 0 := by
    change ((1 : BitVec (wordLength n x.bits))-1).toNat = _
    rw [BitVec.sub_self]; rfl
  have h1 : (start u 24).toNat = 1 := BitVec.toNat_one (by unfold wordLength; omega)
  rw [h0,h1,Nat.zero_add,Nat.one_mul] at hm
  refine ⟨_,by omega,_,htr,fetched Q 10,?_⟩
  change Stage48.RAM.total x (m' 2).toNat n = _
  rw [hm,Stage48.RAM.total_sum,← weight_index,hz]

theorem found_oracle (σ : Memory x) (hs : Seal x u (ticks n))
    (hy : x.yes) (hD : n*(D+9)+9 < ticks n)
    (hq : Oracle Q (wordLength n x.bits) x.t D n) :
    Found (code Q) x u σ := by
  apply found_answers Q σ hs hy hD
  exact all_answers Q σ hq (initialized hs).1 (Nat.le_refl _) (by simp) ((mask_spec _ _).mpr hy)

#print axioms all_answers
#print axioms initialized
#print axioms found_answers
#print axioms found_oracle
end Stage49.Recovery
