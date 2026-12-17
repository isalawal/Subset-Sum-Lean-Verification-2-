import Lookup51
/- Stage 51: physical enumeration of all 2^k subset keys, indexed by subset mask.
   Entry i of the array is  b + sum_{j<k, bit j of i} f j  (mod 2^w).  The array
   position is therefore the original index (the mask) of each key.  Nothing is
   pre-populated except the k weight words and the start word b. -/
namespace Stage51.Enum
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-! ## Pure specification -/
section Spec
variable {w : Nat}

def dbl (L : List (BitVec w)) (x : BitVec w) : List (BitVec w) := L ++ L.map (· + x)

def gen (b : BitVec w) (f : Nat → BitVec w) : Nat → List (BitVec w)
  | 0 => [b]
  | k+1 => dbl (gen b f k) (f k)

/-- Sum of the weights selected by the bits of the mask `i` among the first `k`. -/
def ssum (f : Nat → BitVec w) : Nat → Nat → BitVec w
  | 0, _ => 0
  | k+1, i => ssum f k (i % 2^k) + (if 2^k ≤ i then f k else 0)

theorem gen_length (b : BitVec w) (f : Nat → BitVec w) (k : Nat) : (gen b f k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gen, dbl, ih, Nat.pow_succ]; omega

theorem gen_get (b : BitVec w) (f : Nat → BitVec w) (k i : Nat) (hi : i < 2^k) :
    (gen b f k)[i]? = some (b + ssum f k i) := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst this; simp [gen, ssum]
  | succ k ih =>
    have hl := gen_length b f k
    by_cases h : i < 2^k
    · simp only [gen, dbl]
      rw [List.getElem?_append_left (by omega), ih i h]
      have : ¬ 2^k ≤ i := by omega
      simp [ssum, Nat.mod_eq_of_lt h, this]
    · simp only [gen, dbl]
      have hp : 2^(k+1) = 2^k*2 := Nat.pow_succ ..
      have h2 : i - 2^k < 2^k := by omega
      rw [List.getElem?_append_right (by omega), hl, List.getElem?_map, ih _ h2]
      simp only [Option.map_some, ssum]
      have h3 : 2^k ≤ i := by omega
      have h4 : i % 2^k = i - 2^k := by
        rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt h2]
      rw [ite_eq_left h3, h4]
      simp [BitVec.add_assoc]
end Spec

/-! ## Physical doubling round -/
section Phys
variable {w : Nat} {p pc r A n s : Nat} {P : List Instr} {m ρ : Mem w}
  {L : List (BitVec w)} {x : BitVec w}

def body (p : Nat) : List Instr :=
  [.load 107 104, .add 107 107 103, .store 105 107, .add 104 104 82, .add 105 105 82,
   .blt 104 106 p]

def BodyAt (P : List Instr) (p : Nat) :=
  ∀ i, i < 6 → P.getD (p+i) .reject = (body p).getD i .reject

def Arr (m : Mem w) (A : Nat) (L : List (BitVec w)) : Prop :=
  ∀ i v, L[i]? = some v → m (A+i) = v

structure Inv (m : Mem w) (A n s : Nat) (x : BitVec w) (L : List (BitVec w)) : Prop where
  lo : 128 ≤ A
  fence : (m 127).toNat ≤ A
  room : A + 2*n + 1 < 2^w
  len : L.length = n
  src : (m 104).toNat = A+s
  dst : (m 105).toNat = A+n+s
  fin : (m 106).toNat = A+n
  one : (m 82).toNat = 1
  wt : m 103 = x
  arr : Arr m A L
  done : ∀ i v, L[i]? = some v → i < s → m (A+n+i) = v + x

theorem iter (h : Inv m A n s x L) (hs : s < n) (e : BodyAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 6 ⟨if s+1 < n then p else p+6,r,u⟩ ∧ Inv u A n (s+1) x L ∧
      ∀ i, i ≠ 104 → i ≠ 105 → i ≠ 107 → (i < A+n ∨ A+2*n ≤ i) → u i = m i := by
  have hA := h.lo
  have hr := h.room
  have hl := h.len
  have hsrc : (m 104).toNat ≠ 8 := by rw [h.src]; omega
  have vs : L[s]? = some L[s] := List.getElem?_eq_getElem (by omega)
  have v0 : m (A+s) = L[s] := h.arr s _ vs
  have t0 := beginTrace P ρ p r m
  have t1 := load (i:=107) (a:=104) t0 (e 0 (by decide)) rfl (by decide) hsrc
  have t2 := add (i:=107) (a:=107) (b:=103) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := store (a:=105) (b:=107) t2 (e 2 (by decide)) (by decide) (by decide)
    (by have := h.dst; have := h.fence; simp [wr]; omega)
    (by have := h.dst; simp [wr]; omega)
  have t4 := add (i:=104) (a:=104) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=105) (a:=105) (b:=82) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := branch (a:=104) (b:=106) (i:=p) t5 (e 5 (by decide)) (by decide) (by decide)
  have c104 : (m 104 + m 82).toNat = A+s+1 := by
    rw [BitVec.toNat_add, h.src, h.one, Nat.mod_eq_of_lt (by omega)]
  have c105 : (m 105 + m 82).toNat = A+n+s+1 := by
    rw [BitVec.toNat_add, h.dst, h.one, Nat.mod_eq_of_lt (by omega)]
  let m1 : Mem w := wr m 107 (m (m 104).toNat)
  let m2 : Mem w := wr m1 107 (m1 107 + m1 103)
  have g2 (i : Nat) (hi : i ≠ 107) : m2 i = m i := by simp [m2,m1,wr,hi]
  have e107 : m2 107 = L[s] + x := by
    have : (m 104).toNat = A+s := h.src
    simp [m2,m1,wr,this,v0,h.wt]
  have a105 : (m2 105).toNat = A+n+s := by rw [g2 105 (by decide)]; exact h.dst
  let m3 : Mem w := wr m2 (A+n+s) (m2 107)
  let m4 : Mem w := wr m3 104 (m3 104 + m3 82)
  let m5 : Mem w := wr m4 105 (m4 105 + m4 82)
  have t3' : Traced P ρ ⟨p,r,m⟩ 3 ⟨p+3,r,m3⟩ := by
    have := t3; rw [a105] at this; simpa using this
  have t4 : Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r,m4⟩ :=
    add (i:=104) (a:=104) (b:=82) t3' (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 : Traced P ρ ⟨p,r,m⟩ 5 ⟨p+5,r,m5⟩ :=
    add (i:=105) (a:=105) (b:=82) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := branch (a:=104) (b:=106) (i:=p) t5 (e 5 (by decide)) (by decide) (by decide)
  have n1 : (104:Nat) ≠ A+n+s := by omega
  have n2 : (105:Nat) ≠ A+n+s := by omega
  have n3 : (82:Nat) ≠ A+n+s := by omega
  have n4 : (106:Nat) ≠ A+n+s := by omega
  have n5 : (103:Nat) ≠ A+n+s := by omega
  have n6 : (127:Nat) ≠ A+n+s := by omega
  have f5 (i : Nat) (h1 : i ≠ 104) (h2 : i ≠ 105) (h3 : i ≠ 107) (h4 : i ≠ A+n+s) :
      m5 i = m i := by
    have := g2 i h3
    simp [m5,m4,m3,wr,h1,h2,h4,this]
  have v104 : m5 104 = m 104 + m 82 := by
    simp [m5,m4,m3,wr,g2 104 (by decide),g2 82 (by decide),n1,n3]
  have v105 : m5 105 = m 105 + m 82 := by
    simp [m5,m4,m3,wr,g2 105 (by decide),g2 82 (by decide),g2 104 (by decide),n1,n2,n3]
  have v104' : (m5 104).toNat = A+s+1 := by rw [v104]; exact c104
  have v105' : (m5 105).toNat = A+n+s+1 := by rw [v105]; exact c105
  have v106 : m5 106 = m 106 := f5 106 (by decide) (by decide) (by decide) n4
  have hcond : (m5 104 < m5 106) ↔ s+1 < n := by
    rw [BitVec.lt_def, v104', v106, h.fin]; omega
  have vAns : m5 (A+n+s) = L[s] + x := by
    simp [m5,m4,m3,wr,show A+n+s ≠ 104 by omega,show A+n+s ≠ 105 by omega,e107]
  refine ⟨m5, ?_, ?_, ?_⟩
  · have e6 : (if m5 104 < m5 106 then p else p+5+1) = (if s+1 < n then p else p+6) := by
      by_cases hh : s+1 < n
      · rw [ite_eq_left (hcond.mpr hh), ite_eq_left hh]
      · rw [ite_eq_right (mt hcond.mp hh), ite_eq_right hh]
    rw [e6] at t6
    exact t6
  · refine ⟨h.lo,?_,h.room,h.len,v104',?_,?_,?_,?_,?_,?_⟩
    · rw [f5 127 (by decide) (by decide) (by decide) n6]; exact h.fence
    · have : A+n+(s+1) = A+n+s+1 := by omega
      rw [this]; exact v105'
    · rw [v106]; exact h.fin
    · rw [f5 82 (by decide) (by decide) (by decide) n3]; exact h.one
    · rw [f5 103 (by decide) (by decide) (by decide) n5]; exact h.wt
    · intro i v hv
      have hi := (List.getElem?_eq_some_iff.mp hv).choose
      rw [f5 (A+i) (by omega) (by omega) (by omega) (by omega)]
      exact h.arr i v hv
    · intro i v hv hi
      by_cases hs' : i = s
      · subst hs'
        have : L[i] = v := by
          have := List.getElem?_eq_getElem (l:=L) (i:=i) (by omega)
          rw [this] at hv; exact Option.some.inj hv
        rw [vAns, this]
      · have hlt : i < s := by omega
        have hl' := (List.getElem?_eq_some_iff.mp hv).choose
        rw [f5 (A+n+i) (by omega) (by omega) (by omega) (by omega)]
        exact h.done i v hv hlt
  · intro i h1 h2 h3 h4
    exact f5 i h1 h2 h3 (by omega)

theorem inner (h : Inv m A n s x L) (hs : s < n) (e : BodyAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (6*(n-s)) ⟨p+6,r,u⟩ ∧ Inv u A n n x L ∧
      ∀ i, i ≠ 104 → i ≠ 105 → i ≠ 107 → (i < A+n ∨ A+2*n ≤ i) → u i = m i := by
  suffices H : ∀ d (s : Nat) (m : Mem w), n - s = d → Inv m A n s x L → s < n →
      ∃ u, Traced P ρ ⟨p,r,m⟩ (6*d) ⟨p+6,r,u⟩ ∧ Inv u A n n x L ∧
        ∀ i, i ≠ 104 → i ≠ 105 → i ≠ 107 → (i < A+n ∨ A+2*n ≤ i) → u i = m i from
    H (n-s) s m rfl h hs
  intro d
  induction d with
  | zero => intro s m hd _ hs; omega
  | succ d ih =>
    intro s m hd h hs
    obtain ⟨u1,t1,i1,f1⟩ := iter h hs e ρ r
    by_cases hn : s+1 < n
    · rw [ite_eq_left hn] at t1
      obtain ⟨u2,t2,i2,f2⟩ := ih (s+1) u1 (by omega) i1 hn
      refine ⟨u2,?_,i2,fun i a b c d' => (f2 i a b c d').trans (f1 i a b c d')⟩
      have := t1.join t2
      rwa [show 6 + 6*d = 6*(d+1) by omega] at this
    · rw [ite_eq_right hn] at t1
      have hs1 : s+1 = n := by omega
      have hd0 : d = 0 := by omega
      subst hd0
      rw [hs1] at i1
      exact ⟨u1,by simpa using t1,i1,f1⟩

/-- A completed round holds exactly the doubled list. -/
theorem Inv.dbl {u : Mem w} (h : Inv u A n n x L) : Arr u A (dbl L x) := by
  intro j v hj
  change (L ++ L.map (· + x))[j]? = some v at hj
  by_cases hjn : j < L.length
  · rw [List.getElem?_append_left hjn] at hj
    exact h.arr j v hj
  · rw [List.getElem?_append_right (by omega),List.getElem?_map] at hj
    have hl := h.len
    cases hq : L[j - L.length]? with
    | none => rw [hq] at hj; simp at hj
    | some y =>
      rw [hq] at hj
      have hv : y + x = v := Option.some.inj hj
      have hy : j - L.length < n := by
        have := (List.getElem?_eq_some_iff.mp hq).choose; omega
      have := h.done (j - L.length) y hq hy
      rw [show A + j = A + n + (j - L.length) by omega, this, hv]

/-! ## Outer loop over the weights -/

def round (o : Nat) : List Instr :=
  [.load 103 108] ++ body (o+1) ++
  [.add 108 108 82, .add 106 105 83, .add 104 110 83, .blt 108 109 o]

def RoundAt (P : List Instr) (o : Nat) :=
  ∀ i, i < 11 → P.getD (o+i) .reject = (round o).getD i .reject

theorem RoundAt.body (e : RoundAt P o) : BodyAt P (o+1) := by
  intro i hi
  rw [Nat.add_assoc, e (1+i) (by omega)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

structure Out (m : Mem w) (A W k j : Nat) (b : BitVec w) (f : Nat → BitVec w) : Prop where
  lo : 128 ≤ A
  wlo : 128 ≤ W
  disj : W + k ≤ A
  fence : (m 127).toNat ≤ A
  room : A + 2^(k+1) + 1 < 2^w
  r108 : (m 108).toNat = W + j
  r109 : (m 109).toNat = W + k
  r110 : (m 110).toNat = A
  r104 : (m 104).toNat = A
  r105 : (m 105).toNat = A + 2^j
  r106 : (m 106).toNat = A + 2^j
  one : (m 82).toNat = 1
  zero : m 83 = 0
  wts : ∀ i, i < k → m (W+i) = f i
  arr : Arr m A (gen b f j)

theorem round_step {o k j W : Nat} {b : BitVec w} {f : Nat → BitVec w}
    (h : Out m A W k j b f) (hj : j < k) (e : RoundAt P o) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨o,r,m⟩ (6*2^j+5) ⟨if j+1 < k then o else o+11,r,u⟩ ∧
      Out u A W k (j+1) b f ∧
      ∀ i, i ≠ 103 → i ≠ 104 → i ≠ 105 → i ≠ 106 → i ≠ 107 → i ≠ 108 →
        (i < A+2^j ∨ A+2^(j+1) ≤ i) → u i = m i := by
  have hA := h.lo
  have hW := h.wlo
  have hd := h.disj
  have hp : 2^(j+1) = 2*2^j := by rw [Nat.pow_succ]; omega
  have hpk : 2^(j+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have hpk1 : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hr := h.room
  have hl := gen_length b f j
  have t0 := beginTrace P ρ o r m
  have t1 := load (i:=103) (a:=108) t0 (e 0 (by decide)) rfl (by decide)
    (by rw [h.r108]; omega)
  let m1 : Mem w := wr m 103 (m (m 108).toNat)
  have x1 : m1 103 = f j := by
    have : (m 108).toNat = W + j := h.r108
    simp [m1,wr,this,h.wts j hj]
  have g1 (i : Nat) (hi : i ≠ 103) : m1 i = m i := by simp [m1,wr,hi]
  have inv : Inv m1 A (2^j) 0 (f j) (gen b f j) := by
    refine ⟨h.lo,?_,?_,hl,?_,?_,?_,?_,x1,?_,?_⟩
    · rw [g1 127 (by decide)]; exact h.fence
    · omega
    · rw [g1 104 (by decide)]; simpa using h.r104
    · rw [g1 105 (by decide), h.r105]; omega
    · rw [g1 106 (by decide), h.r106]
    · rw [g1 82 (by decide)]; exact h.one
    · intro i v hv; rw [g1 (A+i) (by have := (List.getElem?_eq_some_iff.mp hv).choose; omega)]
      exact h.arr i v hv
    · intro i v _ hi; omega
  have t1' : Traced P ρ ⟨o,r,m⟩ 1 ⟨o+1,r,m1⟩ := t1
  obtain ⟨u,tin,iv,fin⟩ := inner (p:=o+1) inv (Nat.two_pow_pos j) e.body ρ r
  have tt := t1'.join tin
  have z83 : u 83 = 0 := by
    rw [fin 83 (by decide) (by decide) (by decide) (Or.inl (by omega)), g1 83 (by decide)]; exact h.zero
  have u82 : u 82 = m 82 := by
    rw [fin 82 (by decide) (by decide) (by decide) (Or.inl (by omega)), g1 82 (by decide)]
  have u108 : u 108 = m 108 := by
    rw [fin 108 (by decide) (by decide) (by decide) (Or.inl (by omega)), g1 108 (by decide)]
  have u109 : u 109 = m 109 := by
    rw [fin 109 (by decide) (by decide) (by decide) (Or.inl (by omega)), g1 109 (by decide)]
  have u110 : u 110 = m 110 := by
    rw [fin 110 (by decide) (by decide) (by decide) (Or.inl (by omega)), g1 110 (by decide)]
  have u127 : u 127 = m 127 := by
    rw [fin 127 (by decide) (by decide) (by decide) (Or.inl (by omega)), g1 127 (by decide)]
  have u105 : (u 105).toNat = A + 2^j + 2^j := by
    have := iv.dst; omega
  let v1 : Mem w := wr u 108 (u 108 + u 82)
  let v2 : Mem w := wr v1 106 (v1 105 + v1 83)
  let v3 : Mem w := wr v2 104 (v2 110 + v2 83)
  have t7 : Traced P ρ ⟨o,r,m⟩ (1+6*(2^j-0)+1) ⟨o+8,r,v1⟩ :=
    add (i:=108) (a:=108) (b:=82) tt (e 7 (by decide)) rfl (by decide) (by decide)
  have t8 : Traced P ρ ⟨o,r,m⟩ (1+6*(2^j-0)+1+1) ⟨o+9,r,v2⟩ :=
    add (i:=106) (a:=105) (b:=83) t7 (e 8 (by decide)) rfl (by decide) (by decide)
  have t9 : Traced P ρ ⟨o,r,m⟩ (1+6*(2^j-0)+1+1+1) ⟨o+10,r,v3⟩ :=
    add (i:=104) (a:=110) (b:=83) t8 (e 9 (by decide)) rfl (by decide) (by decide)
  have t10 := branch (a:=108) (b:=109) (i:=o) t9 (e 10 (by decide)) (by decide) (by decide)
  have w108 : (v3 108).toNat = W + j + 1 := by
    have : v3 108 = m 108 + m 82 := by simp [v3,v2,v1,wr,u108,u82]
    rw [this, BitVec.toNat_add, h.r108, h.one, Nat.mod_eq_of_lt (by omega)]
  have w109 : v3 109 = m 109 := by simp [v3,v2,v1,wr,u109]
  have w106 : (v3 106).toNat = A + 2^(j+1) := by
    have : v3 106 = u 105 + u 83 := by simp [v3,v2,v1,wr]
    rw [this, z83, show u 105 + 0 = u 105 by simp, hp]; omega
  have w104 : (v3 104).toNat = A := by
    have : v3 104 = m 110 := by simp [v3,v2,v1,wr,u110,z83]
    rw [this]; exact h.r110
  have w105 : (v3 105).toNat = A + 2^(j+1) := by
    have : v3 105 = u 105 := by simp [v3,v2,v1,wr]
    rw [this, hp]; omega
  have hcond : (v3 108 < v3 109) ↔ j+1 < k := by
    rw [BitVec.lt_def, w108, w109, h.r109]; omega
  have hv3 (i : Nat) (h103 : i ≠ 103) (h104 : i ≠ 104) (h105 : i ≠ 105) (h106 : i ≠ 106)
      (h107 : i ≠ 107) (h108 : i ≠ 108) (hr : i < A+2^j ∨ A+2^(j+1) ≤ i) : v3 i = m i := by
    have := fin i h104 h105 h107 (by omega)
    simp [v3,v2,v1,wr,h104,h106,h108,this,g1 i h103]
  refine ⟨v3, ?_, ?_, fun i a b c d' e' f' g' => hv3 i a b c d' e' f' g'⟩
  · have e6 : (if v3 108 < v3 109 then o else o+10+1) = (if j+1 < k then o else o+11) := by
      by_cases hh : j+1 < k
      · rw [ite_eq_left (hcond.mpr hh), ite_eq_left hh]
      · rw [ite_eq_right (mt hcond.mp hh), ite_eq_right hh]
    rw [e6] at t10
    have hs : 1 + 6*(2^j-0) + 1 + 1 + 1 + 1 = 6*2^j+5 := by omega
    rwa [hs] at t10
  · have v3u (i : Nat) (h4 : i ≠ 104) (h6 : i ≠ 106) (h8 : i ≠ 108) : v3 i = u i := by
      simp [v3,v2,v1,wr,h4,h6,h8]
    have hid (i : Nat) (hi : i < 128) (hne : i ≠ 103 ∧ i ≠ 104 ∧ i ≠ 105 ∧ i ≠ 106 ∧ i ≠ 107 ∧ i ≠ 108) :
        v3 i = m i :=
      hv3 i hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 (Or.inl (by omega))
    refine ⟨h.lo,h.wlo,h.disj,?_,h.room,?_,?_,?_,w104,w105,w106,?_,?_,?_,?_⟩
    · rw [hid 127 (by omega) (by decide)]; exact h.fence
    · rw [show W + (j+1) = W + j + 1 by omega]; exact w108
    · rw [w109]; exact h.r109
    · rw [hid 110 (by omega) (by decide)]; exact h.r110
    · rw [hid 82 (by omega) (by decide)]; exact h.one
    · rw [hid 83 (by omega) (by decide)]; exact h.zero
    · intro i hi
      rw [hv3 (W+i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
      exact h.wts i hi
    · intro i v hv
      rw [v3u (A+i) (by omega) (by omega) (by omega)]
      exact iv.dbl i v hv

theorem rounds {o k W : Nat} {b : BitVec w} {f : Nat → BitVec w} (e : RoundAt P o)
    (ρ : Mem w) (r : Nat) :
    ∀ d j (m : Mem w), k - j = d → Out m A W k j b f → j < k →
    ∃ u, Traced P ρ ⟨o,r,m⟩ (6*(2^k-2^j)+5*(k-j)) ⟨o+11,r,u⟩ ∧ Out u A W k k b f ∧
      ∀ i, i ≠ 103 → i ≠ 104 → i ≠ 105 → i ≠ 106 → i ≠ 107 → i ≠ 108 →
        (i < A ∨ A+2^k ≤ i) → u i = m i := by
  intro d
  induction d with
  | zero => intro j m hd _ hj; omega
  | succ d ih =>
    intro j m hd h hj
    have hp : 2^(j+1) = 2*2^j := by rw [Nat.pow_succ]; omega
    have hpk : 2^(j+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hlo := h.lo
    obtain ⟨u1,t1,o1,f1⟩ := round_step h hj e ρ r
    by_cases hn : j+1 < k
    · rw [ite_eq_left hn] at t1
      obtain ⟨u2,t2,o2,f2⟩ := ih (j+1) u1 (by omega) o1 hn
      refine ⟨u2,?_,o2,fun i a b c d' e' f' g => ?_⟩
      · have := t1.join t2
        rwa [show 6*2^j+5 + (6*(2^k-2^(j+1))+5*(k-(j+1))) = 6*(2^k-2^j)+5*(k-j) by omega] at this
      · rw [f2 i a b c d' e' f' g, f1 i a b c d' e' f' (by omega)]
    · rw [ite_eq_right hn] at t1
      have hk : j+1 = k := by omega
      subst hk
      refine ⟨u1,?_,o1,fun i a b c d' e' f' g => f1 i a b c d' e' f' (by omega)⟩
      have : 6*(2^(j+1)-2^j)+5*(j+1-j) = 6*2^j+5 := by omega
      rwa [this]

/-- Fixed 17-instruction program: six setup instructions and one round loop. -/
def enumCode (p : Nat) : List Instr :=
  [.store 110 111, .add 104 110 83, .add 105 110 82, .add 106 110 82,
   .add 108 112 83, .add 109 113 83] ++ round (p+6)

def EnumAt (P : List Instr) (p : Nat) :=
  ∀ i, i < 17 → P.getD (p+i) .reject = (enumCode p).getD i .reject

theorem placedEnum (pre tail : List Instr) :
    EnumAt (pre ++ (enumCode pre.length ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < (enumCode pre.length).length from hi)]

theorem EnumAt.round {p : Nat} (e : EnumAt P p) : RoundAt P (p+6) := by
  intro i hi
  rw [Nat.add_assoc, e (6+i) (by omega)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- From the k weight words at W.. and the start word b, the array at A..A+2^k-1 holds,
at index i, the word b + (sum of the weights selected by the bits of i). -/
theorem enum_trace {p k A W : Nat} {b : BitVec w} (hk : 1 ≤ k) (hA : 128 ≤ A) (hW : 128 ≤ W)
    (hd : W + k ≤ A) (hf : (m 127).toNat ≤ A) (hr : A + 2^(k+1) + 1 < 2^w)
    (r110 : (m 110).toNat = A) (r111 : m 111 = b) (r112 : (m 112).toNat = W)
    (r113 : (m 113).toNat = W + k) (one : (m 82).toNat = 1) (zero : m 83 = 0)
    (e : EnumAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (6*2^k+5*k) ⟨p+17,r,u⟩ ∧
      (∀ i, i < 2^k → u (A+i) = b + ssum (fun j => m (W+j)) k i) ∧
      ∀ i, (i < 103 ∨ 109 < i) → (i < A ∨ A+2^k ≤ i) → u i = m i := by
  let f : Nat → BitVec w := fun j => m (W+j)
  have hpow : 1 ≤ 2^(k+1) := Nat.one_le_two_pow
  have hpow' : 1 ≤ 2^k := Nat.one_le_two_pow
  have t0 := beginTrace P ρ p r m
  have s0 := Stage50.Dictionary.store (a:=110) (b:=111) t0 (e 0 (by decide)) (by decide) (by decide)
    (by rw [r110]; exact hf) (by rw [r110]; omega)
  have s1 := add (i:=104) (a:=110) (b:=83) s0 (e 1 (by decide)) rfl (by decide) (by decide)
  have s2 := add (i:=105) (a:=110) (b:=82) s1 (e 2 (by decide)) rfl (by decide) (by decide)
  have s3 := add (i:=106) (a:=110) (b:=82) s2 (e 3 (by decide)) rfl (by decide) (by decide)
  have s4 := add (i:=108) (a:=112) (b:=83) s3 (e 4 (by decide)) rfl (by decide) (by decide)
  have s5 := add (i:=109) (a:=113) (b:=83) s4 (e 5 (by decide)) rfl (by decide) (by decide)
  let q0 : Mem w := wr m (m 110).toNat (m 111)
  let q1 : Mem w := wr q0 104 (q0 110 + q0 83)
  let q2 : Mem w := wr q1 105 (q1 110 + q1 82)
  let q3 : Mem w := wr q2 106 (q2 110 + q2 82)
  let q4 : Mem w := wr q3 108 (q3 112 + q3 83)
  let q5 : Mem w := wr q4 109 (q4 113 + q4 83)
  have s5' : Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r,q5⟩ := s5
  have hq (i : Nat) (h1 : i ≠ A) (h2 : i ≠ 104) (h3 : i ≠ 105) (h4 : i ≠ 106) (h5 : i ≠ 108)
      (h6 : i ≠ 109) : q5 i = m i := by
    have : (m 110).toNat = A := r110
    simp [q5,q4,q3,q2,q1,q0,wr,this,h1,h2,h3,h4,h5,h6]
  have hqA : q5 A = b := by
    have : (m 110).toNat = A := r110
    simp [q5,q4,q3,q2,q1,q0,wr,this,r111,show A ≠ 104 by omega,show A ≠ 105 by omega,
      show A ≠ 106 by omega,show A ≠ 108 by omega,show A ≠ 109 by omega]
  have c105 : (q5 105).toNat = A + 1 := by
    have : q5 105 = m 110 + m 82 := by
      simp [q5,q4,q3,q2,q1,q0,wr,r110,show (110:Nat) ≠ A by omega,show (82:Nat) ≠ A by omega]
    rw [this, BitVec.toNat_add, r110, one, Nat.mod_eq_of_lt (by omega)]
  have c106 : (q5 106).toNat = A + 1 := by
    have : q5 106 = m 110 + m 82 := by
      simp [q5,q4,q3,q2,q1,q0,wr,r110,show (110:Nat) ≠ A by omega,show (82:Nat) ≠ A by omega]
    rw [this, BitVec.toNat_add, r110, one, Nat.mod_eq_of_lt (by omega)]
  have c104 : (q5 104).toNat = A := by
    have : q5 104 = m 110 + m 83 := by
      simp [q5,q4,q3,q2,q1,q0,wr,r110,show (110:Nat) ≠ A by omega,show (83:Nat) ≠ A by omega]
    rw [this, zero, show m 110 + 0 = m 110 by simp]; exact r110
  have c108 : (q5 108).toNat = W := by
    have : q5 108 = m 112 + m 83 := by
      simp [q5,q4,q3,q2,q1,q0,wr,r110,show (112:Nat) ≠ A by omega,show (83:Nat) ≠ A by omega]
    rw [this, zero, show m 112 + 0 = m 112 by simp]; exact r112
  have c109 : (q5 109).toNat = W + k := by
    have : q5 109 = m 113 + m 83 := by
      simp [q5,q4,q3,q2,q1,q0,wr,r110,show (113:Nat) ≠ A by omega,show (83:Nat) ≠ A by omega]
    rw [this, zero, show m 113 + 0 = m 113 by simp]; exact r113
  have hout : Out q5 A W k 0 b f := by
    refine ⟨hA,hW,hd,?_,hr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hq 127 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hf
    · simpa using c108
    · exact c109
    · rw [hq 110 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r110
    · exact c104
    · simpa using c105
    · simpa using c106
    · rw [hq 82 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact one
    · rw [hq 83 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact zero
    · intro i hi
      rw [hq (W+i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    · intro i v hv
      have hi : i = 0 := by
        have := (List.getElem?_eq_some_iff.mp hv).choose; simpa [gen] using this
      subst hi
      simp [gen] at hv
      rw [← hv]; simpa using hqA
  obtain ⟨u,tr,ou,fr⟩ := rounds (A:=A) (W:=W) (b:=b) (f:=f) e.round ρ r (k-0) 0 q5 rfl hout (by omega)
  refine ⟨u, ?_, ?_, ?_⟩
  · have := s5'.join tr
    rwa [show 6 + (6*(2^k-2^0)+5*(k-0)) = 6*2^k+5*k by
      have : 2^0 = 1 := rfl
      have : 1 ≤ 2^k := Nat.one_le_two_pow
      omega] at this
  · intro i hi
    have hg := gen_get b f k i hi
    have := ou.arr i _ hg
    exact this
  · intro i h1 h2
    rw [fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2]
    exact hq i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end Phys
end Stage51.Enum

#print axioms Stage51.Enum.gen_length
#print axioms Stage51.Enum.gen_get
#print axioms Stage51.Enum.iter
#print axioms Stage51.Enum.inner
#print axioms Stage51.Enum.Inv.dbl
#print axioms Stage51.Enum.round_step
#print axioms Stage51.Enum.rounds
#print axioms Stage51.Enum.placedEnum
#print axioms Stage51.Enum.enum_trace
