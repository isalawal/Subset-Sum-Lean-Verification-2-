import CoreDims51
import Stage49.ram.proof.Prefix
import Stage49.bounds.proof.Reserve

/-! Gate A: stable gathering of the two cores from the already generated
    split flags and encoded weights. No new random words or isolation step.
    A single store is executed for each original index. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

def gatherCode (p : Nat) : List Instr :=
  [.load 65 60,.load 66 61,.sub 67 63 62,.mul 67 67 66,
   .sub 67 63 67,.store 67 65,.add 62 62 66,.sub 66 82 66,
   .add 63 63 66,.add 60 60 82,.add 61 61 82,.blt 60 64 p]

def GatherAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 12 → P.getD (p+i) .reject = (gatherCode p).getD i .reject

def selectCore (b : Bool) : List (Bool × BitVec w) → List (BitVec w)
  | [] => []
  | (c,v)::xs => if c=b then v::selectCore b xs else selectCore b xs

def GatherFrame (m u : Mem w) (A B a b : Nat) : Prop :=
  ∀ i, (i < 60 ∨ 63 < i) → (i < 65 ∨ 67 < i) →
    (i < A ∨ A+a ≤ i) → (i < B ∨ B+b ≤ i) → u i = m i

structure GatherInv (m : Mem w) (I J A B : Nat)
    (xs : List (Bool × BitVec w)) : Prop where
  low : 128 ≤ I
  split : I+xs.length ≤ J
  inputEnd : J+xs.length ≤ A
  disj : A+(selectCore true xs).length ≤ B
  fence : (m 127).toNat ≤ A
  room : B+(selectCore false xs).length < 2^w
  src : (m 60).toNat = I
  flags : (m 61).toNat = J
  first : (m 62).toNat = A
  second : (m 63).toNat = B
  finish : (m 64).toNat = I+xs.length
  one : (m 82).toNat = 1
  data : ∀ i v, xs[i]? = some v → m (I+i) = v.2
  mask : ∀ i v, xs[i]? = some v → (m (J+i)).toNat = v.1.toNat

/-- Exact address selector, including the one-past-end pointer case.
    The balance is needed only for capacities, not for selection. -/
theorem select_address {a b flag : BitVec w} (h : a.toNat ≤ b.toNat)
    (hf : flag.toNat ≤ 1) :
    b-(b-a)*flag = if flag.toNat = 1 then a else b := by
  rcases (by omega : flag.toNat = 0 ∨ flag.toNat = 1) with h0|h1
  · have hz : flag = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa using h0
    subst flag
    simp
  · have hp : (b-a)*flag = b-a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul,h1,Nat.mul_one,Nat.mod_eq_of_lt (b-a).isLt]
    rw [ite_eq_left h1,hp]
    apply BitVec.eq_of_toNat_eq
    have hab : a ≤ b := by rw [BitVec.le_def]; exact h
    have hba : b-a ≤ b := by
      rw [BitVec.le_def,BitVec.toNat_sub_of_le hab]
      omega
    rw [BitVec.toNat_sub_of_le hba,BitVec.toNat_sub_of_le hab]
    omega

/-- Protected iteration, consuming the first pair and preserving both
    remaining input streams and all cells outside the one written slot
    and the seven scratch registers. -/
theorem gather_step {I J A B : Nat} {f : Bool} {v : BitVec w}
    {xs : List (Bool × BitVec w)}
    (h : GatherInv m I J A B ((f,v)::xs))
    (e : GatherAt P p) (ρ : Mem w) (r : Nat) :
    let da := f.toNat
    let db := (!f).toNat
    let d := if f then A else B
    ∃ u, Traced P ρ ⟨p,r,m⟩ 12
        ⟨if xs.isEmpty then p+12 else p,r,u⟩ ∧
      GatherInv u (I+1) (J+1) (A+da) (B+db) xs ∧ u d = v ∧
      (∀ i, (i < 60 ∨ 63 < i) → (i < 65 ∨ 67 < i) → i ≠ d → u i = m i) := by
  dsimp only
  have low := h.low
  have sp := h.split
  have ie := h.inputEnd
  have dis := h.disj
  have rm := h.room
  have fe := h.fence
  have fv := h.data 0 (f,v) rfl
  have ff := h.mask 0 (f,v) rfl
  simp only [Nat.add_zero,Prod.fst,Prod.snd] at fv ff
  have Ahi : 128 ≤ A := by omega
  have Bhi : A ≤ B := by omega
  have hx : (m J).toNat ≤ 1 := by
    rw [ff]
    cases f <;> decide
  let d := if f then A else B
  have ld : 128 ≤ d := by unfold d; split <;> omega
  have hd : (m 63-(m 63-m 62)*m J).toNat = d := by
    rw [select_address (by rw [h.first,h.second]; omega) hx]
    cases f <;> simp [ff,d,h.first,h.second]
  have ha : (m 62+m J).toNat = A+f.toNat := by
    apply alloc_add_exact h.first ff
    cases f <;> simp [selectCore] at dis rm ⊢ <;> omega
  have hcomp : (m 82-m J).toNat = (!f).toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h.one]; exact hx),h.one,ff]
    cases f <;> decide
  have hb : (m 63+(m 82-m J)).toNat = B+(!f).toNat := by
    apply alloc_add_exact h.second hcomp
    cases f <;> simp [selectCore] at rm ⊢ <;> omega
  have hi : (m 60+m 82).toNat = I+1 :=
    alloc_add_exact h.src h.one (by simp at sp ie; omega)
  have hj : (m 61+m 82).toNat = J+1 :=
    alloc_add_exact h.flags h.one (by simp at ie; omega)
  have t0 := beginTrace P ρ p r m
  have t1 := load (i:=65) (a:=60) t0 (e 0 (by decide)) rfl (by decide) (by rw [h.src]; omega)
  have t2 := load (i:=66) (a:=61) t1 (e 1 (by decide)) rfl (by decide)
    (by simp [wr,h.flags]; simp at sp; omega)
  have t3 := sub (i:=67) (a:=63) (b:=62) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := mul (i:=67) (a:=67) (b:=66) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := sub (i:=67) (a:=63) (b:=67) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  let v1 := wr m 65 (m (m 60).toNat)
  let v2 := wr v1 66 (v1 (v1 61).toNat)
  let v3 := wr v2 67 (v2 63-v2 62)
  let v4 := wr v3 67 (v3 67*v3 66)
  let v5 := wr v4 67 (v4 63-v4 67)
  have g5 (i : Nat) (a : i ≠ 65) (b : i ≠ 66) (c : i ≠ 67) : v5 i = m i := by
    simp [v5,v4,v3,v2,v1,wr,a,b,c]
  have val65 : v5 65 = v := by simp [v5,v4,v3,v2,v1,wr,h.src,fv]
  have val66 : v5 66 = m J := by
    simp [v5,v4,v3,v2,v1,wr,h.flags,show J ≠ 65 by simp at sp; omega]
  have adr : (v5 67).toNat = d := by
    simpa [v5,v4,v3,v2,v1,wr,h.flags,show J ≠ 65 by simp at sp; omega] using hd
  have t5' : Traced P ρ ⟨p,r,m⟩ 5 ⟨p+5,r,v5⟩ := t5
  have t6 := store (a:=67) (b:=65) t5' (e 5 (by decide)) (by decide) (by decide)
    (by rw [adr,g5 127 (by decide) (by decide) (by decide)]; unfold d; split <;> omega)
    (by rw [adr]; omega)
  let v6 := wr v5 d (v5 65)
  have t6' : Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r,v6⟩ := by rw [adr] at t6; exact t6
  have t7 := add (i:=62) (a:=62) (b:=66) t6' (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := sub (i:=66) (a:=82) (b:=66) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=63) (a:=63) (b:=66) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=60) (a:=60) (b:=82) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=61) (a:=61) (b:=82) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  let v7 := wr v6 62 (v6 62+v6 66)
  let v8 := wr v7 66 (v7 82-v7 66)
  let v9 := wr v8 63 (v8 63+v8 66)
  let v10 := wr v9 60 (v9 60+v9 82)
  let u := wr v10 61 (v10 61+v10 82)
  have t11' : Traced P ρ ⟨p,r,m⟩ 11 ⟨p+11,r,u⟩ := t11
  have t12 := branch (a:=60) (b:=64) (i:=p) t11' (e 11 (by decide)) (by decide) (by decide)
  have fr (i : Nat) (a : i < 60 ∨ 63 < i) (b : i < 65 ∨ 67 < i) (c : i ≠ d) : u i = m i := by
    simp [u,v10,v9,v8,v7,v6,wr,c,
      show i ≠ 60 by omega,show i ≠ 61 by omega,show i ≠ 62 by omega,show i ≠ 63 by omega,
      show i ≠ 66 by omega,g5 i (by omega) (by omega) (by omega)]
  have v6lo (i : Nat) (h' : i < 128) : v6 i = v5 i := by simp [v6,wr,show i ≠ d by omega]
  have p62 : (u 62).toNat = A+f.toNat := by
    simpa [u,v10,v9,v8,v7,wr,v6lo 62 (by decide),v6lo 66 (by decide),
      g5 62 (by decide) (by decide) (by decide),val66] using ha
  have p63 : (u 63).toNat = B+(!f).toNat := by
    simpa [u,v10,v9,v8,v7,wr,v6lo 63 (by decide),v6lo 82 (by decide),v6lo 66 (by decide),
      g5 63 (by decide) (by decide) (by decide),g5 82 (by decide) (by decide) (by decide),val66] using hb
  have p60 : (u 60).toNat = I+1 := by
    simpa [u,v10,v9,v8,v7,wr,v6lo 60 (by decide),v6lo 82 (by decide),
      g5 60 (by decide) (by decide) (by decide),g5 82 (by decide) (by decide) (by decide)] using hi
  have p61 : (u 61).toNat = J+1 := by
    simpa [u,v10,v9,v8,v7,wr,v6lo 61 (by decide),v6lo 82 (by decide),
      g5 61 (by decide) (by decide) (by decide),g5 82 (by decide) (by decide) (by decide)] using hj
  have cond : u 60 < u 64 ↔ xs.isEmpty = false := by
    rw [BitVec.lt_def,p60,fr 64 (by decide) (by decide) (by omega),h.finish]
    cases xs <;> simp <;> omega
  have eq : (if u 60 < u 64 then p else p+11+1) = (if xs.isEmpty then p+12 else p) := by
    cases he : xs.isEmpty
    · have hc := cond.mpr (by simp [he])
      rw [ite_eq_left hc]; rfl
    · have hc : ¬u 60 < u 64 := by intro hc; have := cond.mp hc; simp [he] at this
      rw [ite_eq_right hc]; rfl
  rw [eq] at t12
  refine ⟨u,t12,?_,?_,fr⟩
  · have hlen : ((f,v)::xs).length = xs.length+1 := rfl
    rw [hlen] at sp ie
    refine ⟨by omega,by omega,by omega,?_,?_,?_,p60,p61,p62,p63,?_,?_,?_,?_⟩
    · cases f <;> simp [selectCore] at dis ⊢ <;> omega
    · rw [fr 127 (by decide) (by decide) (by omega)]; omega
    · cases f <;> simp [selectCore] at rm ⊢ <;> omega
    · rw [fr 64 (by decide) (by decide) (by omega),h.finish,hlen]; omega
    · rw [fr 82 (by decide) (by decide) (by omega)]; exact h.one
    · intro i z hz
      have hidx := (List.getElem?_eq_some_iff.mp hz).choose
      rw [fr _ (by omega) (by omega) (by unfold d; split <;> omega)]
      have hh := h.data (i+1) z (by simpa using hz)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    · intro i z hz
      have hidx := (List.getElem?_eq_some_iff.mp hz).choose
      rw [fr _ (by omega) (by omega) (by unfold d; split <;> omega)]
      have hh := h.mask (i+1) z (by simpa using hz)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  · change u d = v
    simp [u,v10,v9,v8,v7,v6,wr,val65,show d ≠ 60 by omega,show d ≠ 61 by omega,
      show d ≠ 62 by omega,show d ≠ 63 by omega,show d ≠ 66 by omega]

/-- A complete stable gather. Empty input enters at the exit; the actual
    guarded core has positive length. The two outputs keep multiplicity
    and the original index order; the source data and flags are unchanged. -/
theorem gather_all {I J A B : Nat} {xs : List (Bool × BitVec w)}
    (h : GatherInv m I J A B xs) (e : GatherAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨if xs.isEmpty then p+12 else p,r,m⟩ (12*xs.length) ⟨p+12,r,u⟩ ∧
      GatherInv u (I+xs.length) (J+xs.length) (A+(selectCore true xs).length)
        (B+(selectCore false xs).length) [] ∧
      Stage51.Enum.Arr u A (selectCore true xs) ∧
      Stage51.Enum.Arr u B (selectCore false xs) ∧
      GatherFrame m u A B (selectCore true xs).length (selectCore false xs).length := by
  induction xs generalizing m I J A B with
  | nil =>
    refine ⟨m,?_,?_,?_,?_,?_⟩
    · simpa using beginTrace P ρ (p+12) r m
    · simpa [selectCore] using h
    · intro i v hv; simp [selectCore] at hv
    · intro i v hv; simp [selectCore] at hv
    · intro i _ _ _ _; rfl
  | cons z xs ih =>
    obtain ⟨f,v⟩ := z
    obtain ⟨u,t,inv,hit,fr⟩ := gather_step h e ρ r
    obtain ⟨z,tz,iz,ar1,ar2,fz⟩ := ih inv
    have dis := h.disj
    have keep : z (if f then A else B) = v := by
      rw [fz _ (by have := h.low; have := h.split; have := h.inputEnd; cases f <;> simp [selectCore] at dis ⊢ <;> omega)
        (by have := h.low; have := h.split; have := h.inputEnd; cases f <;> simp [selectCore] at dis ⊢ <;> omega)
        (by cases f <;> simp [selectCore] at dis ⊢ <;> omega)
        (by cases f <;> simp [selectCore] at dis ⊢ <;> omega)]
      exact hit
    refine ⟨z,?_,?_,?_,?_,?_⟩
    · have tr := t.join tz
      simpa [List.length_cons,List.isEmpty_cons,
        Nat.mul_succ,Nat.add_comm (12*xs.length) 12] using tr
    · cases f <;> simpa [selectCore,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using iz
    · cases f with
      | false => simpa [selectCore] using ar1
      | true =>
        intro i x hx
        cases i with
        | zero =>
          have he : v = x := by simpa [selectCore] using hx
          simpa [he] using keep
        | succ i =>
          have hx' : (selectCore true xs)[i]? = some x := by simpa [selectCore] using hx
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ar1 i x hx'
    · cases f with
      | true => simpa [selectCore] using ar2
      | false =>
        intro i x hx
        cases i with
        | zero =>
          have he : v = x := by simpa [selectCore] using hx
          simpa [he] using keep
        | succ i =>
          have hx' : (selectCore false xs)[i]? = some x := by simpa [selectCore] using hx
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ar2 i x hx'
    · intro i a b c d
      rw [fz i a b (by cases f <;> simp [selectCore] at c ⊢ <;> omega)
        (by cases f <;> simp [selectCore] at d ⊢ <;> omega)]
      exact fr i a b (by cases f <;> simp [selectCore] at c d ⊢ <;> omega)

/-- The stable partition has the same multiplicities as the split mask. -/
theorem select_count (b : Bool) (xs : List (Bool × BitVec w)) :
    (selectCore b xs).length = (xs.map Prod.fst).count b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f,v⟩ := x
    cases f <;> cases b <;> simp [selectCore,ih]

/-- The two signed-stream banks and the decoder pair table together occupy
    38*n*T words beginning at the saved input fence. Gather beyond them. -/
def gatherBase (I n T : Nat) := I+38*n*T

def gatherSetup : List Instr := [.one 82, .sub 83 82 82, .add 60 127 83, .add 61 60 126, .sub 64 2 126, .sub 123 64 60, .add 69 82 82, .div 123 123 69, .add 84 123 83, .mul 68 126 7, .add 70 68 68, .add 71 70 70, .add 72 71 71, .add 73 72 72, .add 74 73 73, .add 74 74 71, .add 74 74 70, .add 62 60 74, .add 63 62 123]
def GatherSetupAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 19 → P.getD (p+i) .reject = gatherSetup.getD i .reject

theorem gather_setup_trace {I n T d : Nat}
    (hI : 128 ≤ I) (hn : 2*d ≤ n) (hT : 0 < T)
    (h127 : (m 127).toNat = I) (h126 : (m 126).toNat = n)
    (h7 : (m 7).toNat = T) (h2 : (m 2).toNat = I+n+2*d)
    (room : gatherBase I n T+4*d < 2^w)
    (e : GatherSetupAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 19 ⟨p+19,r,u⟩ ∧
      (u 60).toNat = I ∧ (u 61).toNat = I+n ∧ (u 64).toNat = I+2*d ∧
      (u 62).toNat = gatherBase I n T ∧ (u 63).toNat = gatherBase I n T+d ∧
      (u 123).toNat = d ∧ (u 84).toNat = d ∧ (u 82).toNat = 1 ∧
      (u 7).toNat = T ∧ (u 127).toNat = I ∧
      (∀ i, i < 60 ∨ i = 126 → u i = m i) ∧
      (∀ i, 128 ≤ i → u i = m i) := by
  have hnt : n ≤ n*T := by
    have := Nat.mul_le_mul_left n (show 1 ≤ T by omega)
    simpa using this
  have hh : 38*n*T = 38*(n*T) := Nat.mul_assoc 38 n T
  unfold gatherBase at room
  rw [hh] at room
  have hw : 0 < w := by
    apply Nat.lt_of_not_ge
    intro hn'
    have he : w=0 := by omega
    rw [he,Nat.pow_zero] at room
    omega
  have ho : (1:BitVec w).toNat = 1 := BitVec.toNat_one hw
  have ht : ((1:BitVec w)+1).toNat = 2 :=
    alloc_add_exact ho ho (by omega)
  have hJ : (m 127+m 126).toNat = I+n :=
    alloc_add_exact h127 h126 (by omega)
  let E := m 2-m 126
  have hE : E.toNat = I+2*d := by
    unfold E
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h2,h126]; omega),h2,h126]
    omega
  have hK : (E-m 127).toNat = 2*d := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hE,h127]; omega),hE,h127]
    omega
  let D := (E-m 127)/((1:BitVec w)+1)
  have hD : D.toNat = d := by
    unfold D
    rw [BitVec.toNat_udiv,hK,ht]
    omega
  let V := m 126*m 7
  have hV : V.toNat = n*T := by
    rw [BitVec.toNat_mul,h126,h7,Nat.mod_eq_of_lt (by omega)]
  let V2 := V+V
  have hV2 : V2.toNat = 2*(n*T) := by
    unfold V2
    rw [alloc_add_exact hV hV (by omega)]
    omega
  let V4 := V2+V2
  have hV4 : V4.toNat = 4*(n*T) := by
    unfold V4
    rw [alloc_add_exact hV2 hV2 (by omega)]
    omega
  let V8 := V4+V4
  have hV8 : V8.toNat = 8*(n*T) := by
    unfold V8
    rw [alloc_add_exact hV4 hV4 (by omega)]
    omega
  let V16 := V8+V8
  have hV16 : V16.toNat = 16*(n*T) := by
    unfold V16
    rw [alloc_add_exact hV8 hV8 (by omega)]
    omega
  let V32 := V16+V16
  have hV32 : V32.toNat = 32*(n*T) := by
    unfold V32
    rw [alloc_add_exact hV16 hV16 (by omega)]
    omega
  let V36 := V32+V4
  have hV36 : V36.toNat = 36*(n*T) := by
    unfold V36
    rw [alloc_add_exact hV32 hV4 (by omega)]
    omega
  let V38 := V36+V2
  have hV38 : V38.toNat = 38*(n*T) := by
    unfold V38
    rw [alloc_add_exact hV36 hV2 (by omega)]
    omega
  have hA : (m 127+V38).toNat = gatherBase I n T := by
    unfold gatherBase
    rw [alloc_add_exact h127 hV38 (by omega),hh]
  have hB : (m 127+V38+D).toNat = gatherBase I n T+d :=
    alloc_add_exact hA hD (by unfold gatherBase; rw [hh]; omega)
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=60) (a:=127) (b:=83) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=61) (a:=60) (b:=126) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := sub (i:=64) (a:=2) (b:=126) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := sub (i:=123) (a:=64) (b:=60) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=69) (a:=82) (b:=82) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := prep_div (i:=123) (a:=123) (b:=69) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=84) (a:=123) (b:=83) t8 (e 8 (by decide)) rfl (by decide) (by decide)
  have t10 := mul (i:=68) (a:=126) (b:=7) t9 (e 9 (by decide)) rfl (by decide) (by decide)
  have t11 := add (i:=70) (a:=68) (b:=68) t10 (e 10 (by decide)) rfl (by decide) (by decide)
  have t12 := add (i:=71) (a:=70) (b:=70) t11 (e 11 (by decide)) rfl (by decide) (by decide)
  have t13 := add (i:=72) (a:=71) (b:=71) t12 (e 12 (by decide)) rfl (by decide) (by decide)
  have t14 := add (i:=73) (a:=72) (b:=72) t13 (e 13 (by decide)) rfl (by decide) (by decide)
  have t15 := add (i:=74) (a:=73) (b:=73) t14 (e 14 (by decide)) rfl (by decide) (by decide)
  have t16 := add (i:=74) (a:=74) (b:=71) t15 (e 15 (by decide)) rfl (by decide) (by decide)
  have t17 := add (i:=74) (a:=74) (b:=70) t16 (e 16 (by decide)) rfl (by decide) (by decide)
  have t18 := add (i:=62) (a:=60) (b:=74) t17 (e 17 (by decide)) rfl (by decide) (by decide)
  have t19 := add (i:=63) (a:=62) (b:=123) t18 (e 18 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t19,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [wr] using h127
  · simpa [wr] using hJ
  · simpa [wr,E] using hE
  · simpa [wr,V38,V36,V32,V16,V8,V4,V2,V] using hA
  · simpa [wr,V38,V36,V32,V16,V8,V4,V2,V,D,E] using hB
  · simpa [wr,D,E] using hD
  · simpa [wr,D,E] using hD
  · simpa [wr] using ho
  · simpa [wr] using h7
  · simpa [wr] using h127
  · intro i hi
    simp [wr,show i ≠ 82 by omega,show i ≠ 83 by omega,show i ≠ 60 by omega,show i ≠ 61 by omega,show i ≠ 64 by omega,show i ≠ 123 by omega,show i ≠ 69 by omega,show i ≠ 84 by omega,show i ≠ 68 by omega,show i ≠ 70 by omega,show i ≠ 71 by omega,show i ≠ 72 by omega,show i ≠ 73 by omega,show i ≠ 74 by omega,show i ≠ 62 by omega,show i ≠ 63 by omega]
  · intro i hi
    simp [wr,show i ≠ 82 by omega,show i ≠ 83 by omega,show i ≠ 60 by omega,show i ≠ 61 by omega,show i ≠ 64 by omega,show i ≠ 123 by omega,show i ≠ 69 by omega,show i ≠ 84 by omega,show i ≠ 68 by omega,show i ≠ 70 by omega,show i ≠ 71 by omega,show i ≠ 72 by omega,show i ≠ 73 by omega,show i ≠ 74 by omega,show i ≠ 62 by omega,show i ≠ 63 by omega]

/-- Pair the *existing* flags with the *existing* encoded words in index
    order. This is a specification, not a new source of randomness. -/
def pairFlags (m : Mem w) (I : Nat) : List Bool → List (Bool × BitVec w)
  | [] => []
  | b::bs => (b,m I)::pairFlags m (I+1) bs

theorem pairFlags_mask (m : Mem w) (I : Nat) (bs : List Bool) :
    (pairFlags m I bs).map Prod.fst = bs := by
  induction bs generalizing I with
  | nil => rfl
  | cons b bs ih => simp [pairFlags,ih]

theorem pairFlags_length (m : Mem w) (I : Nat) (bs : List Bool) :
    (pairFlags m I bs).length = bs.length := by
  induction bs generalizing I with
  | nil => rfl
  | cons b bs ih => simp [pairFlags,ih]

theorem pairFlags_read (m : Mem w) (I J : Nat) (bs : List Bool)
    (h : Stage49.Randomness.holds m J bs) :
    ∀ i v, (pairFlags m I bs)[i]? = some v →
      m (I+i) = v.2 ∧ (m (J+i)).toNat = v.1.toNat := by
  induction bs generalizing I J with
  | nil => intro i v hv; simp [pairFlags] at hv
  | cons b bs ih =>
    change (m J).toNat = b.toNat ∧ Stage49.Randomness.holds m (J+1) bs at h
    intro i v hv
    cases i with
    | zero =>
      have e : (b,m I) = v := by simpa [pairFlags] using hv
      subst v
      simpa using h.1
    | succ i =>
      have hv' : (pairFlags m (I+1) bs)[i]? = some v := by simpa [pairFlags] using hv
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (I+1) (J+1) h.2 i v hv'

theorem select_total (xs : List (Bool × BitVec w)) :
    (selectCore true xs).length+(selectCore false xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,v⟩ := x
    cases b <;> simp [selectCore] <;> omega

/-- Directly consume the old Ready predicate, not an invented input layout.
    The destination excludes all decoder streams. Both output arrays have
    exactly middle(n) entries, in their original order. -/
theorem ready_gather_trace {n N : Nat} {x : Instance n}
    {z initial ρ : Mem (wordLength n x.bits)} {p : Nat} {P : List Instr}
    (h : Stage49.RAM.Ready x ρ initial 0 N z)
    (hseal : Seal x z (Stage49.Bounds.ticks n))
    (room : gatherBase (Stage49.Ties.dest n) n (Stage49.Ties.scale n N)+4*Stage49.RAM.middle n
       < 2^wordLength n x.bits)
    (hp : 0 < Stage49.RAM.middle n)
    (e : GatherSetupAt P p) (loop : GatherAt P (p+19)) (r : Nat) :
    let d := Stage49.RAM.middle n
    let I := Stage49.Ties.dest n
    let T := Stage49.Ties.scale n N
    let A := gatherBase I n T
    let xs := pairFlags z I (Stage49.Randomness.splitMask ρ (2*d) d n)
    ∃ u, Traced P ρ ⟨p,r,z⟩ (19+24*d) ⟨p+31,r,u⟩ ∧
      Stage51.Enum.Arr u A (selectCore true xs) ∧ Stage51.Enum.Arr u (A+d) (selectCore false xs) ∧
      (selectCore true xs).length = d ∧ (selectCore false xs).length = d ∧
      (u 123).toNat = d ∧ (u 84).toNat = d ∧
      (u 7).toNat = T ∧ (u 127).toNat = I ∧
      (u 62).toNat = A+d ∧ (u 63).toNat = A+2*d ∧
      Seal x u (Stage49.Bounds.ticks n) ∧
      (∀ i, 128 ≤ i → (i < A ∨ A+2*d ≤ i) → u i = z i) := by
  dsimp only
  let d := Stage49.RAM.middle n
  let I := Stage49.Ties.dest n
  let T := Stage49.Ties.scale n N
  let A := gatherBase I n T
  let bs := Stage49.Randomness.splitMask ρ (2*d) d n
  let xs := pairFlags z I bs
  have hd : 2*d ≤ n := Stage49.RAM.middle_le
  have hI : 128 ≤ I := by unfold I Stage49.Ties.dest; have := hseal.hn; omega
  have hT : 0 < T := by unfold T Stage49.Ties.scale; omega
  have h127 : (z 127).toNat = I := by rw [hseal.boundary]; unfold I Stage49.Ties.dest; omega
  have h2 : (z 2).toNat = I+n+2*d := h.closed.ptr
  have hlen : xs.length = 2*d := by
    change (pairFlags z I bs).length = 2*d
    rw [pairFlags_length]
    simpa only [Nat.zero_add] using h.length
  have hl : (selectCore true xs).length = d := by
    change (selectCore true (pairFlags z I bs)).length = d
    rw [select_count,pairFlags_mask]
    simpa only [Nat.zero_add] using h.balanced
  have hr : (selectCore false xs).length = d := by
    have ht := select_total xs
    omega
  have hnt : n ≤ n*T := by
    have := Nat.mul_le_mul_left n (show 1 ≤ T by omega)
    simpa using this
  have hA : I+n+2*d ≤ A := by unfold A gatherBase; rw [Nat.mul_assoc]; omega
  have hflags : Stage49.Randomness.holds z (I+n) bs := by
    simpa only [Stage49.RAM.flags, Nat.zero_add] using h.mask
  have hroom : A+4*d < 2^wordLength n x.bits := room
  obtain ⟨v,t,src,flags,finish,first,second,dim1,dim2,one,fac,fence,lofr,fr⟩ :=
    gather_setup_trace hI hd hT h127 hseal.len h.factor h2 room e ρ r
  have inv : GatherInv v I (I+n) A (A+d) xs := by
    refine ⟨hI,?_,?_,?_,?_,?_,src,flags,first,second,?_,one,?_,?_⟩
    · rw [hlen]; omega
    · rw [hlen]; exact hA
    · rw [hl]; exact Nat.le_refl _
    · rw [fence]; omega
    · rw [hr]; omega
    · rw [hlen]; exact finish
    · intro i a ha
      rw [fr _ (by omega)]
      exact (pairFlags_read z I (I+n) bs hflags i a ha).1
    · intro i a ha
      rw [fr _ (by omega)]
      exact (pairFlags_read z I (I+n) bs hflags i a ha).2
  obtain ⟨u,tu,iu,ar1,ar2,fu⟩ := gather_all inv loop ρ r
  have hn : xs.isEmpty = false := by
    cases he : xs with
    | nil => rw [he] at hlen; simp at hlen; omega
    | cons a as => rfl
  have tu' : Traced P ρ ⟨p+19,r,v⟩ (24*d) ⟨p+31,r,u⟩ := by
    simpa [hn,hlen,show 12*(2*d)=24*d by omega,show p+19+12=p+31 by omega] using tu
  have keep (i : Nat) (hlo : i < 60 ∨ 63 < i) (hhi : i < 65 ∨ 67 < i) (lo : i < A) :
      u i = v i := fu i hlo hhi (Or.inl lo) (Or.inl (by omega))
  refine ⟨u,t.join tu',ar1,ar2,hl,hr,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [keep 123 (by decide) (by decide) (by omega)]; exact dim1
  · rw [keep 84 (by decide) (by decide) (by omega)]; exact dim2
  · rw [keep 7 (by decide) (by decide) (by omega)]; exact fac
  · rw [keep 127 (by decide) (by decide) (by omega)]; exact fence
  · change (u 62).toNat = A+d
    rw [iu.first,hl]
  · change (u 63).toNat = A+2*d
    rw [iu.second,hr]
    omega
  · have low (i : Nat) (h : i < 60 ∨ i = 126) : u i = z i := by
      exact (keep i (by omega) (by omega) (by omega)).trans (lofr i h)
    refine ⟨hseal.hn,?_,?_,?_,hseal.image.low,hseal.image.high,?_,?_⟩
    · simpa only [Stage48.Watchdog.Live,low 8 (by decide),low 9 (by decide),low 10 (by decide)] using hseal.live
    · rw [low 126 (by decide)]; exact hseal.len
    · rw [keep 127 (by decide) (by decide) (by omega)]; rw [fence]; exact h127.symm.trans hseal.boundary
    · intro i hi
      have hw : 128 ≤ 128*n+i := by have := hseal.hn; omega
      have ha : 128*n+i < A := by unfold A gatherBase I Stage49.Ties.dest; omega
      rw [keep _ (by omega) (by omega) ha,fr _ hw]
      exact hseal.image.items i hi
    · have hw : 128 ≤ 128*n+n := by have := hseal.hn; omega
      have ha : 128*n+n < A := by unfold A gatherBase I Stage49.Ties.dest; omega
      rw [keep _ (by omega) (by omega) ha,fr _ hw]
      exact hseal.image.goal
  · intro i hi ho
    change i < A ∨ A+2*d ≤ i at ho
    have hfa : i < A ∨ A+(selectCore true xs).length ≤ i := by
      rw [hl]
      omega
    have hfb : i < A+d ∨ A+d+(selectCore false xs).length ≤ i := by
      rw [hr]
      omega
    exact (fu i (by omega) (by omega) hfa hfb).trans (fr i hi)

/-- Discharge the two numerical premises of ready_gather_trace on the
    actual guard, using the existing clock and reservation theorems. -/
theorem ready_gather_conditions {n b N : Nat}
    (hg : Stage49.Bounds.guarded n b) (hc : Stage49.Ties.Ceiling n N) :
    0 < Stage49.RAM.middle n ∧
    gatherBase (Stage49.Ties.dest n) n (Stage49.Ties.scale n N)+4*Stage49.RAM.middle n
      < 2^wordLength n b := by
  have hn := hg.1
  have hsmall : 3 ≤ n := Nat.le_trans (by decide : 3 ≤ 2^256) hn
  have dpos : 0 < Stage49.RAM.middle n := by unfold Stage49.RAM.middle; omega
  have hd : 2*Stage49.RAM.middle n ≤ n := Stage49.RAM.middle_le
  have hN := hc.2.1
  have hT : Stage49.Ties.scale n N ≤ 25*n^2 := by
    have hh := Nat.mul_le_mul_left n hN
    unfold Stage49.Ties.scale
    rw [Nat.mul_left_comm n 24] at hh
    have hp : 0 < n*n := Nat.mul_pos (by omega) (by omega)
    rw [Nat.pow_two]
    omega
  have cub : 2^19*n^3 ≤ Stage49.Bounds.ticks n := by
    have hp : n^3 ≤ n^1000 := Nat.pow_le_pow_right (by omega) (by decide)
    have hw : 1 ≤ (n+b+2)^39 := Nat.pow_pos (by omega)
    have ho : 2^19 ≤ 2^(Stage49.Bounds.symmetric n + 1000*Stage48.Bounds.overhead n + 1000) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hp
      (Nat.le_mul_of_pos_right _ hw)) ho) (Stage49.Bounds.clock_capacity hg)
  have hpow : n ≤ n^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=n) (by omega) (by decide : 1 ≤ 3)
  have ht := Nat.mul_le_mul_left (38*n) hT
  have he : 38*n*(25*n^2) = 950*n^3 := by
    rw [show n^3=n^2*n from Nat.pow_succ _ 2,show 950=38*25 from rfl]
    ac_rfl
  rw [he] at ht
  have hd4 : 4*Stage49.RAM.middle n ≤ 2*n := by omega
  have work : 38*n*Stage49.Ties.scale n N+4*Stage49.RAM.middle n ≤ Stage49.Bounds.ticks n := by
    calc
      _ ≤ 950*n^3+2*n := Nat.add_le_add ht hd4
      _ ≤ 952*n^3 := by omega
      _ ≤ 2^19*n^3 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ Stage49.Bounds.ticks n := cub
  have res : Stage49.Ties.dest n + Stage49.Bounds.ticks n + 2^(2*(n+b)) < 2^wordLength n b := by
    simpa only [Stage49.Bounds.firstFree,Stage49.Ties.dest] using
      (Stage49.Bounds.reserve_room (n:=n) (b:=b) hsmall)
  refine ⟨dpos,?_⟩
  calc
    _ = Stage49.Ties.dest n + (38*n*Stage49.Ties.scale n N+4*Stage49.RAM.middle n) := by
      unfold gatherBase
      omega
    _ ≤ Stage49.Ties.dest n + Stage49.Bounds.ticks n := Nat.add_le_add_left work _
    _ < 2^wordLength n b := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) res

#print axioms ready_gather_conditions

#print axioms gather_setup_trace
#print axioms pairFlags_mask
#print axioms pairFlags_length
#print axioms pairFlags_read
#print axioms select_total
#print axioms ready_gather_trace

#print axioms gather_all
#print axioms select_count

#print axioms select_address
#print axioms gather_step
end Stage51.Composition
