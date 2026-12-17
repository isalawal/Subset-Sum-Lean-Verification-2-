import DirectSelect51
import RouteOutputs51

/-! Exact initialization and side-completion boundaries of the existing
    direct builder. The instruction list is unchanged. All bank stores
    are protected, and the scratch frame is explicit. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch patchState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

theorem direct_shr_step {s : Config w} {t pc r i a b : Nat}
    (h : Traced P ρ s t ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .shr i a b) (ok : bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (t+1) ⟨pc+1,r,wr m i (m a >>> m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← move _ _ _ _ hi]; rfl

/-- First eight instructions calculate the dimensions and arena base. -/
theorem direct_head_trace (e : DirectBuildAt P p) (r : Nat) (zero : m 83=0) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 8 ⟨p+8,r,u⟩ ∧
      u 16=m 127 ∧ u 17=m 126 ∧ u 18=m 123+m 123 ∧
      u 19=(m 126 >>> m 82)+m 123 ∧ u 20=m 63*m 63+m 101 ∧ u 21=m 78 ∧
      (∀ a, a<16 ∨ 21<a → u a=m a) := by
  have t0 := beginTrace P ρ p r m
  have t1 := add (i:=16) (a:=127) (b:=83) t0 (e 0 (by decide)) rfl (by decide) (by decide)
  have t2 := add (i:=17) (a:=126) (b:=83) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=18) (a:=123) (b:=123) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := direct_shr_step (i:=19) (a:=126) (b:=82) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=19) (a:=19) (b:=123) t4 (e 4 (by decide)) rfl (by decide) (by decide)
  have t6 := mul (i:=20) (a:=63) (b:=63) t5 (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=20) (a:=20) (b:=101) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=21) (a:=78) (b:=83) t7 (e 7 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t8,?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro a ha
  simp only [wr,if_neg (show a≠16 by omega),if_neg (show a≠17 by omega),
    if_neg (show a≠18 by omega),if_neg (show a≠19 by omega),
    if_neg (show a≠20 by omega),if_neg (show a≠21 by omega)]

theorem direct_banks_trace (e : DirectBuildAt P p) (r : Nat) (zero : m 83=0) :
    ∃ u, Traced P ρ ⟨p+8,r,m⟩ 5 ⟨p+13,r,u⟩ ∧
      u 22=m 21+m 21 ∧ u 23=(m 21+m 21)+(m 21+m 21) ∧
      u 24=0 ∧ u 28=m 16+m 17 ∧ u 29=m 20 ∧
      (∀ a, a≠22 → a≠23 → a≠24 → a≠28 → a≠29 → u a=m a) := by
  have t1 := add (i:=22) (a:=21) (b:=21) (beginTrace P ρ (p+8) r m) (e 8 (by decide)) rfl (by decide) (by decide)
  have t2 := add (i:=23) (a:=22) (b:=22) t1 (e 9 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=24) (a:=83) (b:=83) t2 (e 10 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=28) (a:=16) (b:=17) t3 (e 11 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=29) (a:=20) (b:=83) t4 (e 12 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t5,?_,?_,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro a h1 h2 h3 h4 h5
  simp [wr,h1,h2,h3,h4,h5]

/-- Both physical halves use this exact initialization, including two
    stores to dirty memory. The initial row is (sum 0, original mask 0).
    The other bank need not be cleared. -/
theorem direct_half_init {A C I : Nat}
    (e : DirectBuildAt P p) (r : Nat)
    (base : (m 29).toNat=A) (stride : (m 21).toNat=C)
    (twice : (m 22).toNat=2*C) (input : (m 16).toNat=I)
    (safe : 128≤A) (fence : (m 127).toNat≤A)
    (cap : 0<C) (room : A+2*C<2^w)
    (one : (m 82).toNat=1) (zero : m 83=0) :
    ∃ u, Traced P ρ ⟨p+13,r,m⟩ 8 ⟨p+21,r,u⟩ ∧
      (u 29).toNat=A ∧ (u 30).toNat=A+2*C ∧
      u 25=0 ∧ (u 26).toNat=1 ∧ (u 27).toNat=I ∧
      (u 31).toNat=1 ∧ u A=0 ∧ u (A+C)=0 ∧
      (∀ a, a≠25 → a≠26 → a≠27 → a≠30 → a≠31 → a≠34 →
        a≠A → a≠A+C → u a=m a) := by
  have t1 := add (i:=30) (a:=29) (b:=22) (beginTrace P ρ (p+13) r m) (e 13 (by decide)) rfl (by decide) (by decide)
  have t2 := add (i:=25) (a:=83) (b:=83) t1 (e 14 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=26) (a:=82) (b:=83) t2 (e 15 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=27) (a:=16) (b:=83) t3 (e 16 (by decide)) rfl (by decide) (by decide)
  let v := wr (wr (wr (wr m 30 (m 29+m 22)) 25 0) 26 (m 82)) 27 (m 16)
  have t4' : Traced P ρ ⟨p+13,r,m⟩ 4 ⟨p+17,r,v⟩ := by
    simpa [v,wr,zero] using t4
  have vb : (v 29).toNat=A := by simpa [v,wr] using base
  have vf : (v 127).toNat≤(v 29).toNat := by rw [vb]; simpa [v,wr] using fence
  have t5 := Stage50.Dictionary.store (a:=29) (b:=83) t4' (e 17 (by decide)) (by decide) (by decide) vf (by rw [vb]; omega)
  let z := wr v A 0
  have t5' : Traced P ρ ⟨p+13,r,m⟩ 5 ⟨p+18,r,z⟩ := by
    have vz : v 83=0 := by simp [v,wr,zero]
    simpa only [z,vb,vz] using t5
  have t6 := add (i:=34) (a:=29) (b:=21) t5' (e 18 (by decide)) rfl (by decide) (by decide)
  let q := wr z 34 (m 29+m 21)
  have t6' : Traced P ρ ⟨p+13,r,m⟩ 6 ⟨p+19,r,q⟩ := by
    simpa [q,z,v,wr,show 29≠A by omega,show 21≠A by omega] using t6
  have qp : (q 34).toNat=A+C := by
    simpa [q,wr] using alloc_add_exact base stride (by omega)
  have qf : (q 127).toNat≤(q 34).toNat := by
    rw [qp]
    have same : q 127=m 127 := by simp [q,z,v,wr,show 127≠A by omega]
    rw [same]; omega
  have t7 := Stage50.Dictionary.store (a:=34) (b:=83) t6' (e 19 (by decide)) (by decide) (by decide) qf (by rw [qp]; omega)
  let b := wr q (A+C) 0
  have t7' : Traced P ρ ⟨p+13,r,m⟩ 7 ⟨p+20,r,b⟩ := by
    have qz : q 83=0 := by simp [q,z,v,wr,zero,show 83≠A by omega]
    simpa only [b,qp,qz] using t7
  have t8 := add (i:=31) (a:=82) (b:=83) t7' (e 20 (by decide)) rfl (by decide) (by decide)
  let u := wr b 31 (m 82)
  have t8' : Traced P ρ ⟨p+13,r,m⟩ 8 ⟨p+21,r,u⟩ := by
    have bo : b 82=m 82 := by simp [b,q,z,v,wr,show 82≠A by omega,show 82≠A+C by omega]
    have bz : b 83=0 := by simp [b,q,z,v,wr,zero,show 83≠A by omega,show 83≠A+C by omega]
    simpa [u,bo,bz] using t8
  have reg (a : Nat) (ha : a<128) (h1:a≠25) (h2:a≠26) (h3:a≠27)
      (h4:a≠30) (h5:a≠31) (h6:a≠34) : u a=m a := by
    simp [u,b,q,z,v,wr,h1,h2,h3,h4,h5,h6,show a≠A by omega,show a≠A+C by omega]
  refine ⟨u,t8',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [reg 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact base
  · simpa [u,b,q,z,v,wr,show 30≠A by omega,show 30≠A+C by omega] using alloc_add_exact base twice room
  · simp [u,b,q,z,v,wr,show 25≠A by omega,show 25≠A+C by omega]
  · simpa [u,b,q,z,v,wr,show 26≠A by omega,show 26≠A+C by omega] using one
  · simpa [u,b,q,z,v,wr,show 27≠A by omega,show 27≠A+C by omega] using input
  · simpa [u,wr] using one
  · simp [u,b,q,z,wr,show A≠31 by omega,show A≠34 by omega,show A≠A+C by omega]
  · simp [u,b,wr,show A+C≠31 by omega]
  · intro a h1 h2 h3 h4 h5 h6 h7 h8
    simp [u,b,q,z,v,wr,h1,h2,h3,h4,h5,h6,h7,h8]

/-- First half completion saves the actual representative bank and starts
    the second half, without changing the first half's memory. -/
theorem direct_left_finish (e : DirectBuildAt P p) (r : Nat)
    (left : m 24<m 82) (un : m 83<m 82) (zero : m 83=0) :
    ∃ u, Traced P ρ ⟨p+80,r,m⟩ 6 ⟨p+13,r,u⟩ ∧
      u 36=m 29 ∧ u 37=m 31 ∧ u 24=m 82 ∧ u 29=m 20+m 23 ∧
      (∀ a, a≠36 → a≠37 → a≠24 → a≠29 → u a=m a) := by
  have t1 := branch (a:=24) (b:=82) (i:=p+82) (beginTrace P ρ (p+80) r m) (e 80 (by decide)) (by decide) (by decide)
  rw [ite_eq_left left] at t1
  have t2 := add (i:=36) (a:=29) (b:=83) t1 (e 82 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=37) (a:=31) (b:=83) t2 (e 83 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=24) (a:=82) (b:=83) t3 (e 84 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=29) (a:=20) (b:=23) t4 (e 85 (by decide)) rfl (by decide) (by decide)
  have t6 := branch (a:=83) (b:=82) (i:=p+13) t5 (e 86 (by decide)) (by decide) (by decide)
  change Traced P ρ ⟨p+80,r,m⟩ 6 ⟨if m 83<m 82 then p+13 else p+87,r,
    wr (wr (wr (wr m 36 (m 29+m 83)) 37 (m 31+m 83)) 24 (m 82+m 83)) 29 (m 20+m 23)⟩ at t6
  rw [ite_eq_left un] at t6
  refine ⟨_,t6,?_,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro a h1 h2 h3 h4; simp [wr,h1,h2,h3,h4]

/-- The second half completion installs the exact two-pointer scan
    boundary. All representative rows are unchanged. -/
theorem direct_right_finish (e : DirectBuildAt P p) (r : Nat)
    (right : ¬m 24<m 82) (un : m 83<m 82) (zero : m 83=0) :
    ∃ u, Traced P ρ ⟨p+80,r,m⟩ 10 ⟨p+95,r,u⟩ ∧
      u 38=m 29 ∧ u 39=m 31 ∧ u 105=m 36 ∧ u 106=m 36+m 37 ∧
      u 107=m 29+m 31 ∧ u 108=m 29 ∧ u 109=m 15 ∧ u 110=m 15+m 7 ∧
      (∀ a, a≠38 → a≠39 → (a<105 ∨ 110<a) → u a=m a) := by
  have t1 := branch (a:=24) (b:=82) (i:=p+82) (beginTrace P ρ (p+80) r m) (e 80 (by decide)) (by decide) (by decide)
  rw [ite_eq_right right] at t1
  have t2 := branch (a:=83) (b:=82) (i:=p+87) t1 (e 81 (by decide)) (by decide) (by decide)
  rw [ite_eq_left un] at t2
  have t3 := add (i:=38) (a:=29) (b:=83) t2 (e 87 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=39) (a:=31) (b:=83) t3 (e 88 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=105) (a:=36) (b:=83) t4 (e 89 (by decide)) rfl (by decide) (by decide)
  have t6 := add (i:=106) (a:=36) (b:=37) t5 (e 90 (by decide)) rfl (by decide) (by decide)
  have t7 := add (i:=107) (a:=38) (b:=39) t6 (e 91 (by decide)) rfl (by decide) (by decide)
  have t8 := add (i:=108) (a:=38) (b:=83) t7 (e 92 (by decide)) rfl (by decide) (by decide)
  have t9 := add (i:=109) (a:=15) (b:=83) t8 (e 93 (by decide)) rfl (by decide) (by decide)
  have t10 := add (i:=110) (a:=15) (b:=7) t9 (e 94 (by decide)) rfl (by decide) (by decide)
  refine ⟨_,t10,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [wr,zero]
  intro a h1 h2 h3
  simp only [wr,if_neg h1,if_neg h2,if_neg (show a≠105 by omega),
    if_neg (show a≠106 by omega),if_neg (show a≠107 by omega),
    if_neg (show a≠108 by omega),if_neg (show a≠109 by omega),if_neg (show a≠110 by omega)]

#print axioms direct_shr_step
#print axioms direct_head_trace
#print axioms direct_banks_trace
#print axioms direct_half_init
#print axioms direct_left_finish
#print axioms direct_right_finish

/- The outer loop below is the existing PC21..79 loop, not a new
   algorithm. Its invariant refers to original indices and the actual
   two ping-pong arrays. Only numerical capacity/address premises
   remain at the entry; neither success nor a trace is assumed. -/

def directPick51 (n d side : Nat) (flag : Nat → Nat) (i : Nat) : Prop :=
  if i < 2*d then flag i ≠ side else
    if i < n/2+d then side < 1 else 0 < side

instance (n d side : Nat) (flag : Nat → Nat) (i : Nat) :
    Decidable (directPick51 n d side flag i) := by
  unfold directPick51
  infer_instance

def directWeights51 (n d side : Nat) (a flag : Nat → Nat) : Nat → List Nat
  | 0 => []
  | j+1 => if directPick51 n d side flag j then
      a j :: directWeights51 n d side a flag j
    else directWeights51 n d side a flag j

def DirectRowOK51 (n d side k : Nat) (a flag : Nat → Nat)
    (z : IndexedRow w) : Prop :=
  z.1 = indexedSum51 a z.2 n ∧
    ∀ i, i<n → z.2.getLsbD i=true → i<k ∧ directPick51 n d side flag i

/-- Frame of the actual outer loop. In particular the saved first-half
    bank, original input and split stream, timer, factor and fence are
    unchanged by running the second half. -/
def DirectLoopFrame51 (m u : Mem w) (F C : Nat) : Prop :=
  ∀ k, (k<25 ∨ k=28 ∨ (36≤k ∧ k<105) ∨ 117<k) →
    (k<F ∨ F+4*C≤k) → u k=m k

theorem DirectLoopFrame51.trans {u v : Mem w} {F C : Nat}
    (a : DirectLoopFrame51 m u F C) (b : DirectLoopFrame51 u v F C) :
    DirectLoopFrame51 m v F C := fun k hk ho => (b k hk ho).trans (a k hk ho)

structure DirectHalfFixed51 (m : Mem w) (I F C n d side : Nat)
    (a flag : Nat → Nat) : Prop where
  inputSafe : 128≤I
  inputEnd : I+n+2*d≤F
  arenaRoom : F+4*C<2^w
  fence : (m 127).toNat≤F
  capPos : 0<C
  markerRoom : n<w
  coreBound : 2*d≤n
  sideBound : side≤1
  prefixCap : ∀ j, j≤n → Stage48.width (directWeights51 n d side a flag j)≤C
  sumRoom : ∀ j, j<n → ∀ v∈Stage48.supp (directWeights51 n d side a flag j),
    v+a j<2^w
  countReg : (m 17).toNat=n
  coreReg : (m 18).toNat=2*d
  pivotReg : (m 19).toNat=n/2+d
  sideReg : (m 24).toNat=side
  flagReg : (m 28).toNat=I+n
  capReg : (m 21).toNat=C
  one : (m 82).toNat=1
  zero : m 83=0
  weights : ∀ i, i<n → (m (I+i)).toNat=a i
  flags : ∀ i, i<2*d → (m (I+n+i)).toNat=flag i

theorem DirectHalfFixed51.keep {u : Mem w} {I F C n d side : Nat}
    {a flag : Nat → Nat} (h : DirectHalfFixed51 m I F C n d side a flag)
    (fr : DirectLoopFrame51 m u F C) : DirectHalfFixed51 u I F C n d side a flag := by
  have hI := h.inputSafe
  have he := h.inputEnd
  have hF : 128≤F := by omega
  refine ⟨hI,he,h.arenaRoom,?_,h.capPos,h.markerRoom,h.coreBound,h.sideBound,
    h.prefixCap,h.sumRoom,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [fr 127 (by omega) (by omega)]; exact h.fence
  · rw [fr 17 (by omega) (by omega)]; exact h.countReg
  · rw [fr 18 (by omega) (by omega)]; exact h.coreReg
  · rw [fr 19 (by omega) (by omega)]; exact h.pivotReg
  · rw [fr 24 (by omega) (by omega)]; exact h.sideReg
  · rw [fr 28 (by omega) (by omega)]; exact h.flagReg
  · rw [fr 21 (by omega) (by omega)]; exact h.capReg
  · rw [fr 82 (by omega) (by omega)]; exact h.one
  · rw [fr 83 (by omega) (by omega)]; exact h.zero
  · intro i hi; rw [fr _ (by omega) (by omega)]; exact h.weights i hi
  · intro i hi; rw [fr _ (by omega) (by omega)]; exact h.flags i hi

structure DirectHalfRows51 (m : Mem w) (F C n d side j A B L : Nat)
    (a flag f : Nat → Nat) (g : Nat → BitVec w) : Prop where
  banks : (A=F ∧ B=F+2*C) ∨ (A=F+2*C ∧ B=F)
  width : L≤C
  src : (m 29).toNat=A
  dst : (m 30).toNat=B
  len : (m 31).toNat=L
  order : MergeIncreasing f L
  cover : ∀ v, mergeSuffix f L 0 v ↔ v ∈ Stage48.supp (directWeights51 n d side a flag j)
  keys : ∀ i, i<L → (m (A+i)).toNat=f i
  masks : ∀ i, i<L → m (A+C+i)=g i
  valid : ∀ i, i<L → DirectRowOK51 n d side j a flag (f i,g i)

structure DirectHalfCursor51 (m : Mem w) (I j : Nat) : Prop where
  index : (m 25).toNat=j
  marker : (m 26).toNat=2^j
  ptr : (m 27).toNat=I+j

/-- Original-index marker sum; this is the same bit used by PC77.
    The equation is valid independently of the input magnitudes. -/
private theorem direct_marker_sum51 (a : Nat → Nat) (z : BitVec w) (j k : Nat)
    (h : z.toNat=2^j) :
    indexedSum51 a z k = if j<k then a j else 0 := by
  have bit (i : Nat) : z.getLsbD i = (2^j : Nat).testBit i := by
    rw [← BitVec.testBit_toNat,h]
  induction k with
  | zero => simp [indexedSum51]
  | succ k ih =>
    rw [indexedSum51,ih,bit,Nat.testBit_two_pow]
    by_cases hk : j<k
    · have ne : j≠k := by omega
      simp [hk,show j<k+1 by omega,ne,Ne.symm ne]
    · by_cases eq : j=k
      · subst j; simp
      · simp [hk,eq,Ne.symm eq,show ¬j<k+1 by omega]

private theorem direct_row_shift51 {n d side j : Nat} {a flag : Nat → Nat}
    {v : IndexedRow w} {bit : BitVec w}
    (h : DirectRowOK51 n d side j a flag v)
    (hb : bit.toNat=2^j) (hj : j<n) (take : directPick51 n d side flag j) :
    DirectRowOK51 n d side (j+1) a flag (v.1+a j,v.2 ||| bit) := by
  have bb (i : Nat) : bit.getLsbD i=(2^j : Nat).testBit i := by
    rw [← BitVec.testBit_toNat,hb]
  have dis (i : Nat) (hi : i<n) : (v.2.getLsbD i && bit.getLsbD i)=false := by
    rw [bb,Nat.testBit_two_pow]
    by_cases eq : i=j
    · subst i
      have off : v.2.getLsbD j=false := by
        cases e : v.2.getLsbD j
        · rfl
        · have ht := h.2 j hj e
          omega
      simp [off]
    · simp [eq,Ne.symm eq]
  refine ⟨?_,?_⟩
  · change v.1+a j=indexedSum51 a (v.2 ||| bit) n
    rw [indexedSum51_disjoint a v.2 bit n dis,direct_marker_sum51 a bit j n hb,if_pos hj,h.1]
  · intro i hi hz
    rw [BitVec.getLsbD_or,Bool.or_eq_true_iff] at hz
    rcases hz with hv|hm
    · obtain ⟨hk,hs⟩ := h.2 i hi hv
      exact ⟨by omega,hs⟩
    · rw [bb,Nat.testBit_two_pow] at hm
      have eq : i=j := by simpa [eq_comm] using hm
      subst i
      exact ⟨by omega,take⟩

private theorem direct_row_keep51 {n d side j : Nat} {a flag : Nat → Nat}
    {v : IndexedRow w} (h : DirectRowOK51 n d side j a flag v) :
    DirectRowOK51 n d side (j+1) a flag v :=
  ⟨h.1,fun i hi hz => ⟨by have := (h.2 i hi hz).1; omega,(h.2 i hi hz).2⟩⟩

/-- Dispatch at the real PC21 and advance to the real merge entry or
    common back edge. No input-specific program selection. -/
theorem direct_choose51 {I F C n d side j : Nat} {a flag : Nat → Nat}
    (h : DirectHalfFixed51 m I F C n d side a flag) (cur : DirectHalfCursor51 m I j)
    (hj : j<n) (e : DirectBuildAt P p) (r : Nat) :
    ∃ t≤7, ∃ u, Traced P ρ ⟨p+21,r,m⟩ t
      ⟨if directPick51 n d side flag j then p+34 else p+76,r,u⟩ ∧
      ∀ k, k≠34 → k≠35 → u k=m k := by
  have live : m 25<m 17 := by rw [BitVec.lt_def,cur.index,h.countReg]; exact hj
  have un : m 83<m 82 := by simp [BitVec.lt_def,h.zero,h.one]
  by_cases core : j<2*d
  · have hc : m 25<m 18 := by rw [BitVec.lt_def,cur.index,h.coreReg]; exact core
    have hi := h.inputSafe
    have hr := h.arenaRoom
    have he := h.inputEnd
    have adr : (m 28+m 25).toNat=I+n+j :=
      alloc_add_exact h.flagReg cur.index (by omega)
    obtain ⟨t,ht,u,tu,fu⟩ := direct_core_select (ρ:=ρ) e r live hc (by rw [adr]; omega) un
    have cond : m ((m 28+m 25).toNat) ≠ m 24 ↔ directPick51 n d side flag j := by
      rw [adr,directPick51,if_pos core]
      constructor
      · intro ne eq
        apply ne
        apply BitVec.eq_of_toNat_eq
        rw [h.flags j core,h.sideReg,eq]
      · intro ne eq
        apply ne
        have z := congrArg BitVec.toNat eq
        simpa only [h.flags j core,h.sideReg] using z
    rw [show (if m ((m 28+m 25).toNat) ≠ m 24 then p+34 else p+76) =
        (if directPick51 n d side flag j then p+34 else p+76) by
      by_cases ht : directPick51 n d side flag j
      · rw [if_pos (cond.mpr ht),if_pos ht]
      · rw [if_neg (mt cond.mp ht),if_neg ht]] at tu
    exact ⟨t,ht,u,tu,fu⟩
  · have hc : ¬m 25<m 18 := by rw [BitVec.lt_def,cur.index,h.coreReg]; exact core
    obtain ⟨t,ht,tu⟩ := direct_tail_select (ρ:=ρ) e r live hc un
    have zero : (m 83).toNat=0 := by rw [h.zero]; rfl
    simp only [BitVec.lt_def,cur.index,h.pivotReg,h.sideReg,h.one,zero] at tu
    have cond : directPick51 n d side flag j ↔
        (if j < n/2+d then side<1 else 0<side) := by
      simp only [directPick51,if_neg core]
    have pcEq : (if directPick51 n d side flag j then p+34 else p+76) =
        (if (if j<n/2+d then side<1 else 0<side) then p+34 else p+76) := by
      by_cases hp : directPick51 n d side flag j
      · rw [if_pos hp,if_pos (cond.mp hp)]
      · rw [if_neg hp,if_neg (mt cond.mpr hp)]
    rw [pcEq]
    exact ⟨t,by omega,m,tu,fun _ _ _ => rfl⟩

/-- Actual selected/skipped outer iteration, including the common
    pointer increment. The output rows and their masks are those written
    by the fixed builder; no row oracle or assumption of Found. -/
theorem direct_outer_step51 {I F C n d side j A B L : Nat}
    {a flag f : Nat → Nat} {g : Nat → BitVec w}
    (h : DirectHalfFixed51 m I F C n d side a flag)
    (cur : DirectHalfCursor51 m I j)
    (rows : DirectHalfRows51 m F C n d side j A B L a flag f g)
    (hj : j<n) (e : DirectBuildAt P p) (r : Nat) :
    ∃ t≤20*C+27, ∃ u, ∃ A' B' L' f' g',
      Traced P ρ ⟨p+21,r,m⟩ t ⟨p+21,r,u⟩ ∧
      DirectHalfFixed51 u I F C n d side a flag ∧
      DirectHalfCursor51 u I (j+1) ∧
      DirectHalfRows51 u F C n d side (j+1) A' B' L' a flag f' g' ∧
      DirectLoopFrame51 m u F C := by
  have hI := h.inputSafe
  have hEnd := h.inputEnd
  have hRoom := h.arenaRoom
  have hF : 128≤F := by omega
  have hBanks := rows.banks
  have hW := rows.width
  have hA : F≤A ∧ A+2*C≤F+4*C := by rcases hBanks with h|h <;> omega
  have hB : F≤B ∧ B+2*C≤F+4*C := by rcases hBanks with h|h <;> omega
  obtain ⟨t,ht,v,tv,fv⟩ := direct_choose51 h cur hj e r
  have fs : DirectLoopFrame51 m v F C := fun k hk _ => fv k (by omega) (by omega)
  have hv := h.keep fs
  have cv : DirectHalfCursor51 v I j := by
    refine ⟨?_,?_,?_⟩
    · rw [fv 25 (by decide) (by decide)]; exact cur.index
    · rw [fv 26 (by decide) (by decide)]; exact cur.marker
    · rw [fv 27 (by decide) (by decide)]; exact cur.ptr
  have rv : DirectHalfRows51 v F C n d side j A B L a flag f g := by
    refine ⟨hBanks,hW,?_,?_,?_,rows.order,rows.cover,?_,?_,rows.valid⟩
    · rw [fv 29 (by decide) (by decide)]; exact rows.src
    · rw [fv 30 (by decide) (by decide)]; exact rows.dst
    · rw [fv 31 (by decide) (by decide)]; exact rows.len
    · intro i hi; rw [fv _ (by omega) (by omega)]; exact rows.keys i hi
    · intro i hi; rw [fv _ (by omega) (by omega)]; exact rows.masks i hi
  have stage : ∃ s≤20*C+16, ∃ q, ∃ A' B' L' f' g',
      Traced P ρ ⟨if directPick51 n d side flag j then p+34 else p+76,r,v⟩ s
        ⟨p+76,r,q⟩ ∧ DirectHalfFixed51 q I F C n d side a flag ∧
      DirectHalfCursor51 q I j ∧ DirectHalfRows51 q F C n d side (j+1) A' B' L' a flag f' g' ∧
      DirectLoopFrame51 v q F C := by
    by_cases take : directPick51 n d side flag j
    · rw [if_pos take]
      have sep : A+2*C≤B ∨ B+2*C≤A := by rcases hBanks with h|h <;> omega
      have hd : SelectedData v f g A B C L (a j) (v 26) := by
        refine ⟨by omega,by omega,by omega,by omega,sep,hW,by have := hv.fence; omega,
          rv.src,rv.dst,rv.len,hv.capReg,by rw [cv.ptr]; omega,?_,rfl,hv.one,hv.zero,
          rv.keys,rv.masks,?_⟩
        · rw [cv.ptr]; exact hv.weights j hj
        · intro i hi; exact h.sumRoom j hj _ ((rv.cover _).mp ⟨i,by omega,hi,rfl⟩)
      have cap : Stage48.width (a j::directWeights51 n d side a flag j)≤C := by
        have hc := h.prefixCap (j+1) (by omega)
        simpa only [directWeights51,if_pos take] using hc
      obtain ⟨rs,s,hs,q,tq,plan,sz,ord,cover,src,dst,len,read,fr⟩ :=
        direct_selected_merge_trace (ρ:=ρ) hd rv.order (directWeights51 n d side a flag j) rv.cover cap e r
      have keep : DirectLoopFrame51 v q F C := by
        intro k hk ho
        exact fr k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have cq : DirectHalfCursor51 q I j := by
        refine ⟨?_,?_,?_⟩
        · rw [fr 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]; exact cv.index
        · rw [fr 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]; exact cv.marker
        · rw [fr 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]; exact cv.ptr
      let f' (i : Nat) := (rs[i]?.getD (0,0)).1
      let g' (i : Nat) := (rs[i]?.getD (0,0)).2
      have idx (i : Nat) (hi : i<rs.length) : rs[i]?=some rs[i] := by simp [hi]
      have fe (i : Nat) (hi : i<rs.length) : f' i=rs[i].1 := by simp [f',idx i hi]
      have ge (i : Nat) (hi : i<rs.length) : g' i=rs[i].2 := by simp [g',idx i hi]
      have good : ∀ z∈rs, DirectRowOK51 n d side (j+1) a flag z :=
        merge_schedule_row_property plan _ (fun i hi => direct_row_keep51 (rv.valid i hi))
          (fun i hi => direct_row_shift51 (rv.valid i hi) cv.marker hj take)
      refine ⟨s,hs,q,B,A,rs.length,f',g',tq,hv.keep keep,cq,
        ⟨hBanks.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩),
          sz,src,dst,len,?_,?_,?_,?_,?_⟩,keep⟩
      · intro i k hik hk
        have hi : i<rs.length := by omega
        rw [fe i hi,fe k hk]
        have hh := List.pairwise_iff_getElem.mp ord
        have hm : k<(rs.map Prod.fst).length := by simpa
        have hn : i<(rs.map Prod.fst).length := by simpa
        simpa using hh i k hn hm hik
      · intro z
        rw [directWeights51,if_pos take,←cover]
        constructor
        · rintro ⟨i,_,hi,eq⟩
          rw [eq,fe i hi]
          exact List.mem_map.mpr ⟨rs[i],List.getElem_mem _,rfl⟩
        · intro hz
          obtain ⟨row,hr,eq⟩ := List.mem_map.mp hz
          obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
          refine ⟨i,by omega,hi,?_⟩
          rw [fe i hi,he,eq]
      · intro i hi; rw [fe i hi]; exact (read i rs[i] (idx i hi)).1
      · intro i hi; rw [ge i hi]; exact (read i rs[i] (idx i hi)).2
      · intro i hi
        rw [fe i hi,ge i hi]
        have he : (rs[i].1,rs[i].2)=rs[i] := by rfl
        rw [he]
        exact good _ (List.getElem_mem _)
    · rw [if_neg take]
      refine ⟨0,by omega,v,A,B,L,f,g,beginTrace P ρ _ r v,hv,cv,?_,fun _ _ _ => rfl⟩
      refine ⟨rv.banks,rv.width,rv.src,rv.dst,rv.len,rv.order,?_,rv.keys,rv.masks,?_⟩
      · intro z; simpa only [directWeights51,if_neg take] using rv.cover z
      · intro i hi; exact direct_row_keep51 (rv.valid i hi)
  obtain ⟨s,hs,q,A',B',L',f',g',tq,hq,cq,rq,fq⟩ := stage
  have un : q 83<q 82 := by simp [BitVec.lt_def,hq.zero,hq.one]
  obtain ⟨u,tu,i25,i26,i27,fu⟩ := direct_advance_item (ρ:=ρ) e r un
  have keep : DirectLoopFrame51 q u F C := fun k hk _ => fu k (by omega) (by omega) (by omega)
  have hM := hq.markerRoom
  have pow : 2^(j+1)<2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have cur' : DirectHalfCursor51 u I (j+1) := by
    refine ⟨?_,?_,?_⟩
    · rw [i25]; exact alloc_add_exact cq.index hq.one (by
        have hlt : n<2^w := Nat.lt_trans (by omega : n<w) Nat.lt_two_pow_self
        omega)
    · rw [i26,Nat.pow_succ]
      exact route_shift_exact cq.marker hq.one (by simpa only [Nat.pow_succ,Nat.pow_one] using pow)
    · rw [i27]; simpa only [Nat.add_assoc] using alloc_add_exact cq.ptr hq.one (by omega)
  have bA : 128≤A' := by rcases rq.banks with h|h <;> omega
  have ru : DirectHalfRows51 u F C n d side (j+1) A' B' L' a flag f' g' := by
    refine ⟨rq.banks,rq.width,?_,?_,?_,rq.order,rq.cover,?_,?_,rq.valid⟩
    · rw [fu 29 (by decide) (by decide) (by decide)]; exact rq.src
    · rw [fu 30 (by decide) (by decide) (by decide)]; exact rq.dst
    · rw [fu 31 (by decide) (by decide) (by decide)]; exact rq.len
    · intro i hi; rw [fu _ (by omega) (by omega) (by omega)]; exact rq.keys i hi
    · intro i hi; rw [fu _ (by omega) (by omega) (by omega)]; exact rq.masks i hi
  exact ⟨t+s+4,by omega,u,A',B',L',f',g',(tv.join tq).join tu,
    hq.keep keep,cur',ru,(fs.trans fq).trans keep⟩

/-- Run *all* remaining original indices of one half and the physical
    exhausted-loop exit, including all skipped indices and tail items. -/
theorem direct_half_all51 {I F C n d side j A B L : Nat}
    {a flag f : Nat → Nat} {g : Nat → BitVec w}
    (h : DirectHalfFixed51 m I F C n d side a flag)
    (cur : DirectHalfCursor51 m I j)
    (rows : DirectHalfRows51 m F C n d side j A B L a flag f g)
    (hj : j≤n) (e : DirectBuildAt P p) (r : Nat) :
    ∃ t≤(n-j)*(20*C+27)+2, ∃ u, ∃ A' B' L' f' g',
      Traced P ρ ⟨p+21,r,m⟩ t ⟨p+80,r,u⟩ ∧
      DirectHalfFixed51 u I F C n d side a flag ∧
      DirectHalfRows51 u F C n d side n A' B' L' a flag f' g' ∧
      DirectLoopFrame51 m u F C := by
  suffices main : ∀ k j (m : Mem w) A B L f g, n-j=k → j≤n →
      DirectHalfFixed51 m I F C n d side a flag →
      DirectHalfCursor51 m I j →
      DirectHalfRows51 m F C n d side j A B L a flag f g →
      ∃ t≤k*(20*C+27)+2, ∃ u, ∃ A' B' L' f' g',
        Traced P ρ ⟨p+21,r,m⟩ t ⟨p+80,r,u⟩ ∧
        DirectHalfFixed51 u I F C n d side a flag ∧
        DirectHalfRows51 u F C n d side n A' B' L' a flag f' g' ∧
        DirectLoopFrame51 m u F C from main (n-j) j m A B L f g rfl hj h cur rows
  intro k
  induction k with
  | zero =>
    intro j m A B L f g hk hj h cur rows
    have eq : j=n := by omega
    subst j
    have done : ¬m 25<m 17 := by rw [BitVec.lt_def,cur.index,h.countReg]; omega
    have un : m 83<m 82 := by simp [BitVec.lt_def,h.zero,h.one]
    exact ⟨2,by simp,m,A,B,L,f,g,direct_items_done (ρ:=ρ) e r done un,
      h,rows,fun _ _ _ => rfl⟩
  | succ k ih =>
    intro j m A B L f g hk hj h cur rows
    have hlt : j<n := by omega
    obtain ⟨t,ht,u,A',B',L',f',g',tu,hu,cu,ru,fu⟩ :=
      direct_outer_step51 h cur rows hlt e r
    obtain ⟨s,hs,v,A'',B'',L'',f'',g'',tv,hv,rv,fv⟩ :=
      ih (j+1) u A' B' L' f' g' (by omega) (by omega) hu cu ru
    refine ⟨t+s,?_,v,A'',B'',L'',f'',g'',tu.join tv,hv,rv,fu.trans fv⟩
    rw [Nat.succ_mul]
    omega

#print axioms direct_choose51
#print axioms direct_outer_step51
#print axioms direct_half_all51


/-- Initialization and all original indices of one half, on the
    physical PC13..80 path. In particular the base case is the actual
    dirty-memory stores of PC17 and PC19. -/
theorem direct_half_execute51 {I F C n d side : Nat}
    {a flag : Nat → Nat}
    (h : DirectHalfFixed51 m I F C n d side a flag)
    (base : (m 29).toNat=F) (input : (m 16).toNat=I)
    (stride : (m 22).toNat=2*C)
    (e : DirectBuildAt P p) (r : Nat) :
    ∃ t≤n*(20*C+27)+10, ∃ u, ∃ A B L f g,
      Traced P ρ ⟨p+13,r,m⟩ t ⟨p+80,r,u⟩ ∧
      DirectHalfFixed51 u I F C n d side a flag ∧
      DirectHalfRows51 u F C n d side n A B L a flag f g ∧
      DirectLoopFrame51 m u F C := by
  have hI := h.inputSafe
  have hEnd := h.inputEnd
  have hRoom := h.arenaRoom
  have hC := h.capPos
  obtain ⟨v,tv,v29,v30,v25,v26,v27,v31,vF,vFC,fr⟩ :=
    direct_half_init (ρ:=ρ) e r base h.capReg stride input
      (by omega) h.fence hC (by omega) h.one h.zero
  have keep : DirectLoopFrame51 m v F C := by
    intro k hk ho
    exact fr k (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have cur : DirectHalfCursor51 v I 0 := by
    refine ⟨?_,by simpa using v26,by simpa using v27⟩
    rw [v25]; rfl
  have zeroSum (k : Nat) : indexedSum51 a (0 : BitVec w) k=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [indexedSum51]
      simpa using ih
  have initRows : DirectHalfRows51 v F C n d side 0 F (F+2*C) 1 a flag
      (fun _ => 0) (fun _ => 0) := by
    refine ⟨Or.inl ⟨rfl,rfl⟩,by omega,v29,v30,v31,?_,?_,?_,?_,?_⟩
    · intro i j hi hj; omega
    · intro z
      change (∃ i, 0≤i ∧ i<1 ∧ z=0) ↔ z∈Stage48.supp []
      simp only [Stage48.supp,List.mem_singleton]
      constructor
      · rintro ⟨i,_,_,eq⟩; exact eq
      · intro eq; exact ⟨0,by omega,by omega,eq⟩
    · intro i hi
      have eq : i=0 := by omega
      subst i
      simpa [vF]
    · intro i hi
      have eq : i=0 := by omega
      subst i
      simpa using vFC
    · intro i hi
      refine ⟨(zeroSum n).symm,?_⟩
      intro j hj hb
      simp at hb
  obtain ⟨t,ht,u,A,B,L,f,g,tu,hu,rows,fu⟩ :=
    direct_half_all51 (ρ:=ρ) (h.keep keep) cur initRows (Nat.zero_le _) e r
  simp only [Nat.sub_zero] at ht
  exact ⟨8+t,by omega,u,A,B,L,f,g,tv.join tu,hu,rows,keep.trans fu⟩

/-- The same original solution splits into the two physically chosen
    lists. This uses every original index exactly once. -/
private theorem direct_pick_complement51 (n d : Nat) (flag : Nat → Nat)
    (hf : ∀ i, i<2*d → flag i≤1) (i : Nat) :
    directPick51 n d 0 flag i ↔ ¬directPick51 n d 1 flag i := by
  by_cases hc : i<2*d
  · have h := hf i hc
    simp only [directPick51,if_pos hc]
    omega
  · by_cases hp : i<n/2+d <;> simp [directPick51,hc,hp]

private def directChosenSum51 (n d side : Nat) (a flag : Nat → Nat)
    (z : BitVec w) : Nat → Nat
  | 0 => 0
  | k+1 => directChosenSum51 n d side a flag z k +
      if directPick51 n d side flag k ∧ z.getLsbD k=true then a k else 0

private theorem direct_chosen_mem51 (n d side : Nat) (a flag : Nat → Nat)
    (z : BitVec w) (k : Nat) :
    directChosenSum51 n d side a flag z k∈Stage48.supp (directWeights51 n d side a flag k) := by
  induction k with
  | zero => simp [directChosenSum51,directWeights51,Stage48.supp]
  | succ k ih =>
    rw [directWeights51,directChosenSum51]
    by_cases take : directPick51 n d side flag k
    · rw [if_pos take,Stage48.step]
      by_cases bit : z.getLsbD k=true
      · rw [if_pos ⟨take,bit⟩]
        exact Or.inr ⟨_,ih,by omega⟩
      · rw [if_neg (fun h => bit h.2),Nat.add_zero]
        exact Or.inl ih
    · rw [if_neg take,if_neg (fun h => take h.1),Nat.add_zero]
      exact ih

private theorem direct_chosen_partition51 (n d : Nat) (a flag : Nat → Nat)
    (hf : ∀ i, i<2*d → flag i≤1) (z : BitVec w) (k : Nat) :
    directChosenSum51 n d 0 a flag z k+directChosenSum51 n d 1 a flag z k =
      indexedSum51 a z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [directChosenSum51,directChosenSum51,indexedSum51]
    have comp := direct_pick_complement51 n d flag hf k
    by_cases take : directPick51 n d 0 flag k
    · have no := comp.mp take
      by_cases bit : z.getLsbD k=true
      · simp only [if_pos (show directPick51 n d 0 flag k ∧ z.getLsbD k=true from ⟨take,bit⟩),if_neg (fun h : directPick51 n d 1 flag k ∧ _ => no h.1),if_pos bit]
        omega
      · simp only [if_neg (fun h : directPick51 n d 0 flag k ∧ _ => bit h.2),
          if_neg (fun h : directPick51 n d 1 flag k ∧ _ => no h.1),if_neg bit]
        omega
    · have yes : directPick51 n d 1 flag k := by
        by_cases hr : directPick51 n d 1 flag k
        · exact hr
        · exact False.elim (take (comp.mpr hr))
      by_cases bit : z.getLsbD k=true
      · simp only [if_neg (fun h : directPick51 n d 0 flag k ∧ _ => take h.1),
          if_pos (show directPick51 n d 1 flag k ∧ z.getLsbD k=true from ⟨yes,bit⟩),if_pos bit]
        omega
      · simp only [if_neg (fun h : directPick51 n d 0 flag k ∧ _ => take h.1),
          if_neg (fun h : directPick51 n d 1 flag k ∧ _ => bit h.2),if_neg bit]
        omega

/-- Actual Found on the full direct continuation starting at PC13.
    The only prefix supplied is the *physical* opening trace. The two
    halves are constructed by this same P, not by a support oracle.
    Every capacity/no-wrap/time premise is arithmetic, and a successful
    original witness is derived from x.yes, not assumed for the rows. -/
theorem direct_found_from_initialized51 {n : Nat} {x : Instance n}
    {P : List Instr} {m v ρ : Memory x}
    {I F C d N j r p : Nat} {flag : Nat → Nat}
    (h : DirectHalfFixed51 v I F C n d 0 (Stage49.Ties.transformed x ρ 0 N) flag)
    (hf : ∀ i, i<2*d → flag i≤1)
    (hN : 0<N) (hy : x.yes)
    (base : (v 29).toNat=F) (input : (v 16).toNat=I)
    (stride : (v 22).toNat=2*C) (arena : (v 20).toNat=F)
    (four : (v 23).toNat=4*C)
    (room : F+8*C<2^wordLength n x.bits)
    (rightCap : ∀ k, k≤n → Stage48.width
      (directWeights51 n d 1 (Stage49.Ties.transformed x ρ 0 N) flag k)≤C)
    (rightFit : ∀ k, k<n → ∀ a∈Stage48.supp
      (directWeights51 n d 1 (Stage49.Ties.transformed x ρ 0 N) flag k),
      a+Stage49.Ties.transformed x ρ 0 N k<2^wordLength n x.bits)
    (pairFit : ∀ a∈Stage48.supp (directWeights51 n d 0 (Stage49.Ties.transformed x ρ 0 N) flag n),
      ∀ b∈Stage48.supp (directWeights51 n d 1 (Stage49.Ties.transformed x ρ 0 N) flag n),
        a+b<2^wordLength n x.bits)
    (factor : (v 7).toNat=Stage49.Ties.scale n N)
    (target : (v 15).toNat=Stage49.Ties.scale n N*x.t)
    (targetRoom : Stage49.Ties.scale n N*(x.t+1)<2^wordLength n x.bits)
    (entry : Traced P ρ ⟨0,0,m⟩ j ⟨p+13,r,v⟩)
    (e : DirectBuildAt P p) (scan : DirectScanAt P (p+95) (p+109) (p+115))
    (finish : DirectFinishAt P (p+109))
    (budget : j+2*(n*(20*C+27)+10)+6+10+20*C+8<Stage49.Bounds.ticks n) :
    Found P x m ρ := by
  let a := Stage49.Ties.transformed x ρ 0 N
  let T := Stage49.Ties.scale n N
  have hI := h.inputSafe
  have hEnd := h.inputEnd
  have hC := h.capPos
  have hbit := h.markerRoom
  obtain ⟨t,ht,u,A,A',L,f,g,tu,hu,rl,fl⟩ :=
    direct_half_execute51 (ρ:=ρ) h base input stride e r
  have leftA : F≤A ∧ A+2*C≤F+4*C := by rcases rl.banks with h|h <;> omega
  have left : u 24<u 82 := by rw [BitVec.lt_def,hu.sideReg,hu.one]; decide
  have un : u 83<u 82 := by simp [BitVec.lt_def,hu.zero,hu.one]
  obtain ⟨q,tq,q36,q37,q24,q29,fq⟩ := direct_left_finish (ρ:=ρ) e r left un hu.zero
  have frq (i : Nat) (h1 : i≠36) (h2 : i≠37) (h3 : i≠24) (h4 : i≠29)
      (hr : i<25 ∨ i=28 ∨ (36≤i ∧ i<105) ∨ 117<i) (ho : i<F ∨ F+4*C≤i) :
      q i=v i := (fq i h1 h2 h3 h4).trans (fl i hr ho)
  have qb : (q 29).toNat=F+4*C := by
    rw [q29]
    apply alloc_add_exact
    · rw [fl 20 (by omega) (by omega)]; exact arena
    · rw [fl 23 (by omega) (by omega)]; exact four
    · omega
  have hright : DirectHalfFixed51 q I (F+4*C) C n d 1 a flag := by
    refine ⟨hI,by omega,by omega,?_,hC,hbit,h.coreBound,by decide,rightCap,rightFit,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [fq 127 (by decide) (by decide) (by decide) (by decide)]
      have := hu.fence; omega
    · rw [fq 17 (by decide) (by decide) (by decide) (by decide)]; exact hu.countReg
    · rw [fq 18 (by decide) (by decide) (by decide) (by decide)]; exact hu.coreReg
    · rw [fq 19 (by decide) (by decide) (by decide) (by decide)]; exact hu.pivotReg
    · rw [q24]; exact hu.one
    · rw [fq 28 (by decide) (by decide) (by decide) (by decide)]; exact hu.flagReg
    · rw [fq 21 (by decide) (by decide) (by decide) (by decide)]; exact hu.capReg
    · rw [fq 82 (by decide) (by decide) (by decide) (by decide)]; exact hu.one
    · rw [fq 83 (by decide) (by decide) (by decide) (by decide)]; exact hu.zero
    · intro i hi
      rw [fq _ (by omega) (by omega) (by omega) (by omega)]
      exact hu.weights i hi
    · intro i hi
      rw [fq _ (by omega) (by omega) (by omega) (by omega)]
      exact hu.flags i hi
  have q16 : (q 16).toNat=I := by
    rw [frq 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]; exact input
  have q22 : (q 22).toNat=2*C := by
    rw [frq 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]; exact stride
  obtain ⟨s,hs,z,B,B',R,b,c,tz,hz,rr,fz⟩ :=
    direct_half_execute51 (ρ:=ρ) hright qb q16 q22 e r
  have rightB : F+4*C≤B ∧ B+2*C≤F+8*C := by rcases rr.banks with h|h <;> omega
  have hR := rr.width
  have hL := rl.width
  have done : ¬z 24<z 82 := by rw [BitVec.lt_def,hz.sideReg,hz.one]; decide
  have unz : z 83<z 82 := by simp [BitVec.lt_def,hz.zero,hz.one]
  obtain ⟨o,to,o38,o39,o105,o106,o107,o108,o109,o110,fo⟩ :=
    direct_right_finish (ρ:=ρ) e r done unz hz.zero
  have z36 : (z 36).toNat=A := by
    rw [fz 36 (by omega) (by omega),q36]; exact rl.src
  have z37 : (z 37).toNat=L := by
    rw [fz 37 (by omega) (by omega),q37]; exact rl.len
  have z7 : (z 7).toNat=T := by
    rw [fz 7 (by omega) (by omega),
      frq 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]
    exact factor
  have z15 : (z 15).toNat=T*x.t := by
    rw [fz 15 (by omega) (by omega),
      frq 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)]
    exact target
  have lo := z15
  have high : (o 110).toNat=T*(x.t+1) := by
    rw [o110,Nat.mul_succ]
    exact alloc_add_exact z15 z7 (by simpa only [Nat.mul_succ] using targetRoom)
  have frameLeft (k : Nat) (hk : A≤k) (he : k<A+2*C) : o k=u k := by
    rw [fo k (by omega) (by omega) (by omega),
      fz k (by omega) (by omega),fq k (by omega) (by omega) (by omega) (by omega)]
  have frameRight (k : Nat) (hk : B≤k) (he : k<B+2*C) : o k=z k :=
    fo k (by omega) (by omega) (by omega)
  have init : DirectState o f b A B L R (T*x.t) (T*(x.t+1)) 0 R := by
    refine ⟨⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,high,?_,?_,?_,?_⟩,
      ?_,?_,by omega,by omega⟩
    · intro i k hi hk
      exact pairFit _ ((rl.cover _).mp ⟨i,by omega,hi,rfl⟩)
        _ ((rr.cover _).mp ⟨k,by omega,hk,rfl⟩)
    · rw [o106]; exact alloc_add_exact z36 z37 (by omega)
    · rw [o108]; exact rr.src
    · rw [o109]; exact lo
    · rw [fo 82 (by decide) (by decide) (by decide)]; exact hz.one
    · rw [fo 83 (by decide) (by decide) (by decide),hz.zero]
      exact BitVec.toNat_zero
    · intro i hi; rw [frameLeft _ (by omega) (by omega)]; exact rl.keys i hi
    · intro k hk; rw [frameRight _ (by omega) (by omega)]; exact rr.keys k hk
    · rw [o105,Nat.add_zero]; exact z36
    · rw [o107]; exact alloc_add_exact rr.src rr.len (by omega)
  have incL : increasingPrefix f L := by
    intro i k hik hk
    by_cases eq : i=k
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (rl.order _ _ (by omega) hk)
  have incR : increasingPrefix b R := by
    intro i k hik hk
    by_cases eq : i=k
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (rr.order _ _ (by omega) hk)
  obtain ⟨mask,hm,yes⟩ := (Stage48.RAM.yes_iff x).mp hy
  let zz := BitVec.ofNat (wordLength n x.bits) mask
  have mfit : mask<2^wordLength n x.bits :=
    Nat.lt_trans hm (Nat.pow_lt_pow_right (by decide) hbit)
  have zn : zz.toNat=mask := by simp [zz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt mfit]
  let U := directChosenSum51 n d 0 a flag zz n
  let V := directChosenSum51 n d 1 a flag zz n
  have total : U+V=T*x.t+indexedSum51 (Stage49.Ties.tie ρ 0 N) zz n := by
    rw [show U+V=indexedSum51 a zz n from direct_chosen_partition51 n d a flag hf zz n]
    rw [show a=Stage49.Ties.transformed x ρ 0 N from rfl,indexedSum51_tied,zn,yes]
  have err := indexedSum51_tie_bound ρ 0 N zz n hN
  have lt : indexedSum51 (Stage49.Ties.tie ρ 0 N) zz n<T := by
    unfold T Stage49.Ties.scale
    omega
  obtain ⟨i,_,hi,ui⟩ := (rl.cover U).mpr (direct_chosen_mem51 n d 0 a flag zz n)
  obtain ⟨k,_,hk,vk⟩ := (rr.cover V).mpr (direct_chosen_mem51 n d 1 a flag zz n)
  have pair : directRectangle f b L (T*x.t) (T*(x.t+1)) 0 R := by
    refine ⟨i,k,by omega,hi,hk,?_,?_⟩
    · rw [←ui,←vk,total]; omega
    · rw [←ui,←vk,total,Nat.mul_succ]; omega
  have witness : ∀ i k, i<L → k<R → T*x.t≤f i+b k → f i+b k<T*(x.t+1) →
      Stage48.RAM.total x ((o (A+i+C) ||| o (B+k+C)).toNat) n=x.t := by
    intro i k hi hk low high
    have hl := rl.valid i hi
    have hr := rr.valid k hk
    have gm : o (A+i+C)=g i := by
      rw [frameLeft _ (by omega) (by omega)]
      simpa only [Nat.add_assoc,Nat.add_comm i C] using rl.masks i hi
    have cm : o (B+k+C)=c k := by
      rw [frameRight _ (by omega) (by omega)]
      simpa only [Nat.add_assoc,Nat.add_comm k C] using rr.masks k hk
    rw [gm,cm]
    have dis (l : Nat) (hl' : l<n) : ((g i).getLsbD l && (c k).getLsbD l)=false := by
      by_cases gbit : (g i).getLsbD l=true
      · have yes := (hl.2 l hl' gbit).2
        have no := (direct_pick_complement51 n d flag hf l).mp yes
        have off : ¬(c k).getLsbD l=true := fun hc => no (hr.2 l hl' hc).2
        have eq : (c k).getLsbD l=false := Bool.eq_false_iff.mpr off
        simp [gbit,eq]
      · have eq : (g i).getLsbD l=false := Bool.eq_false_iff.mpr gbit
        simp [eq]
    exact direct_indexed_window51 x ρ 0 N (g i) (c k) (f i) (b k) hN dis
      hl.1 hr.1 low high
  have strideOut : (o 21).toNat=C := by
    rw [fo 21 (by decide) (by decide) (by decide)]; exact hz.capReg
  have fullTrace := (((entry.join tu).join tq).join tz).join to
  exact direct_found_from_rows fullTrace init incL incR (by rw [Nat.mul_succ]; omega)
    scan finish strideOut (by omega) (by omega) pair witness (by omega)

#print axioms direct_half_execute51
#print axioms direct_found_from_initialized51


/-- Full direct continuation from the routed PC328 boundary (p is
    relocatable). The caller's arithmetic bounds are on the actual
    tied input, capacities and layout, not a fabricated memory or
    independently generated support table. -/
theorem direct_found_from_route_state51 {n : Nat} {x : Instance n}
    {P : List Instr} {m v ρ : Memory x} {I F C d N j r p : Nat}
    {flag : Nat → Nat}
    (hg : Stage49.Bounds.guarded n x.bits) (hy : x.yes)
    (hN : 0<N) (hI : 128≤I) (hEnd : I+n+2*d≤F)
    (hd : 2*d≤n) (hC : 0<C)
    (room : F+8*C<2^wordLength n x.bits)
    (boundary : (v 127).toNat=I) (count : (v 126).toNat=n)
    (core : (v 123).toNat=d) (cap : (v 78).toNat=C)
    (base : (v 63).toNat*(v 63).toNat+(v 101).toNat=F)
    (one : (v 82).toNat=1) (zero : v 83=0)
    (weights : ∀ i, i<n → (v (I+i)).toNat=Stage49.Ties.transformed x ρ 0 N i)
    (flags : ∀ i, i<2*d → (v (I+n+i)).toNat=flag i)
    (hf : ∀ i, i<2*d → flag i≤1)
    (prefixCap : ∀ side, side≤1 → ∀ k, k≤n → Stage48.width
      (directWeights51 n d side (Stage49.Ties.transformed x ρ 0 N) flag k)≤C)
    (sumFit : ∀ side, side≤1 → ∀ k, k<n → ∀ a∈Stage48.supp
      (directWeights51 n d side (Stage49.Ties.transformed x ρ 0 N) flag k),
      a+Stage49.Ties.transformed x ρ 0 N k<2^wordLength n x.bits)
    (pairFit : ∀ a∈Stage48.supp (directWeights51 n d 0 (Stage49.Ties.transformed x ρ 0 N) flag n),
      ∀ b∈Stage48.supp (directWeights51 n d 1 (Stage49.Ties.transformed x ρ 0 N) flag n),
        a+b<2^wordLength n x.bits)
    (factor : (v 7).toNat=Stage49.Ties.scale n N)
    (target : (v 15).toNat=Stage49.Ties.scale n N*x.t)
    (targetRoom : Stage49.Ties.scale n N*(x.t+1)<2^wordLength n x.bits)
    (entry : Traced P ρ ⟨0,0,m⟩ j ⟨p,r,v⟩)
    (e : DirectBuildAt P p) (scan : DirectScanAt P (p+95) (p+109) (p+115))
    (finish : DirectFinishAt P (p+109))
    (budget : j+13+2*(n*(20*C+27)+10)+6+10+20*C+8<Stage49.Bounds.ticks n) :
    Found P x m ρ := by
  have bitRoom : n<wordLength n x.bits := by
    unfold wordLength
    omega
  obtain ⟨u,tu,u16,u17,u18,u19,u20,u21,fu⟩ :=
    direct_head_trace (ρ:=ρ) e r zero
  have a16 : (u 16).toNat=I := by rw [u16]; exact boundary
  have a17 : (u 17).toNat=n := by rw [u17]; exact count
  have a18 : (u 18).toNat=2*d := by
    rw [u18,show 2*d=d+d by omega]
    exact alloc_add_exact core core (by omega)
  have half : (v 126 >>> v 82).toNat=n/2 := by
    change (v 126 >>> (v 82).toNat).toNat=n/2
    rw [one,BitVec.toNat_ushiftRight,count,Nat.shiftRight_eq_div_pow]
  have a19 : (u 19).toNat=n/2+d := by
    rw [u19]; exact alloc_add_exact half core (by omega)
  have a20 : (u 20).toNat=F := by
    rw [u20,←base]
    apply alloc_add_exact
    · exact route_mul_exact rfl rfl (by omega)
    · rfl
    · omega
  have a21 : (u 21).toNat=C := by rw [u21]; exact cap
  have uz : u 83=0 := (fu 83 (by omega)).trans zero
  obtain ⟨q,tq,q22,q23,q24,q28,q29,fq⟩ :=
    direct_banks_trace (ρ:=ρ) e r uz
  have a22 : (q 22).toNat=2*C := by
    rw [q22,show 2*C=C+C by omega]
    exact alloc_add_exact a21 a21 (by omega)
  have a23 : (q 23).toNat=4*C := by
    have twice : (u 21+u 21).toNat=2*C := by rw [←q22]; exact a22
    rw [q23,show 4*C=2*C+2*C by omega]
    exact alloc_add_exact twice twice (by omega)
  have keep (i : Nat) (hi : i<16 ∨ 29<i) : q i=v i := by
    rw [fq i (by omega) (by omega) (by omega) (by omega) (by omega),fu i (by omega)]
  have left : DirectHalfFixed51 q I F C n d 0 (Stage49.Ties.transformed x ρ 0 N) flag := by
    refine ⟨hI,hEnd,by omega,?_,hC,bitRoom,hd,by decide,
      prefixCap 0 (by decide),sumFit 0 (by decide),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [keep 127 (by omega),boundary]; omega
    · rw [fq 17 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a17
    · rw [fq 18 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a18
    · rw [fq 19 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a19
    · rw [q24]; rfl
    · rw [q28]; exact alloc_add_exact a16 a17 (by omega)
    · rw [fq 21 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a21
    · rw [keep 82 (by omega)]; exact one
    · rw [keep 83 (by omega)]; exact zero
    · intro i hi; rw [keep _ (by omega)]; exact weights i hi
    · intro i hi; rw [keep _ (by omega)]; exact flags i hi
  have qb : (q 29).toNat=F := by rw [q29]; exact a20
  have qi : (q 16).toNat=I := by
    rw [fq 16 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a16
  have qa : (q 20).toNat=F := by
    rw [fq 20 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a20
  have qf : (q 7).toNat=Stage49.Ties.scale n N := by rw [keep 7 (by omega)]; exact factor
  have qt : (q 15).toNat=Stage49.Ties.scale n N*x.t := by rw [keep 15 (by omega)]; exact target
  exact direct_found_from_initialized51 left hf hN hy qb qi a22 qa a23 room
    (prefixCap 1 (by decide)) (sumFit 1 (by decide)) pairFit qf qt targetRoom
    ((entry.join tu).join tq) e scan finish (by omega)

#print axioms direct_found_from_route_state51



/-! Discharge the capacity and arithmetic premises of the existing direct
executor against the actual gathered ordinary arrays and route counts.
Offline candidate; no change to executable instructions or clock. -/

private def directPrefixList51 (a : Nat → Nat) (keep : Nat → Bool) : Nat → List Nat
  | 0 => []
  | k+1 => if keep k then a k :: directPrefixList51 a keep k
      else directPrefixList51 a keep k

private theorem directPrefixList_shift51 (a : Nat → Nat) (keep : Nat → Bool) (k : Nat) :
    directPrefixList51 a keep (k+1) =
      directPrefixList51 (fun i => a (i+1)) (fun i => keep (i+1)) k ++
        (if keep 0 then [a 0] else []) := by
  induction k with
  | zero => simp [directPrefixList51]
  | succ k ih =>
    change (if keep (k+1) then a (k+1)::directPrefixList51 a keep (k+1)
      else directPrefixList51 a keep (k+1)) =
      (if keep (k+1) then a (k+1)::directPrefixList51
        (fun i => a (i+1)) (fun i => keep (i+1)) k
      else directPrefixList51 (fun i => a (i+1)) (fun i => keep (i+1)) k) ++
      (if keep 0 then [a 0] else [])
    rw [ih]
    cases h : keep (k+1) <;> simp [h]

/-- The prefix list used by the direct loop is in reverse processing
order. The gathered array is in forward order. This identity, not a
comparison of cardinalities of masks, relates the two physical orders. -/
private theorem directPrefixList_core51 (b : Bool) (xs : List (Bool × BitVec w))
    (a : Nat → Nat) (keep : Nat → Bool)
    (h : ∀ i v, xs[i]?=some v → a i=v.2.toNat ∧ keep i=(v.1 == b)) :
    directPrefixList51 a keep xs.length =
      ((selectCore b xs).map BitVec.toNat).reverse := by
  induction xs generalizing a keep with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨c,z⟩ := v
    obtain ⟨ha,hk⟩ := h 0 (c,z) rfl
    have tail := ih (fun i => a (i+1)) (fun i => keep (i+1)) (by
      intro i v hv
      exact h (i+1) v (by simpa using hv))
    rw [List.length_cons,directPrefixList_shift51,tail,ha,hk]
    cases b <;> cases c <;> simp [selectCore,List.reverse_cons]

private theorem directPrefixList_array51 (L : List (BitVec w)) (f : Nat → Nat)
    (h : ∀ i v, L[i]?=some v → f i=v.toNat) :
    directPrefixList51 f (fun _ => true) L.length = (L.map BitVec.toNat).reverse := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    have tail := ih (fun i => f (i+1)) (by
      intro i v hv
      exact h (i+1) v (by simpa using hv))
    rw [List.length_cons,directPrefixList_shift51,tail,h 0 a rfl]
    simp [List.reverse_cons]

private theorem direct_core_prefix51 (n d side : Nat) (a flag : Nat → Nat)
    (k : Nat) (hk : k≤2*d) :
    directWeights51 n d side a flag k =
      directPrefixList51 a (fun i => decide (flag i≠side)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (by omega)
    by_cases pick : flag k≠side
    · simp [directWeights51,directPrefixList51,directPick51,
        show k<2*d by omega,pick,h]
    · simp [directWeights51,directPrefixList51,directPick51,
        show k<2*d by omega,pick,h]

/-- Exact support of a finite array as enumerated by the existing
maskSum recurrence, including ties and duplicate subset sums. -/
private theorem direct_array_support51 (f : Nat → Nat) (k t : Nat) :
    t∈Stage48.supp (directPrefixList51 f (fun _ => true) k) ↔
      ∃ i, i<2^k ∧ maskSum f k i=t := by
  induction k generalizing t with
  | zero =>
    simp [directPrefixList51,Stage48.supp,maskSum] <;> omega
  | succ k ih =>
    have pos : 0<2^k := Nat.pow_pos (by decide)
    change t∈Stage48.supp (f k::directPrefixList51 f (fun _ => true) k) ↔ _
    rw [Stage48.step]
    simp only [ih]
    constructor
    · rintro (⟨i,hi,eq⟩|⟨v,⟨i,hi,eq⟩,ev⟩)
      · refine ⟨i,by rw [Nat.pow_succ]; omega,?_⟩
        simp [maskSum,Nat.mod_eq_of_lt hi,show ¬2^k≤i by omega,eq]
      · refine ⟨i+2^k,by rw [Nat.pow_succ]; omega,?_⟩
        have hm : (i+2^k)%2^k=i := by
          rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hi]
        rw [maskSum,hm,if_pos (by omega : 2^k≤i+2^k),eq]
        omega
    · rintro ⟨i,hi,eq⟩
      have hm := Nat.mod_lt i pos
      rw [maskSum] at eq
      by_cases h : 2^k≤i
      · right
        refine ⟨maskSum f k (i%2^k),⟨i%2^k,hm,rfl⟩,?_⟩
        rw [if_pos h] at eq
        omega
      · left
        refine ⟨i%2^k,hm,?_⟩
        simpa [h] using eq

private theorem direct_bias_nodup51 (B : Nat) (L : List Nat) (h : L.Nodup) :
    (L.map (fun a => B+a)).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hm
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
    have eq : z=a := by omega
    subst z
    exact h.1 hz

/-- The actual ordinary bank count equals the support width of
the selected core consumed by the direct executor. This uses the
enumerator's exact membership characterization, not an ideal counter. -/
theorem direct_core_bank_count51 {n d side : Nat} {a flag f : Nat → Nat}
    {b : Bool} {xs : List (Bool × BitVec w)} {L : List Nat} (B : Nat)
    (hlen : xs.length=2*d) (hs : (selectCore b xs).length=d)
    (hx : ∀ i v, xs[i]?=some v →
      a i=v.2.toNat ∧ decide (flag i≠side)=(v.1 == b))
    (ha : ∀ i v, (selectCore b xs)[i]?=some v → f i=v.toNat)
    (hnodup : L.Nodup)
    (hm : ∀ t, t∈L ↔ ∃ i, i<2^d ∧ B+maskSum f d i=t) :
    Stage48.width (directWeights51 n d side a flag (2*d))=L.length := by
  have h1 := directPrefixList_core51 b xs a (fun i => decide (flag i≠side)) hx
  rw [hlen] at h1
  have h2 := directPrefixList_array51 (selectCore b xs) f ha
  rw [hs] at h2
  have he : directWeights51 n d side a flag (2*d)=
      directPrefixList51 f (fun _ => true) d :=
    (direct_core_prefix51 n d side a flag (2*d) (by omega)).trans (h1.trans h2.symm)
  rw [he]
  let S := Stage48.supp (directPrefixList51 f (fun _ => true) d)
  have sub : (S.map (fun t => B+t)) ⊆ L := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,hi,eq⟩ := (direct_array_support51 f d v).mp hv
    exact (hm _).mpr ⟨i,hi,by rw [eq]⟩
  have reverseSub : L ⊆ S.map (fun t => B+t) := by
    intro t ht
    obtain ⟨i,hi,eq⟩ := (hm t).mp ht
    exact List.mem_map.mpr ⟨maskSum f d i,(direct_array_support51 f d _).mpr ⟨i,hi,rfl⟩,eq⟩
  have count := (direct_bias_nodup51 B S (Stage48.unique _)).length_le_of_subset sub
  have count' := hnodup.length_le_of_subset reverseSub
  exact Nat.le_antisymm (by simpa [S,Stage48.width] using count)
    (by simpa [S,Stage48.width] using count')

private theorem direct_width_mono51 (n d side : Nat) (a flag : Nat → Nat)
    (k l : Nat) (h : k≤l) :
    Stage48.width (directWeights51 n d side a flag k)≤
      Stage48.width (directWeights51 n d side a flag l) := by
  induction l with
  | zero =>
    have e : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ l ih =>
    by_cases eq : k=l+1
    · subst k
      exact Nat.le_refl _
    · have u := ih (by omega)
      rw [directWeights51]
      split
      · exact Nat.le_trans u (Stage48.grow_width _ _).1
      · exact u

private def directTailList51 (n d side : Nat) (a flag : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if directPick51 n d side flag (2*d+k) then
      a (2*d+k)::directTailList51 n d side a flag k
    else directTailList51 n d side a flag k

private theorem direct_tail_split51 (n d side : Nat) (a flag : Nat → Nat) (k : Nat) :
    directWeights51 n d side a flag (2*d+k)=
      directTailList51 n d side a flag k ++ directWeights51 n d side a flag (2*d) := by
  induction k with
  | zero => simp [directTailList51]
  | succ k ih =>
    rw [show 2*d+(k+1)=2*d+k+1 by omega,directWeights51,directTailList51,ih]
    split <;> rfl

private theorem direct_tail_length51 (n d side : Nat) (a flag : Nat → Nat)
    (hd : 2*d≤n) (hs : side≤1) (k : Nat) :
    (directTailList51 n d side a flag k).length=
      if side=0 then min k (n/2-d) else k-(n/2-d) := by
  have dd : d≤n/2 := by omega
  induction k with
  | zero => simp [directTailList51]
  | succ k ih =>
    have noncore : ¬2*d+k<2*d := by omega
    by_cases left : 2*d+k<n/2+d
    · by_cases side0 : side=0
      · have take : directPick51 n d side flag (2*d+k) := by
          simp [directPick51,noncore,left,side0]
        simp only [directTailList51,if_pos take,List.length_cons,ih,if_pos side0]
        omega
      · have take : ¬directPick51 n d side flag (2*d+k) := by
          simp [directPick51,noncore,left]; omega
        simp only [directTailList51,if_neg take,ih,if_neg side0]
        omega
    · by_cases side0 : side=0
      · have take : ¬directPick51 n d side flag (2*d+k) := by
          simp [directPick51,noncore,left,side0]
        simp only [directTailList51,if_neg take,ih,if_pos side0]
        omega
      · have take : directPick51 n d side flag (2*d+k) := by
          simp [directPick51,noncore,left]; omega
        simp only [directTailList51,if_pos take,List.length_cons,ih,if_neg side0]
        omega

/-- The exact router inequality pays for both complete halves and every
selected prefix, including the larger tail when n is odd. -/
theorem direct_prefix_capacity51 (n d side s : Nat) (a flag : Nat → Nat)
    (hd : 2*d≤n) (hs : side≤1)
    (core : Stage48.width (directWeights51 n d side a flag (2*d))≤s)
    (route : directCriterion n d s) (j : Nat) (hj : j≤n) :
    Stage48.width (directWeights51 n d side a flag j)≤2^Stage49.Randomness.digits n := by
  have tail := direct_tail_length51 n d side a flag hd hs (n-2*d)
  have ht : (directTailList51 n d side a flag (n-2*d)).length≤(n+1)/2-d := by
    by_cases h : side=0
    · rw [tail,if_pos h]; omega
    · rw [tail,if_neg h]; omega
  have split := direct_tail_split51 n d side a flag (n-2*d)
  rw [show 2*d+(n-2*d)=n by omega] at split
  apply Nat.le_trans (direct_width_mono51 n d side a flag j n hj)
  rw [split]
  apply Nat.le_trans (Stage48.extend_width _ _).2
  unfold directCriterion at route
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) core)
    (by simpa only [Nat.mul_comm] using route)

/-- Every exact support key is bounded by the number of processed items,
not by the number of masks or the size of the support. -/
private theorem direct_support_sum_le51 (n d side : Nat) (a flag : Nat → Nat)
    (K : Nat) (j : Nat) (h : ∀ i, i<j → a i≤K) :
    ∀ v∈Stage48.supp (directWeights51 n d side a flag j), v≤j*K := by
  induction j with
  | zero => intro v hv; simpa [directWeights51,Stage48.supp] using hv
  | succ j ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hk := h j (by omega)
    intro v hv
    rw [directWeights51] at hv
    split at hv
    · rcases (Stage48.step _ _ _).mp hv with hm|⟨u,hu,eq⟩
      · have b := hi _ hm
        rw [Nat.succ_mul]; omega
      · have b := hi _ hu
        rw [Nat.succ_mul]; omega
    · have b := hi _ hv
      rw [Nat.succ_mul]; omega

/-- Concrete strict direct clock, including opening, both complete
merge loops and the original-mask finishing instructions. -/
theorem direct_budget51 {n b j : Nat} (hg : Stage49.Bounds.guarded n b)
    (hj : j≤57*n+34+19+24*Stage49.RAM.middle n+48*2^Stage49.RAM.middle n+
      34*Stage49.RAM.middle n+78+80) :
    let C := 2^Stage49.Randomness.digits n
    j+13+2*(n*(20*C+27)+10)+6+10+20*C+8<Stage49.Bounds.ticks n := by
  dsimp only
  let C := 2^Stage49.Randomness.digits n
  have hn : 1024≤n := Nat.le_trans (by decide : 1024≤2^256) hg.1
  have d_le : Stage49.RAM.middle n≤n := by
    have := Stage49.RAM.middle_le (n:=n); omega
  have dD : Stage49.RAM.middle n≤Stage49.Randomness.digits n := by
    unfold Stage49.RAM.middle Stage49.Randomness.digits
    omega
  have hC : 1≤C := Nat.pow_pos (by decide)
  have dC : 2^Stage49.RAM.middle n≤C := Nat.pow_le_pow_right (by decide) dD
  have nC : n≤n*C := by simpa using Nat.mul_le_mul_left n hC
  have Cn : C≤n*C := by simpa using Nat.mul_le_mul_right C (show 1≤n by omega)
  have charge : j+13+2*(n*(20*C+27)+10)+6+10+20*C+8≤512*n*C := by
    change j+13+2*(n*(20*C+27)+10)+6+10+20*C+8≤512*n*C
    rw [Nat.mul_add n (20*C) 27,show n*(20*C)=20*(n*C) by ac_rfl,
      show n*27=27*n by ac_rfl,show 512*n*C=512*(n*C) by ac_rfl]
    omega
  have hpoly : 512*n<n^1000 := by
    calc
      _ ≤ n*n := Nat.mul_le_mul_right n (by omega)
      _ < n*n*n := by
        have z : 0<n*n := Nat.mul_pos (by omega) (by omega)
        have h := Nat.mul_lt_mul_of_pos_left (show 1<n by omega) z
        simpa using h
      _ = n^3 := by simp [Nat.pow_succ]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have exp : C≤2^(Stage49.Bounds.symmetric n+1000*Stage48.Bounds.overhead n+1000) := by
    apply Nat.pow_le_pow_right (by decide)
    unfold Stage49.Randomness.digits Stage49.Bounds.symmetric
    omega
  have hw : 1≤(n+b+2)^39 := Nat.pow_pos (by omega)
  have hmul : n^1000≤n^1000*(n+b+2)^39 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n^1000) hw
  exact Nat.lt_of_le_of_lt charge (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hpoly (show 0<C by omega))
    (Nat.le_trans (Nat.mul_le_mul hmul exp) (Stage49.Bounds.clock_capacity hg)))

#print axioms direct_core_bank_count51
#print axioms direct_prefix_capacity51
#print axioms direct_budget51



/-- A small explicit consequence of the already certified clock
capacity. Used only to prove room for the actual tied keys and banks. -/
private theorem direct_poly_room51 {n b : Nat} (hg : Stage49.Bounds.guarded n b) :
    2^19*n^3≤2^n := by
  have hn := hg.1
  have hp : n^3≤n^1000 := Nat.pow_le_pow_right (by omega) (by decide)
  have hw : 1≤(n+b+2)^39 := Nat.pow_pos (by omega)
  have ho : 2^19≤2^(Stage49.Bounds.symmetric n+1000*Stage48.Bounds.overhead n+1000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have cub : 2^19*n^3≤Stage49.Bounds.ticks n := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hp
      (Nat.le_mul_of_pos_right _ hw)) ho) (Stage49.Bounds.clock_capacity hg)
  exact Nat.le_trans cub (by
    unfold Stage49.Bounds.ticks
    exact Nat.pow_le_pow_right (by decide) (by omega))

private theorem direct_target_bound51 {n : Nat} (x : Instance n) : x.t<2^x.bits := by
  have fold : ∀ (xs : List Nat) (a : Nat), a≤xs.foldl max a := by
    intro xs
    induction xs with
    | nil => intro a; exact Nat.le_refl _
    | cons y xs ih =>
      intro a
      exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))
  exact Nat.lt_of_le_of_lt (fold (List.ofFn x.a) x.t)
    (Nat.lt_log2_self (n:=x.maxValue))

/-- Arithmetic for all selected additions, all possible scan pairs and
the half-open target interval, with the actual Ties.Ceiling. No
assumption on support sizes or a particular solution is needed. -/
theorem direct_key_room51 {n N : Nat} {x : Instance n} (ρ : Memory x)
    (hg : Stage49.Bounds.guarded n x.bits) (hN : Stage49.Ties.Ceiling n N)
    (flag : Nat → Nat) :
    let a := Stage49.Ties.transformed x ρ 0 N
    let d := Stage49.RAM.middle n
    (∀ side, side≤1 → ∀ j, j<n → ∀ v∈Stage48.supp (directWeights51 n d side a flag j),
        v+a j<2^wordLength n x.bits) ∧
    (∀ v∈Stage48.supp (directWeights51 n d 0 a flag n),
        ∀ z∈Stage48.supp (directWeights51 n d 1 a flag n),
          v+z<2^wordLength n x.bits) ∧
    Stage49.Ties.scale n N*(x.t+1)<2^wordLength n x.bits := by
  dsimp only
  let a := Stage49.Ties.transformed x ρ 0 N
  let d := Stage49.RAM.middle n
  let K := 2^x.bits*(49*n^2)
  have hn : 1≤n := by have := hg.1; omega
  have poly := direct_poly_room51 hg
  have hK (i : Nat) : a i≤K := ordinary_tied_bound x ρ 0 i hn hN
  have half : n*K≤49*n^3*2^x.bits := by
    apply Nat.le_of_eq
    unfold K
    rw [Nat.pow_succ n 2]
    ac_rfl
  have total : 2*(n*K)≤2^(n+x.bits) := by
    rw [Nat.pow_add]
    calc
      _ ≤ 2*(49*n^3*2^x.bits) := Nat.mul_le_mul_left _ half
      _ = 98*n^3*2^x.bits := by
        rw [show 98=2*49 by decide]; ac_rfl
      _ ≤ (2^19*n^3)*2^x.bits := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide))
      _ ≤ _ := Nat.mul_le_mul_right _ poly
  have word : 2^(n+x.bits)<2^wordLength n x.bits :=
    Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)
  refine ⟨?_,?_,?_⟩
  · intro side _ j hj v hv
    have h := direct_support_sum_le51 n d side a flag K j (fun i _ => hK i) v hv
    have e := Nat.mul_le_mul_right K (show j+1≤n by omega)
    rw [Nat.add_mul,Nat.one_mul] at e
    exact Nat.lt_of_le_of_lt (show v+a j≤2^(n+x.bits) by
      have := hK j; omega) word
  · intro v hv z hz
    have h1 := direct_support_sum_le51 n d 0 a flag K n (fun i _ => hK i) v hv
    have h2 := direct_support_sum_le51 n d 1 a flag K n (fun i _ => hK i) z hz
    exact Nat.lt_of_le_of_lt (by omega) word
  · have hT := ordinary_scale_bound hn hN
    have ht := direct_target_bound51 x
    have hpow : n^2≤n^3 := Nat.pow_le_pow_right hn (by decide)
    apply Nat.lt_of_le_of_lt _ word
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul hT (by omega : x.t+1≤2^x.bits))
      (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left 25 hpow)
        (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 25≤2^19)) poly)))

/-- Actual base is register 101 plus the square of register 63.
The ordinary dictionary ends there. Reserve all eight C-sized
columns after it, and prove the final exclusive address fits. -/
theorem direct_arena_room51 {n b N : Nat}
    (hg : Stage49.Bounds.guarded n b) (hN : Stage49.Ties.Ceiling n N)
    (f : Nat → Nat) (hf : ∀ i, i<2*Stage49.RAM.middle n → f i≤2^b*(49*n^2)) :
    let d := Stage49.RAM.middle n
    let I := Stage49.Ties.dest n
    let A := gatherBase I n (Stage49.Ties.scale n N)
    let H := 1+rawTotal f (2*d)
    let U := Stage51.Composition.«universe» H
    let F := A+4*d+2*2^d+2+U+2*2^d+2+U
    let C := 2^Stage49.Randomness.digits n
    I+n+2*d≤F ∧ F+8*C<2^wordLength n b := by
  dsimp only
  let d := Stage49.RAM.middle n
  let I := Stage49.Ties.dest n
  let A := gatherBase I n (Stage49.Ties.scale n N)
  let H := 1+rawTotal f (2*d)
  let U := Stage51.Composition.«universe» H
  let F := A+4*d+2*2^d+2+U+2*2^d+2+U
  let C := 2^Stage49.Randomness.digits n
  let Z := 2^(2*(n+b))
  have hn : 1024≤n := Nat.le_trans (by decide : 1024≤2^256) hg.1
  have hd : 2*d≤n := Stage49.RAM.middle_le
  have hT : 1≤Stage49.Ties.scale n N := by unfold Stage49.Ties.scale; omega
  have hnT : n≤n*Stage49.Ties.scale n N := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hT
  have before : I+n+2*d≤F := by
    unfold F A gatherBase
    rw [Nat.mul_assoc 38 n (Stage49.Ties.scale n N)]
    omega
  have poly := direct_poly_room51 hg
  have ht := Nat.mul_le_mul_left (38*n) (ordinary_scale_bound (by omega : 1≤n) hN)
  have he : 38*n*(25*n^2)=950*n^3 := by
    rw [Nat.pow_succ n 2,show 950=38*25 from rfl]; ac_rfl
  rw [he] at ht
  have hn3 : n≤n^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=n) (by omega) (by decide : 1≤3)
  have hA : A+4*d≤1082*n^3 := by
    unfold A gatherBase I Stage49.Ties.dest
    omega
  have hA' : A+4*d≤2^n :=
    Nat.le_trans hA (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 1082≤2^19)) poly)
  let X := 2^b*n^3
  have hX : 1≤X := Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by omega))
  have hR : rawTotal f (2*d)≤49*X := by
    calc
      _ ≤ (2*d)*(2^b*(49*n^2)) := rawTotal_le_bound f _ _ hf
      _ ≤ n*(2^b*(49*n^2)) := Nat.mul_le_mul_right _ hd
      _ = 49*X := by unfold X; rw [Nat.pow_succ n 2]; ac_rfl
  have h100 : 100*n^3≤2^n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 100≤2^19)) poly
  have h2H : 2*H≤2^(n+b) := by
    calc
      _ ≤ 100*X := by unfold H; omega
      _ = (100*n^3)*2^b := by unfold X; ac_rfl
      _ ≤ 2^n*2^b := Nat.mul_le_mul_right _ h100
      _ = _ := (Nat.pow_add 2 n b).symm
  have hU : U≤Z := by
    unfold U Z Stage51.Composition.«universe»
    calc
      _ ≤ 2^(n+b)*2^(n+b) := Nat.mul_le_mul h2H h2H
      _ = _ := by rw [←Nat.pow_add]; congr 1 <;> omega
  have nZ : 2^n≤Z := Nat.pow_le_pow_right (by decide) (by omega)
  have dZ : 2^d≤Z := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) nZ
  have hD := (route_dims hn).2
  have cZ : C≤Z := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) nZ
  have oneZ : 1≤Z := Nat.one_le_two_pow
  have aZ := Nat.le_trans hA' nZ
  have hfit : F+8*C≤32*Z := by unfold F; omega
  refine ⟨before,Nat.lt_of_le_of_lt hfit ?_⟩
  unfold Z
  rw [show 32=2^5 by decide,←Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

#print axioms direct_key_room51
#print axioms direct_arena_room51


/-- The tie ceiling is the least qualifying power of two, hence
the one selected by the machine is the one used by the direct event. -/
private theorem direct_ceiling_unique51 {n N M : Nat}
    (hN : Stage49.Ties.Ceiling n N) (hM : Stage49.Ties.Ceiling n M) : N=M := by
  obtain ⟨loN,hiN,k,hk,mk⟩ := hN
  obtain ⟨loM,hiM,l,hl,ml⟩ := hM
  by_cases lt : k<l
  · have c := ml k lt
    omega
  · by_cases lt' : l<k
    · have c := mk l lt'
      omega
    · have eq : k=l := by omega
      rw [hk,hl,eq]

private theorem direct_flag_read51 {m : Mem w} {J : Nat} {bs : List Bool}
    (h : Stage49.Randomness.holds m J bs) (i : Nat) (hi : i<bs.length) :
    (m (J+i)).toNat=(bs.getD i false).toNat := by
  induction bs generalizing J i with
  | nil => simp at hi
  | cons b bs ih =>
    change (m J).toNat=b.toNat ∧ Stage49.Randomness.holds m (J+1) bs at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hlt : i<bs.length := by simpa using hi
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih h.2 i hlt

/-- Execute the actual fixed direct arm, from the original sealed memory,
on every tape whose actual tied-core counts choose that arm.
The only continuation parameter is the literal alias instruction list.
There is no assumed accepting execution, fabricated support bank,
extra memory-size hypothesis or enlarged clock. -/
theorem direct_found51 {n : Nat} {x : Instance n}
    (alias : List Instr) (ρ m : Memory x)
    (hg : Stage49.Bounds.guarded n x.bits) (hy : x.yes)
    (hs : Seal x m (Stage49.Bounds.ticks n)) (hc : Copied x m)
    (N0 : Nat) (hN0 : Stage49.Ties.Ceiling n N0)
    (event : let d := Stage49.RAM.middle n
      let a := Stage49.Ties.transformed x ρ 0 N0
      let flag := fun i => ((Stage49.Randomness.splitMask ρ (2*d) d n).getD i false).toNat
      directCriterion n d (max (Stage48.width (directWeights51 n d 0 a flag (2*d)))
        (Stage48.width (directWeights51 n d 1 a flag (2*d))))) :
    Found (Stage50.Path.source (directRoutedMiddle alias)) x m ρ := by
  let d := Stage49.RAM.middle n
  let I := Stage49.Ties.dest n
  let direct := directBuildCode 328
  let tail := routeCode 248 (328+direct.length) ++ (direct ++ alias)
  let mid := routedMiddle direct alias
  let P := Stage50.Path.source mid
  change Found P x m ρ
  let pre := Stage50.Opening.first ++ ordinaryLead
  let allpre := Stage50.Opening.first ++ mid
  let after := alias ++ (Stage50.Endgame.setup ++
    (Stage50.Emit.code (allpre.length+10) ++
      Stage50.Find.code ((allpre ++ Stage50.Endgame.setup) ++
        Stage50.Emit.code (allpre.length+10)).length))
  let rest := direct ++ after
  have plen : pre.length=248 := rfl
  have form : P=pre ++ (routeCode pre.length (328+direct.length) ++ rest) := by
    rw [plen]
    simp only [P,Stage50.Path.source,Stage50.Endgame.full,Stage50.Find.body,
      rest,after,allpre,mid,pre,routedMiddle,List.append_assoc]
  obtain ⟨j,hj,N,z,u,v,l1,l2,k,hk,hready,tj,tg,tk,whole,sv,ar1,ar2,hl,hr,
    bk1,bk2,nd1,nd2,mem1,mem2,g97,g98,g99,g100,g101,g102,dd1,dd2,rad,fac,f7,f15,streams⟩ :=
    opening_gather_ordinary tail ρ m hg hs hc
  have eqN : N0=N := direct_ceiling_unique51 hN0 hready.ceiling
  subst N0
  let T := Stage49.Ties.scale n N
  let A := gatherBase I n T
  let H := 1+rawTotal (fun k => (u (A+k)).toNat) (2*d)
  let U := Stage51.Composition.«universe» H
  let F := A+4*d+2*2^d+2+U+2*2^d+2+U
  let C := 2^Stage49.Randomness.digits n
  let a := Stage49.Ties.transformed x ρ 0 N
  let bs := Stage49.Randomness.splitMask ρ (2*d) d n
  let xs := pairFlags z I bs
  let flag := fun i => (bs.getD i false).toNat
  have hd : 2*d≤n := Stage49.RAM.middle_le
  have hI : 128≤I := by unfold I Stage49.Ties.dest; have := hs.hn; omega
  have hn : 1024≤n := Nat.le_trans (by decide : 1024≤2^256) hg.1
  have hA : 128≤A := by unfold A gatherBase; omega
  have hlenBs : bs.length=2*d := by simpa only [bs,d,Nat.zero_add] using hready.length
  have hlen : xs.length=2*d := by unfold xs; rw [pairFlags_length,hlenBs]
  have hmask : Stage49.Randomness.holds z (I+n) bs := by
    simpa only [Stage49.RAM.flags,Nat.zero_add] using hready.mask
  have input (i : Nat) (hi : i<n) : (z (I+i)).toNat=a i :=
    hready.tied i hi
  have flagRead (i : Nat) (hi : i<2*d) : (z (I+n+i)).toNat=flag i :=
    direct_flag_read51 hmask i (by rw [hlenBs]; exact hi)
  have flags01 (i : Nat) (_ : i<2*d) : flag i≤1 := by
    unfold flag
    cases bs.getD i false <;> decide
  have hx (i : Nat) (q : Bool × BitVec (wordLength n x.bits)) (hq : xs[i]?=some q) :
      a i=q.2.toNat ∧ flag i=q.1.toNat := by
    have hi := (List.getElem?_eq_some_iff.mp hq).choose
    have hlt : i<2*d := by rw [←hlen]; exact hi
    have rd := pairFlags_read z I (I+n) bs hmask i q hq
    exact ⟨(input i (by omega)).symm.trans (congrArg BitVec.toNat rd.1),
      (flagRead i hlt).symm.trans rd.2⟩
  have count1 : Stage48.width (directWeights51 n d 0 a flag (2*d))=l1.length := by
    apply direct_core_bank_count51 (b:=true) (xs:=xs) (f:=fun j => (v (A+j)).toNat)
      (Stage50.Lifted.bias H) hlen hl _ _ nd1 mem1
    · intro i q hq
      obtain ⟨hv,hf⟩ := hx i q hq
      refine ⟨hv,?_⟩
      rw [hf]
      cases q.1 <;> decide
    · intro i q hq
      exact congrArg BitVec.toNat (ar1 i q hq)
  have count2 : Stage48.width (directWeights51 n d 1 a flag (2*d))=l2.length := by
    apply direct_core_bank_count51 (b:=false) (xs:=xs) (f:=fun j => (v (A+d+j)).toNat)
      (Stage50.Lifted.bias H) hlen hr _ _ nd2 mem2
    · intro i q hq
      obtain ⟨hv,hf⟩ := hx i q hq
      refine ⟨hv,?_⟩
      rw [hf]
      cases q.1 <;> decide
    · intro i q hq
      exact congrArg BitVec.toNat (ar2 i q hq)
  have route : directCriterion n d (max l1.length l2.length) := by
    change directCriterion n d (max (Stage48.width (directWeights51 n d 0 a flag (2*d)))
        (Stage48.width (directWeights51 n d 1 a flag (2*d)))) at event
    rwa [count1,count2] at event
  obtain ⟨hdh,hD⟩ := route_dims hn
  obtain ⟨cap,exp⟩ := route_scalar_room (b:=x.bits) hn
  obtain ⟨hp1,hs1⟩ := support_count_bound (fun j => (v (A+j)).toNat) d
    (Stage50.Lifted.bias H) l1 nd1 mem1
  obtain ⟨hp2,hs2⟩ := support_count_bound (fun j => (v (A+d+j)).toNat) d
    (Stage50.Lifted.bias H) l2 nd2 mem2
  have hp : 0<max l1.length l2.length := by omega
  have hmax : max l1.length l2.length≤2^d := Nat.max_le.mpr ⟨hs1,hs2⟩
  obtain ⟨rr,hrr,out,tr,om,orr,oc,oo,oz,fr⟩ :=
    route_outputs sv.len dd1 g99 g102 hp hmax hdh hD cap exp pre rest ρ (n+2*d)
  rw [←form,plen,if_pos route] at tr
  have final := whole.join tr
  have high (i : Nat) (hi : 127≤i) : out i=v i :=
    fr i (Or.inr (by omega)) (by omega) (by omega)
  have low (i : Nat) (hi : i<69) : out i=v i :=
    fr i (Or.inl hi) (by omega) (by omega)
  -- Recover the gathered memory at PC88, by determinism of the SAME trace.
  have gform : P=Stage50.Opening.first ++ (gatherSetup ++ (gatherCode 76 ++
      (ordinaryMiddle 88 ++ (routeCode 248 (328+direct.length) ++ rest)))) := by
    rw [form,plen]
    simp only [pre,ordinaryLead,List.append_assoc]
  have ge : GatherSetupAt P 57 := by
    intro i hi
    rw [gform]
    exact fixed_loc _ _ _ 57 i rfl hi
  have gl : GatherAt P 76 := by
    intro i hi
    have eq : P=(Stage50.Opening.first ++ gatherSetup) ++ (gatherCode 76 ++
        (ordinaryMiddle 88 ++ (routeCode 248 (328+direct.length) ++ rest))) := by
      rw [gform]; simp only [List.append_assoc]
    rw [eq]
    exact fixed_loc _ _ _ 76 i rfl hi
  obtain ⟨dpos,groom⟩ := ready_gather_conditions hg hready.ceiling
  have sz := traced_keeps_seal tj hs
  obtain ⟨ug,tug,ag1,ag2,hg1,hg2,_⟩ :=
    ready_gather_framed hready sz groom dpos ge gl (n+2*d)
  have eu : u=ug := by
    have eq := Outcome.running.inj (tg.1.symm.trans tug.1)
    exact congrArg Config.mem eq
  rw [←eu] at ag1 ag2
  let K := 2^x.bits*(49*n^2)
  have bz (i : Nat) (hi : i<bs.length) : (z (I+i)).toNat≤K := by
    rw [input i (by omega)]
    exact ordinary_tied_bound x ρ 0 i (by omega) hready.ceiling
  have bx : ∀ q∈xs, q.2.toNat≤K := pairFlags_bounded z I K bs bz
  have ba := selectCore_bounded true xs K bx
  have bb := selectCore_bounded false xs K bx
  have raw (i : Nat) (hi : i<2*d) : (u (A+i)).toNat≤K := by
    by_cases h : i<d
    · exact arr_bounded ag1 ba i (by rw [hl]; exact h)
    · have h' := arr_bounded ag2 bb (i-d) (by rw [hr]; omega)
      rwa [show A+d+(i-d)=A+i by omega] at h'
  obtain ⟨before,room⟩ := direct_arena_room51 hg hready.ceiling
    (fun i => (u (A+i)).toNat) raw
  obtain ⟨sumFit,pairFit,targetRoom⟩ := direct_key_room51 ρ hg hready.ceiling flag
  have capAll : ∀ side, side≤1 → ∀ j, j≤n →
      Stage48.width (directWeights51 n d side a flag j)≤C := by
    intro side hside j hj
    have cr : Stage48.width (directWeights51 n d side a flag (2*d))≤max l1.length l2.length := by
      rcases (by omega : side=0 ∨ side=1) with h|h
      · rw [h,count1]; exact Nat.le_max_left _ _
      · rw [h,count2]; exact Nat.le_max_right _ _
    exact direct_prefix_capacity51 n d side _ a flag hd hside cr route j hj
  have boundary : (out 127).toNat=I := by
    rw [high 127 (by omega),sv.boundary]
    unfold I Stage49.Ties.dest; omega
  have count : (out 126).toNat=n := by
    rw [fr 126 (Or.inr (by decide)) (by decide) (by decide)]; exact sv.len
  have core : (out 123).toNat=d := by
    rw [fr 123 (Or.inr (by decide)) (by decide) (by decide)]; exact dd1
  have base : (out 63).toNat*(out 63).toNat+(out 101).toNat=F := by
    rw [low 63 (by decide),rad,fr 101 (Or.inr (by decide)) (by decide) (by decide),g101]
    change (2*H)*(2*H)+(A+4*d+2*2^d+2+U+2*2^d+2)=F
    unfold F U Stage51.Composition.«universe»
    omega
  have weights (i : Nat) (hi : i<n) : (out (I+i)).toNat=a i := by
    rw [high _ (by omega),streams i (by omega)]
    exact input i hi
  have flags (i : Nat) (hi : i<2*d) : (out (I+n+i)).toNat=flag i := by
    rw [high _ (by omega),show I+n+i=I+(n+i) by omega,streams (n+i) (by omega),
      ←Nat.add_assoc]
    exact flagRead i hi
  have factor : (out 7).toNat=T := by rw [low 7 (by decide)]; exact fac
  have target : (out 15).toNat=T*x.t := by
    rw [low 15 (by decide),f15]
    simpa only [Nat.mul_comm] using hready.firstTarget
  -- Exact program offsets; no caller-provided code-placement predicates.
  let directPre := pre ++ routeCode 248 (328+direct.length)
  have place : P=directPre ++ (directBuildPrefix 328 ++
      (directScanCode 423 437 443 ++ (directBuildSuffix ++ after))) := by
    rw [form,plen]
    simp only [directPre,rest,direct,directBuildCode,List.append_assoc]
  have e : DirectBuildAt P 328 := by
    intro i hi
    rw [place]
    exact fixed_loc directPre _ _ 328 i rfl hi
  have scan : DirectScanAt P (328+95) (328+109) (328+115) := by
    intro i hi
    have eq : P=(directPre++directBuildPrefix 328) ++
        (directScanCode 423 437 443 ++ (directBuildSuffix ++ after)) := by
      rw [place]; simp only [List.append_assoc]
    rw [eq]
    exact fixed_loc _ _ _ 423 i rfl hi
  have finish : DirectFinishAt P (328+109) := by
    intro i hi
    have eq : P=(directPre++directBuildPrefix 328++directScanCode 423 437 443) ++
        (directBuildSuffix ++ after) := by
      rw [place]; simp only [List.append_assoc]
    rw [eq]
    exact fixed_loc _ _ _ 437 i rfl hi
  have budget := direct_budget51 hg (j:=j+(19+24*d)+k+rr) (by omega)
  exact direct_found_from_route_state51 hg hy (by have := hready.ceiling.1; omega)
    hI before hd (Nat.pow_pos (by decide)) room boundary count core oc base oo oz
    weights flags flags01 capAll sumFit pairFit factor target targetRoom final e scan finish budget

#print axioms direct_found51

end Stage51.Composition
