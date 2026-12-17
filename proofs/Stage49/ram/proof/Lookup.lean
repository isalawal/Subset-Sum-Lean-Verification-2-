import Submission.ExecutionBridge

/-! A relocatable real RAM binary lookup, usable on subranges and ties. -/
namespace Stage49.Lookup
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def code (k : Nat) : List Instr :=
  [.one 4, .sub 5 4 4,
   .blt 0 1 (k+4), .blt 5 4 (k+13),
   .add 6 0 1, .shr 6 6 4, .add 7 2 6, .load 7 7,
   .blt 7 3 (k+11),
   .add 1 6 5, .blt 5 4 (k+2),
   .add 0 6 4, .blt 5 4 (k+2)]

def prog (pre tail : List Instr) := pre ++ (code pre.length ++ tail)

variable {w : Nat} (pre tail : List Instr) (ρ : Nat → BitVec w) (r : Nat)
abbrev Mem (w : Nat) := Nat → BitVec w

private theorem fetch (i : Nat) (h : i < 13) :
    (prog pre tail).getD (pre.length+i) .reject = (code pre.length).getD i .reject := by
  simp only [prog,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i < (code pre.length).length from h)]

private theorem pc0 : (prog pre tail).getD (pre.length+0) .reject =
    .one 4 := fetch pre tail 0 (by decide)
private theorem pc1 : (prog pre tail).getD (pre.length+1) .reject =
    .sub 5 4 4 := fetch pre tail 1 (by decide)
private theorem pc2 : (prog pre tail).getD (pre.length+2) .reject =
    .blt 0 1 (pre.length+4) := fetch pre tail 2 (by decide)
private theorem pc3 : (prog pre tail).getD (pre.length+3) .reject =
    .blt 5 4 (pre.length+13) := fetch pre tail 3 (by decide)
private theorem pc4 : (prog pre tail).getD (pre.length+4) .reject =
    .add 6 0 1 := fetch pre tail 4 (by decide)
private theorem pc5 : (prog pre tail).getD (pre.length+5) .reject =
    .shr 6 6 4 := fetch pre tail 5 (by decide)
private theorem pc6 : (prog pre tail).getD (pre.length+6) .reject =
    .add 7 2 6 := fetch pre tail 6 (by decide)
private theorem pc7 : (prog pre tail).getD (pre.length+7) .reject =
    .load 7 7 := fetch pre tail 7 (by decide)
private theorem pc8 : (prog pre tail).getD (pre.length+8) .reject =
    .blt 7 3 (pre.length+11) := fetch pre tail 8 (by decide)
private theorem pc9 : (prog pre tail).getD (pre.length+9) .reject =
    .add 1 6 5 := fetch pre tail 9 (by decide)
private theorem pc10 : (prog pre tail).getD (pre.length+10) .reject =
    .blt 5 4 (pre.length+2) := fetch pre tail 10 (by decide)
private theorem pc11 : (prog pre tail).getD (pre.length+11) .reject =
    .add 0 6 4 := fetch pre tail 11 (by decide)
private theorem pc12 : (prog pre tail).getD (pre.length+12) .reject =
    .blt 5 4 (pre.length+2) := fetch pre tail 12 (by decide)

def put (m : Mem w) (a : Nat) (v : BitVec w) : Mem w := fun i => if i=a then v else m i
def mid (m : Mem w) := (m 0 + m 1) >>> m 4
def value (m : Mem w) := m (m 2 + mid m).toNat
def updates (m : Mem w) :=
  put (put (put (put m 6 (m 0+m 1)) 6 (mid m)) 7 (m 2+mid m)) 7 (value m)
def iter (m : Mem w) :=
  if (value m).toNat < (m 3).toNat then put (updates m) 0 (mid m+m 4)
  else put (updates m) 1 (mid m+m 5)

private theorem start (m : Mem w) :
    drive (prog pre tail) ρ 2 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+2,r,put (put m 4 1) 5 0⟩ := by
  have i0 := pc0 pre tail
  simp only [Nat.add_zero] at i0
  simp +decide only [drive,tick,i0,pc1,BitVec.sub_self,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
  rfl

private theorem exit (m : Mem w) (h : ¬(m 0).toNat < (m 1).toNat)
    (ho : (m 5).toNat < (m 4).toNat) :
    drive (prog pre tail) ρ 2 ⟨pre.length+2,r,m⟩ =
      .running ⟨pre.length+13,r,m⟩ := by
  simp only [drive,tick,pc2,pc3,BitVec.lt_def,h,ho,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]

private theorem advance (m : Mem w) (h : (m 0).toNat < (m 1).toNat)
    (ho : (m 5).toNat < (m 4).toNat) (ha : 8 ≤ (m 2+mid m).toNat) :
    drive (prog pre tail) ρ 8 ⟨pre.length+2,r,m⟩ =
      .running ⟨pre.length+2,r,iter m⟩ := by
  unfold mid at ha
  have h6 : (m 2+(m 0+m 1) >>> m 4).toNat ≠ 6 := by omega
  have h7 : (m 2+(m 0+m 1) >>> m 4).toNat ≠ 7 := by omega
  by_cases hx : (value m).toNat < (m 3).toNat <;>
    unfold value mid at hx <;>
    simp +decide only [drive,tick,pc2,pc4,pc5,pc6,pc7,pc8,pc9,pc10,pc11,pc12,iter,value,mid,
      BitVec.lt_def,h,ho,h6,h7,hx,↓reduceIte,Nat.add_assoc,Nat.reduceAdd] <;> rfl

theorem seq (P : List Instr) {k t : Nat} {x y z : Config w}
    (ha : drive P ρ k x = .running y) (hb : drive P ρ t y = .running z) :
    drive P ρ (k+t) x = .running z := by
  induction k generalizing x with
  | zero => simp [drive] at ha; subst x; simpa using hb
  | succ k ih =>
    rw [Nat.succ_add, drive]
    rw [drive] at ha
    cases h : tick P ρ x <;> simp only [h] at ha ⊢
    · exact ih ha
    · contradiction

structure Table (w : Nat) where
  base : Nat
  count : Nat
  key : Nat
  row : Nat → Nat
  first : 8 ≤ base
  room : base+count ≤ 2^w
  double : count+count < 2^w
  order : ∀ i j, i ≤ j → j < count → row i ≤ row j

structure Rep (a : Table w) (lo hi : Nat) (m : Mem w) : Prop where
  left : (m 0).toNat = lo
  right : (m 1).toNat = hi
  ptr : (m 2).toNat = a.base
  search : (m 3).toNat = a.key
  one : (m 4).toNat = 1
  zero : (m 5).toNat = 0
  data : ∀ i, i < a.count → (m (a.base+i)).toNat = a.row i

def Lower (a : Table w) (lo hi i : Nat) : Prop :=
  lo ≤ i ∧ i ≤ hi ∧
  (∀ j, lo ≤ j → j < i → a.row j < a.key) ∧
  (∀ j, i ≤ j → j < hi → a.key ≤ a.row j)

private theorem step {a : Table w} {lo hi : Nat} (m : Mem w) (h : Rep a lo hi m)
    (hl : lo < hi) (hh : hi ≤ a.count) :
    drive (prog pre tail) ρ 8 ⟨pre.length+2,r,m⟩ = .running ⟨pre.length+2,r,iter m⟩ ∧
    (∀ x ≥ 8, iter m x = m x) ∧
    let j := (lo+hi)/2
    if a.row j < a.key then Rep a (j+1) hi (iter m) else Rep a lo j (iter m) := by
  let j := (lo+hi)/2
  have hj : j < a.count := by unfold j; omega
  have hm : (mid m).toNat = j := by
    change ((m 0+m 1) >>> (m 4).toNat).toNat = _
    have := a.double
    rw [BitVec.toNat_ushiftRight,h.one,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_add,h.left,h.right,Nat.mod_eq_of_lt (by omega)]
  have ha : (m 2+mid m).toNat = a.base+j := by
    have := a.room
    rw [BitVec.toNat_add,h.ptr,hm,Nat.mod_eq_of_lt (by omega)]
  have hv : (value m).toNat = a.row j := by rw [value,ha,h.data j hj]
  have hb := a.first
  have frame (x : Nat) (hx : 8 ≤ x) : iter m x = m x := by
    simp only [iter,updates]
    split <;> simp only [put,ite_eq_right (show x ≠ 0 by omega),
      ite_eq_right (show x ≠ 1 by omega),ite_eq_right (show x ≠ 6 by omega),
      ite_eq_right (show x ≠ 7 by omega)]
  refine ⟨advance pre tail ρ r m (by rwa [h.left,h.right]) (by rw [h.zero,h.one]; decide)
      (by omega),frame,?_⟩
  have data (i : Nat) (hi : i < a.count) : (iter m (a.base+i)).toNat = a.row i := by
    rw [frame _ (by omega),h.data i hi]
  dsimp only
  by_cases hx : a.row j < a.key
  · rw [ite_eq_left hx]
    unfold iter at *
    rw [hv,h.search,ite_eq_left hx] at data ⊢
    refine ⟨?_,h.right,h.ptr,h.search,h.one,h.zero,data⟩
    change (mid m+m 4).toNat = _
    have := a.double
    rw [BitVec.toNat_add,hm,h.one,Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hx]
    unfold iter at *
    rw [hv,h.search,ite_eq_right hx] at data ⊢
    refine ⟨h.left,?_,h.ptr,h.search,h.one,h.zero,data⟩
    change (mid m+m 5).toNat = _
    have := a.double
    rw [BitVec.toNat_add,hm,h.zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]

private theorem loop (a : Table w) (k lo hi : Nat) (m : Mem w)
    (hk : hi-lo < 2^k) (hl : lo ≤ hi) (hh : hi ≤ a.count) (h : Rep a lo hi m) :
    ∃ i t out, t ≤ 8*k+2 ∧ Lower a lo hi i ∧ Rep a i i out ∧
    (∀ x ≥ 8, out x = m x) ∧
    drive (prog pre tail) ρ t ⟨pre.length+2,r,m⟩ = .running ⟨pre.length+13,r,out⟩ := by
  induction k generalizing lo hi m with
  | zero =>
    rw [Nat.pow_zero] at hk
    have he : hi=lo := by omega
    subst hi
    exact ⟨lo,2,m,by decide,⟨hl,hl,by intros; omega,by intros; omega⟩,h,fun _ _ => rfl,
      exit pre tail ρ r m (by rw [h.left,h.right]; omega) (by rw [h.zero,h.one]; decide)⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hk
    by_cases he : hi=lo
    · subst hi
      exact ⟨lo,2,m,by omega,⟨hl,hl,by intros; omega,by intros; omega⟩,h,fun _ _ => rfl,
        exit pre tail ρ r m (by rw [h.left,h.right]; omega) (by rw [h.zero,h.one]; decide)⟩
    obtain ⟨hd,hf,hr⟩ := step pre tail ρ r m h (by omega) hh
    dsimp only at hr
    split at hr
    next ht =>
      obtain ⟨i,t,out,hc,⟨hu,hv,hp,hq⟩,hr',hf',hd'⟩ :=
        ih _ _ _ (by omega) (by omega) hh hr
      refine ⟨i,8+t,out,by omega,⟨by omega,hv,?_,hq⟩,hr',
        fun x hx => (hf' x hx).trans (hf x hx),seq ρ _ hd hd'⟩
      intro j _ hj
      by_cases hb : (lo+hi)/2 < j
      · exact hp j hb hj
      · exact Nat.lt_of_le_of_lt (a.order j _ (by omega) (by omega)) ht
    next ht =>
      obtain ⟨i,t,out,hc,⟨hu,hv,hp,hq⟩,hr',hf',hd'⟩ :=
        ih _ _ _ (by omega) (by omega) (by omega) hr
      refine ⟨i,8+t,out,by omega,⟨hu,by omega,hp,?_⟩,hr',
        fun x hx => (hf' x hx).trans (hf x hx),seq ρ _ hd hd'⟩
      intro j hj hj'
      by_cases hb : j < (lo+hi)/2
      · exact hq j hj hb
      · exact Nat.le_trans (Nat.le_of_not_gt ht) (a.order _ j (by omega) (by omega))

structure Ready (a : Table w) (lo hi : Nat) (m : Mem w) : Prop where
  left : (m 0).toNat = lo
  right : (m 1).toNat = hi
  ptr : (m 2).toNat = a.base
  search : (m 3).toNat = a.key
  data : ∀ i, i < a.count → (m (a.base+i)).toNat = a.row i

/-- The one-past-range result is allowed. No read of that endpoint occurs. -/
theorem lookup_drive (a : Table w) (k lo hi : Nat) (m : Mem w)
    (hk : hi-lo < 2^k) (hl : lo ≤ hi) (hh : hi ≤ a.count) (h : Ready a lo hi m) :
    ∃ i t out, t ≤ 8*k+4 ∧ Lower a lo hi i ∧ Rep a i i out ∧
    (∀ x ≥ 8, out x = m x) ∧
    drive (prog pre tail) ρ t ⟨pre.length,r,m⟩ = .running ⟨pre.length+13,r,out⟩ := by
  let m' := put (put m 4 1) 5 0
  have hw : 0 < w := by
    have h0 := a.first
    have h1 := a.room
    by_cases he : w=0
    · subst w; rw [Nat.pow_zero] at h1; omega
    · omega
  have hf (x : Nat) (hx : 8 ≤ x) : m' x = m x := by
    simp only [m',put,ite_eq_right (show x ≠ 4 by omega),ite_eq_right (show x ≠ 5 by omega)]
  have h' : Rep a lo hi m' := by
    refine ⟨h.left,h.right,h.ptr,h.search,BitVec.toNat_one hw,rfl,?_⟩
    intro i hi'
    have := a.first
    rw [hf _ (by omega),h.data i hi']
  obtain ⟨i,t,out,hc,ha,hr,hf',hd⟩ := loop pre tail ρ r a k lo hi m' hk hl hh h'
  exact ⟨i,2+t,out,by omega,ha,hr,fun x hx => (hf' x hx).trans (hf x hx),
    seq ρ _ (start pre tail ρ r m) hd⟩

theorem lookup_exec (a : Table w) (k lo hi : Nat) (m : Mem w)
    (hk : hi-lo < 2^k) (hl : lo ≤ hi) (hh : hi ≤ a.count) (h : Ready a lo hi m) :
    ∃ i t out, t ≤ 8*k+4 ∧ Lower a lo hi i ∧ Rep a i i out ∧
    (∀ x ≥ 8, out x = m x) ∧
    ∀ u, exec (prog pre tail) ρ (t+u) pre.length r m =
      exec (prog pre tail) ρ u (pre.length+13) r out := by
  obtain ⟨i,t,out,hc,ha,hr,hf,hd⟩ := lookup_drive pre tail ρ r a k lo hi m hk hl hh h
  refine ⟨i,t,out,hc,ha,hr,hf,fun u => ?_⟩
  exact (exec_split _ ρ t u ⟨pre.length,r,m⟩).trans (by rw [hd])

theorem Lower.exact {a : Table w} {lo hi i : Nat} (h : Lower a lo hi i)
    (hh : hi ≤ a.count) :
    (∃ j, lo ≤ j ∧ j < hi ∧ a.row j = a.key) ↔ i < hi ∧ a.row i = a.key := by
  obtain ⟨hl,hu,hp,hq⟩ := h
  constructor
  · rintro ⟨j,hj,hj',he⟩
    have hi' : i ≤ j := by
      by_cases hz : j < i
      · have := hp j hj hz; omega
      · omega
    have := a.order i j hi' (by omega)
    have := hq i (by omega) (by omega)
    omega
  · rintro ⟨ht,hk⟩
    exact ⟨i,hl,ht,hk⟩

/-- Binary rank search: query index+1 on cumulative counts, first stop above index. -/
theorem Lower.rank {a : Table w} {i rank : Nat} (h : Lower a 0 a.count i)
    (hk : a.key = rank+1) (hz : ∃ j, j < a.count ∧ rank < a.row j) :
    i < a.count ∧ rank < a.row i ∧ ∀ j < i, a.row j ≤ rank := by
  obtain ⟨j,hj,hj'⟩ := hz
  obtain ⟨_,_,hp,hq⟩ := h
  have h1 : i < a.count := by
    by_cases h2 : j < i
    · have := hp j (by omega) h2; omega
    · omega
  have := hq i (by omega) h1
  exact ⟨h1,by omega,fun k he => by have := hp k (by omega) he; omega⟩

#print axioms lookup_drive
#print axioms lookup_exec
#print axioms Lower.exact
#print axioms Lower.rank
end Stage49.Lookup
