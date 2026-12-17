import DirectArms51

/-! Whole shifted-merge traversal, reusing the exact verified/candidate
    physical arms, not a new program. The schedule is a proof object, not
    a data structure constructed or stored by the RAM. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

abbrev IndexedRow (w : Nat) := Nat × BitVec w

def MergeStable (a : Nat) : Prop :=
  a≠105 ∧ a≠106 ∧ a≠108 ∧ a≠112 ∧ a≠113 ∧ a≠114 ∧ a≠115 ∧ a≠116

def MergeWrite (m u : Mem w) (B C k : Nat) : Prop :=
  ∀ a, MergeStable a → a≠B+k → a≠B+C+k → u a=m a

structure MergeFixed (m : Mem w) (f : Nat → Nat) (g : Nat → BitVec w)
    (A B C L x : Nat) (bit : BitVec w) : Prop where
  srcSafe : 128 ≤ A
  dstSafe : 128 ≤ B
  sourceRoom : A+2*C < 2^w
  destRoom : B+2*C < 2^w
  separate : A+2*C ≤ B ∨ B+2*C ≤ A
  size : L ≤ C
  fence : (m 127).toNat ≤ B
  finish : (m 107).toNat = A+L
  shift : (m 109).toNat = x
  marker : m 110 = bit
  stride : (m 111).toNat = C
  capacity : (m 117).toNat = B+C
  one : (m 82).toNat = 1
  zero : (m 83).toNat = 0
  key : ∀ i, i < L → (m (A+i)).toNat = f i
  mask : ∀ i, i < L → m (A+C+i) = g i
  fit : ∀ i, i < L → f i+x < 2^w

structure MergePosition (m : Mem w) (f : Nat → Nat) (g : Nat → BitVec w)
    (A B C L x : Nat) (bit : BitVec w) (i j k : Nat) : Prop where
  fixed : MergeFixed m f g A B C L x bit
  left : (m 105).toNat = A+i
  right : (m 106).toNat = A+j
  dest : (m 108).toNat = B+k
  ibound : i ≤ L
  jbound : j ≤ L
  kbound : k ≤ C

theorem MergeFixed.keep {u : Mem w} {f : Nat → Nat} {g : Nat → BitVec w}
    {A B C L x k : Nat} {bit : BitVec w}
    (h : MergeFixed m f g A B C L x bit) (hk : k<C) (fr : MergeWrite m u B C k) :
    MergeFixed u f g A B C L x bit := by
  have hA := h.srcSafe
  have hB := h.dstSafe
  have hL := h.size
  have hd := h.separate
  have reg (a : Nat) (ha : a<128) (hs : MergeStable a) : u a=m a :=
    fr a hs (by omega) (by omega)
  have src (a : Nat) (ha : A≤a) (hb : a<A+2*C) : u a=m a :=
    fr a (by unfold MergeStable; omega) (by omega) (by omega)
  refine ⟨hA,hB,h.sourceRoom,h.destRoom,hd,hL,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.fit⟩
  · rw [reg 127 (by decide) (by unfold MergeStable; decide)]; exact h.fence
  · rw [reg 107 (by decide) (by unfold MergeStable; decide)]; exact h.finish
  · rw [reg 109 (by decide) (by unfold MergeStable; decide)]; exact h.shift
  · rw [reg 110 (by decide) (by unfold MergeStable; decide)]; exact h.marker
  · rw [reg 111 (by decide) (by unfold MergeStable; decide)]; exact h.stride
  · rw [reg 117 (by decide) (by unfold MergeStable; decide)]; exact h.capacity
  · rw [reg 82 (by decide) (by unfold MergeStable; decide)]; exact h.one
  · rw [reg 83 (by decide) (by unfold MergeStable; decide)]; exact h.zero
  · intro i hi; rw [src (A+i) (by omega) (by omega)]; exact h.key i hi
  · intro i hi; rw [src (A+C+i) (by omega) (by omega)]; exact h.mask i hi

theorem MergeWrite.trans {u v : Mem w} {B C k : Nat}
    (a : MergeWrite m u B C k) (b : MergeWrite u v B C k) :
    MergeWrite m v B C k := fun z h1 h2 h3 => (b z h1 h2 h3).trans (a z h1 h2 h3)

theorem direct_merge_left_row {f : Nat → Nat} {g : Nat → BitVec w}
    {A B C L x i j k : Nat} {bit : BitVec w}
    (h : MergePosition m f g A B C L x bit i j k) (active : i<L) (hk : k<C)
    (e : DirectBuildAt P p) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+54,r,m⟩ 11 ⟨p+43,r,u⟩ ∧
      MergePosition u f g A B C L x bit (i+1) j (k+1) ∧
      (u (B+k)).toNat = f i ∧ u (B+C+k) = (g i) ∧ MergeWrite m u B C k := by
  have hA := h.fixed.srcSafe
  have hB := h.fixed.dstSafe
  have hL := h.fixed.size
  have ha := h.fixed.sourceRoom
  have hb := h.fixed.destRoom
  have hi := h.ibound
  have hj := h.jbound
  obtain ⟨v,tv,key,mask,ptr,fv⟩ := direct_take_left (m:=m) (ρ:=ρ)
    (a:=A+i) (C:=C) (by omega) (by omega) h.left h.fixed.stride h.fixed.one h.fixed.zero (by omega) e r
  have kv : (v 112).toNat = f i := by rw [key]; exact h.fixed.key i active
  have mv : v 115 = g i := by rw [mask,show A+i+C=A+C+i by omega]; exact h.fixed.mask i active
  have before : MergeWrite m v B C k := by
    intro a hs _ _
    exact fv a (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind)
      (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind)
  have vf := h.fixed.keep hk before
  have vd : (v 108).toNat = B+k := by rw [fv 108 (by decide) (by decide) (by decide) (by decide)]; exact h.dest
  have vo : (v 106).toNat = A+j := by rw [fv 106 (by decide) (by decide) (by decide) (by decide)]; exact h.right
  obtain ⟨u,tu,ku,mu,up,fu⟩ := direct_merge_emit (m:=v) (ρ:=ρ) (B:=B) (C:=C) (k:=k)
    hB hk vf.fence hb vd vf.capacity vf.stride vf.one vf.zero e r
  have after : MergeWrite v u B C k := by
    intro a hs h1 h2
    exact fu a (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind) h1 h2
  have uf := vf.keep hk after
  have uleft : (u 105).toNat = A+(i+1) := by
    rw [fu 105 (by decide) (by decide) (by omega) (by omega)]
    omega
  have uright : (u 106).toNat = A+j := by
    rw [fu 106 (by decide) (by decide) (by omega) (by omega)]
    exact vo
  refine ⟨u,tv.join tu,⟨uf,uleft,uright,up,by omega,by omega,by omega⟩,?_,?_,before.trans after⟩
  · rw [ku,kv]
  · exact mu.trans mv

theorem direct_merge_right_row {f : Nat → Nat} {g : Nat → BitVec w}
    {A B C L x i j k : Nat} {bit : BitVec w}
    (h : MergePosition m f g A B C L x bit i j k) (active : j<L) (hk : k<C)
    (e : DirectBuildAt P p) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+59,r,m⟩ 12 ⟨p+43,r,u⟩ ∧
      MergePosition u f g A B C L x bit i (j+1) (k+1) ∧
      (u (B+k)).toNat = f j+x ∧ u (B+C+k) = (g j ||| bit) ∧ MergeWrite m u B C k := by
  have hA := h.fixed.srcSafe
  have hB := h.fixed.dstSafe
  have hL := h.fixed.size
  have ha := h.fixed.sourceRoom
  have hb := h.fixed.destRoom
  have hi := h.ibound
  have hj := h.jbound
  obtain ⟨v,tv,key,mask,ptr,fv⟩ := direct_take_right (m:=m) (ρ:=ρ)
    (a:=A+j) (C:=C) (x:=x) (by omega) (by omega) h.right h.fixed.stride h.fixed.one h.fixed.shift
    (by rw [h.fixed.key j active]; exact h.fixed.fit j active) (by omega) e r
  have kv : (v 112).toNat = f j+x := by rw [key,h.fixed.key j active]
  have mv : v 115 = (g j ||| bit) := by rw [mask,show A+j+C=A+C+j by omega,h.fixed.mask j active,h.fixed.marker]
  have before : MergeWrite m v B C k := by
    intro a hs _ _
    exact fv a (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind)
      (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind)
  have vf := h.fixed.keep hk before
  have vd : (v 108).toNat = B+k := by rw [fv 108 (by decide) (by decide) (by decide) (by decide)]; exact h.dest
  have vo : (v 105).toNat = A+i := by rw [fv 105 (by decide) (by decide) (by decide) (by decide)]; exact h.left
  obtain ⟨u,tu,ku,mu,up,fu⟩ := direct_merge_emit (m:=v) (ρ:=ρ) (B:=B) (C:=C) (k:=k)
    hB hk vf.fence hb vd vf.capacity vf.stride vf.one vf.zero e r
  have after : MergeWrite v u B C k := by
    intro a hs h1 h2
    exact fu a (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind) h1 h2
  have uf := vf.keep hk after
  have uleft : (u 105).toNat = A+i := by
    rw [fu 105 (by decide) (by decide) (by omega) (by omega)]
    exact vo
  have uright : (u 106).toNat = A+(j+1) := by
    rw [fu 106 (by decide) (by decide) (by omega) (by omega)]
    omega
  refine ⟨u,tv.join tu,⟨uf,uleft,uright,up,by omega,by omega,by omega⟩,?_,?_,before.trans after⟩
  · rw [ku,kv]
  · exact mu.trans mv

/-- The comparison rule, including both exhausted-arm cases and ties. -/
inductive MergeAction (f : Nat → Nat) (x L : Nat) :
    Nat → Nat → Nat → Nat → Bool → Prop
  | leftOnly {i} : i<L → MergeAction f x L i L (i+1) L false
  | rightOnly {j} : j<L → MergeAction f x L L j L (j+1) true
  | left {i j} : i<L → j<L → f i < f j+x → MergeAction f x L i j (i+1) j false
  | right {i j} : i<L → j<L → f j+x < f i → MergeAction f x L i j i (j+1) true
  | equal {i j} : i<L → j<L → f i = f j+x → MergeAction f x L i j (i+1) (j+1) false

def mergeRow (f : Nat → Nat) (g : Nat → BitVec w) (x : Nat)
    (bit : BitVec w) (i j : Nat) (shifted : Bool) : IndexedRow w :=
  if shifted then (f j+x,g j ||| bit) else (f i,g i)

theorem direct_merge_one {f : Nat → Nat} {g : Nat → BitVec w}
    {A B C L x i j k : Nat} {bit : BitVec w} {i' j' : Nat} {shifted : Bool}
    (h : MergePosition m f g A B C L x bit i j k) (hk : k<C)
    (act : MergeAction f x L i j i' j' shifted) (e : DirectBuildAt P p) (r : Nat) :
    ∃ t ≤ 20, ∃ u, Traced P ρ ⟨p+43,r,m⟩ t ⟨p+43,r,u⟩ ∧
      MergePosition u f g A B C L x bit i' j' (k+1) ∧
      (u (B+k)).toNat = (mergeRow f g x bit i j shifted).1 ∧
      u (B+C+k) = (mergeRow f g x bit i j shifted).2 ∧ MergeWrite m u B C k := by
  have hA := h.fixed.srcSafe
  have ha := h.fixed.sourceRoom
  have hL := h.fixed.size
  have cl : m 105 < m 107 ↔ i<L := by rw [BitVec.lt_def,h.left,h.fixed.finish]; omega
  have cr : m 106 < m 107 ↔ j<L := by rw [BitVec.lt_def,h.right,h.fixed.finish]; omega
  have un : m 83 < m 82 := by rw [BitVec.lt_def,h.fixed.zero,h.fixed.one]; decide
  cases act with
  | leftOnly hi =>
    have a := direct_merge_left_only (ρ:=ρ) e r (cl.mpr hi) (mt cr.mp (by omega)) un
    obtain ⟨u,b,c,d,g,fr⟩ := direct_merge_left_row h hi hk e r
    exact ⟨14,by decide,u,a.join b,c,d,g,fr⟩
  | rightOnly hj =>
    have a := direct_merge_right_only (ρ:=ρ) e r (mt cl.mp (by omega)) (cr.mpr hj)
    obtain ⟨u,b,c,d,g,fr⟩ := direct_merge_right_row h hj hk e r
    exact ⟨14,by decide,u,a.join b,c,d,g,fr⟩
  | left hi hj comp =>
    obtain ⟨t,ht,v,tv,_,_,vp,fv⟩ := direct_merge_choose_both (m:=m) (ρ:=ρ)
      (A:=A) (L:=L) (i:=i) (j:=j) (x:=x)
      hA hi hj (by omega) h.left h.right h.fixed.finish h.fixed.shift h.fixed.one
      (by rw [h.fixed.key j hj]; exact h.fixed.fit j hj) e r
    simp only [h.fixed.key i hi,h.fixed.key j hj] at tv vp
    have cc : ¬f j+x < f i := by omega
    have ce : f i≠f j+x := by omega
    rw [ite_eq_right cc] at tv
    rw [ite_eq_right ce] at vp
    have fr : MergeWrite m v B C k := by
      intro a hs _ _
      exact fv a (by unfold MergeStable at hs; grind)
        (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind)
    have vf := h.fixed.keep hk fr
    have vl : (v 105).toNat=A+i := by rw [fv 105 (by decide) (by decide) (by decide)]; exact h.left
    have vd : (v 108).toNat=B+k := by rw [fv 108 (by decide) (by decide) (by decide)]; exact h.dest
    have hv : MergePosition v f g A B C L x bit i j k :=
      ⟨vf,vl,vp,vd,by omega,by omega,by omega⟩
    obtain ⟨u,tu,hu,ku,mu,fu⟩ := direct_merge_left_row hv hi hk e r
    exact ⟨t+11,by omega,u,tv.join tu,hu,ku,mu,fr.trans fu⟩
  | right hi hj comp =>
    obtain ⟨t,ht,v,tv,_,_,vp,fv⟩ := direct_merge_choose_both (m:=m) (ρ:=ρ)
      (A:=A) (L:=L) (i:=i) (j:=j) (x:=x)
      hA hi hj (by omega) h.left h.right h.fixed.finish h.fixed.shift h.fixed.one
      (by rw [h.fixed.key j hj]; exact h.fixed.fit j hj) e r
    simp only [h.fixed.key i hi,h.fixed.key j hj] at tv vp
    have cc : f j+x < f i := by omega
    have ce : f i≠f j+x := by omega
    rw [ite_eq_left cc] at tv
    rw [ite_eq_right ce] at vp
    have fr : MergeWrite m v B C k := by
      intro a hs _ _
      exact fv a (by unfold MergeStable at hs; grind)
        (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind)
    have vf := h.fixed.keep hk fr
    have vl : (v 105).toNat=A+i := by rw [fv 105 (by decide) (by decide) (by decide)]; exact h.left
    have vd : (v 108).toNat=B+k := by rw [fv 108 (by decide) (by decide) (by decide)]; exact h.dest
    have hv : MergePosition v f g A B C L x bit i j k :=
      ⟨vf,vl,vp,vd,by omega,by omega,by omega⟩
    obtain ⟨u,tu,hu,ku,mu,fu⟩ := direct_merge_right_row hv hj hk e r
    exact ⟨t+12,by omega,u,tv.join tu,hu,ku,mu,fr.trans fu⟩
  | equal hi hj comp =>
    obtain ⟨t,ht,v,tv,_,_,vp,fv⟩ := direct_merge_choose_both (m:=m) (ρ:=ρ)
      (A:=A) (L:=L) (i:=i) (j:=j) (x:=x)
      hA hi hj (by omega) h.left h.right h.fixed.finish h.fixed.shift h.fixed.one
      (by rw [h.fixed.key j hj]; exact h.fixed.fit j hj) e r
    simp only [h.fixed.key i hi,h.fixed.key j hj] at tv vp
    have cc : ¬f j+x < f i := by omega
    have ce : f i=f j+x := by omega
    rw [ite_eq_right cc] at tv
    rw [ite_eq_left ce] at vp
    have fr : MergeWrite m v B C k := by
      intro a hs _ _
      exact fv a (by unfold MergeStable at hs; grind)
        (by unfold MergeStable at hs; grind) (by unfold MergeStable at hs; grind)
    have vf := h.fixed.keep hk fr
    have vl : (v 105).toNat=A+i := by rw [fv 105 (by decide) (by decide) (by decide)]; exact h.left
    have vd : (v 108).toNat=B+k := by rw [fv 108 (by decide) (by decide) (by decide)]; exact h.dest
    have hv : MergePosition v f g A B C L x bit i (j+1) k :=
      ⟨vf,vl,vp,vd,by omega,by omega,by omega⟩
    obtain ⟨u,tu,hu,ku,mu,fu⟩ := direct_merge_left_row hv hi hk e r
    exact ⟨t+11,by omega,u,tv.join tu,hu,ku,mu,fr.trans fu⟩

inductive MergeSchedule (f : Nat → Nat) (g : Nat → BitVec w) (x L : Nat)
    (bit : BitVec w) : Nat → Nat → List (IndexedRow w) → Prop
  | done : MergeSchedule f g x L bit L L []
  | more {i j i' j' shifted rest} :
      MergeAction f x L i j i' j' shifted →
      MergeSchedule f g x L bit i' j' rest →
      MergeSchedule f g x L bit i j (mergeRow f g x bit i j shifted :: rest)

/-- A finite schedule always exists. The measure counts remaining input
    heads, not emitted rows, so ties strictly decrease it by two. -/
theorem merge_schedule_exists (f : Nat → Nat) (g : Nat → BitVec w) (x L : Nat)
    (bit : BitVec w) (i j : Nat) (hi : i≤L) (hj : j≤L) :
    ∃ rows, MergeSchedule f g x L bit i j rows := by
  suffices main : ∀ k i j, i≤L → j≤L → (L-i)+(L-j)≤k →
    ∃ rows, MergeSchedule f g x L bit i j rows from main _ _ _ hi hj (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro i j hi hj hk
    have a : i=L := by omega
    have b : j=L := by omega
    subst i; subst j
    exact ⟨[],.done⟩
  | succ k ih =>
    intro i j hi hj hk
    by_cases il : i<L
    · by_cases jl : j<L
      · by_cases c : f i<f j+x
        · obtain ⟨rows,hs⟩ := ih (i+1) j (by omega) hj (by omega)
          exact ⟨_,.more (.left il jl c) hs⟩
        · by_cases d : f j+x<f i
          · obtain ⟨rows,hs⟩ := ih i (j+1) hi (by omega) (by omega)
            exact ⟨_,.more (.right il jl d) hs⟩
          · obtain ⟨rows,hs⟩ := ih (i+1) (j+1) (by omega) (by omega) (by omega)
            exact ⟨_,.more (.equal il jl (by omega)) hs⟩
      · have eq : j=L := by omega
        subst j
        obtain ⟨rows,hs⟩ := ih (i+1) L (by omega) (Nat.le_refl _) (by omega)
        exact ⟨_,.more (.leftOnly il) hs⟩
    · have eq : i=L := by omega
      subst i
      by_cases jl : j<L
      · obtain ⟨rows,hs⟩ := ih L (j+1) (Nat.le_refl _) (by omega) (by omega)
        exact ⟨_,.more (.rightOnly jl) hs⟩
      · have eq : j=L := by omega
        subst j
        exact ⟨[],.done⟩

/-- No physical step is charged to a mathematical schedule. The trace
    executes one bounded merge iteration per output row, then the real
    exhausted check. It stores precisely the prescribed indexed rows. -/
theorem direct_merge_all {f : Nat → Nat} {g : Nat → BitVec w}
    {A B C L x i j k : Nat} {bit : BitVec w} {rows : List (IndexedRow w)}
    (plan : MergeSchedule f g x L bit i j rows)
    (h : MergePosition m f g A B C L x bit i j k)
    (cap : k+rows.length≤C) (e : DirectBuildAt P p) (r : Nat) :
    ∃ t≤20*rows.length+3, ∃ u,
      Traced P ρ ⟨p+43,r,m⟩ t ⟨p+72,r,u⟩ ∧
      MergePosition u f g A B C L x bit L L (k+rows.length) ∧
      (∀ a row, rows[a]?=some row →
        (u (B+k+a)).toNat=row.1 ∧ u (B+C+k+a)=row.2) ∧
      (∀ a, MergeStable a →
        (a<B+k ∨ B+k+rows.length≤a) →
        (a<B+C+k ∨ B+C+k+rows.length≤a) → u a=m a) := by
  induction plan generalizing m k with
  | done =>
    have hl : ¬m 105 < m 107 := by rw [BitVec.lt_def,h.left,h.fixed.finish]; omega
    have hr : ¬m 106 < m 107 := by rw [BitVec.lt_def,h.right,h.fixed.finish]; omega
    have un : m 83 < m 82 := by rw [BitVec.lt_def,h.fixed.zero,h.fixed.one]; decide
    refine ⟨3,by simp,m,direct_merge_empty e r hl hr un,?_,?_,fun _ _ _ _ => rfl⟩
    · simpa using h
    · intro a row hh; simp at hh
  | @more i j i' j' shifted rest act tail ih =>
    have hc : k<C := by simp only [List.length_cons] at cap; omega
    obtain ⟨t,ht,v,tv,hv,kv,mv,fv⟩ := direct_merge_one h hc act e r
    obtain ⟨s,hs,u,tu,hu,ru,fu⟩ := ih hv (by simp only [List.length_cons] at cap; omega)
    have hB := h.fixed.dstSafe
    have len : k+rest.length+1≤C := by simp only [List.length_cons] at cap; omega
    refine ⟨t+s,by simp only [List.length_cons]; omega,u,tv.join tu,?_,?_,?_⟩
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using hu
    · intro a row ha
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
        subst row
        have f1 := fu (B+k) (by unfold MergeStable; omega) (Or.inl (by omega)) (by omega)
        have f2 := fu (B+C+k) (by unfold MergeStable; omega) (by omega) (Or.inl (by omega))
        simpa only [Nat.add_zero,f1,f2] using And.intro kv mv
      | succ a =>
        simp only [List.getElem?_cons_succ] at ha
        have h1 : B+(k+1)+a=B+k+(a+1) := by omega
        have h2 : B+C+(k+1)+a=B+C+k+(a+1) := by omega
        have hh := ru a row ha
        rw [h1,h2] at hh
        exact hh
    · intro a ha h1 h2
      have b1 : a≠B+k := by simp only [List.length_cons] at h1; omega
      have b2 : a≠B+C+k := by simp only [List.length_cons] at h2; omega
      exact (fu a ha (by simp only [List.length_cons] at h1; omega)
        (by simp only [List.length_cons] at h2; omega)).trans (fv a ha b1 b2)

#print axioms MergeFixed.keep
#print axioms direct_merge_left_row
#print axioms direct_merge_right_row
#print axioms direct_merge_one
#print axioms merge_schedule_exists
#print axioms direct_merge_all
end Stage51.Composition
