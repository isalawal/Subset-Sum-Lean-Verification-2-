import Arena51
import Submission.ScanCorrectness

/-! Gate A direct interval scan, the interval variant of Submission.ScanCorrectness.
   The arrays contain sorted exact full-half sums. They are not enumerated
   within this scan. The successful pair retains both physical row addresses
   for indexed witness recovery. This is a component, not a complete route. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

def directRectangle (a b : Nat → Nat) (L lo hi i j : Nat) : Prop :=
  ∃ u v : Nat, i ≤ u ∧ u < L ∧ v < j ∧ lo ≤ a u+b v ∧ a u+b v < hi

theorem direct_drop_left {a b : Nat → Nat} {L R lo hi i j : Nat}
    (hb : increasingPrefix b R) (hj : j ≤ R)
    (hs : a i+b (j-1) < lo) :
    directRectangle a b L lo hi i j ↔ directRectangle a b L lo hi (i+1) j := by
  constructor
  · rintro ⟨u,v,hu,hul,hv,hl,hh⟩
    have hne : u ≠ i := by
      intro he
      subst u
      have := hb v (j-1) (by omega) (by omega)
      omega
    exact ⟨u,v,by omega,hul,hv,hl,hh⟩
  · rintro ⟨u,v,hu,hul,hv,hl,hh⟩
    exact ⟨u,v,by omega,hul,hv,hl,hh⟩

theorem direct_drop_right {a b : Nat → Nat} {L lo hi i j : Nat}
    (ha : increasingPrefix a L) (hs : hi ≤ a i+b (j-1)) :
    directRectangle a b L lo hi i j ↔ directRectangle a b L lo hi i (j-1) := by
  constructor
  · rintro ⟨u,v,hu,hul,hv,hl,hh⟩
    have hne : v ≠ j-1 := by
      intro he
      rw [he] at hh
      have := ha i u hu hul
      omega
    exact ⟨u,v,hu,hul,by omega,hl,hh⟩
  · rintro ⟨u,v,hu,hul,hv,hl,hh⟩
    exact ⟨u,v,hu,hul,by omega,hl,hh⟩

def directScanCode (p hit miss : Nat) : List Instr :=
  [.blt 105 106 (p+2),.blt 83 82 miss,
   .blt 108 107 (p+4),.blt 83 82 miss,
   .sub 111 107 82,.load 112 105,.load 113 111,.add 114 112 113,
   .blt 114 109 (p+12),.blt 114 110 hit,
   .sub 107 107 82,.blt 83 82 p,.add 105 105 82,.blt 83 82 p]

def DirectScanAt (P : List Instr) (p hit miss : Nat) : Prop :=
  ∀ i, i < 14 → P.getD (p+i) .reject = (directScanCode p hit miss).getD i .reject

def DirectScanFrame (m u : Mem w) : Prop :=
  ∀ i, i ≠ 105 → i ≠ 107 → (i < 111 ∨ 114 < i) → u i = m i

theorem DirectScanFrame.trans {u v : Mem w}
    (h : DirectScanFrame m u) (g : DirectScanFrame u v) : DirectScanFrame m v :=
  fun i ha hb hc => (g i ha hb hc).trans (h i ha hb hc)

structure DirectFixed (m : Mem w) (a b : Nat → Nat) (A B L R lo hi : Nat) : Prop where
  leftSafe : 128 ≤ A
  rightSafe : 128 ≤ B
  leftRoom : A+L < 2^w
  rightRoom : B+R < 2^w
  pairRoom : ∀ i j, i < L → j < R → a i+b j < 2^w
  leftEnd : (m 106).toNat = A+L
  rightBase : (m 108).toNat = B
  low : (m 109).toNat = lo
  high : (m 110).toNat = hi
  one : (m 82).toNat = 1
  zero : (m 83).toNat = 0
  leftRead : ∀ i, i < L → (m (A+i)).toNat = a i
  rightRead : ∀ j, j < R → (m (B+j)).toNat = b j

theorem DirectFixed.keep {u : Mem w} {a b : Nat → Nat} {A B L R lo hi : Nat}
    (h : DirectFixed m a b A B L R lo hi) (f : DirectScanFrame m u) :
    DirectFixed u a b A B L R lo hi := by
  have hA := h.leftSafe
  have hB := h.rightSafe
  refine ⟨hA,hB,h.leftRoom,h.rightRoom,h.pairRoom,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [f 106 (by decide) (by decide) (by decide)]; exact h.leftEnd
  · rw [f 108 (by decide) (by decide) (by decide)]; exact h.rightBase
  · rw [f 109 (by decide) (by decide) (by decide)]; exact h.low
  · rw [f 110 (by decide) (by decide) (by decide)]; exact h.high
  · rw [f 82 (by decide) (by decide) (by decide)]; exact h.one
  · rw [f 83 (by decide) (by decide) (by decide)]; exact h.zero
  · intro i hi; rw [f _ (by omega) (by omega) (by omega)]; exact h.leftRead i hi
  · intro j hj; rw [f _ (by omega) (by omega) (by omega)]; exact h.rightRead j hj

structure DirectState (m : Mem w) (a b : Nat → Nat) (A B L R lo hi i j : Nat) : Prop where
  fixed : DirectFixed m a b A B L R lo hi
  left : (m 105).toNat = A+i
  right : (m 107).toNat = B+j
  ibound : i ≤ L
  jbound : j ≤ R

theorem direct_empty_trace {a b : Nat → Nat} {A B L R lo hi i j hit miss : Nat}
    (h : DirectState m a b A B L R lo hi i j)
    (hempty : L ≤ i ∨ j = 0) (e : DirectScanAt P p hit miss) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 3, Traced P ρ ⟨p,r,m⟩ t ⟨miss,r,m⟩ := by
  have uncond : m 83 < m 82 := by rw [BitVec.lt_def,h.fixed.zero,h.fixed.one]; decide
  have t0 := beginTrace P ρ p r m
  have t1 := branch (a:=105) (b:=106) (i:=p+2) t0 (e 0 (by decide)) (by decide) (by decide)
  by_cases hleft : i < L
  · have c : m 105 < m 106 := by rw [BitVec.lt_def,h.left,h.fixed.leftEnd]; omega
    rw [ite_eq_left c] at t1
    have hj : j = 0 := by omega
    have t2 := branch (a:=108) (b:=107) (i:=p+4) t1 (e 2 (by decide)) (by decide) (by decide)
    have c2 : ¬ m 108 < m 107 := by rw [BitVec.lt_def,h.fixed.rightBase,h.right,hj]; omega
    rw [ite_eq_right c2] at t2
    have t3 := branch (a:=83) (b:=82) (i:=miss) t2 (e 3 (by decide)) (by decide) (by decide)
    rw [ite_eq_left uncond] at t3
    exact ⟨3,by decide,t3⟩
  · have c : ¬m 105 < m 106 := by rw [BitVec.lt_def,h.left,h.fixed.leftEnd]; omega
    rw [ite_eq_right c] at t1
    have t2 := branch (a:=83) (b:=82) (i:=miss) t1 (e 1 (by decide)) (by decide) (by decide)
    rw [ite_eq_left uncond] at t2
    exact ⟨2,by decide,t2⟩

theorem direct_read_trace {a b : Nat → Nat} {A B L R lo hi i j hit miss : Nat}
    (h : DirectState m a b A B L R lo hi i j) (hi' : i < L) (hj : 0 < j)
    (e : DirectScanAt P p hit miss) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 6 ⟨p+8,r,u⟩ ∧
      DirectState u a b A B L R lo hi i j ∧
      (u 111).toNat = B+(j-1) ∧ (u 114).toNat = a i+b (j-1) ∧
      (∀ k, k < 111 ∨ 114 < k → u k = m k) := by
  have hA := h.fixed.leftSafe
  have hB := h.fixed.rightSafe
  have hjR := h.jbound
  have c1 : m 105 < m 106 := by rw [BitVec.lt_def,h.left,h.fixed.leftEnd]; omega
  have c2 : m 108 < m 107 := by rw [BitVec.lt_def,h.fixed.rightBase,h.right]; omega
  have rp : (m 107-m 82).toNat = B+(j-1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h.right,h.fixed.one]; omega),
      h.right,h.fixed.one]
    omega
  have t0 := beginTrace P ρ p r m
  have t1 := branch (a:=105) (b:=106) (i:=p+2) t0 (e 0 (by decide)) (by decide) (by decide)
  rw [ite_eq_left c1] at t1
  have t2 := branch (a:=108) (b:=107) (i:=p+4) t1 (e 2 (by decide)) (by decide) (by decide)
  rw [ite_eq_left c2] at t2
  have t3 := sub (i:=111) (a:=107) (b:=82) t2 (e 4 (by decide)) rfl (by decide) (by decide)
  let v := wr m 111 (m 107-m 82)
  have t3' : Traced P ρ ⟨p,r,m⟩ 3 ⟨p+5,r,v⟩ := t3
  have lp : (v 105).toNat = A+i := by simpa [v,wr] using h.left
  have t4 := load (i:=112) (a:=105) t3' (e 5 (by decide)) rfl (by decide) (by rw [lp]; omega)
  let z := wr v 112 (m (A+i))
  have t4' : Traced P ρ ⟨p,r,m⟩ 4 ⟨p+6,r,z⟩ := by
    simpa only [lp,z,show v (A+i)=m (A+i) by simp [v,wr,show A+i≠111 by omega]] using t4
  have zp : (z 111).toNat = B+(j-1) := by simpa [z,v,wr] using rp
  have t5 := load (i:=113) (a:=111) t4' (e 6 (by decide)) rfl (by decide) (by rw [zp]; omega)
  let q := wr z 113 (m (B+(j-1)))
  have t5' : Traced P ρ ⟨p,r,m⟩ 5 ⟨p+7,r,q⟩ := by
    simpa only [zp,q,show z (B+(j-1))=m (B+(j-1)) by
      simp [z,v,wr,show B+(j-1)≠111 by omega,show B+(j-1)≠112 by omega]] using t5
  have t6 := add (i:=114) (a:=112) (b:=113) t5' (e 7 (by decide)) rfl (by decide) (by decide)
  let u := wr q 114 (m (A+i)+m (B+(j-1)))
  have eq : Traced P ρ ⟨p,r,m⟩ 6 ⟨p+8,r,u⟩ := t6
  have f (k : Nat) (hk : k < 111 ∨ 114 < k) : u k = m k := by
    simp [u,q,z,v,wr,show k≠111 by omega,show k≠112 by omega,
      show k≠113 by omega,show k≠114 by omega]
  have ff : DirectScanFrame m u := fun k _ _ hk => f k hk
  have su : DirectState u a b A B L R lo hi i j :=
    ⟨h.fixed.keep ff,by rw [f 105 (by decide)]; exact h.left,
      by rw [f 107 (by decide)]; exact h.right,h.ibound,h.jbound⟩
  refine ⟨u,eq,su,?_,?_,f⟩
  · simpa [u,q,z,v,wr] using rp
  · have hsum := alloc_add_exact (h.fixed.leftRead i hi') (h.fixed.rightRead (j-1) (by omega))
      (h.fixed.pairRoom i (j-1) hi' (by omega))
    simpa [u,wr] using hsum

theorem direct_step_trace {a b : Nat → Nat} {A B L R lo hi i j hit miss : Nat}
    (h : DirectState m a b A B L R lo hi i j) (hi' : i < L) (hj : 0 < j) (hinterval : lo ≤ hi)
    (e : DirectScanAt P p hit miss) (ρ : Mem w) (r : Nat) :
    let v := a i+b (j-1)
    ∃ t ≤ 10, ∃ u,
      Traced P ρ ⟨p,r,m⟩ t ⟨if v < lo then p else if v < hi then hit else p,r,u⟩ ∧
      DirectState u a b A B L R lo hi (if v < lo then i+1 else i) (if hi ≤ v then j-1 else j) ∧
      (u 111).toNat = B+(j-1) ∧ DirectScanFrame m u := by
  dsimp only
  let v := a i+b (j-1)
  obtain ⟨q,tq,hq,rp,val,fq⟩ := direct_read_trace h hi' hj e ρ r
  have ff : DirectScanFrame m q := fun k _ _ hk => fq k hk
  have uncond : q 83 < q 82 := by rw [BitVec.lt_def,hq.fixed.zero,hq.fixed.one]; decide
  have t7 := branch (a:=114) (b:=109) (i:=p+12) tq (e 8 (by decide)) (by decide) (by decide)
  have lcond : q 114 < q 109 ↔ v < lo := by rw [BitVec.lt_def,val,hq.fixed.low]
  have hcond : q 114 < q 110 ↔ v < hi := by rw [BitVec.lt_def,val,hq.fixed.high]
  by_cases hl : v < lo
  · rw [ite_eq_left (lcond.mpr hl)] at t7
    have hl' : a i+b (j-1) < lo := hl
    have hn : ¬hi ≤ a i+b (j-1) := by change ¬hi ≤ v; omega
    simp only [ite_eq_left hl',ite_eq_right hn]
    have t8 := add (i:=105) (a:=105) (b:=82) t7 (e 12 (by decide)) rfl (by decide) (by decide)
    let u := wr q 105 (q 105+q 82)
    have t8' : Traced P ρ ⟨p,r,m⟩ 8 ⟨p+13,r,u⟩ := t8
    have fu : DirectScanFrame q u := by intro k hk _ _; simp [u,wr,hk]
    have un : u 83 < u 82 := by simpa [u,wr] using uncond
    have t9 := branch (a:=83) (b:=82) (i:=p) t8' (e 13 (by decide)) (by decide) (by decide)
    rw [ite_eq_left un] at t9
    have hroom := hq.fixed.leftRoom
    have ptr : (u 105).toNat = A+(i+1) := by
      simpa [u,wr,Nat.add_assoc] using alloc_add_exact hq.left hq.fixed.one (by omega)
    refine ⟨9,by decide,u,t9,⟨hq.fixed.keep fu,ptr,?_,by omega,hq.jbound⟩,?_,ff.trans fu⟩
    · simpa [u,wr] using hq.right
    · simpa [u,wr] using rp
  · rw [ite_eq_right (mt lcond.mp hl)] at t7
    have hl' : ¬a i+b (j-1) < lo := hl
    simp only [ite_eq_right hl']
    have t8 := branch (a:=114) (b:=110) (i:=hit) t7 (e 9 (by decide)) (by decide) (by decide)
    by_cases hh : v < hi
    · rw [ite_eq_left (hcond.mpr hh)] at t8
      have hh' : a i+b (j-1) < hi := hh
      have hn : ¬hi ≤ a i+b (j-1) := by change ¬hi ≤ v; omega
      simp only [ite_eq_left hh',ite_eq_right hn]
      exact ⟨8,by decide,q,t8,hq,rp,ff⟩
    · rw [ite_eq_right (mt hcond.mp hh)] at t8
      have hh' : ¬a i+b (j-1) < hi := hh
      have hge : hi ≤ a i+b (j-1) := by change hi ≤ v; omega
      simp only [ite_eq_right hh',ite_eq_left hge]
      have t9 := sub (i:=107) (a:=107) (b:=82) t8 (e 10 (by decide)) rfl (by decide) (by decide)
      let u := wr q 107 (q 107-q 82)
      have t9' : Traced P ρ ⟨p,r,m⟩ 9 ⟨p+11,r,u⟩ := t9
      have fu : DirectScanFrame q u := by intro k _ hk _; simp [u,wr,hk]
      have un : u 83 < u 82 := by simpa [u,wr] using uncond
      have t10 := branch (a:=83) (b:=82) (i:=p) t9' (e 11 (by decide)) (by decide) (by decide)
      rw [ite_eq_left un] at t10
      have ptr : (u 107).toNat = B+(j-1) := by
        change (q 107-q 82).toNat = B+(j-1)
        have hle : q 82 ≤ q 107 := by rw [BitVec.le_def,hq.fixed.one,hq.right]; omega
        rw [BitVec.toNat_sub_of_le hle,hq.right,hq.fixed.one]
        omega
      have hjR := hq.jbound
      refine ⟨10,by decide,u,t10,⟨hq.fixed.keep fu,?_,ptr,hq.ibound,by omega⟩,?_,ff.trans fu⟩
      · simpa [u,wr] using hq.left
      · simpa [u,wr] using rp

/-- The complete scan over two sorted arrays. Each failed corner strictly
    decreases the remaining rectangle rank. A success returns both indices
    in the original physical arrays; no per-key witness search is performed. -/
theorem direct_scan_trace {a b : Nat → Nat} {A B L R lo hi i j hit miss : Nat}
    (h : DirectState m a b A B L R lo hi i j)
    (ha : increasingPrefix a L) (hb : increasingPrefix b R) (hinterval : lo ≤ hi)
    (e : DirectScanAt P p hit miss) (ρ : Mem w) (r : Nat) :
    ∃ t ≤ 10*(L-i+j)+3, ∃ u zpc,
      Traced P ρ ⟨p,r,m⟩ t ⟨zpc,r,u⟩ ∧ DirectScanFrame m u ∧
      ((zpc = hit ∧ ∃ v q, i ≤ v ∧ v < L ∧ q < j ∧
        lo ≤ a v+b q ∧ a v+b q < hi ∧
        (u 105).toNat = A+v ∧ (u 111).toNat = B+q) ∨
       (zpc = miss ∧ ¬directRectangle a b L lo hi i j)) := by
  suffices main : ∀ k i j (m : Mem w), L-i+j = k → DirectState m a b A B L R lo hi i j →
    ∃ t ≤ 10*k+3, ∃ u zpc,
      Traced P ρ ⟨p,r,m⟩ t ⟨zpc,r,u⟩ ∧ DirectScanFrame m u ∧
      ((zpc = hit ∧ ∃ v q, i ≤ v ∧ v < L ∧ q < j ∧
        lo ≤ a v+b q ∧ a v+b q < hi ∧
        (u 105).toNat = A+v ∧ (u 111).toNat = B+q) ∨
       (zpc = miss ∧ ¬directRectangle a b L lo hi i j))
    from main (L-i+j) i j m rfl h
  intro k
  induction k with
  | zero =>
    intro i j m hk hs
    have he : L ≤ i ∨ j = 0 := by omega
    obtain ⟨t,ht,tr⟩ := direct_empty_trace hs he e ρ r
    refine ⟨t,by omega,m,miss,tr,(fun _ _ _ _ => rfl),Or.inr ⟨rfl,?_⟩⟩
    rintro ⟨v,q,hv,hvl,hq,_,_⟩
    omega
  | succ k ih =>
    intro i j m hk hs
    by_cases he : L ≤ i ∨ j = 0
    · obtain ⟨t,ht,tr⟩ := direct_empty_trace hs he e ρ r
      refine ⟨t,by omega,m,miss,tr,(fun _ _ _ _ => rfl),Or.inr ⟨rfl,?_⟩⟩
      rintro ⟨v,q,hv,hvl,hq,_,_⟩
      omega
    have hi' : i < L := by omega
    have hj : 0 < j := by omega
    have hjR := hs.jbound
    let v := a i+b (j-1)
    obtain ⟨t,ht,u,tr,hu,rp,fr⟩ := direct_step_trace hs hi' hj hinterval e ρ r
    by_cases hl : v < lo
    · have hh : ¬hi ≤ v := by omega
      rw [ite_eq_left hl] at tr
      rw [ite_eq_left hl,ite_eq_right hh] at hu
      obtain ⟨s,hs',z,zpc,tz,fz,res⟩ := ih (i+1) j u (by omega) hu
      refine ⟨t+s,by omega,z,zpc,tr.join tz,fr.trans fz,?_⟩
      rcases res with ⟨hp,a',b',h1,h2,h3,h4,h5,h6,h7⟩ | ⟨hp,hn⟩
      · exact Or.inl ⟨hp,a',b',by omega,h2,h3,h4,h5,h6,h7⟩
      · exact Or.inr ⟨hp,fun ex => hn ((direct_drop_left hb hjR hl).mp ex)⟩
    · rw [ite_eq_right hl] at tr hu
      by_cases hh : v < hi
      · rw [ite_eq_left hh] at tr
        rw [ite_eq_right (show ¬hi ≤ v by omega)] at hu
        exact ⟨t,by omega,u,hit,tr,fr,Or.inl ⟨rfl,i,j-1,by omega,hi',by omega,by omega,hh,hu.left,rp⟩⟩
      · rw [ite_eq_right hh] at tr
        rw [ite_eq_left (show hi ≤ v by omega)] at hu
        obtain ⟨s,hs',z,zpc,tz,fz,res⟩ := ih i (j-1) u (by omega) hu
        refine ⟨t+s,by omega,z,zpc,tr.join tz,fr.trans fz,?_⟩
        rcases res with ⟨hp,a',b',h1,h2,h3,h4,h5,h6,h7⟩ | ⟨hp,hn⟩
        · exact Or.inl ⟨hp,a',b',h1,h2,by omega,h4,h5,h6,h7⟩
        · exact Or.inr ⟨hp,fun ex => hn ((direct_drop_right ha (show hi ≤ v by omega)).mp ex)⟩

#print axioms direct_drop_left
#print axioms direct_drop_right
#print axioms DirectFixed.keep
#print axioms direct_empty_trace
#print axioms direct_read_trace
#print axioms direct_step_trace
#print axioms direct_scan_trace
end Stage51.Composition
