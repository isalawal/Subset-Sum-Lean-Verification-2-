import DirectBuild51

/-! Physical left/right row selection and scan-to-accept refinement.
    No instruction is introduced into the builder; these contracts refer
    to the exact offsets of DirectBuild51. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch patchState patchOutcome)
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

theorem direct_or_step {s : Config w} {t pc r i a b : Nat}
    (h : Traced P ρ s t ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .or i a b) (ok : bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (t+1) ⟨pc+1,r,wr m i (m a ||| m b)⟩ := by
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

theorem direct_merge_left_only (e : DirectBuildAt P p) (r : Nat)
    (hl : m 105 < m 107) (hr : ¬m 106 < m 107)
    (un : m 83 < m 82) :
    Traced P ρ ⟨p+43,r,m⟩ 3 ⟨p+54,r,m⟩ := by
  have t1 := branch (a:=105) (b:=107) (i:=p+46) (beginTrace P ρ (p+43) r m) (e 43 (by decide)) (by decide) (by decide)
  rw [ite_eq_left hl] at t1
  have t2 := branch (a:=106) (b:=107) (i:=p+48) t1 (e 46 (by decide)) (by decide) (by decide)
  rw [ite_eq_right hr] at t2
  have t3 := branch (a:=83) (b:=82) (i:=p+54) t2 (e 47 (by decide)) (by decide) (by decide)
  rw [ite_eq_left un] at t3
  exact t3

theorem direct_merge_right_only (e : DirectBuildAt P p) (r : Nat)
    (hl : ¬m 105 < m 107) (hr : m 106 < m 107) :
    Traced P ρ ⟨p+43,r,m⟩ 2 ⟨p+59,r,m⟩ := by
  have t1 := branch (a:=105) (b:=107) (i:=p+46) (beginTrace P ρ (p+43) r m) (e 43 (by decide)) (by decide) (by decide)
  rw [ite_eq_right hl] at t1
  have t2 := branch (a:=106) (b:=107) (i:=p+59) t1 (e 44 (by decide)) (by decide) (by decide)
  rw [ite_eq_left hr] at t2
  exact t2

theorem direct_merge_empty (e : DirectBuildAt P p) (r : Nat)
    (hl : ¬m 105 < m 107) (hr : ¬m 106 < m 107)
    (un : m 83 < m 82) :
    Traced P ρ ⟨p+43,r,m⟩ 3 ⟨p+72,r,m⟩ := by
  have t1 := branch (a:=105) (b:=107) (i:=p+46) (beginTrace P ρ (p+43) r m) (e 43 (by decide)) (by decide) (by decide)
  rw [ite_eq_right hl] at t1
  have t2 := branch (a:=106) (b:=107) (i:=p+59) t1 (e 44 (by decide)) (by decide) (by decide)
  rw [ite_eq_right hr] at t2
  have t3 := branch (a:=83) (b:=82) (i:=p+72) t2 (e 45 (by decide)) (by decide) (by decide)
  rw [ite_eq_left un] at t3
  exact t3

/-- Five instructions at the actual unshifted selection arm. -/
theorem direct_take_left {a C : Nat} (ha : 128 ≤ a) (room : a+C < 2^w)
    (ptr : (m 105).toNat = a) (stride : (m 111).toNat = C)
    (one : (m 82).toNat = 1) (zero : (m 83).toNat = 0)
    (inc : a+1 < 2^w)
    (e : DirectBuildAt P p) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+54,r,m⟩ 5 ⟨p+65,r,u⟩ ∧
      u 112 = m a ∧ u 115 = m (a+C) ∧ (u 105).toNat = a+1 ∧
      (∀ k, k≠105 → k≠112 → k≠114 → k≠115 → u k=m k) := by
  have t1 := load (i:=112) (a:=105) (beginTrace P ρ (p+54) r m) (e 54 (by decide)) rfl (by decide)
    (by rw [ptr]; omega)
  let v := wr m 112 (m a)
  have t1' : Traced P ρ ⟨p+54,r,m⟩ 1 ⟨p+55,r,v⟩ := by simpa only [ptr,v] using t1
  have t2 := add (i:=114) (a:=105) (b:=111) t1' (e 55 (by decide)) rfl (by decide) (by decide)
  let z := wr v 114 (m 105+m 111)
  have t2' : Traced P ρ ⟨p+54,r,m⟩ 2 ⟨p+56,r,z⟩ := t2
  have zp : (z 114).toNat = a+C := by simpa [z,wr] using alloc_add_exact ptr stride room
  have t3 := load (i:=115) (a:=114) t2' (e 56 (by decide)) rfl (by decide)
    (by rw [zp]; omega)
  let q := wr z 115 (m (a+C))
  have t3' : Traced P ρ ⟨p+54,r,m⟩ 3 ⟨p+57,r,q⟩ := by
    simpa only [zp,q,show z (a+C)=m (a+C) by simp [z,v,wr,show a+C≠112 by omega,show a+C≠114 by omega]] using t3
  have t4 := add (i:=105) (a:=105) (b:=82) t3' (e 57 (by decide)) rfl (by decide) (by decide)
  let u := wr q 105 (m 105+m 82)
  have t4' : Traced P ρ ⟨p+54,r,m⟩ 4 ⟨p+58,r,u⟩ := t4
  have fr (k : Nat) (h1 : k≠105) (h2 : k≠112) (h3 : k≠114) (h4 : k≠115) :
      u k=m k := by simp [u,q,z,v,wr,h1,h2,h3,h4]
  have un : u 83 < u 82 := by
    rw [BitVec.lt_def,fr 83 (by decide) (by decide) (by decide) (by decide),
      fr 82 (by decide) (by decide) (by decide) (by decide),zero,one]; decide
  have t5 := branch (a:=83) (b:=82) (i:=p+65) t4' (e 58 (by decide)) (by decide) (by decide)
  rw [ite_eq_left un] at t5
  refine ⟨u,t5,by simp [u,q,z,v,wr],by simp [u,q,wr],?_,fr⟩
  simpa [u,wr] using alloc_add_exact ptr one inc

/-- Six instructions at the actual shifted selection arm. -/
theorem direct_take_right {a C x : Nat} (ha : 128 ≤ a) (room : a+C < 2^w)
    (ptr : (m 106).toNat = a) (stride : (m 111).toNat = C)
    (one : (m 82).toNat = 1) (shift : (m 109).toNat = x)
    (fit : (m a).toNat+x < 2^w) (inc : a+1 < 2^w)
    (e : DirectBuildAt P p) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+59,r,m⟩ 6 ⟨p+65,r,u⟩ ∧
      (u 112).toNat = (m a).toNat+x ∧ u 115 = (m (a+C) ||| m 110) ∧
      (u 106).toNat = a+1 ∧
      (∀ k, k≠106 → k≠112 → k≠114 → k≠115 → u k=m k) := by
  have t1 := load (i:=112) (a:=106) (beginTrace P ρ (p+59) r m) (e 59 (by decide)) rfl (by decide)
    (by rw [ptr]; omega)
  let v := wr m 112 (m a)
  have t1' : Traced P ρ ⟨p+59,r,m⟩ 1 ⟨p+60,r,v⟩ := by simpa only [ptr,v] using t1
  have t2 := add (i:=112) (a:=112) (b:=109) t1' (e 60 (by decide)) rfl (by decide) (by decide)
  let z := wr v 112 (m a+m 109)
  have t2' : Traced P ρ ⟨p+59,r,m⟩ 2 ⟨p+61,r,z⟩ := t2
  have t3 := add (i:=114) (a:=106) (b:=111) t2' (e 61 (by decide)) rfl (by decide) (by decide)
  let q := wr z 114 (m 106+m 111)
  have t3' : Traced P ρ ⟨p+59,r,m⟩ 3 ⟨p+62,r,q⟩ := t3
  have qp : (q 114).toNat = a+C := by simpa [q,wr] using alloc_add_exact ptr stride room
  have t4 := load (i:=115) (a:=114) t3' (e 62 (by decide)) rfl (by decide)
    (by rw [qp]; omega)
  let v4 := wr q 115 (m (a+C))
  have t4' : Traced P ρ ⟨p+59,r,m⟩ 4 ⟨p+63,r,v4⟩ := by
    simpa only [qp,v4,show q (a+C)=m (a+C) by simp [q,z,v,wr,show a+C≠112 by omega,show a+C≠114 by omega]] using t4
  have t5 := direct_or_step (i:=115) (a:=115) (b:=110) t4' (e 63 (by decide)) rfl (by decide) (by decide)
  let v5 := wr v4 115 (m (a+C) ||| m 110)
  have t5' : Traced P ρ ⟨p+59,r,m⟩ 5 ⟨p+64,r,v5⟩ := t5
  have t6 := add (i:=106) (a:=106) (b:=82) t5' (e 64 (by decide)) rfl (by decide) (by decide)
  let u := wr v5 106 (m 106+m 82)
  have t6' : Traced P ρ ⟨p+59,r,m⟩ 6 ⟨p+65,r,u⟩ := t6
  refine ⟨u,t6',?_,by simp [u,v5,wr],?_,?_⟩
  · simpa [u,v5,v4,q,z,wr] using alloc_add_exact (rfl : (m a).toNat = _) shift fit
  · simpa [u,wr] using alloc_add_exact ptr one inc
  · intro k h1 h2 h3 h4; simp [u,v5,v4,q,z,v,wr,h1,h2,h3,h4]

/-- Actual mask loads and OR at the hit PC, stopping *before* accept.
    The successful protected trace can be joined to any genuine prefix. -/
def DirectFinishAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 7 → P.getD (p+i) .reject = directBuildSuffix.getD i .reject

theorem direct_finish_trace {a b C : Nat} (ha : 128 ≤ a) (hb : 128 ≤ b)
    (ra : a+C < 2^w) (rb : b+C < 2^w)
    (pa : (m 105).toNat = a) (pb : (m 111).toNat = b)
    (stride : (m 21).toNat = C) (e : DirectFinishAt P p) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 5 ⟨p+5,r,u⟩ ∧
      P.getD (p+5) .reject = .accept ∧ u 2 = (m (a+C) ||| m (b+C)) := by
  have t1 := add (i:=112) (a:=105) (b:=21) (beginTrace P ρ p r m) (e 0 (by decide)) rfl (by decide) (by decide)
  let v := wr m 112 (m 105+m 21)
  have vp : (v 112).toNat = a+C := by simpa [v,wr] using alloc_add_exact pa stride ra
  have t2 := load (i:=112) (a:=112) t1 (e 1 (by decide)) rfl (by decide)
    (by change (v 112).toNat ≠ 8; rw [vp]; omega)
  let z := wr v 112 (m (a+C))
  have t2' : Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r,z⟩ := by
    change Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r,wr v 112 (v (v 112).toNat)⟩ at t2
    rw [vp,show v (a+C)=m (a+C) by simp [v,wr,show a+C≠112 by omega]] at t2
    exact t2
  have t3 := add (i:=113) (a:=111) (b:=21) t2' (e 2 (by decide)) rfl (by decide) (by decide)
  let q := wr z 113 (m 111+m 21)
  have t3' : Traced P ρ ⟨p,r,m⟩ 3 ⟨p+3,r,q⟩ := t3
  have qp : (q 113).toNat = b+C := by simpa [q,wr] using alloc_add_exact pb stride rb
  have t4 := load (i:=113) (a:=113) t3' (e 3 (by decide)) rfl (by decide)
    (by rw [qp]; omega)
  let v4 := wr q 113 (m (b+C))
  have t4' : Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r,v4⟩ := by
    simpa only [qp,v4,show q (b+C)=m (b+C) by simp [q,z,v,wr,show b+C≠112 by omega,show b+C≠113 by omega]] using t4
  have t5 := direct_or_step (i:=2) (a:=112) (b:=113) t4' (e 4 (by decide)) rfl (by decide) (by decide)
  exact ⟨_,t5,e 5 (by decide),rfl⟩

/-- Given the real sorted support boundary, the verified interval scan
    and actual finish instructions imply Found in the same program.
    The hypothesis on indexed rows is the outstanding builder contract,
    not a claim that the builder already satisfies it. -/
theorem direct_found_from_rows {n : Nat} {x : Instance n}
    {P : List Instr} {m u ρ : Memory x} {a b : Nat → Nat}
    {A B L R lo hi C j r scan hit miss : Nat}
    (entry : Traced P ρ ⟨0,0,m⟩ j ⟨scan,r,u⟩)
    (h : DirectState u a b A B L R lo hi 0 R)
    (ha : increasingPrefix a L) (hb : increasingPrefix b R) (interval : lo ≤ hi)
    (s : DirectScanAt P scan hit miss) (f : DirectFinishAt P hit)
    (width : (u 21).toNat = C)
    (ra : A+L+C < 2^wordLength n x.bits) (rb : B+R+C < 2^wordLength n x.bits)
    (existsPair : directRectangle a b L lo hi 0 R)
    (witness : ∀ i k, i < L → k < R → lo ≤ a i+b k → a i+b k < hi →
      Stage48.RAM.total x ((u (A+i+C) ||| u (B+k+C)).toNat) n = x.t)
    (budget : j+10*(L+R)+8 < Stage49.Bounds.ticks n) :
    Found P x m ρ := by
  obtain ⟨t,ht,v,pc,tr,fr,result⟩ := direct_scan_trace h ha hb interval s ρ r
  rcases result with ⟨hp,i,k,_,hi,hk,hl,hh,pa,pb⟩ | ⟨_,no⟩
  · subst pc
    have hA := h.fixed.leftSafe
    have hB := h.fixed.rightSafe
    have ws : (v 21).toNat = C := by rw [fr 21 (by decide) (by decide) (by decide)]; exact width
    obtain ⟨z,tz,accept,mask⟩ := direct_finish_trace (m:=v) (ρ:=ρ) (p:=hit)
      (a:=A+i) (b:=B+k) (C:=C) (by omega) (by omega) (by omega) (by omega) pa pb ws f r
    refine ⟨j+t+5,by omega,⟨hit+5,r,z⟩,(entry.join tr).join tz,accept,?_⟩
    change Stage48.RAM.total x (z 2).toNat n = x.t
    rw [mask,fr (A+i+C) (by omega) (by omega) (by omega),
      fr (B+k+C) (by omega) (by omega) (by omega)]
    exact witness i k hi hk hl hh
  · exact False.elim (no existsPair)

#print axioms direct_or_step
#print axioms direct_merge_left_only
#print axioms direct_merge_right_only
#print axioms direct_merge_empty
#print axioms direct_take_left
#print axioms direct_take_right
#print axioms direct_finish_trace
#print axioms direct_found_from_rows
end Stage51.Composition
