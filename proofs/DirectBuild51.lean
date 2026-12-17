import DirectScan51
import Support
import Routed51

/-! The direct continuation of the frozen solver.py support/hit algorithm.
    Sorted supports are rebuilt once, only on the direct route. Each item
    merges the two strictly sorted streams (old and shifted old), consuming
    both equal heads and keeping the unshifted original-index mask. Banks
    are column-major, stride C = 2^digits(n). No full-half mask enumeration.
    The 14-instruction scan is the existing DirectScan51 scan, not a copy.
    This is actual source code; its complete guarded trace remains to prove. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 4000000

/-- Source PC offsets from the direct continuation entry. -/
def directBuildPrefix (p : Nat) : List Instr := [
  .add 16 127 83, .add 17 126 83, .add 18 123 123,
  .shr 19 126 82, .add 19 19 123, .mul 20 63 63,
  .add 20 20 101, .add 21 78 83, .add 22 21 21,
  .add 23 22 22, .add 24 83 83, .add 28 16 17,
  .add 29 20 83, .add 30 29 22, .add 25 83 83,
  .add 26 82 83, .add 27 16 83, .store 29 83,
  .add 34 29 21, .store 34 83, .add 31 82 83,
  .blt 25 17 (p+23), .blt 83 82 (p+80), .blt 25 18 (p+29),
  .blt 25 19 (p+27), .blt 83 24 (p+34), .blt 83 82 (p+76),
  .blt 24 82 (p+34), .blt 83 82 (p+76), .add 34 28 25,
  .load 35 34, .blt 24 35 (p+34), .blt 35 24 (p+34),
  .blt 83 82 (p+76), .load 33 27, .add 105 29 83,
  .add 106 29 83, .add 107 29 31, .add 108 30 83,
  .add 109 33 83, .add 110 26 83, .add 111 21 83,
  .add 117 30 21, .blt 105 107 (p+46), .blt 106 107 (p+59),
  .blt 83 82 (p+72), .blt 106 107 (p+48), .blt 83 82 (p+54),
  .load 112 105, .load 113 106, .add 113 113 109,
  .blt 112 113 (p+54), .blt 113 112 (p+59), .add 106 106 82,
  .load 112 105, .add 114 105 111, .load 115 114,
  .add 105 105 82, .blt 83 82 (p+65), .load 112 106,
  .add 112 112 109, .add 114 106 111, .load 115 114,
  .or 115 115 110, .add 106 106 82, .blt 108 117 (p+67),
  .blt 83 82 (p+115), .store 108 112, .add 116 108 111,
  .store 116 115, .add 108 108 82, .blt 83 82 (p+43),
  .sub 31 108 30, .add 34 29 83, .add 29 30 83,
  .add 30 34 83, .add 25 25 82, .shl 26 26 82,
  .add 27 27 82, .blt 83 82 (p+21), .blt 24 82 (p+82),
  .blt 83 82 (p+87), .add 36 29 83, .add 37 31 83,
  .add 24 82 83, .add 29 20 23, .blt 83 82 (p+13),
  .add 38 29 83, .add 39 31 83, .add 105 36 83,
  .add 106 36 37, .add 107 38 39, .add 108 38 83,
  .add 109 15 83, .add 110 15 7
  ]

def directBuildSuffix : List Instr := [
  .add 112 105 21, .load 112 112, .add 113 111 21,
  .load 113 113, .or 2 112 113, .accept,
  .reject
  ]

def directBuildCode (p : Nat) : List Instr :=
  directBuildPrefix p ++ (directScanCode (p+95) (p+109) (p+115) ++ directBuildSuffix)

theorem directBuild_length (p : Nat) : (directBuildCode p).length = 116 := rfl

/-- The actual direct continuation, followed by the still caller-supplied
    alias code. The alias must be completed separately; this is not a
    claimed solver. -/
def directRoutedMiddle (alias : List Instr) : List Instr :=
  routedMiddle (directBuildCode 328) alias

/-- Each tail extension at most doubles the width of the core support.
    Here `tail` is in reverse processing order, as in Stage48.supp. -/
theorem direct_width_charge (core tail : List Nat) (D : Nat)
    (h : Stage48.width core * 2^tail.length ≤ 2^D) :
    Stage48.width (tail++core) ≤ 2^D := by
  apply Nat.le_trans (Stage48.extend_width tail core).2
  rwa [Nat.mul_comm]

#print axioms directBuild_length
#print axioms direct_width_charge

/-- The actual merge loop uses one cursor for each of the old and shifted
    old streams. At equal keys it advances the shifted cursor immediately,
    then selects the unshifted row. -/
def DirectBuildAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 95 → P.getD (p+i) .reject = (directBuildPrefix p).getD i .reject

section MergeTrace
open Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Dictionary (store)
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- Comparison of the two live heads of the actual direct merge. On a tie
    the shifted head is consumed; the unshifted head is the chosen row.
    No output store has happened yet. -/
theorem direct_merge_choose_both {A L i j x : Nat}
    (hA : 128 ≤ A) (hi : i<L) (hj : j<L) (room : A+L < 2^w)
    (h105 : (m 105).toNat = A+i) (h106 : (m 106).toNat = A+j)
    (h107 : (m 107).toNat = A+L) (h109 : (m 109).toNat = x)
    (h82 : (m 82).toNat = 1)
    (fit : (m (A+j)).toNat+x < 2^w)
    (e : DirectBuildAt P p) (r : Nat) :
    let a := (m (A+i)).toNat
    let b := (m (A+j)).toNat+x
    ∃ t ≤ 8, ∃ u,
      Traced P ρ ⟨p+43,r,m⟩ t ⟨if b<a then p+59 else p+54,r,u⟩ ∧
      (u 112).toNat = a ∧ (u 113).toNat = b ∧
      (u 106).toNat = A+(if a=b then j+1 else j) ∧
      (∀ k, k≠106 → k≠112 → k≠113 → u k=m k) := by
  dsimp only
  let a := (m (A+i)).toNat
  let b := (m (A+j)).toNat+x
  have left : m 105 < m 107 := by rw [BitVec.lt_def,h105,h107]; omega
  have right : m 106 < m 107 := by rw [BitVec.lt_def,h106,h107]; omega
  have t0 := beginTrace P ρ (p+43) r m
  have t1 := branch (a:=105) (b:=107) (i:=p+46) t0 (e 43 (by decide)) (by decide) (by decide)
  rw [ite_eq_left left] at t1
  have t2 := branch (a:=106) (b:=107) (i:=p+48) t1 (e 46 (by decide)) (by decide) (by decide)
  rw [ite_eq_left right] at t2
  have t3 := load (i:=112) (a:=105) t2 (e 48 (by decide)) rfl (by decide)
    (by rw [h105]; omega)
  let v := wr m 112 (m (A+i))
  have t3' : Traced P ρ ⟨p+43,r,m⟩ 3 ⟨p+49,r,v⟩ := by
    simpa only [h105,v] using t3
  have vp : (v 106).toNat = A+j := by simpa [v,wr] using h106
  have t4 := load (i:=113) (a:=106) t3' (e 49 (by decide)) rfl (by decide)
    (by rw [vp]; omega)
  let z := wr v 113 (m (A+j))
  have t4' : Traced P ρ ⟨p+43,r,m⟩ 4 ⟨p+50,r,z⟩ := by
    simpa only [vp,z,show v (A+j)=m (A+j) by simp [v,wr,show A+j≠112 by omega]] using t4
  have t5 := add (i:=113) (a:=113) (b:=109) t4' (e 50 (by decide)) rfl (by decide) (by decide)
  let q := wr z 113 (m (A+j)+m 109)
  have t5' : Traced P ρ ⟨p+43,r,m⟩ 5 ⟨p+51,r,q⟩ := t5
  have qa : (q 112).toNat = a := by simp [q,z,v,wr,a]
  have qb : (q 113).toNat = b := by
    simpa [q,wr,b] using alloc_add_exact (rfl : (m (A+j)).toNat = _) h109 fit
  have qp : (q 106).toNat = A+j := by simpa [q,z,v,wr] using h106
  have qo : (q 82).toNat = 1 := by simpa [q,z,v,wr] using h82
  have f (k : Nat) (h112 : k≠112) (h113 : k≠113) : q k=m k := by
    simp [q,z,v,wr,h112,h113]
  have t6 := branch (a:=112) (b:=113) (i:=p+54) t5' (e 51 (by decide)) (by decide) (by decide)
  have c1 : q 112 < q 113 ↔ a<b := by rw [BitVec.lt_def,qa,qb]
  have c2 : q 113 < q 112 ↔ b<a := by rw [BitVec.lt_def,qa,qb]
  by_cases hl : a<b
  · rw [ite_eq_left (c1.mpr hl)] at t6
    refine ⟨6,by decide,q,?_,qa,qb,?_,fun k _ h1 h2 => f k h1 h2⟩
    · rw [ite_eq_right (show ¬b<a by omega)]; exact t6
    · rw [ite_eq_right (show a≠b by omega)]; exact qp
  · rw [ite_eq_right (mt c1.mp hl)] at t6
    have t7 := branch (a:=113) (b:=112) (i:=p+59) t6 (e 52 (by decide)) (by decide) (by decide)
    by_cases hh : b<a
    · rw [ite_eq_left (c2.mpr hh)] at t7
      refine ⟨7,by decide,q,?_,qa,qb,?_,fun k _ h1 h2 => f k h1 h2⟩
      · rw [ite_eq_left hh]; exact t7
      · rw [ite_eq_right (show a≠b by omega)]; exact qp
    · rw [ite_eq_right (mt c2.mp hh)] at t7
      have eq : a=b := by omega
      have t8 := add (i:=106) (a:=106) (b:=82) t7 (e 53 (by decide)) rfl (by decide) (by decide)
      let u := wr q 106 (q 106+q 82)
      have up : (u 106).toNat = A+(j+1) := by
        simpa [u,wr,Nat.add_assoc] using alloc_add_exact qp qo (by omega)
      refine ⟨8,by decide,u,?_,?_,?_,?_,?_⟩
      · rw [ite_eq_right hh]; exact t8
      · simpa [u,wr] using qa
      · simpa [u,wr] using qb
      · rw [ite_eq_left eq]; exact up
      · intro k h0 h1 h2; simpa [u,wr,h0] using f k h1 h2

/-- The actual two-column output write at PCs 65..71. If the next row fits,
    its key and original-index mask are written to separate columns and
    the output pointer increases. All other data cells are preserved. -/
theorem direct_merge_emit {B C k : Nat}
    (hB : 128 ≤ B) (hk : k<C) (fence : (m 127).toNat ≤ B)
    (room : B+2*C < 2^w)
    (ptr : (m 108).toNat = B+k) (cap : (m 117).toNat = B+C)
    (stride : (m 111).toNat = C)
    (one : (m 82).toNat = 1) (zero : (m 83).toNat = 0)
    (e : DirectBuildAt P p) (r : Nat) :
    ∃ u, Traced P ρ ⟨p+65,r,m⟩ 6 ⟨p+43,r,u⟩ ∧
      u (B+k) = m 112 ∧ u (B+C+k) = m 115 ∧
      (u 108).toNat = B+(k+1) ∧
      (∀ a, a≠108 → a≠116 → a≠B+k → a≠B+C+k → u a=m a) := by
  have c : m 108 < m 117 := by rw [BitVec.lt_def,ptr,cap]; omega
  have t0 := beginTrace P ρ (p+65) r m
  have t1 := branch (a:=108) (b:=117) (i:=p+67) t0 (e 65 (by decide)) (by decide) (by decide)
  rw [ite_eq_left c] at t1
  have t2 := store (a:=108) (b:=112) t1 (e 67 (by decide)) (by decide) (by decide)
    (by rw [ptr]; omega) (by rw [ptr]; omega)
  let v := wr m (B+k) (m 112)
  have t2' : Traced P ρ ⟨p+65,r,m⟩ 2 ⟨p+68,r,v⟩ := by simpa only [ptr,v] using t2
  have vp : (v 108).toNat = B+k := by simpa [v,wr,show 108≠B+k by omega] using ptr
  have vs : (v 111).toNat = C := by simpa [v,wr,show 111≠B+k by omega] using stride
  have t3 := add (i:=116) (a:=108) (b:=111) t2' (e 68 (by decide)) rfl (by decide) (by decide)
  let z := wr v 116 (v 108+v 111)
  have t3' : Traced P ρ ⟨p+65,r,m⟩ 3 ⟨p+69,r,z⟩ := t3
  have zp : (z 116).toNat = B+C+k := by
    simpa [z,wr,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using alloc_add_exact vp vs (by omega)
  have zf : (z 127).toNat ≤ B := by simpa [z,v,wr,show 127≠B+k by omega] using fence
  have t4 := store (a:=116) (b:=115) t3' (e 69 (by decide)) (by decide) (by decide)
    (by rw [zp]; omega) (by rw [zp]; omega)
  let a := wr z (B+C+k) (m 115)
  have t4' : Traced P ρ ⟨p+65,r,m⟩ 4 ⟨p+70,r,a⟩ := by
    simpa only [zp,a,show z 115=m 115 by simp [z,v,wr,show 115≠B+k by omega]] using t4
  have ap : (a 108).toNat = B+k := by
    simpa [a,z,wr,show 108≠B+C+k by omega] using vp
  have ao : (a 82).toNat = 1 := by
    simpa [a,z,v,wr,show 82≠B+k by omega,show 82≠B+C+k by omega] using one
  have t5 := add (i:=108) (a:=108) (b:=82) t4' (e 70 (by decide)) rfl (by decide) (by decide)
  let u := wr a 108 (a 108+a 82)
  have t5' : Traced P ρ ⟨p+65,r,m⟩ 5 ⟨p+71,r,u⟩ := t5
  have up : (u 108).toNat = B+(k+1) := by
    simpa [u,wr,Nat.add_assoc] using alloc_add_exact ap ao (by omega)
  have f (i : Nat) (h1 : i≠108) (h2 : i≠116) (h3 : i≠B+k) (h4 : i≠B+C+k) :
      u i=m i := by simp [u,a,z,v,wr,h1,h2,h3,h4]
  have uncond : u 83 < u 82 := by
    rw [BitVec.lt_def,f 83 (by decide) (by decide) (by omega) (by omega),
      f 82 (by decide) (by decide) (by omega) (by omega),zero,one]; decide
  have t6 := branch (a:=83) (b:=82) (i:=p+43) t5' (e 71 (by decide)) (by decide) (by decide)
  rw [ite_eq_left uncond] at t6
  have hC : C ≠ 0 := by omega
  refine ⟨u,t6,?_,?_,up,f⟩
  · simp [u,a,z,v,wr,hC,show B+k≠108 by omega,show B+k≠116 by omega,show B+k≠B+C+k by omega]
  · simp [u,a,wr,hC,show B+C+k≠108 by omega]

#print axioms direct_merge_choose_both
#print axioms direct_merge_emit
end MergeTrace
end Stage51.Composition
