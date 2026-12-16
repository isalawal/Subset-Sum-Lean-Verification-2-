import Stage49.ram.proof.Ties
import SplitCode
import Stage49.bounds.proof.Dispatch

namespace Stage49.RAM
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Randomness Stage49.Ties
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def middle (n : Nat) := 487*n/1000
def flags (n : Nat) := dest n+n

def setupCode (_ : Nat) : List Instr :=
  [.one 4, .sub 3 4 4, .add 5 4 4, .add 6 5 5, .add 6 6 6, .add 12 6 5,
   .mul 6 12 12, .mul 6 6 12, .div 14 6 5,
   .add 12 12 5, .add 12 12 4, .sub 14 14 12,
   .mul 0 0 14, .div 0 0 6, .add 1 0 0]

variable {w n : Nat} (pre tail : List Instr) (ρ : Mem w) (r : Nat)

private theorem pc1 : (splice pre setupCode tail).getD (pre.length+1) .reject =
    .sub 3 4 4 := at_pc pre tail setupCode 1 (by simp [setupCode])
private theorem pc2 : (splice pre setupCode tail).getD (pre.length+2) .reject =
    .add 5 4 4 := at_pc pre tail setupCode 2 (by simp [setupCode])
private theorem pc3 : (splice pre setupCode tail).getD (pre.length+3) .reject =
    .add 6 5 5 := at_pc pre tail setupCode 3 (by simp [setupCode])
private theorem pc4 : (splice pre setupCode tail).getD (pre.length+4) .reject =
    .add 6 6 6 := at_pc pre tail setupCode 4 (by simp [setupCode])
private theorem pc5 : (splice pre setupCode tail).getD (pre.length+5) .reject =
    .add 12 6 5 := at_pc pre tail setupCode 5 (by simp [setupCode])
private theorem pc6 : (splice pre setupCode tail).getD (pre.length+6) .reject =
    .mul 6 12 12 := at_pc pre tail setupCode 6 (by simp [setupCode])
private theorem pc7 : (splice pre setupCode tail).getD (pre.length+7) .reject =
    .mul 6 6 12 := at_pc pre tail setupCode 7 (by simp [setupCode])
private theorem pc8 : (splice pre setupCode tail).getD (pre.length+8) .reject =
    .div 14 6 5 := at_pc pre tail setupCode 8 (by simp [setupCode])
private theorem pc9 : (splice pre setupCode tail).getD (pre.length+9) .reject =
    .add 12 12 5 := at_pc pre tail setupCode 9 (by simp [setupCode])
private theorem pc10 : (splice pre setupCode tail).getD (pre.length+10) .reject =
    .add 12 12 4 := at_pc pre tail setupCode 10 (by simp [setupCode])
private theorem pc11 : (splice pre setupCode tail).getD (pre.length+11) .reject =
    .sub 14 14 12 := at_pc pre tail setupCode 11 (by simp [setupCode])
private theorem pc12 : (splice pre setupCode tail).getD (pre.length+12) .reject =
    .mul 0 0 14 := at_pc pre tail setupCode 12 (by simp [setupCode])
private theorem pc13 : (splice pre setupCode tail).getD (pre.length+13) .reject =
    .div 0 0 6 := at_pc pre tail setupCode 13 (by simp [setupCode])
private theorem pc14 : (splice pre setupCode tail).getD (pre.length+14) .reject =
    .add 1 0 0 := at_pc pre tail setupCode 14 (by simp [setupCode])

def prep (m : Mem w) :=
  let t := (1 : BitVec w)+1
  let f := t+t
  let e := f+f
  let d := e+t
  let h := d*d
  let p := h*d
  let q := p/t
  let g := d+t+1
  let z := q-g
  let x := m 0*z
  let y := x/p
  let m := wr (wr (wr m 4 1) 3 0) 5 t
  let m := wr (wr (wr m 6 f) 6 e) 12 d
  let m := wr (wr (wr m 6 h) 6 p) 14 q
  let m := wr (wr (wr m 12 (d+t)) 12 g) 14 z
  wr (wr (wr m 0 x) 0 y) 1 (y+y)

private theorem prepare (m : Mem w) :
    drive (splice pre setupCode tail) ρ 15 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+15,r,prep m⟩ := by
  have pc0 : (splice pre setupCode tail).getD pre.length .reject =
    .one 4 := at_pc pre tail setupCode 0 (by simp [setupCode])
  simp +decide only [drive,tick,pc0,pc1,pc2,pc3,pc4,pc5,pc6,pc7,pc8,
    pc9,pc10,pc11,pc12,pc13,pc14,↓reduceIte,BitVec.sub_self,Nat.add_assoc,Nat.reduceAdd]
  rfl

private theorem frame (m : Mem w) (i : Nat) (hi : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ 15 ≤ i) :
    prep m i = m i := by
  simp only [prep,wr,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 1 by omega),
    ite_eq_right (show i ≠ 3 by omega),ite_eq_right (show i ≠ 4 by omega),
    ite_eq_right (show i ≠ 5 by omega),ite_eq_right (show i ≠ 6 by omega),
    ite_eq_right (show i ≠ 12 by omega),ite_eq_right (show i ≠ 14 by omega)]

private theorem prep_ready {m : Mem w} (hs : (m 0).toNat = n)
    (hb : (m 2).toNat = flags n) (hr : 1000*n < 2^w) (hn : 2 ≤ n) :
    Slots (prep m) (flags n) (2*middle n) (middle n) := by
  let t := (1 : BitVec w)+1
  let f := t+t
  let e := f+f
  let d := e+t
  let h := d*d
  let p := h*d
  let q := p/t
  let g := d+t+1
  let z := q-g
  let x := m 0*z
  let y := x/p
  have ho : (1 : BitVec w).toNat = 1 := BitVec.toNat_one (by cases w <;> simp at * <;> omega)
  have ht : t.toNat = 2 := by unfold t; rw [scan_nat_add _ _ (by omega),ho]
  have hf : f.toNat = 4 := by unfold f; rw [scan_nat_add _ _ (by omega),ht]
  have he : e.toNat = 8 := by unfold e; rw [scan_nat_add _ _ (by omega),hf]
  have hd : d.toNat = 10 := by unfold d; rw [scan_nat_add _ _ (by omega),he,ht]
  have hh : h.toNat = 100 := by
    unfold h; rw [BitVec.toNat_mul,hd,Nat.mod_eq_of_lt (by omega)]
  have hp : p.toNat = 1000 := by
    unfold p; rw [BitVec.toNat_mul,hh,hd,Nat.mod_eq_of_lt (by omega)]
  have hq : q.toNat = 500 := by unfold q; rw [BitVec.toNat_udiv,hp,ht]
  have hg : g.toNat = 13 := by
    unfold g
    rw [BitVec.toNat_add,BitVec.toNat_add,hd,ht,ho,
      Nat.mod_eq_of_lt (by omega : 10+2 < 2^w),Nat.mod_eq_of_lt (by omega)]
  have hz : z.toNat = 487 := by
    unfold z
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,hq,hg]; decide),hq,hg]
  have hx : x.toNat = 487*n := by
    unfold x
    rw [BitVec.toNat_mul,hs,hz,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  have hy : y.toNat = middle n := by unfold y; rw [BitVec.toNat_udiv,hx,hp]; rfl
  refine ⟨hy,?_,hb,rfl,ho,?_,?_,by omega⟩
  · change (y+y).toNat = _
    rw [scan_nat_add _ _ (by unfold middle at hy; omega),hy]; omega
  · unfold flags dest; omega
  · unfold flags dest middle; omega

theorem middle_le : 2*middle n ≤ n := by unfold middle; omega

private theorem setup_margin (x : Instance n) (hn : 2 ≤ n) : 1000*n < 2^wordLength n x.bits := by
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  have hw := stage_pow_mono (show n+10 ≤ wordLength n x.bits by unfold wordLength; omega)
  rw [Nat.pow_add,show 2^10 = (1024:Nat) by decide] at hw
  have hh := stage_n_le_pow n
  omega

/-- First 57 fast-source instructions. Entry from a saved input with [0] = n+2
    and [2] = 129*n+1. The split reads fresh words immediately after the ties. -/
def body (k : Nat) := code k ++ (setupCode (k+29) ++ splitCode (k+44))
def pipeline (pre tail : List Instr) := pre ++ (body pre.length ++ tail)

theorem body_length (k : Nat) : (body k).length = 57 := rfl

structure Ready (x : Instance n) (σ m₀ : Mem w) (r N : Nat) (m : Mem w) : Prop where
  ceiling : Ceiling n N
  saved : Saved x m
  factor : (m 7).toNat = scale n N
  firstTarget : (m 15).toNat = x.t*scale n N
  tied : ∀ j, j < n → (m (dest n+j)).toNat = transformed x σ r N j
  closed : Slots m (flags n+2*middle n) 0 0
  mask : holds m (flags n) (splitMask σ (2*middle n) (middle n) (r+n))
  length : (splitMask σ (2*middle n) (middle n) (r+n)).length = 2*middle n
  balanced : (splitMask σ (2*middle n) (middle n) (r+n)).count true = middle n
  frame : ∀ j, Keep n (n+2*middle n) j → m j = m₀ j

private theorem ready_of_split {x : Instance n} {N : Nat} {m m₀ m' : Mem w}
    (hn : 2 ≤ n) (h : Output x ρ m₀ r N m)
    (hc : Slots m' (flags n+2*middle n) 0 0)
    (hm : holds m' (flags n) (splitMask ρ (2*middle n) (middle n) (r+n)))
    (hf : ∀ i, 7 ≤ i → i < flags n ∨ flags n+2*middle n ≤ i → m' i = prep m i) :
    Ready x ρ m₀ r N m' := by
  have same (i : Nat) (hi : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ 15 ≤ i)
      (ho : i < flags n ∨ flags n+2*middle n ≤ i) : m' i = m i :=
    (hf i (by omega) ho).trans (frame m i hi)
  have hs := split_counts ρ (r+n) (show middle n ≤ 2*middle n by omega)
  refine ⟨h.ceiling, ⟨?_,?_⟩,?_,?_,?_,hc,hm,hs.1,hs.2,?_⟩
  · intro i hi
    rw [same _ (by unfold base; omega) (by unfold flags base dest; omega),h.saved.input _ hi]
  · rw [same _ (by unfold base; omega) (by unfold flags base dest; omega),h.saved.target]
  · rw [same _ (by omega) (by unfold flags dest; omega),h.factor]
  · rw [same _ (by omega) (by unfold flags dest; omega),h.firstTarget]
  · intro i hi
    rw [same _ (by unfold dest; omega) (by unfold flags; omega),h.tied _ hi]
  · intro i hi
    unfold Keep at hi
    rw [same _ (by omega) (by unfold flags; unfold dest at *; omega),h.frame _ (by unfold Keep; omega)]

theorem pipeline_drive (x : Instance n) (σ m : Mem (wordLength n x.bits)) (hn : 2 ≤ n)
    (hs : Saved x m) (hsize : (m 0).toNat = n+2) (hdest : (m 2).toNat = dest n) :
    ∃ t N out, t ≤ 57*n+34 ∧ Ready x σ m r N out ∧
    drive (pipeline pre tail) σ t ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+57,r+n+2*middle n,out⟩ := by
  let p := pre ++ code pre.length
  let q := p ++ setupCode p.length
  let rest := splitCode q.length ++ tail
  have hp : p.length = pre.length+29 := by rw [show p=pre ++ code pre.length from rfl,List.length_append]; rfl
  have hq : q.length = pre.length+44 := by
    rw [show q=p ++ setupCode p.length from rfl,List.length_append,hp]; rfl
  obtain ⟨t,N,b,hb,h1,d1⟩ := tie_saved pre (setupCode p.length ++ rest) r x σ m hn hs hsize hdest
  have d2 := prepare p rest σ (r+n) b
  have h2 := prep_ready h1.size h1.endPtr (setup_margin x hn) hn
  obtain ⟨out,d3,hc,hm,hf⟩ := split_drive q tail σ h2 (r+n)
  have e1 : prog pre (setupCode p.length ++ rest) = pipeline pre tail := by
    simp only [prog,rest,hp,hq,pipeline,body,List.append_assoc]
  have e2 : splice p setupCode rest = pipeline pre tail := by
    simp only [splice,rest,hp,hq,pipeline,body]
    simp only [p,List.append_assoc]
  have e3 : splice q splitCode tail = pipeline pre tail := by
    simp only [splice,hq,pipeline,body]
    simp only [q,hp,p,List.append_assoc]
  rw [e1] at d1
  rw [e2,hp] at d2
  rw [e3,hq] at d3
  exact ⟨_,N,out,by have := middle_le (n:=n); omega,
    ready_of_split σ r hn h1 hc hm hf,chain (chain d1 d2) d3⟩

/-- On the fast guard, the first 118 physical instructions run from the
    official input to the split continuation. The suffix remains arbitrary. -/
theorem dispatch_pipeline (slow : Nat) (x : Instance n)
    (σ : Mem (wordLength n x.bits)) (hg : Bounds.guarded n x.bits) :
    ∃ t N m out, t ≤ 69*n+75 ∧ Ready x σ m 0 N out ∧
    drive (pipeline (Bounds.dispatch slow 61) tail) σ t ⟨0,0,loadWords _ x.input⟩ =
      .running ⟨118,n+2*middle n,out⟩ := by
  have hn : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2^256) hg.1
  obtain ⟨t,m,ht,hd,hc⟩ := Bounds.dispatch_drive slow 61 (body 61 ++ tail) x hn σ
  rw [ite_eq_left hg] at hd
  have hi := copy_values x hn hc
  obtain ⟨u,N,out,hu,ho,hd'⟩ := pipeline_drive (Bounds.dispatch slow 61) tail 0 x σ m hn
    ⟨hi.1,hi.2⟩ hc.end_cell (by rw [hc.dest_cell]; unfold dest; omega)
  rw [Nat.zero_add] at hd'
  exact ⟨t+u,N,m,out,by omega,ho,chain hd hd'⟩

#print axioms pipeline_drive
#print axioms dispatch_pipeline
end Stage49.RAM
