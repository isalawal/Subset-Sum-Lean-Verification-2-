import Submission.OfficialBounds
import Stage48.ram.proof.Words

namespace Stage49.Ties
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def code (k : Nat) : List Instr :=
  [.one 3, .sub 4 3 3, .sub 0 0 3, .sub 0 0 3, .sub 11 2 3, .sub 1 11 0,
   .add 5 0 0, .add 5 5 0, .add 5 5 5, .add 5 5 5, .one 6,
   .blt 6 5 (k+13), .blt 4 3 (k+15),
   .add 6 6 6, .blt 4 3 (k+11),
   .mul 7 0 6, .add 7 7 3,
   .load 12 1, .mul 12 12 7, .rand 13, .rem 13 13 6, .add 13 13 3,
   .add 12 12 13, .store 2 12, .add 1 1 3, .add 2 2 3, .blt 1 11 (k+17),
   .load 12 1, .mul 15 12 7]

def prog (pre tail : List Instr) := pre ++ (code pre.length ++ tail)
abbrev Mem (w : Nat) := Nat → BitVec w
variable {w n : Nat} (pre tail : List Instr) (ρ : Mem w) (r : Nat)

private theorem seq {P : List Instr} {σ : Mem w} {s t u : Config w} {a b : Nat}
    (ha : drive P σ a s = .running t) (hb : drive P σ b t = .running u) :
    drive P σ (a+b) s = .running u := by rw [drive_add,ha]; exact hb

private theorem fetch (i : Nat) (h : i < 29) :
    (prog pre tail).getD (pre.length+i) .reject = (code pre.length).getD i .reject := by
  simp only [prog,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i < (code pre.length).length from h)]

private theorem pc0 : (prog pre tail).getD (pre.length+0) .reject =
    .one 3 := fetch pre tail 0 (by decide)
private theorem pc1 : (prog pre tail).getD (pre.length+1) .reject =
    .sub 4 3 3 := fetch pre tail 1 (by decide)
private theorem pc2 : (prog pre tail).getD (pre.length+2) .reject =
    .sub 0 0 3 := fetch pre tail 2 (by decide)
private theorem pc3 : (prog pre tail).getD (pre.length+3) .reject =
    .sub 0 0 3 := fetch pre tail 3 (by decide)
private theorem pc4 : (prog pre tail).getD (pre.length+4) .reject =
    .sub 11 2 3 := fetch pre tail 4 (by decide)
private theorem pc5 : (prog pre tail).getD (pre.length+5) .reject =
    .sub 1 11 0 := fetch pre tail 5 (by decide)
private theorem pc6 : (prog pre tail).getD (pre.length+6) .reject =
    .add 5 0 0 := fetch pre tail 6 (by decide)
private theorem pc7 : (prog pre tail).getD (pre.length+7) .reject =
    .add 5 5 0 := fetch pre tail 7 (by decide)
private theorem pc8 : (prog pre tail).getD (pre.length+8) .reject =
    .add 5 5 5 := fetch pre tail 8 (by decide)
private theorem pc9 : (prog pre tail).getD (pre.length+9) .reject =
    .add 5 5 5 := fetch pre tail 9 (by decide)
private theorem pc10 : (prog pre tail).getD (pre.length+10) .reject =
    .one 6 := fetch pre tail 10 (by decide)
private theorem pc11 : (prog pre tail).getD (pre.length+11) .reject =
    .blt 6 5 (pre.length+13) := fetch pre tail 11 (by decide)
private theorem pc12 : (prog pre tail).getD (pre.length+12) .reject =
    .blt 4 3 (pre.length+15) := fetch pre tail 12 (by decide)
private theorem pc13 : (prog pre tail).getD (pre.length+13) .reject =
    .add 6 6 6 := fetch pre tail 13 (by decide)
private theorem pc14 : (prog pre tail).getD (pre.length+14) .reject =
    .blt 4 3 (pre.length+11) := fetch pre tail 14 (by decide)
private theorem pc15 : (prog pre tail).getD (pre.length+15) .reject =
    .mul 7 0 6 := fetch pre tail 15 (by decide)
private theorem pc16 : (prog pre tail).getD (pre.length+16) .reject =
    .add 7 7 3 := fetch pre tail 16 (by decide)
private theorem pc17 : (prog pre tail).getD (pre.length+17) .reject =
    .load 12 1 := fetch pre tail 17 (by decide)
private theorem pc18 : (prog pre tail).getD (pre.length+18) .reject =
    .mul 12 12 7 := fetch pre tail 18 (by decide)
private theorem pc19 : (prog pre tail).getD (pre.length+19) .reject =
    .rand 13 := fetch pre tail 19 (by decide)
private theorem pc20 : (prog pre tail).getD (pre.length+20) .reject =
    .rem 13 13 6 := fetch pre tail 20 (by decide)
private theorem pc21 : (prog pre tail).getD (pre.length+21) .reject =
    .add 13 13 3 := fetch pre tail 21 (by decide)
private theorem pc22 : (prog pre tail).getD (pre.length+22) .reject =
    .add 12 12 13 := fetch pre tail 22 (by decide)
private theorem pc23 : (prog pre tail).getD (pre.length+23) .reject =
    .store 2 12 := fetch pre tail 23 (by decide)
private theorem pc24 : (prog pre tail).getD (pre.length+24) .reject =
    .add 1 1 3 := fetch pre tail 24 (by decide)
private theorem pc25 : (prog pre tail).getD (pre.length+25) .reject =
    .add 2 2 3 := fetch pre tail 25 (by decide)
private theorem pc26 : (prog pre tail).getD (pre.length+26) .reject =
    .blt 1 11 (pre.length+17) := fetch pre tail 26 (by decide)
private theorem pc27 : (prog pre tail).getD (pre.length+27) .reject =
    .load 12 1 := fetch pre tail 27 (by decide)
private theorem pc28 : (prog pre tail).getD (pre.length+28) .reject =
    .mul 15 12 7 := fetch pre tail 28 (by decide)

def wr (m : Mem w) (i : Nat) (v : BitVec w) : Mem w :=
  fun j => if j=i then v else m j

def init (m : Mem w) : Mem w :=
  let a := m 0-1-1
  let d := m 2-1
  let b := a+a+a
  let p := wr (wr m 3 1) 4 0
  let p := wr (wr p 0 (m 0-1)) 0 a
  let p := wr (wr p 11 d) 1 (d-a)
  let p := wr (wr p 5 (a+a)) 5 b
  wr (wr (wr p 5 (b+b)) 5 (b+b+(b+b))) 6 1

def grow (m : Mem w) := wr m 6 (m 6+m 6)

def setup (m : Mem w) :=
  wr (wr m 7 (m 0*m 6)) 7 (m 0*m 6 + m 3)

def move (m : Mem w) (z : BitVec w) :=
  let a := m (m 1).toNat
  let t := a*m 7
  let u := z % m 6
  let p := wr (wr m 12 a) 12 t
  let p := wr (wr (wr p 13 z) 13 u) 13 (u+m 3)
  let v := t+(u+m 3)
  let p := wr (wr p 12 v) (m 2).toNat v
  wr (wr p 1 (m 1+m 3)) 2 (m 2+m 3)

def finish (m : Mem w) :=
  wr (wr m 12 (m (m 1).toNat)) 15 (m (m 1).toNat*m 7)

private theorem first (m : Mem w) :
    drive (prog pre tail) ρ 11 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+11,r,init m⟩ := by
  have h0 := pc0 pre tail
  simp only [Nat.add_zero] at h0
  simp +decide only [drive,tick,h0,pc1,pc2,pc3,pc4,pc5,pc6,pc7,pc8,pc9,pc10,
    ↓reduceIte,BitVec.sub_self,Nat.add_assoc,Nat.reduceAdd]
  rfl

private theorem dbl (m : Mem w) (h : (m 6).toNat < (m 5).toNat)
    (hj : (m 4).toNat < (m 3).toNat) :
    drive (prog pre tail) ρ 3 ⟨pre.length+11,r,m⟩ =
      .running ⟨pre.length+11,r,grow m⟩ := by
  simp +decide only [drive,tick,pc11,pc13,pc14,BitVec.lt_def,h,hj,
    ↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
  rfl

private theorem rest (m : Mem w) (h : ¬ (m 6).toNat < (m 5).toNat)
    (hj : (m 4).toNat < (m 3).toNat) :
    drive (prog pre tail) ρ 4 ⟨pre.length+11,r,m⟩ =
      .running ⟨pre.length+17,r,setup m⟩ := by
  simp +decide only [drive,tick,pc11,pc12,pc15,pc16,BitVec.lt_def,h,hj,
    ↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
  rfl

private theorem advance (m : Mem w) (h : 16 ≤ (m 2).toNat) :
    drive (prog pre tail) ρ 10 ⟨pre.length+17,r,m⟩ =
      .running ⟨if (m 1+m 3).toNat < (m 11).toNat then pre.length+17 else pre.length+27,
        r+1,move m (ρ r)⟩ := by
  have h1 : 1 ≠ (m 2).toNat := by omega
  have h2 : 2 ≠ (m 2).toNat := by omega
  have h3 : 3 ≠ (m 2).toNat := by omega
  have h11 : 11 ≠ (m 2).toNat := by omega
  simp +decide only [drive,tick,pc17,pc18,pc19,pc20,pc21,pc22,pc23,pc24,pc25,pc26,
    BitVec.lt_def,h1,h2,h3,h11,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
  rfl

private theorem last (m : Mem w) :
    drive (prog pre tail) ρ 2 ⟨pre.length+27,r,m⟩ =
      .running ⟨pre.length+29,r,finish m⟩ := by
  simp +decide only [drive,tick,pc27,pc28,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
  rfl

def base (n : Nat) := 128*n
def dest (n : Nat) := 129*n+1
def scale (n N : Nat) := n*N+1
def Ceiling (n N : Nat) : Prop :=
  12*n ≤ N ∧ N ≤ 24*n ∧ ∃ k, N=2^k ∧ ∀ i < k, 2^i < 12*n

private structure Head (m₀ : Mem w) (n N : Nat) (m : Mem w) : Prop where
  size : (m 0).toNat = n
  ptr : (m 1).toNat = base n
  out : (m 2).toNat = dest n
  one : (m 3).toNat = 1
  zero : (m 4).toNat = 0
  lim : (m 5).toNat = 12*n
  power : (m 6).toNat = N
  goal : (m 11).toNat = base n+n
  frame : ∀ j, 8 ≤ j → j ≠ 11 → m j = m₀ j

private theorem init_ok {m : Mem w} (h0 : (m 0).toNat = n+2)
    (h1 : (1 : BitVec w).toNat = 1) (h2 : (m 2).toNat = dest n)
    (hr : 128*n+n+1 < 2^w) (hn : 2 ≤ n) : Head m n 1 (init m) := by
  unfold dest at h2
  have ha : (m 0-1).toNat = n+1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),h0,h1]; omega
  have ha' : (m 0-1-1).toNat = n := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),ha,h1]; omega
  have hd : (m 2-1).toNat = base n+n := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),h2,h1]
    unfold base; omega
  have hb : ((m 0-1-1)+(m 0-1-1)).toNat = 2*n := by
    rw [scan_nat_add _ _ (by omega)]; omega
  let b := m 0-1-1+(m 0-1-1)+(m 0-1-1)
  have hh : b.toNat = 3*n := by
    unfold b
    rw [scan_nat_add _ _ (by omega)]; omega
  have h6 : (b+b).toNat = 6*n := by rw [scan_nat_add _ _ (by omega)]; omega
  refine ⟨ha',?_,?_,h1,rfl,?_,h1,hd,?_⟩
  · change (m 2-1-(m 0-1-1)).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),ha',hd]
    omega
  · change (m 2).toNat = dest n
    unfold dest; omega
  · change (b+b+(b+b)).toNat = _
    rw [scan_nat_add _ _ (by omega)]; omega
  · intro j hj h11
    simp only [init,wr,ite_eq_right h11,ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega),ite_eq_right (show j ≠ 3 by omega),
      ite_eq_right (show j ≠ 4 by omega),ite_eq_right (show j ≠ 5 by omega),
      ite_eq_right (show j ≠ 6 by omega)]

private theorem search (m₀ : Mem w) (n j k : Nat) (m : Mem w) (_hn : 2 ≤ n)
    (hr : 24*n < 2^w) (hjk : j+k = 12*n) (hp : 2^j ≤ 24*n)
    (hl : ∀ i < j, 2^i < 12*n) (h : Head m₀ n (2^j) m) :
    ∃ t N m', t ≤ 3*k+4 ∧ Ceiling n N ∧ Head m₀ n N m' ∧
    drive (prog pre tail) ρ t ⟨pre.length+11,r,m⟩ =
      .running ⟨pre.length+17,r,setup m'⟩ := by
  induction k generalizing j m with
  | zero =>
    have hj : 12*n ≤ 2^j := by have : j < 2^j := Nat.lt_two_pow_self; omega
    exact ⟨4,_,m,by decide,⟨hj,hp,j,rfl,hl⟩,h,rest pre tail ρ r m
      (by rw [h.power,h.lim]; omega) (by rw [h.zero,h.one]; decide)⟩
  | succ k ih =>
    by_cases hj : 12*n ≤ 2^j
    · exact ⟨4,_,m,by omega,⟨hj,hp,j,rfl,hl⟩,h,rest pre tail ρ r m
        (by rw [h.power,h.lim]; omega) (by rw [h.zero,h.one]; decide)⟩
    have hd := dbl pre tail ρ r m (by rw [h.power,h.lim]; omega) (by rw [h.zero,h.one]; decide)
    have hg : Head m₀ n (2^(j+1)) (grow m) := by
      refine ⟨h.size,h.ptr,h.out,h.one,h.zero,h.lim,?_,h.goal,?_⟩
      · change (m 6+m 6).toNat = _
        rw [Nat.pow_succ,scan_nat_add _ _ (by rw [h.power]; omega),h.power]; omega
      · intro i hi hx
        simpa only [grow,wr,ite_eq_right (show i ≠ 6 by omega)] using h.frame i hi hx
    have hprev (i : Nat) (hi : i < j+1) : 2^i < 12*n := by
      by_cases he : i = j
      · subst i; omega
      · exact hl i (by omega)
    obtain ⟨t,N,m',ht,hN,hh,hd'⟩ := ih (j+1) (grow m) (by omega) (by rw [Nat.pow_succ]; omega) hprev hg
    exact ⟨3+t,N,m',by omega,hN,hh,seq hd hd'⟩

def Keep (n i j : Nat) :=
  (8 ≤ j ∧ j ≤ 10) ∨ (16 ≤ j ∧ (j < dest n ∨ dest n+i ≤ j))

def tie (ρ : Mem w) (r N i : Nat) := (ρ (r+i)).toNat % N+1

def transformed (x : Instance n) (ρ : Mem w) (r N i : Nat) :=
  weight x i*scale n N + tie ρ r N i

structure Saved (x : Instance n) (m : Mem w) : Prop where
  input : ∀ i, i < n → (m (base n+i)).toNat = weight x i
  target : (m (base n+n)).toNat = x.t

structure State (x : Instance n) (ρ m₀ : Mem w) (r N i : Nat) (m : Mem w) : Prop where
  size : (m 0).toNat = n
  ptr : (m 1).toNat = base n+i
  out : (m 2).toNat = dest n+i
  one : (m 3).toNat = 1
  zero : (m 4).toNat = 0
  power : (m 6).toNat = N
  factor : (m 7).toNat = scale n N
  goal : (m 11).toNat = base n+n
  frame : ∀ j, Keep n i j → m j = m₀ j
  result : ∀ j, j < i → (m (dest n+j)).toNat = transformed x ρ r N j

variable {x : Instance n} {N i : Nat} {m₀ : Mem w}

private theorem big (x : Instance n) (hn : 2 ≤ n) (hN : Ceiling n N) :
    2^x.bits * scale n N + N < 2^wordLength n x.bits := by
  have hb : 1 ≤ x.bits := by unfold Instance.bits; omega
  have h := Stage48.RAM.key_room n x.bits N hn hb hN.2.1
  rw [Nat.mul_assoc, Nat.mul_comm (n*N+1)] at h
  have hs : N ≤ n*N+1 := by
    have := Nat.mul_le_mul_right N (by omega : 1 ≤ n)
    rw [Nat.one_mul] at this; omega
  have hp : n*N+1 ≤ 2^x.bits*(n*N+1) := by
    simpa using Nat.mul_le_mul_right (n*N+1) (Nat.pow_pos (a:=2) (n:=x.bits) (by decide))
  have hf := Nat.mul_le_mul_right (2^x.bits*(n*N+1)) (by omega : 2 ≤ 128*n)
  unfold scale; omega

private theorem setup_ok (x : Instance n) (σ : Mem (wordLength n x.bits)) (r : Nat)
    (hn : 2 ≤ n) (hN : Ceiling n N)
    {m₀ m : Mem (wordLength n x.bits)} (h : Head m₀ n N m) :
    State x σ m₀ r N 0 (setup m) := by
  have h1 : 1 ≤ 2^x.bits := Nat.pow_pos (by decide)
  have hs := big x hn hN
  have h2 := Nat.mul_le_mul_right (scale n N) h1
  rw [Nat.one_mul] at h2
  refine ⟨h.size,h.ptr,h.out,h.one,h.zero,h.power,?_,h.goal,?_,by intros; omega⟩
  · change (m 0*m 6+m 3).toNat = _
    have h0 := h.size
    have hp := h.power
    have ho := h.one
    unfold scale at *
    rw [BitVec.toNat_add,BitVec.toNat_mul,h0,hp,ho,
      Nat.mod_eq_of_lt (by omega : n*N < 2^wordLength n x.bits),
      Nat.mod_eq_of_lt (by omega)]
  · intro j hj
    unfold Keep at hj
    simpa only [setup,wr,ite_eq_right (show j ≠ 7 by omega)] using h.frame j (by omega) (by omega)

private theorem next (x : Instance n) (σ m₀ m : Mem (wordLength n x.bits))
    (hn : 2 ≤ n) (hN : Ceiling n N) (saved : Saved x m₀)
    (hi : i < n) (h : State x σ m₀ r N i m) :
    State x σ m₀ r N (i+1) (move m (σ (r+i))) := by
  let z := σ (r+i)
  have hp := h.ptr
  have hd := h.out
  have ho := h.one
  have h6 := h.power
  have h7 := h.factor
  have hs := (word_room x hn).1
  have hsrc : base n+i < 256*n := by unfold base; omega
  have hdst : 16 ≤ (m 2).toNat ∧ (m 2).toNat+1 ≤ 256*n := by unfold dest at hd; omega
  have hv : (m (m 1).toNat).toNat = weight x i := by
    rw [hp,h.frame _ (by unfold Keep base dest; omega),saved.input _ hi]
  have hb := big x hn hN
  have hu := Nat.mod_lt z.toNat (by have := hN.1; omega : 0 < N)
  have hx := Nat.mul_le_mul_right (scale n N) (weight_bound x i)
  have hval : (m (m 1).toNat*m 7 + (z%m 6+m 3)).toNat = transformed x σ r N i := by
    rw [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_add,BitVec.toNat_umod,hv,h7,h6,ho,
      Nat.mod_eq_of_lt (by omega : weight x i*scale n N < 2^wordLength n x.bits),
      Nat.mod_eq_of_lt (by omega : z.toNat%N+1 < 2^wordLength n x.bits),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have same (j : Nat) (hj : j ≠ (m 2).toNat) (hu : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 12 ∧ j ≠ 13) :
      move m z j = m j := by
    obtain ⟨h1,h2,h12,h13⟩ := hu
    simp only [move,wr,ite_eq_right hj,ite_eq_right h1,ite_eq_right h2,
      ite_eq_right h12,ite_eq_right h13]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same _ (by omega) (by decide),h.size]
  · change (m 1+m 3).toNat = _
    rw [scan_nat_add _ _ (by omega),hp,ho]; omega
  · change (m 2+m 3).toNat = _
    rw [scan_nat_add _ _ (by omega),hd,ho]; omega
  · rw [same _ (by omega) (by decide),h.one]
  · rw [same _ (by omega) (by decide),h.zero]
  · rw [same _ (by omega) (by decide),h.power]
  · rw [same _ (by omega) (by decide),h.factor]
  · rw [same _ (by omega) (by decide),h.goal]
  · intro j hj
    unfold Keep at hj
    rw [same _ (by omega) (by omega),h.frame _ (by unfold Keep; omega)]
  · intro j hj
    by_cases he : j=i
    · subst j
      simp only [move,wr,ite_eq_right (show dest n+i ≠ 2 by omega),
        ite_eq_right (show dest n+i ≠ 1 by omega),ite_eq_left hd.symm]
      exact hval
    · rw [same _ (by omega) (by unfold dest; omega),h.result _ (by omega)]

private theorem copy_loop (x : Instance n) (σ m₀ : Mem (wordLength n x.bits))
    (hn : 2 ≤ n) (hN : Ceiling n N) (saved : Saved x m₀)
    (k i : Nat) (hi : i+(k+1)=n) (m : Mem (wordLength n x.bits))
    (h : State x σ m₀ r N i m) :
    ∃ out, State x σ m₀ r N n out ∧
    drive (prog pre tail) σ (10*(k+1)) ⟨pre.length+17,r+i,m⟩ =
      .running ⟨pre.length+27,r+n,out⟩ := by
  induction k generalizing i m with
  | zero =>
    have ht := next r x σ m₀ m hn hN saved (by omega) h
    have hd := advance pre tail σ (r+i) m (by rw [h.out]; unfold dest; omega)
    have hj : ¬ (m 1+m 3).toNat < (m 11).toNat := by
      rw [show (m 1+m 3).toNat = base n+(i+1) from ht.ptr,h.goal]; omega
    rw [ite_eq_right hj,show r+i+1=r+n by omega] at hd
    rw [show i+1=n by omega] at ht
    exact ⟨_,ht,hd⟩
  | succ k ih =>
    have ht := next r x σ m₀ m hn hN saved (by omega) h
    have hd := advance pre tail σ (r+i) m (by rw [h.out]; unfold dest; omega)
    have hj : (m 1+m 3).toNat < (m 11).toNat := by
      rw [show (m 1+m 3).toNat = base n+(i+1) from ht.ptr,h.goal]; omega
    rw [ite_eq_left hj, Nat.add_assoc r] at hd
    obtain ⟨out,hs,hg⟩ := ih (i+1) (by omega) _ ht
    rw [show 10*(k+1+1) = 10+10*(k+1) by omega]
    exact ⟨_,hs,seq hd hg⟩

private theorem t_le (x : Instance n) : x.t ≤ 2^x.bits := by
  have step (ls : List Nat) (t : Nat) : t ≤ ls.foldl max t := by
    induction ls generalizing t with
    | nil => simp
    | cons y ys ih =>
      simpa only [List.foldl_cons] using Nat.le_trans (Nat.le_max_left t y) (ih _)
  exact Nat.le_trans (step _ _) (Nat.le_of_lt (Nat.lt_log2_self (n:=x.maxValue)))

/-- A completed tie pass before the split, with the exact original instance
    and complete memory frame for a subsequent decision or verification. -/
structure Output (x : Instance n) (ρ m₀ : Mem w) (r N : Nat) (m : Mem w) : Prop where
  ceiling : Ceiling n N
  saved : Saved x m
  size : (m 0).toNat = n
  power : (m 6).toNat = N
  factor : (m 7).toNat = scale n N
  firstTarget : (m 15).toNat = x.t*scale n N
  endPtr : (m 2).toNat = dest n+n
  tied : ∀ j, j < n → (m (dest n+j)).toNat = transformed x ρ r N j
  frame : ∀ j, Keep n n j → m j = m₀ j

private theorem finish_ok (x : Instance n) (σ m₀ m : Mem (wordLength n x.bits))
    (hn : 2 ≤ n) (hN : Ceiling n N) (saved : Saved x m₀)
    (h : State x σ m₀ r N n m) :
    Output x σ m₀ r N (finish m) := by
  have frame (j : Nat) (hj : Keep n n j) : finish m j = m₀ j := by
    have h1 : j ≠ 12 := by unfold Keep at hj; omega
    have h2 : j ≠ 15 := by unfold Keep at hj; omega
    simpa only [finish,wr,ite_eq_right h1,ite_eq_right h2] using h.frame j hj
  refine ⟨hN,⟨?_,?_⟩,h.size,h.power,h.factor,?_,h.out,?_,frame⟩
  · intro i hi
    rw [frame _ (by unfold Keep base dest; omega),saved.input i hi]
  · rw [frame _ (by unfold Keep base dest; omega),saved.target]
  · change (m (m 1).toNat*m 7).toNat = _
    have hu := Nat.mul_le_mul_right (scale n N) (t_le x)
    have hb := big x hn hN
    rw [BitVec.toNat_mul,h.ptr,h.frame _ (by unfold Keep base dest; omega),
      saved.target,h.factor,Nat.mod_eq_of_lt (by omega)]
  · intro j hj
    simpa only [finish,wr,ite_eq_right (show dest n+j ≠ 12 by unfold dest; omega),
      ite_eq_right (show dest n+j ≠ 15 by unfold dest; omega)] using h.result j hj

theorem tie_saved (x : Instance n) (σ m : Mem (wordLength n x.bits))
    (hn : 2 ≤ n) (hs : Saved x m) (hsize : (m 0).toNat = n+2) (hdest : (m 2).toNat = dest n) :
    ∃ t N out, t ≤ 46*n+17 ∧ Output x σ m r N out ∧
    drive (prog pre tail) σ t ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+29,r+n,out⟩ := by
  have hr := (word_room x hn).1
  have h0 := init_ok hsize (BitVec.toNat_one (by unfold wordLength; omega)) hdest (by omega) hn
  obtain ⟨k,N,m',hk,hN,hh,hg⟩ := search pre tail σ r m n 0 (12*n) _ hn
    (by omega) (by omega) (by rw [Nat.pow_zero]; omega) (by intros; omega) h0
  have hw := setup_ok x σ r hn hN hh
  obtain ⟨out,hf,hd⟩ := copy_loop pre tail r x σ m hn hN hs (n-1) 0 (by omega) _ hw
  refine ⟨_,N,_,?_,finish_ok r x σ m out hn hN hs hf,
    seq (seq (seq (first pre tail σ r m) hg) hd) (last pre tail σ (r+n) out)⟩
  omega

theorem tie_drive (x : Instance n) (σ m : Mem (wordLength n x.bits))
    (hn : 2 ≤ n) (hc : CopyRep m (loadWords _ x.input) n (128*n) (n+2)) :
    ∃ t N out, t ≤ 46*n+17 ∧ Output x σ m r N out ∧
    drive (prog pre tail) σ t ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+29,r+n,out⟩ := by
  exact tie_saved pre tail r x σ m hn ⟨(copy_values x hn hc).1,(copy_values x hn hc).2⟩
    hc.end_cell (by rw [hc.dest_cell]; unfold dest; omega)

theorem tie_exec (x : Instance n) (σ m : Mem (wordLength n x.bits))
    (hn : 2 ≤ n) (hc : CopyRep m (loadWords _ x.input) n (128*n) (n+2)) :
    ∃ t N out, t ≤ 46*n+17 ∧ Output x σ m r N out ∧
    ∀ u, exec (prog pre tail) σ (t+u) pre.length r m =
      exec (prog pre tail) σ u (pre.length+29) (r+n) out := by
  obtain ⟨t,N,out,ht,hout,hd⟩ := tie_drive pre tail r x σ m hn hc
  refine ⟨t,N,out,ht,hout,fun u => ?_⟩
  exact (exec_split _ σ t u ⟨pre.length,r,m⟩).trans (by rw [hd])

#print axioms tie_saved
#print axioms tie_drive
#print axioms tie_exec
end Stage49.Ties
