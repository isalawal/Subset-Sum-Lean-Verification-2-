import Submission.ExecutionBridge

/-! A relocatable terminal subroutine for the *original* instance. -/
namespace Stage48.RAM
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def verifyCode (p : Nat) : List Instr :=
  [ .one 4, .sub 5 4 4, .sub 3 4 4,
    .blt 3 0 (p+9),
    .load 7 1, .blt 5 7 (p+8), .blt 7 5 (p+8), .accept, .reject,
    .load 7 1, .and 6 2 4, .mul 6 7 6, .add 5 5 6,
    .shr 2 2 4, .add 1 1 4, .sub 0 0 4, .blt 3 4 (p+3) ]

def withVerify (pre : List Instr) := pre ++ verifyCode pre.length

private theorem instr (pre : List Instr) (i : Nat) :
    (withVerify pre).getD (pre.length+i) .reject =
    (verifyCode pre.length).getD i .reject := by
  simp only [withVerify,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem pc0 (pre : List Instr) : (withVerify pre).getD (pre.length+0) .reject =
    .one 4 := instr pre 0
private theorem pc1 (pre : List Instr) : (withVerify pre).getD (pre.length+1) .reject =
    .sub 5 4 4 := instr pre 1
private theorem pc2 (pre : List Instr) : (withVerify pre).getD (pre.length+2) .reject =
    .sub 3 4 4 := instr pre 2
private theorem pc3 (pre : List Instr) : (withVerify pre).getD (pre.length+3) .reject =
    .blt 3 0 (pre.length+9) := instr pre 3
private theorem pc4 (pre : List Instr) : (withVerify pre).getD (pre.length+4) .reject =
    .load 7 1 := instr pre 4
private theorem pc5 (pre : List Instr) : (withVerify pre).getD (pre.length+5) .reject =
    .blt 5 7 (pre.length+8) := instr pre 5
private theorem pc6 (pre : List Instr) : (withVerify pre).getD (pre.length+6) .reject =
    .blt 7 5 (pre.length+8) := instr pre 6
private theorem pc7 (pre : List Instr) : (withVerify pre).getD (pre.length+7) .reject =
    .accept := instr pre 7
private theorem pc8 (pre : List Instr) : (withVerify pre).getD (pre.length+8) .reject =
    .reject := instr pre 8
private theorem pc9 (pre : List Instr) : (withVerify pre).getD (pre.length+9) .reject =
    .load 7 1 := instr pre 9
private theorem pc10 (pre : List Instr) : (withVerify pre).getD (pre.length+10) .reject =
    .and 6 2 4 := instr pre 10
private theorem pc11 (pre : List Instr) : (withVerify pre).getD (pre.length+11) .reject =
    .mul 6 7 6 := instr pre 11
private theorem pc12 (pre : List Instr) : (withVerify pre).getD (pre.length+12) .reject =
    .add 5 5 6 := instr pre 12
private theorem pc13 (pre : List Instr) : (withVerify pre).getD (pre.length+13) .reject =
    .shr 2 2 4 := instr pre 13
private theorem pc14 (pre : List Instr) : (withVerify pre).getD (pre.length+14) .reject =
    .add 1 1 4 := instr pre 14
private theorem pc15 (pre : List Instr) : (withVerify pre).getD (pre.length+15) .reject =
    .sub 0 0 4 := instr pre 15
private theorem pc16 (pre : List Instr) : (withVerify pre).getD (pre.length+16) .reject =
    .blt 3 4 (pre.length+3) := instr pre 16

def put {w : Nat} (m : Nat → BitVec w) (a : Nat) (v : BitVec w) :=
  fun j => if j = a then v else m j

def iter {w : Nat} (m : Nat → BitVec w) :=
  let a := m (m 1).toNat
  let v := a * (m 2 &&& m 4)
  put (put (put (put (put (put (put m 7 a) 6 (m 2 &&& m 4)) 6 v) 5 (m 5 + v))
    2 (m 2 >>> m 4)) 1 (m 1 + m 4)) 0 (m 0 - m 4)

variable {w n : Nat} (pre : List Instr) (ρ : Nat → BitVec w) (r : Nat)

private theorem start (m : Nat → BitVec w) :
    drive (withVerify pre) ρ 3 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+3,r,put (put (put m 4 1) 5 0) 3 0⟩ := by
  have i0 := pc0 pre
  simp only [Nat.add_zero] at i0
  simp +decide only [drive,tick,i0,pc1,pc2,BitVec.sub_self,↓reduceIte, Nat.add_assoc, Nat.reduceAdd]
  rfl

private theorem advance (m : Nat → BitVec w)
    (h : (m 3).toNat < (m 0).toNat) (h' : (m 3).toNat < (m 4).toNat) :
    drive (withVerify pre) ρ 9 ⟨pre.length+3,r,m⟩ =
      .running ⟨pre.length+3,r,iter m⟩ := by
  simp +decide only [drive,tick,pc3,pc9,pc10,pc11,pc12,pc13,pc14,pc15,pc16,↓reduceIte,Nat.add_assoc,Nat.reduceAdd, BitVec.lt_def,h,h']
  rfl

private theorem ending (m : Nat → BitVec w) (h : ¬(m 3).toNat < (m 0).toNat) :
    exec (withVerify pre) ρ 5 (pre.length+3) r m =
      some (decide ((m 5).toNat = (m (m 1).toNat).toNat)) := by
  rcases Nat.lt_trichotomy (m 5).toNat (m (m 1).toNat).toNat with hl | he | hg
  · have hne := Nat.ne_of_lt hl
    simp +decide only [exec,pc3,pc4,pc5,pc8,↓reduceIte,Nat.add_assoc,Nat.reduceAdd,
      BitVec.lt_def,h,hl,decide_eq_false hne]
  · simp +decide only [exec,pc3,pc4,pc5,pc6,pc7,↓reduceIte,Nat.add_assoc,Nat.reduceAdd,
      BitVec.lt_def,h,he,Nat.lt_irrefl,decide_true]
  · have hle := Nat.not_lt.mpr (Nat.le_of_lt hg)
    have hne := Ne.symm (Nat.ne_of_lt hg)
    simp +decide only [exec,pc3,pc4,pc5,pc6,pc8,↓reduceIte,Nat.add_assoc,Nat.reduceAdd,
      BitVec.lt_def,h,hg,hle,decide_eq_false hne]

def item (x : Instance n) (i : Nat) := if h : i < n then x.a ⟨i,h⟩ else 0

def total (x : Instance n) (z : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total x z i + if z.testBit i then item x i else 0

private theorem item_bound (x : Instance n) (i : Nat) : item x i ≤ 2^x.bits := by
  have upper (as : List Nat) (t a : Nat) (ha : a ∈ as) : a ≤ as.foldl max t := by
    have go (ls : List Nat) (u : Nat) : u ≤ ls.foldl max u ∧ ∀ b ∈ ls, b ≤ ls.foldl max u := by
      induction ls generalizing u with
      | nil => simp
      | cons v ls ih =>
        obtain ⟨hu,hb⟩ := ih (max u v)
        simp only [List.foldl_cons,List.mem_cons]
        refine ⟨by omega, ?_⟩
        rintro b (rfl | h)
        · omega
        · exact hb b h
    exact (go as t).2 a ha
  unfold item
  split
  · exact Nat.le_trans (upper _ _ _ (List.mem_ofFn.mpr ⟨_,rfl⟩))
      (Nat.le_of_lt (Nat.lt_log2_self (n := x.maxValue)))
  · exact Nat.zero_le _

theorem total_bound (x : Instance n) (z i : Nat) : total x z i ≤ i * 2^x.bits := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [total,Nat.succ_mul]
    have := item_bound x i
    split <;> omega

theorem total_room (x : Instance n) (z i : Nat) (hi : i ≤ n) :
    total x z i < 2^wordLength n x.bits := by
  refine Nat.lt_of_le_of_lt (total_bound x z i) ?_
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans hi
      (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))))) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

structure Image (x : Instance n) (B : Nat) (m : Nat → BitVec w) : Prop where
  low : 8 ≤ B
  high : B+n < 2^w
  items : ∀ i, i < n → (m (B+i)).toNat = item x i
  goal : (m (B+n)).toNat = x.t

structure Rep (x : Instance n) (B z i : Nat) (m : Nat → BitVec w) : Prop extends
    Image x B m where
  rem : (m 0).toNat = n-i
  ptr : (m 1).toNat = B+i
  mask : (m 2).toNat = z >>> i
  zero : (m 3).toNat = 0
  one : (m 4).toNat = 1
  acc : (m 5).toNat = total x z i

private theorem iter_frame (m : Nat → BitVec w) (a : Nat) (ha : 8 ≤ a) :
    iter m a = m a := by
  simp only [iter,put]
  split <;> first | omega | skip
  all_goals repeat' first | split | omega | rfl

private theorem step {x : Instance n} {B z i : Nat}
    (m : Nat → BitVec (wordLength n x.bits)) (h : Rep x B z i m) (hi : i < n) :
    Rep x B z (i+1) (iter m) := by
  have hb := h.low
  have hr := h.high
  have hh : m 4 ≤ m 0 := by
    rw [BitVec.le_def,h.one,h.rem]; omega
  have hv : (m (m 1).toNat * (m 2 &&& m 4)).toNat =
      (if z.testBit i then item x i else 0) := by
    have he := BitVec.isLt (m (B+i))
    rw [BitVec.toNat_mul,h.ptr,h.items i hi,BitVec.toNat_and,h.one,
      Nat.and_one_is_mod,h.mask,Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    simp only [decide_eq_true_eq]
    rw [h.items i hi] at he
    have h2 := Nat.mod_lt (z/2^i) (by decide : 0 < 2)
    split
    next hbit => rw [hbit,Nat.mul_one,Nat.mod_eq_of_lt he]
    next hbit => rw [show z/2^i%2 = 0 by omega,Nat.mul_zero,Nat.zero_mod]
  refine ⟨⟨hb,hr,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [iter_frame m _ (by omega),h.items j hj]
  · rw [iter_frame m _ (by omega),h.goal]
  · change (m 0-m 4).toNat = _
    rw [BitVec.toNat_sub_of_le hh,h.rem,h.one]; omega
  · change (m 1+m 4).toNat = _
    rw [BitVec.toNat_add,h.ptr,h.one,Nat.mod_eq_of_lt (by omega)]; omega
  · change (m 2 >>> (m 4).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight,h.mask,h.one,Nat.shiftRight_add]
  · exact h.zero
  · exact h.one
  · change (m 5 + m (m 1).toNat * (m 2 &&& m 4)).toNat = _
    rw [BitVec.toNat_add,h.acc,hv]
    exact Nat.mod_eq_of_lt (total_room x z (i+1) hi)

private theorem loop_exec {x : Instance n} {B z : Nat}
    (tape : Nat → BitVec (wordLength n x.bits)) (j i : Nat)
    (m : Nat → BitVec (wordLength n x.bits)) (h : Rep x B z i m) (hi : i+j=n) :
    exec (withVerify pre) tape (9*j+5) (pre.length+3) r m =
      some (decide (total x z n = x.t)) := by
  induction j generalizing i m with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    have h0 : ¬(m 3).toNat < (m 0).toNat := by rw [h.zero,h.rem]; omega
    rw [show 9*0+5=5 by decide, ending pre tape r m h0,h.acc,h.ptr,h.goal]
  | succ j ih =>
    have h1 : (m 3).toNat < (m 0).toNat := by rw [h.zero,h.rem]; omega
    have h2 : (m 3).toNat < (m 4).toNat := by rw [h.zero,h.one]; omega
    have s := exec_split (withVerify pre) tape 9 (9*j+5) ⟨pre.length+3,r,m⟩
    rw [advance pre tape r m h1 h2] at s
    rw [show 9*(j+1)+5=9+(9*j+5) by omega]
    exact s.trans (ih (i+1) _ (step m h (by omega)) (by omega))

/-- Consumes no random words. No restriction on the high bits of the proposed mask. -/
theorem verify_exec (x : Instance n) (B : Nat)
    (tape : Nat → BitVec (wordLength n x.bits))
    (m : Nat → BitVec (wordLength n x.bits)) (h : Image x B m)
    (hn : (m 0).toNat = n) (hp : (m 1).toNat = B) :
    exec (withVerify pre) tape (9*n+8) pre.length r m =
      some (decide (total x (m 2).toNat n = x.t)) := by
  let m' := put (put (put m 4 1) 5 0) 3 0
  have hb := h.low
  have frame (a : Nat) (ha : 8 ≤ a) : m' a = m a := by
    simp only [m',put]
    split <;> first | omega | skip
    all_goals repeat' first | split | omega | rfl
  have hh : Rep x B (m 2).toNat 0 m' := by
    refine ⟨⟨hb,h.high,?_,?_⟩,hn,hp,?_,?_,?_,?_⟩
    · intro j hj
      rw [frame _ (by omega),h.items j hj]
    · rw [frame _ (by omega),h.goal]
    · rw [Nat.shiftRight_zero]; rfl
    · rfl
    · exact BitVec.toNat_one (by unfold wordLength; omega)
    · rfl
  have s := exec_split (withVerify pre) tape 3 (9*n+5) ⟨pre.length,r,m⟩
  rw [start pre tape r m] at s
  rw [show 9*n+8 = 3+(9*n+5) by omega]
  exact s.trans (loop_exec pre r tape n 0 m' hh (by omega))

#print axioms verify_exec

private theorem pack (S : Fin n → Bool) :
    ∃ z, z < 2^n ∧ ∀ i : Fin n, z.testBit i = S i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih (fun i => S i.succ)
    let b := if S 0 then 1 else 0
    have hb : b ≤ 1 := by unfold b; split <;> decide
    refine ⟨2*v+b,by rw [Nat.pow_succ]; omega,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.testBit_zero]
      unfold b
      cases S 0 <;> simp
    · rw [Fin.val_succ,Nat.testBit_succ,show (2*v+b)/2 = v by omega]
      exact he j

theorem total_sum (x : Instance n) (z : Nat) :
    total x z n = (List.ofFn fun i : Fin n => if z.testBit i then x.a i else 0).sum := by
  have h (k : Nat) : total x z k =
      (List.ofFn fun i : Fin k => if z.testBit i then item x i else 0).sum := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [total,ih,List.ofFn_succ_last,List.sum_append,List.sum_singleton]; rfl
  simpa [item] using h n

theorem yes_iff (x : Instance n) :
    x.yes ↔ ∃ z, z < 2^n ∧ total x z n = x.t := by
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨z,hz,he⟩ := pack S
    exact ⟨z,hz,by simpa only [total_sum,he] using h⟩
  · rintro ⟨z,_,h⟩
    exact ⟨fun i => z.testBit i, (total_sum x z).symm.trans h⟩

/-- The suffix accepts for some word mask exactly on an official YES instance. -/
theorem verify_iff (x : Instance n) (B : Nat)
    (tape : Nat → BitVec (wordLength n x.bits))
    (m : Nat → BitVec (wordLength n x.bits)) (h : Image x B m)
    (hn : (m 0).toNat = n) (hp : (m 1).toNat = B) :
    x.yes ↔ ∃ z : BitVec (wordLength n x.bits),
      exec (withVerify pre) tape (9*n+8) pre.length r (put m 2 z) = some true := by
  have test (z : BitVec (wordLength n x.bits)) :
      exec (withVerify pre) tape (9*n+8) pre.length r (put m 2 z) = some true ↔
      total x z.toNat n = x.t := by
    have hh : Image x B (put m 2 z) := by
      have hb := h.low
      refine ⟨hb,h.high,?_,?_⟩
      · intro i hi
        simpa only [put,ite_eq_right (show B+i ≠ 2 by omega)] using h.items i hi
      · simpa only [put,ite_eq_right (show B+n ≠ 2 by omega)] using h.goal
    rw [verify_exec pre r x B tape _ hh hn hp]
    simp [put]
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := (yes_iff x).mp hx
    have hsmall : z < 2^wordLength n x.bits :=
      Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by unfold wordLength; omega))
    exact ⟨BitVec.ofNat _ z,(test _).mpr (by rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hsmall])⟩
  · rintro ⟨z,hz⟩
    exact ⟨fun i => z.toNat.testBit i,(total_sum x z.toNat).symm.trans ((test _).mp hz)⟩

#print axioms total_room
#print axioms yes_iff
#print axioms verify_iff
end Stage48.RAM
