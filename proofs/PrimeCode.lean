import SplitCode
import PrimeBase
namespace Stage49.Randomness
open Stage48.Randomness BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Input N=2^L, cap k, zero, one in cells 0..3. Success exits at p+15
    with the prime in cell 4. Exhaustion rejects. 5,6 are scratch. -/
def primeCode (p : Nat) : List Instr :=
  [.blt 2 1 (p+2),.reject,.sub 1 1 3,.rand 4,
   .rem 4 4 0,.add 4 4 0,.add 4 4 3,.add 5 3 3,
   .div 6 4 5,.blt 6 5 (p+15),.rem 6 4 5,.blt 2 6 (p+13),
   .blt 2 3 p,.add 5 5 3,.blt 2 3 (p+8)]

variable {L k w d c t : Nat} {m : Nat → BitVec w}
variable (pre tail : List Instr) (ρ : Nat → BitVec w) (r : Nat)

private theorem p0 : (splice pre primeCode tail).getD pre.length .reject = .blt 2 1 (pre.length+2) :=
  at_pc pre tail primeCode 0 (by simp [primeCode])
private theorem p1 : (splice pre primeCode tail).getD (pre.length+1) .reject = .reject :=
  at_pc pre tail primeCode 1 (by simp [primeCode])
private theorem p2 : (splice pre primeCode tail).getD (pre.length+2) .reject = .sub 1 1 3 :=
  at_pc pre tail primeCode 2 (by simp [primeCode])
private theorem p3 : (splice pre primeCode tail).getD (pre.length+3) .reject = .rand 4 :=
  at_pc pre tail primeCode 3 (by simp [primeCode])
private theorem p4 : (splice pre primeCode tail).getD (pre.length+4) .reject = .rem 4 4 0 :=
  at_pc pre tail primeCode 4 (by simp [primeCode])
private theorem p5 : (splice pre primeCode tail).getD (pre.length+5) .reject = .add 4 4 0 :=
  at_pc pre tail primeCode 5 (by simp [primeCode])
private theorem p6 : (splice pre primeCode tail).getD (pre.length+6) .reject = .add 4 4 3 :=
  at_pc pre tail primeCode 6 (by simp [primeCode])
private theorem p7 : (splice pre primeCode tail).getD (pre.length+7) .reject = .add 5 3 3 :=
  at_pc pre tail primeCode 7 (by simp [primeCode])
private theorem p8 : (splice pre primeCode tail).getD (pre.length+8) .reject = .div 6 4 5 :=
  at_pc pre tail primeCode 8 (by simp [primeCode])
private theorem p9 : (splice pre primeCode tail).getD (pre.length+9) .reject = .blt 6 5 (pre.length+15) :=
  at_pc pre tail primeCode 9 (by simp [primeCode])
private theorem p10 : (splice pre primeCode tail).getD (pre.length+10) .reject = .rem 6 4 5 :=
  at_pc pre tail primeCode 10 (by simp [primeCode])
private theorem p11 : (splice pre primeCode tail).getD (pre.length+11) .reject = .blt 2 6 (pre.length+13) :=
  at_pc pre tail primeCode 11 (by simp [primeCode])
private theorem p12 : (splice pre primeCode tail).getD (pre.length+12) .reject = .blt 2 3 pre.length :=
  at_pc pre tail primeCode 12 (by simp [primeCode])
private theorem p13 : (splice pre primeCode tail).getD (pre.length+13) .reject = .add 5 5 3 :=
  at_pc pre tail primeCode 13 (by simp [primeCode])
private theorem p14 : (splice pre primeCode tail).getD (pre.length+14) .reject = .blt 2 3 (pre.length+8) :=
  at_pc pre tail primeCode 14 (by simp [primeCode])

structure PrimeState (m : Nat → BitVec w) (L k : Nat) : Prop where
  modulus : (m 0).toNat = 2^L
  remaining : (m 1).toNat = k
  zero : (m 2).toNat = 0
  one : (m 3).toNat = 1
  room : 2 * 2^L + 2 < 2^w

def sameAbove (m m' : Nat → BitVec w) := ∀ x, 7 ≤ x → m' x = m x

theorem sameAbove.trans {m u v : Nat → BitVec w} (h : sameAbove m u) (h' : sameAbove u v) :
    sameAbove m v := fun x hx => (h' x hx).trans (h x hx)

private theorem propose (h : PrimeState m L (k+1)) :
    ∃ m', drive (splice pre primeCode tail) ρ 7 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+8,r+1,m'⟩ ∧ PrimeState m' L k ∧
      (m' 4).toNat = candidate L ((ρ r).toNat % 2^L) ∧
      (m' 5).toNat = 2 ∧ sameAbove m m' := by
  let n := (ρ r % m 0) + m 0
  let m' := fun x : Nat => if x = 5 then m 3 + m 3 else if x = 4 then n + m 3
    else if x = 1 then m 1 - m 3 else m x
  have hr := h.room
  have hz := Nat.mod_lt (ρ r).toNat (Nat.pow_pos (by decide : 0 < 2) (n:=L))
  have hj : (m 2).toNat < (m 1).toNat := by rw [h.zero,h.remaining]; omega
  refine ⟨m',?_,⟨h.modulus,?_,h.zero,h.one,h.room⟩,?_,?_,?_⟩
  · simp +decide only [drive,tick,p0,p2,p3,p4,p5,p6,p7,BitVec.lt_def,hj,
      Nat.add_assoc,Nat.reduceAdd,↓reduceIte]
    congr 2
    funext x
    by_cases hx : x=4 <;> simp [m',n,hx]
  · change (m 1 - m 3).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h.one,h.remaining]; omega),
      h.one,h.remaining]; omega
  · change (n+m 3).toNat = _
    unfold n candidate
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_umod,h.modulus,h.one,
      Nat.mod_eq_of_lt (show (ρ r).toNat % 2^L + 2^L < 2^w by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · change (m 3+m 3).toNat = _
    rw [BitVec.toNat_add,h.one,Nat.mod_eq_of_lt (by omega)]
  · intro x hx; simp [m',show x≠5 by omega,show x≠4 by omega,show x≠1 by omega]

/-- Trial division stops on the first divisor, or when c/d<d. This tests
    d²>c without forming the square in a RAM word. -/
private theorem factors (h : PrimeState m L k) (hc : (m 4).toNat = c)
    (hd : (m 5).toNat = d) (hp : 0 < d) (hbound : c ≤ 2*2^L)
    (hb : c < (d+t)*(d+t)) :
    ∃ j ≤ 6*t+5, ∃ m', drive (splice pre primeCode tail) ρ j ⟨pre.length+8,r,m⟩ =
      .running ⟨(if checkFrom c d t then pre.length+15 else pre.length),r,m'⟩ ∧
      PrimeState m' L k ∧ (m' 4).toNat = c ∧ sameAbove m m' := by
  induction t generalizing d m with
  | zero =>
    have he : c/d < d := (Nat.div_lt_iff_lt_mul hp).mpr hb
    let m' := fun x => if x = 6 then m 4 / m 5 else m x
    refine ⟨2,by decide,m',?_,⟨h.modulus,h.remaining,h.zero,h.one,h.room⟩,hc,?_⟩
    · simp +decide only [drive,tick,p8,p9,BitVec.lt_def,BitVec.toNat_udiv,hc,hd,he,
        checkFrom,decide_eq_true_eq,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
      rfl
    · intro x hx; simp [m',show x ≠ 6 by omega]
  | succ t ih =>
    have hj : (m 2).toNat < (m 3).toNat := by rw [h.zero,h.one]; omega
    by_cases he : c/d < d
    · let m' := fun x => if x = 6 then m 4 / m 5 else m x
      refine ⟨2,by omega,m',?_,⟨h.modulus,h.remaining,h.zero,h.one,h.room⟩,hc,?_⟩
      · simp +decide only [drive,tick,p8,p9,BitVec.lt_def,BitVec.toNat_udiv,hc,hd,he,
          checkFrom,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
        rfl
      · intro x hx; simp [m',show x ≠ 6 by omega]
    · by_cases hv : c%d = 0
      · let m' := fun x => if x = 6 then m 4 % m 5 else m x
        refine ⟨5,by omega,m',?_,⟨h.modulus,h.remaining,h.zero,h.one,h.room⟩,hc,?_⟩
        · have h3 := h.one
          simp +decide only [drive,tick,p8,p9,p10,p11,p12,BitVec.lt_def,BitVec.toNat_udiv,
            BitVec.toNat_umod,hc,hd,he,hv,h.zero,h3,checkFrom,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
          congr 2
          funext x
          by_cases hx : x=6 <;> simp [m',hx]
        · intro x hx; simp [m',show x ≠ 6 by omega]
      · let m' := fun x => if x = 5 then m 5 + m 3 else if x = 6 then m 4 % m 5 else m x
        have hpos : (m 2).toNat < c%d := by rw [h.zero]; omega
        have hr : d+1 < 2^w := by have := h.room; have := Nat.div_le_self c d; omega
        have hstep : drive (splice pre primeCode tail) ρ 6 ⟨pre.length+8,r,m⟩ =
            .running ⟨pre.length+8,r,m'⟩ := by
          simp +decide only [drive,tick,p8,p9,p10,p11,p13,p14,BitVec.lt_def,BitVec.toNat_udiv,
            BitVec.toNat_umod,hc,hd,he,hpos,hj,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
          congr 2
          funext x
          by_cases hx : x=6 <;> simp [m',hx]
        have h' : PrimeState m' L k := ⟨h.modulus,h.remaining,h.zero,h.one,h.room⟩
        have hd' : (m' 5).toNat = d+1 := by
          change (m 5 + m 3).toNat = _
          rw [BitVec.toNat_add,hd,h.one,Nat.mod_eq_of_lt hr]
        have hb' : c < (d+1+t)*(d+1+t) := by rw [show d+1+t=d+(t+1) by omega]; exact hb
        obtain ⟨j,hj',m'',run,h'',hc'',frame⟩ := ih h' hc hd' (by omega) hb'
        rw [checkFrom,ite_eq_right he,ite_eq_right hv]
        refine ⟨6+j,by omega,m'',chain hstep run,h'',hc'',sameAbove.trans ?_ frame⟩
        intro x hx; simp [m',show x≠5 by omega,show x≠6 by omega]

def primeBudget (L k : Nat) := (12 + 6*rootCap L)*k+2

def primeTree (L k : Nat) (K : Nat → Tree) :=
  retry (2^L) (primeTest L) (fun z => K (candidate L z)) k

/-- Refinement into a continuation at an arbitrary relocated PC. Each retry
    advances the cursor once and decrements the proposal counter once.
    An unaccepted last word rejects in two more steps. The continuation may
    inspect the prime but must be insensitive to the discarded sampler state. -/
theorem prime_exec (h : PrimeState m L k) (K : Nat → Tree) (T : Nat)
    (finish : ∀ m' r' k' z t', PrimeState m' L k' → sameAbove m m' →
      r < r' → r'+k'=r+k → z < 2^L → primeTest L z = true →
      (m' 4).toNat = candidate L z → T ≤ t' →
      exec (splice pre primeCode tail) ρ t' (pre.length+15) r' m' =
        some ((K (candidate L z)).read (fun i => ρ (r'+i))))
    (ht : primeBudget L k + T ≤ t) :
    exec (splice pre primeCode tail) ρ t pre.length r m =
      some ((primeTree L k K).read (fun i => ρ (r+i))) := by
  induction k generalizing m r t with
  | zero =>
    obtain ⟨t',ht'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by unfold primeBudget at ht; omega)
    rw [ht',Nat.add_comm]
    simp only [exec,p0,p1,BitVec.lt_def,h.zero,h.remaining,Nat.lt_irrefl,
      ↓reduceIte,primeTree,retry,Tree.read]
  | succ k ih =>
    let z := (ρ r).toNat % 2^L
    have hz : z < 2^L := Nat.mod_lt _ (Nat.pow_pos (by decide))
    obtain ⟨m1,hstep,h1,hc,hd,frame1⟩ := propose pre tail ρ r h
    have hv : candidate L z ≤ 2*2^L := by unfold candidate; omega
    obtain ⟨j,hj,m2,hscan,h2,hval,frame2⟩ :=
      factors pre tail ρ (r+1) h1 hc hd (by decide) hv (candidate_room hz)
    have hr := chain hstep hscan
    have hf := frame1.trans frame2
    rw [show primeBudget L (k+1) = (12+6*rootCap L) + primeBudget L k by
      unfold primeBudget; rw [Nat.mul_succ]; omega] at ht
    obtain ⟨t',he⟩ := Nat.exists_eq_add_of_le (show 7+j ≤ t by omega)
    have hs := exec_split (splice pre primeCode tail) ρ (7+j) t' ⟨pre.length,r,m⟩
    rw [hr] at hs
    rw [he]
    apply hs.trans
    dsimp only
    have shift : (fun i => ρ (r+(i+1))) = (fun i => ρ (r+1+i)) := by
      funext i; rw [show r+(i+1)=r+1+i by omega]
    rw [primeTree,retry,Tree.read,shift,Nat.add_zero]
    change exec _ _ t' (if primeTest L z then _ else _) (r+1) m2 =
      some ((if primeTest L z then K (candidate L z) else primeTree L k K).read _)
    split
    · exact finish m2 (r+1) k z t' h2 hf (by omega) (by omega) hz ‹_› hval (by omega)
    · apply ih _ h2 _ (by omega)
      intro m' r' k' z' t'' h' hf' hr' hk' hz' hp' hv' ht'
      exact finish m' r' k' z' t'' h' (hf.trans hf') (by omega) (by omega) hz' hp' hv' ht'

#print axioms propose
#print axioms factors
#print axioms prime_exec
end Stage49.Randomness
