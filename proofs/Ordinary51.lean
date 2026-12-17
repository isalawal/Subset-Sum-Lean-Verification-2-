import MiddleBanks51

/-! Milestone 1: ordinary support preprocessing before any primary draw.
    This uses the same executable packed-bank construction at modulus one.
    Every lifted residue is then zero. H is computed from the raw cores,
    not passed in as a coordinate-bound oracle. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Lifted (bias word)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

def rawTotal (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rawTotal f k + f k

theorem rawTotal_split (f : Nat → Nat) (a b : Nat) :
    rawTotal f (a+b) = rawTotal f a + rawTotal (fun j => f (a+j)) b := by
  induction b with
  | zero => simp [rawTotal]
  | succ b ih =>
    change rawTotal f (a+b) + f (a+b) =
      rawTotal f a + (rawTotal (fun j => f (a+j)) b + f (a+b))
    rw [ih, Nat.add_assoc]

theorem maskSum_le_total (f : Nat → Nat) (k i : Nat) :
    maskSum f k i ≤ rawTotal f k := by
  induction k generalizing i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [maskSum,rawTotal]
    have h := ih (i % 2^k)
    split <;> omega

def coreSumLoop (p : Nat) : List Instr :=
  [.load 65 60,.add 76 76 65,.add 60 60 82,.blt 60 64 p]

def CoreSumAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 4 → P.getD (p+i) .reject = (coreSumLoop p).getD i .reject

def SumFrame (m u : Mem w) : Prop :=
  ∀ i, i ≠ 60 → i ≠ 65 → i ≠ 76 → u i = m i

structure SumInv (m : Mem w) (A K j : Nat) (f : Nat → Nat) : Prop where
  lo : 128 ≤ A
  room : A+K < 2^w
  bound : 1+rawTotal f K < 2^w
  src : (m 60).toNat = A+j
  finish : (m 64).toNat = A+K
  one : (m 82).toNat = 1
  acc : (m 76).toNat = 1+rawTotal f j
  data : ∀ i, i < K → (m (A+i)).toNat = f i

theorem core_sum_iter {A K j : Nat} {f : Nat → Nat}
    (h : SumInv m A K j f) (hj : j < K) (e : CoreSumAt P p)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 4 ⟨if j+1 < K then p else p+4,r,u⟩ ∧
      SumInv u A K (j+1) f ∧ SumFrame m u := by
  have hlo := h.lo
  have hr := h.room
  have hb := h.bound
  have hle : rawTotal f (j+1) ≤ rawTotal f K := by
    have he : K = j+1+(K-(j+1)) := by omega
    calc
      _ ≤ rawTotal f (j+1)+rawTotal (fun l => f (j+1+l)) (K-(j+1)) := Nat.le_add_right _ _
      _ = rawTotal f K := by rw [←rawTotal_split,←he]
  have hx : (m (m 60).toNat).toNat = f j := by rw [h.src,h.data j hj]
  have ha : (m 76+m (m 60).toNat).toNat = 1+rawTotal f (j+1) := by
    have hb' : 1+rawTotal f j+f j < 2^w := by
      simp only [rawTotal] at hle
      omega
    rw [alloc_add_exact h.acc hx hb']
    simp only [rawTotal,Nat.add_assoc]
  have hs : (m 60+m 82).toNat = A+j+1 :=
    alloc_add_exact h.src h.one (by omega)
  have t0 := beginTrace P ρ p r m
  have t1 := load (i:=65) (a:=60) t0 (e 0 (by decide)) rfl (by decide) (by rw [h.src]; omega)
  have t2 := add (i:=76) (a:=76) (b:=65) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=60) (a:=60) (b:=82) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  let v := wr m 65 (m (m 60).toNat)
  let y := wr v 76 (v 76+v 65)
  let u := wr y 60 (y 60+y 82)
  have t3' : Traced P ρ ⟨p,r,m⟩ 3 ⟨p+3,r,u⟩ := t3
  have t4 := branch (a:=60) (b:=64) (i:=p) t3' (e 3 (by decide)) (by decide) (by decide)
  have fr : SumFrame m u := by
    intro i h60 h65 h76
    simp [u,y,v,wr,h60,h65,h76]
  have src : (u 60).toNat = A+j+1 := by simpa [u,y,v,wr] using hs
  have acc : (u 76).toNat = 1+rawTotal f (j+1) := by simpa [u,y,v,wr] using ha
  have fin : (u 64).toNat = A+K := by
    rw [fr 64 (by decide) (by decide) (by decide)]; exact h.finish
  have cond : u 60 < u 64 ↔ j+1 < K := by rw [BitVec.lt_def,src,fin]; omega
  have pcEq : (if u 60 < u 64 then p else p+3+1) = (if j+1 < K then p else p+4) := by
    by_cases he : j+1 < K
    · rw [ite_eq_left (cond.mpr he),ite_eq_left he]
    · rw [ite_eq_right (mt cond.mp he),ite_eq_right he]
  rw [pcEq] at t4
  refine ⟨u,t4,⟨h.lo,h.room,h.bound,?_,fin,?_,acc,?_⟩,fr⟩
  · simpa [Nat.add_assoc] using src
  · rw [fr 82 (by decide) (by decide) (by decide)]; exact h.one
  · intro i hi
    rw [fr (A+i) (by omega) (by omega) (by omega)]
    exact h.data i hi

theorem core_sum_all {A K j : Nat} {f : Nat → Nat}
    (h : SumInv m A K j f) (hj : j < K) (e : CoreSumAt P p)
    (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (4*(K-j)) ⟨p+4,r,u⟩ ∧
      SumInv u A K K f ∧ SumFrame m u := by
  suffices main : ∀ d j (m : Mem w), K-j = d → SumInv m A K j f → j < K →
      ∃ u, Traced P ρ ⟨p,r,m⟩ (4*d) ⟨p+4,r,u⟩ ∧
        SumInv u A K K f ∧ SumFrame m u from main (K-j) j m rfl h hj
  intro d
  induction d with
  | zero => intro j m hd _ hj; omega
  | succ d ih =>
    intro j m hd h hj
    obtain ⟨u,t,inv,fr⟩ := core_sum_iter h hj e ρ r
    by_cases hn : j+1 < K
    · rw [ite_eq_left hn] at t
      obtain ⟨z,tz,iz,fz⟩ := ih (j+1) u (by omega) inv hn
      refine ⟨z,?_,iz,fun i a b c => (fz i a b c).trans (fr i a b c)⟩
      have ht := t.join tz
      rwa [show 4+4*d=4*(d+1) by omega] at ht
    · rw [ite_eq_right hn] at t
      have he : j+1 = K := by omega
      have hz : d = 0 := by omega
      subst d
      rw [he] at inv
      exact ⟨u,by simpa using t,inv,fr⟩

def ordinarySetup : List Instr :=
  [.one 82,.sub 83 82 82,.sub 60 62 123,.add 64 63 83,.one 76,.one 77]

def ordinaryPrefix (p : Nat) : List Instr := ordinarySetup ++ coreSumLoop (p+6)

/-- Charge the physical sum scan and initialize q=1. The exact total comes
    from memory. All gathered data and the bank-layout inputs survive. -/
theorem ordinary_prefix_trace {A d : Nat}
    (a : (m 62).toNat = A+d) (b : (m 63).toNat = A+2*d)
    (d1 : (m 123).toNat = d) (hd : 0 < d) (hA : 128 ≤ A)
    (room : A+2*d < 2^w)
    (cap : 1+rawTotal (fun j => (m (A+j)).toNat) (2*d) < 2^w)
    (pre tail : List Instr) (ρ : Mem w) (r : Nat) :
    let p := pre.length
    let P := pre ++ (ordinaryPrefix p ++ tail)
    ∃ u, Traced P ρ ⟨p,r,m⟩ (6+8*d) ⟨p+10,r,u⟩ ∧
      (u 76).toNat = 1+rawTotal (fun j => (m (A+j)).toNat) (2*d) ∧
      (u 77).toNat = 1 ∧
      (∀ i, i ≠ 60 → i ≠ 64 → i ≠ 65 → i ≠ 76 → i ≠ 77 →
        i ≠ 82 → i ≠ 83 → u i = m i) := by
  dsimp only
  let p := pre.length
  let P := pre ++ (ordinaryPrefix p ++ tail)
  have e (i : Nat) (hi : i < 6) :
      P.getD (p+i) .reject = ordinarySetup.getD i .reject := by
    have hp : P = pre ++ (ordinarySetup ++ (coreSumLoop (p+6) ++ tail)) := by
      simp only [P,ordinaryPrefix,List.append_assoc]
    rw [hp]
    change (pre ++ (ordinarySetup ++ (coreSumLoop (p+6) ++ tail))).getD
      (pre.length+i) .reject = ordinarySetup.getD i .reject
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i < ordinarySetup.length from hi)]
  have ep : CoreSumAt P (p+6) := by
    intro i hi
    change P.getD (p+6+i) .reject = (coreSumLoop (p+6)).getD i .reject
    have hp : P = (pre++ordinarySetup)++(coreSumLoop (p+6)++tail) := by
      simp only [P,ordinaryPrefix,List.append_assoc]
    rw [hp]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (show (pre++ordinarySetup).length ≤ p+6+i by
      rw [List.length_append]; change pre.length+6 ≤ p+6+i; omega)]
    rw [show p+6+i-(pre++ordinarySetup).length = i by
      rw [List.length_append]; change p+6+i-(pre.length+6)=i; omega]
    rw [List.getElem?_append_left (show i < (coreSumLoop (p+6)).length from hi)]
  have hw : 0 < w := by
    cases w with
    | zero => simp only [Nat.pow_zero] at room; omega
    | succ w => omega
  have ho : (1:BitVec w).toNat = 1 := BitVec.toNat_one hw
  have hsrc : (m 62-m 123).toNat = A := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,a,d1]; omega),a,d1]
    omega
  have t0 := beginTrace P ρ p r m
  have t1 := one (i:=82) t0 (e 0 (by decide)) rfl
  have t2 := sub (i:=83) (a:=82) (b:=82) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := sub (i:=60) (a:=62) (b:=123) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=64) (a:=63) (b:=83) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  have t5 := one (i:=76) t4 (e 4 (by decide)) rfl
  have t6 := one (i:=77) t5 (e 5 (by decide)) rfl
  let v := wr (wr (wr (wr (wr (wr m 82 1) 83 (1-1)) 60 (m 62-m 123)) 64 (m 63+(1-1))) 76 1) 77 1
  have tv : Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r,v⟩ := by simpa [v,wr] using t6
  have fr (i : Nat) (h60 : i ≠ 60) (h64 : i ≠ 64) (h76 : i ≠ 76)
      (h77 : i ≠ 77) (h82 : i ≠ 82) (h83 : i ≠ 83) : v i = m i := by
    simp [v,wr,h60,h64,h76,h77,h82,h83]
  have inv : SumInv v A (2*d) 0 (fun j => (m (A+j)).toNat) := by
    refine ⟨hA,room,cap,?_,?_,?_,?_,?_⟩
    · simpa [v,wr] using hsrc
    · simpa [v,wr] using b
    · simpa [v,wr] using ho
    · simpa [v,wr,rawTotal] using ho
    · intro i hi
      rw [fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨u,tu,iu,fu⟩ := core_sum_all inv (by omega) ep ρ r
  have tr : Traced P ρ ⟨p,r,m⟩ (6+8*d) ⟨p+10,r,u⟩ := by
    simpa only [Nat.sub_zero,show 4*(2*d)=8*d by omega,
      show p+6+4=p+10 by omega] using tv.join tu
  refine ⟨u,tr,iu.acc,?_,?_⟩
  · rw [fu 77 (by decide) (by decide) (by decide)]
    simpa [v,wr] using ho
  · intro i h60 h64 h65 h76 h77 h82 h83
    exact (fu i h60 h65 h76).trans (fr i h60 h64 h76 h77 h82 h83)

/-- Modulus one preserves exactly the ordinary sums. No primality or
    probabilistic separation claim is needed on this preliminary route. -/
theorem ordinary_key (H : Nat) (f : Nat → Nat) (k i : Nat)
    (h : maskSum f k i < H) :
    word H ((maskSum f k i : Int),(maskSum (fun j => f j % 1) k i : Int)) =
      bias H+maskSum f k i := by
  have hz : maskSum (fun j => f j % 1) k i = 0 := by
    clear h
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
        simp only [maskSum, ih]
        simp [Nat.mod_one]
  rw [hz]
  have hH : 0 < H := by omega
  have e := (positive_key_word h hH).1
  simpa using e.symm

/-- The first construction pass runs before any random prime draw.
    The ordinary counts are independent of the later choice of modulus. -/
def ordinaryMiddle (p : Nat) : List Instr :=
  ordinaryPrefix p ++ packedMiddle (p+10)

/-- The proof-only repair preserves the exact instruction count. -/
theorem ordinaryMiddle_length (p : Nat) : (ordinaryMiddle p).length = 160 := rfl

#print axioms ordinaryMiddle_length

/-- The actual 160-instruction ordinary-support fragment. All four
    coordinate premises of packedMiddle_trace are derived from the
    physically computed total. The remaining room premise is a bound
    on the actual input total, not on a hypothetical intermediate RAM. -/
theorem ordinary_middle_trace {n B A d : Nat} {x : Instance n}
    {m ρ : Mem (wordLength n x.bits)} (pre tail : List Instr)
    (hs : Seal x m B)
    (a0 : (m 62).toNat = A+d) (b0 : (m 63).toNat = A+2*d)
    (d1 : (m 123).toNat = d) (d2 : (m 84).toNat = d)
    (hA : 128 ≤ A) (hd : 0 < d) (fence : (m 127).toNat ≤ A)
    (room : let H := 1+rawTotal (fun j => (m (A+j)).toNat) (2*d)
      allocEnd (A+4*d) d d («universe» H) («universe» H) < 2^wordLength n x.bits)
    (r : Nat) :
    let p := pre.length
    let P := pre ++ (ordinaryMiddle p ++ tail)
    let H := 1+rawTotal (fun j => (m (A+j)).toNat) (2*d)
    let U := «universe» H
    let a := segmentPlan (A+4*d) (A+2*d) d U (BitVec.ofNat (wordLength n x.bits) (bias H))
    let b := segmentPlan (A+4*d+2*2^d+2+U) (A+3*d) d U
      (BitVec.ofNat (wordLength n x.bits) (bias H))
    ∃ t ≤ 48*2^d+34*d+78, ∃ z l1 l2,
      Traced P ρ ⟨p,r,m⟩ t ⟨p+160,r,z⟩ ∧ Seal x z B ∧
      Stage51.Lookup.Bank z a.D a.S a.U l1 ∧ Stage51.Lookup.Bank z b.D b.S b.U l2 ∧
      l1.Nodup ∧ l2.Nodup ∧
      (∀ v, v ∈ l1 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (m (A+j)).toNat) d i = v) ∧
      (∀ v, v ∈ l2 ↔ ∃ i, i < 2^d ∧ bias H+maskSum (fun j => (m (A+d+j)).toNat) d i = v) ∧
      (z 97).toNat = a.D ∧ (z 98).toNat = a.S ∧ (z 99).toNat = l1.length ∧
      (z 100).toNat = b.D ∧ (z 101).toNat = b.S ∧ (z 102).toNat = l2.length := by
  dsimp only at room ⊢
  let p := pre.length
  let H := 1+rawTotal (fun j => (m (A+j)).toNat) (2*d)
  have hH : 0 < H := by unfold H; omega
  have rm : allocEnd (A+4*d) d d («universe» H) («universe» H) < 2^wordLength n x.bits := room
  have ur : «universe» H < 2^wordLength n x.bits := by unfold allocEnd at rm; omega
  have cap : H < 2^wordLength n x.bits := by
    have hu : 2*H ≤ «universe» H := by
      unfold «universe»
      have hh := Nat.mul_le_mul_left (2*H) (show 1 ≤ 2*H by omega)
      simpa using hh
    omega
  have ar : A+2*d < 2^wordLength n x.bits := by unfold allocEnd at rm; omega
  have split : rawTotal (fun j => (m (A+j)).toNat) (2*d) =
      rawTotal (fun j => (m (A+j)).toNat) d +
        rawTotal (fun j => (m (A+d+j)).toNat) d := by
    rw [show 2*d=d+d by omega,rawTotal_split]
    simp only [Nat.add_assoc]
  have left (i : Nat) : maskSum (fun j => (m (A+j)).toNat) d i < H := by
    have := maskSum_le_total (fun j => (m (A+j)).toNat) d i
    unfold H; omega
  have right (i : Nat) : maskSum (fun j => (m (A+d+j)).toNat) d i < H := by
    have := maskSum_le_total (fun j => (m (A+d+j)).toNat) d i
    unfold H; omega
  have zero (f : Nat → Nat) (k i : Nat) :
      maskSum (fun j => f j % 1) k i = 0 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
        simp only [maskSum, ih]
        simp [Nat.mod_one]
  let pre' := pre++ordinaryPrefix p
  have len : pre'.length = p+10 := by
    simp only [pre',List.length_append]
    rfl
  obtain ⟨u,t,hu,qu,fr⟩ :=
    ordinary_prefix_trace a0 b0 d1 hd hA ar cap pre
      (packedMiddle (p+10)++tail) ρ r
  have high (i : Nat) (hi : 128 ≤ i) : u i = m i :=
    fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq1 : (fun j => (u (A+j)).toNat) = (fun j => (m (A+j)).toNat) := by
    funext j; rw [high _ (by omega)]
  have eq2 : (fun j => (u (A+d+j)).toNat) = (fun j => (m (A+d+j)).toNat) := by
    funext j; rw [high _ (by omega)]
  have a' : (u 62).toNat = A+d := by
    rw [fr 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a0
  have b' : (u 63).toNat = A+2*d := by
    rw [fr 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b0
  have d1' : (u 123).toNat = d := by
    rw [fr 123 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d1
  have d2' : (u 84).toNat = d := by
    rw [fr 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d2
  have fu : (u 127).toNat ≤ A := by
    rw [fr 127 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact fence
  obtain ⟨k,hk,z,l1,l2,tz,sz,bk1,bk2,nd1,nd2,mem1,mem2,g97,g98,g99,g100,g101,g102⟩ :=
    packedMiddle_trace pre' tail (traced_keeps_seal t hs) a' b' d1' d2' hu qu hA hd hH fu rm
      (by intro i _; rw [eq1]; exact left i)
      (by intro i _; rw [zero]; exact hH)
      (by intro i _; rw [eq2]; exact right i)
      (by intro i _; rw [zero]; exact hH) r
  have link : pre' ++ (packedMiddle pre'.length ++ tail) =
      pre ++ (ordinaryPrefix p ++ (packedMiddle (p+10)++tail)) := by
    rw [len]
    simp only [pre',List.append_assoc]
  rw [link,len] at tz
  have tr := t.join tz
  refine ⟨6+8*d+k,by omega,z,l1,l2,?_,sz,bk1,bk2,nd1,nd2,?_,?_,g97,g98,g99,g100,g101,g102⟩
  · simpa only [ordinaryMiddle,List.append_assoc,show p+10+150=p+160 by omega] using tr
  · intro v
    rw [mem1 v,eq1]
    apply exists_congr
    intro i
    simp only [zero]
    have he := ordinary_key H (fun j => (m (A+j)).toNat) d i (left i)
    rw [zero] at he
    rw [he]
  · intro v
    rw [mem2 v,eq2]
    apply exists_congr
    intro i
    simp only [zero]
    have he := ordinary_key H (fun j => (m (A+d+j)).toNat) d i (right i)
    rw [zero] at he
    rw [he]

#print axioms ordinary_middle_trace

#print axioms rawTotal_split
#print axioms maskSum_le_total
#print axioms core_sum_iter
#print axioms core_sum_all
#print axioms ordinary_prefix_trace
#print axioms ordinary_key
end Stage51.Composition
