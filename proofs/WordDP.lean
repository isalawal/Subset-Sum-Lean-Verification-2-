import Stage49.ram.proof.Recovery
import Reach

namespace Stage49.Word
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock
open Stage48
open Stage48.Watchdog (patch patchState patchOutcome)
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {w : Nat}

def query : List Instr :=
  [.one 31,.sub 30 21 26,
   .blt 20 30 12,.blt 25 26 17,
   .load 32 30,.shl 32 31 32,.or 31 31 32,.sub 30 30 26,.blt 25 26 10,
   .shr 27 31 22,.and 27 27 26]

abbrev P := code query

def frame (m m' : Mem w) := ∀ i, (20 ≤ i ∧ i ≤ 26) ∨ 128 ≤ i → m' i = m i

theorem linked {m u z : Mem w} (h : frame m u) (g : frame u z) : frame m z :=
  fun i hi => (g i hi).trans (h i hi)

theorem at13 (m ρ : Mem w) (r : Nat) :
    Traced P ρ ⟨13,r,m⟩ 1 ⟨14,r,wr m 32 (m 31 <<< m 32)⟩ := by
  apply traced
  · rfl
  · rfl
  · intro; rfl
  · intro B
    have h := move m 32 B (m 31 <<< m 32) (by decide)
    change Outcome.running ⟨14,r,wr (patch m B) 32 (m 31 <<< m 32)⟩ =
      .running ⟨14,r,patch (wr m 32 (m 31 <<< m 32)) B⟩
    rw [h]

theorem at14 (m ρ : Mem w) (r : Nat) :
    Traced P ρ ⟨14,r,m⟩ 1 ⟨15,r,wr m 31 (m 31 ||| m 32)⟩ := by
  apply traced
  · rfl
  · rfl
  · intro; rfl
  · intro B
    have h := move m 31 B (m 31 ||| m 32) (by decide)
    change Outcome.running ⟨15,r,wr (patch m B) 31 (m 31 ||| m 32)⟩ =
      .running ⟨15,r,patch (wr m 31 (m 31 ||| m 32)) B⟩
    rw [h]

theorem at17 (m ρ : Mem w) (r : Nat) :
    Traced P ρ ⟨17,r,m⟩ 1 ⟨18,r,wr m 27 (m 31 >>> m 22)⟩ := by
  apply traced
  · rfl
  · rfl
  · intro; rfl
  · intro B
    have h := move m 27 B (m 31 >>> m 22) (by decide)
    change Outcome.running ⟨18,r,wr (patch m B) 27 (m 31 >>> m 22)⟩ =
      .running ⟨18,r,patch (wr m 27 (m 31 >>> m 22)) B⟩
    rw [h]

theorem at18 (m ρ : Mem w) (r : Nat) :
    Traced P ρ ⟨18,r,m⟩ 1 ⟨19,r,wr m 27 (m 27 &&& m 26)⟩ := by
  apply traced
  · rfl
  · rfl
  · intro; rfl
  · intro B
    have h := move m 27 B (m 27 &&& m 26) (by decide)
    change Outcome.running ⟨19,r,wr (patch m B) 27 (m 27 &&& m 26)⟩ =
      .running ⟨19,r,patch (wr m 27 (m 27 &&& m 26)) B⟩
    rw [h]

theorem update (m ρ : Mem w) (r : Nat)
    (ha : 128 ≤ (m 20).toNat) (hc : (m 20).toNat < (m 30).toNat)
    (hz : (m 25).toNat = 0) (ho : (m 26).toNat = 1) :
    ∃ m', Traced P ρ ⟨10,r,m⟩ 6 ⟨10,r,m'⟩ ∧
      (m' 30).toNat+1 = (m 30).toNat ∧
      m' 31 = (m 31 ||| (m 31 <<< (m (m 30).toNat).toNat)) ∧ frame m m' := by
  have a := branch (beginTrace P ρ 10 r m) (i:=12) (a:=20) (b:=30) rfl (by decide) (by decide)
  rw [ite_eq_left (show m 20 < m 30 from hc)] at a
  have b := load a (i:=32) (a:=30) rfl rfl (by decide) (by omega)
  have c := b.join (at13 _ _ _)
  have d := c.join (at14 _ _ _)
  have e := sub d (i:=30) (a:=30) (b:=26) rfl rfl (by decide) (by decide)
  have f := branch e (i:=10) (a:=25) (b:=26) rfl (by decide) (by decide)
  have h : m 25 < m 26 := by rw [BitVec.lt_def,hz,ho]; decide
  change Traced P ρ ⟨10,r,m⟩ 6 ⟨if m 25 < m 26 then 10 else 17,r,_⟩ at f
  rw [ite_eq_left h] at f
  refine ⟨_,f,?_,rfl,?_⟩
  · change (m 30 - m 26).toNat + 1 = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · intro i hi
    simp only [wr,ite_eq_right (by omega : i ≠ 30),ite_eq_right (by omega : i ≠ 31),
      ite_eq_right (by omega : i ≠ 32)]

theorem fold (m ρ : Mem w) (r i : Nat) (l : List Nat) (data : Loaded m i l)
    (ha : 128 ≤ (m 20).toNat) (hi : (m 20).toNat < i)
    (hp : (m 30).toNat+1 = i+l.length) (hb : m 31 = 1)
    (hz : (m 25).toNat = 0) (ho : (m 26).toNat = 1) :
    ∃ m', Traced P ρ ⟨10,r,m⟩ (6*l.length) ⟨10,r,m'⟩ ∧
      (m' 30).toNat+1 = i ∧ m' 31 = reach w l ∧ frame m m' := by
  induction l generalizing i with
  | nil => exact ⟨m,beginTrace _ _ _ _ _,hp,hb,fun _ _ => rfl⟩
  | cons a l ih =>
    have dl : Loaded m (i+1) l := by
      intro j v hj
      rw [show i+1+j = i+(j+1) by omega]
      exact data (j+1) v hj
    rw [List.length_cons] at hp
    obtain ⟨m',e,ptr,bits,fr⟩ := ih (i+1) dl (by omega) (by omega)
    have hh : (m' 20).toNat = (m 20).toNat := by rw [fr 20 (by omega)]
    obtain ⟨u,g,hu,hb',hf⟩ := update m' ρ r (by omega) (by omega)
      (by rw [fr 25 (by omega),hz]) (by rw [fr 26 (by omega),ho])
    rw [List.length_cons,Nat.mul_succ]
    refine ⟨u,e.join g,by omega,?_,linked fr hf⟩
    have head := data 0 a rfl
    rw [Nat.add_zero] at head
    rw [hb',bits,show (m' 30).toNat = i by omega,fr i (by omega),head]
    rfl

theorem finish (m ρ : Mem w) (r : Nat) (l : List Nat) (hp : (m 30).toNat = (m 20).toNat)
    (hb : m 31 = reach w l) (hz : (m 25).toNat = 0) (ho : (m 26).toNat = 1)
    (ht : (m 22).toNat < w) :
    ∃ m', Traced P ρ ⟨10,r,m⟩ 4 ⟨ret query,r,m'⟩ ∧
      (m' 27).toNat = (if (m 22).toNat ∈ supp l then 1 else 0) ∧ frame m m' := by
  have a := branch (beginTrace P ρ 10 r m) (i:=12) (a:=20) (b:=30) rfl (by decide) (by decide)
  rw [ite_eq_right (show ¬m 20 < m 30 by rw [BitVec.lt_def,hp]; omega)] at a
  have b := branch a (i:=17) (a:=25) (b:=26) rfl (by decide) (by decide)
  rw [ite_eq_left (show m 25 < m 26 by rw [BitVec.lt_def,hz,ho]; decide)] at b
  have c := (b.join (at17 _ _ _)).join (at18 _ _ _)
  refine ⟨_,c,?_,?_⟩
  · change ((m 31 >>> m 22) &&& m 26).toNat = _
    rw [hb]
    exact read_bit _ _ _ ht ho
  · intro i hi
    simp only [wr,ite_eq_right (by omega : i ≠ 27)]

theorem oracle {n T : Nat} (h : T < w) : Oracle query w T (6*n+6) n := by
  intro ρ m r a t l ha ht h20 h21 h22 hz ho data len
  have init := sub (one (beginTrace P ρ 8 r m) (i:=31) rfl rfl)
    (i:=30) (a:=21) (b:=26) rfl rfl (by decide) (by decide)
  let m₁ := wr (wr m 31 1) 30 (m 21 - m 26)
  have f : frame m m₁ := by
    intro i hi
    simp only [m₁,wr,ite_eq_right (by omega : i ≠ 30),ite_eq_right (by omega : i ≠ 31)]
  have d : Loaded m₁ (a+1) l := by
    intro i v hv
    rw [f _ (by omega),data i v hv]
  have ptr : (m₁ 30).toNat + 1 = a+1+l.length := by
    change (m 21 - m 26).toNat + 1 = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
  obtain ⟨u,g,pu,bu,fu⟩ := fold m₁ ρ r (a+1) l d
    (by change 128 ≤ (m 20).toNat; omega)
    (by change (m 20).toNat < a+1; omega) ptr rfl hz ho
  have fr := linked f fu
  have ht' : (u 22).toNat = t := by rw [fr _ (by omega),h22]
  obtain ⟨v,b,hv,fv⟩ := finish u ρ r l (by rw [fr 20 (by omega)]; omega) bu
    (by rw [fr _ (by omega),hz]) (by rw [fr _ (by omega),ho]) (by omega)
  rw [ht'] at hv
  exact ⟨2+6*l.length+4,by omega,r,v,(init.join g).join b,hv,linked fr fv⟩

#print axioms update
#print axioms fold
#print axioms finish
#print axioms oracle
end Stage49.Word
