import Emit50
import MaskCost50
import Wrap50
/-! Register 7 holds the number of tie targets. Compute the entire suffix
layout from that value and the sealed state, with no other entry registers. -/
namespace Stage50.Endgame
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock Stage49.Bounds
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n T B : Nat} {x : Instance n}

def setup : List Instr :=
  [.mul 50 127 9,.mul 56 126 7,.add 56 56 56,.add 60 50 56,
   .add 57 56 56,.add 57 57 57,.add 57 57 57,.add 57 57 56,.add 61 60 57,.mul 56 60 9]

def addr (n : Nat) := 129*n+1
def first (n T : Nat) := addr n + 2*n*T
def second (n T : Nat) := first n T + 18*n*T

theorem room (hg : guarded n x.bits) (ht : T ≤ 25*n^2) :
    second n T + 18*n*T < 2^wordLength n x.bits := by
  have h := Mask.address hg ht
  rw [Nat.mul_comm T, Nat.add_mul, Nat.add_mul] at h
  unfold second first addr
  omega

theorem plus {w : Nat} {u v : BitVec w} {a b c : Nat} (hu : u.toNat = a) (hv : v.toNat = b)
    (he : a+b=c) (hr : c < 2^w) : (u+v).toNat = c := by
  rw [BitVec.toNat_add,hu,hv,he,Nat.mod_eq_of_lt hr]

theorem start (pre tail : List Instr) (ρ m : Memory x) (r : Nat)
    (hs : Seal x m B) (ht : (m 7).toNat = T)
    (safe : second n T + 18*n*T < 2^wordLength n x.bits) :
    ∃ u, Traced (pre ++ (setup ++ tail)) ρ ⟨pre.length,r,m⟩ 10 ⟨pre.length+10,r,u⟩ ∧
      Seal x u B ∧ (u 50).toNat = addr n ∧ (u 56).toNat = first n T ∧
      (u 60).toNat = first n T ∧ (u 61).toNat = second n T ∧
      ∀ z, 128 ≤ z → u z = m z := by
  let Q := pre ++ (setup ++ tail)
  have h (k : Nat) (hk : k < 10) : Q.getD (pre.length+k) .reject = setup.getD k .reject := by
    simp only [Q,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_append_left (show k < setup.length from hk)]
  have a := mul (i:=50) (a:=127) (b:=9) (beginTrace Q ρ pre.length r m) (h 0 (by decide)) rfl (by decide) (by decide)
  have b := mul (i:=56) (a:=126) (b:=7) a (h 1 (by decide)) rfl (by decide) (by decide)
  have c := add (i:=56) (a:=56) (b:=56) b (h 2 (by decide)) rfl (by decide) (by decide)
  have d := add (i:=60) (a:=50) (b:=56) c (h 3 (by decide)) rfl (by decide) (by decide)
  have e := add (i:=57) (a:=56) (b:=56) d (h 4 (by decide)) rfl (by decide) (by decide)
  have f := add (i:=57) (a:=57) (b:=57) e (h 5 (by decide)) rfl (by decide) (by decide)
  have g := add (i:=57) (a:=57) (b:=57) f (h 6 (by decide)) rfl (by decide) (by decide)
  have j := add (i:=57) (a:=57) (b:=56) g (h 7 (by decide)) rfl (by decide) (by decide)
  have k := add (i:=61) (a:=60) (b:=57) j (h 8 (by decide)) rfl (by decide) (by decide)
  have t := mul (i:=56) (a:=60) (b:=9) k (h 9 (by decide)) rfl (by decide) (by decide)
  let y := m 127 * m 9
  let v := m 126 * m 7
  let z := v+v
  let d₂ := z+z
  let d₄ := d₂+d₂
  let d₈ := d₄+d₄
  let u := wr (wr (wr (wr (wr (wr (wr (wr (wr (wr m 50 y) 56 v) 56 z) 60 (y+z))
        57 d₂) 57 d₄) 57 d₈) 57 (d₈+z)) 61 (y+z+(d₈+z))) 56 ((y+z)*m 9)
  have fr (l : Nat) (hl : l < 50 ∨ 61 < l) : u l = m l := by
    simp only [u,wr,ite_eq_right (by omega : l ≠ 50),ite_eq_right (by omega : l ≠ 56),
      ite_eq_right (by omega : l ≠ 57),ite_eq_right (by omega : l ≠ 60),ite_eq_right (by omega : l ≠ 61)]
  have hh := hs.hn
  have cap : addr n + 2*(n*T)+18*(n*T)+18*(n*T) < 2^wordLength n x.bits := by
    simpa only [second,first,Nat.mul_assoc] using safe
  have one (a : BitVec (wordLength n x.bits)) : (a*m 9).toNat = a.toNat := by
    rw [BitVec.toNat_mul,hs.live.2.1,Nat.mul_one,Nat.mod_eq_of_lt a.isLt]
  have hy : y.toNat = addr n := by unfold y; rw [one,hs.boundary]; unfold addr; omega
  have hv : v.toNat = n*T := by
    unfold v
    rw [BitVec.toNat_mul,ht,hs.len,Nat.mod_eq_of_lt (by omega)]
  have hz : z.toNat = 2*(n*T) := plus hv hv (by omega) (by omega)
  have h₂ : d₂.toNat = 4*(n*T) := plus hz hz (by omega) (by omega)
  have h₄ : d₄.toNat = 8*(n*T) := plus h₂ h₂ (by omega) (by omega)
  have h₈ : d₈.toNat = 16*(n*T) := plus h₄ h₄ (by omega) (by omega)
  have h₉ : (d₈+z).toNat = 18*(n*T) := plus h₈ hz (by omega) (by omega)
  have hd : (y+z).toNat = first n T := plus hy hz (by rw [first,Nat.mul_assoc]) (by rw [first,Nat.mul_assoc]; omega)
  refine ⟨u,t,?_,hy,(one (y+z)).trans hd,hd,plus hd h₉ (by rw [second,Nat.mul_assoc]) (by omega),fun l le => fr l (by omega)⟩
  refine ⟨hh,?_,?_,?_,hs.image.low,hs.image.high,?_,?_⟩
  · simp only [Stage48.Watchdog.Live,fr 8 (by decide),fr 9 (by decide),fr 10 (by decide)]
    exact hs.live
  · rw [fr 126 (by decide),hs.len]
  · rw [fr 127 (by decide),hs.boundary]
  · intro l hl
    rw [fr _ (by omega),hs.image.items l hl]
  · rw [fr _ (by omega),hs.image.goal]

#print axioms room
#print axioms plus
#print axioms start
end Stage50.Endgame
