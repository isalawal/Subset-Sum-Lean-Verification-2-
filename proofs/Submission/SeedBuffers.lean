import Submission.OuterLoop
import Submission.OfficialBounds

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure FixedCells {w : Nat} (m : Nat → BitVec w) (P l r t : Nat) : Prop where
  zero : (m 1).toNat = 0
  one : (m 2).toNat = 1
  base : (m 3).toNat = P
  left : (m 4).toNat = l
  right : (m 5).toNat = r
  target : (m 24).toNat = t

theorem fixed_frame {w P l r t : Nat} {m u : Nat → BitVec w}
    (h : FixedCells m P l r t)
    (e : ∀ q, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 24 → u q = m q) :
    FixedCells u P l r t := by
  constructor
  · rw [e 1 (by omega), h.zero]
  · rw [e 2 (by omega), h.one]
  · rw [e 3 (by omega), h.base]
  · rw [e 4 (by omega), h.left]
  · rw [e 5 (by omega), h.right]
  · rw [e 24 (by omega), h.target]

/-- Both six-instruction seed sequences use the same writes. Only the
    registers supplying the offset, length and first buffer differ. -/
def seedMem {w : Nat} (m : Nat → BitVec w) (p k z : BitVec w) : Nat → BitVec w :=
  let a := scanWrite m 13 (p + m 1)
  let b := scanWrite a 12 (a 13 + k)
  let c := scanWrite b 9 (z + b 1)
  let d := scanWrite c 10 (c 10 + c 1)
  let e := scanWrite d (d 9).toNat (d 1)
  scanWrite e 11 (e 2 + e 1)

theorem seed_cells {w P o K Z C : Nat} {m : Nat → BitVec w} {p k z : BitVec w}
    (hz : (m 1).toNat = 0) (hu : (m 2).toNat = 1)
    (hp : p.toNat = P+o) (hk : k.toNat = K)
    (ha : z.toNat = Z) (hb : (m 10).toNat = Z+C)
    (hc : 0 < C) (hlo : 30 ≤ Z) (hs : P+o+K < 2^w) :
    Outer (seedMem m p k z) P o K 0 Z (Z+C) ∧
    (seedMem m p k z Z).toNat = 0 ∧
    ∀ q, Outside Z C q → seedMem m p k z q = m q := by
  have zero : m 1 = 0 := BitVec.eq_of_toNat_eq hz
  have h1 : 1 ≠ Z := by omega
  have h2 : 2 ≠ Z := by omega
  have h9 : 9 ≠ Z := by omega
  have h10 : 10 ≠ Z := by omega
  have h12 : 12 ≠ Z := by omega
  have h13 : 13 ≠ Z := by omega
  have h11 : Z ≠ 11 := by omega
  constructor
  · constructor <;> simp [seedMem,scanWrite,zero,ha,hb,hu,hp,h1,h2,h9,h10,h12,h13]
    rw [hk, Nat.mod_eq_of_lt hs]
  constructor
  · simp [seedMem,scanWrite,zero,ha,h11]
  · intro q hq
    unfold Outside at hq
    have ne : q ≠ Z := by omega
    simp [seedMem,scanWrite,zero,ha,ne,show q ≠ 11 by omega,show q ≠ 9 by omega,
      show q ≠ 10 by omega,show q ≠ 12 by omega,show q ≠ 13 by omega]

theorem seed_left {w P l r t Z C : Nat} {m : Nat → BitVec w}
    (h : FixedCells m P l r t) (ha : (m 7).toNat = Z)
    (hb : (m 10).toNat = Z+C) (hc : 0 < C) (hlo : 30 ≤ Z) (hs : P+l < 2^w) :
    Outer (prefixWork58 m) P 0 l 0 Z (Z+C) ∧
    (prefixWork58 m Z).toNat = 0 ∧
    ∀ q, Outside Z C q → prefixWork58 m q = m q :=
  seed_cells (P := P) (o := 0) h.zero h.one h.base h.left ha hb hc hlo hs

theorem seed_right {w P l r t Z C : Nat} {m : Nat → BitVec w}
    (h : FixedCells m P l r t) (hp : (m 16).toNat = P+l)
    (ha : (m 8).toNat = Z) (hb : (m 10).toNat = Z+C)
    (hc : 0 < C) (hlo : 30 ≤ Z) (hs : P+l+r < 2^w) :
    Outer (prefixWork104 m) P l r 0 Z (Z+C) ∧
    (prefixWork104 m Z).toNat = 0 ∧
    ∀ q, Outside Z C q → prefixWork104 m q = m q :=
  seed_cells h.zero h.one hp h.right ha hb hc hlo hs

#print axioms fixed_frame
#print axioms seed_cells
#print axioms seed_left
#print axioms seed_right
end SpeedrunDraft
