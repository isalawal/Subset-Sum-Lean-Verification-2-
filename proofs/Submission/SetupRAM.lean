import Submission.SeedBuffers

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private def twiceN {w : Nat} (a : BitVec w) : Nat → BitVec w
  | 0 => a
  | k+1 => twiceN a k + twiceN a k

private theorem twiceN_exact {w : Nat} (a : BitVec w) (k : Nat)
    (h : 2^k*a.toNat < 2^w) : (twiceN a k).toNat = 2^k*a.toNat := by
  induction k with
  | zero => simp [twiceN]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h ⊢
    have he := ih (by omega)
    rw [twiceN,scan_nat_add] <;> omega

private theorem restore {w n : Nat} {m : Nat → BitVec w}
    (hn : (m 0).toNat = n+2) (hu : (1 : BitVec w).toNat = 1)
    (hs : 128*n < 2^w) :
    ∃ u, (∀ ρ, drive fallback ρ 12 ⟨36,0,m⟩ = .running ⟨48,0,u⟩) ∧
    (u 0).toNat = n ∧ (u 1).toNat = 0 ∧ (u 2).toNat = 1 ∧
    (u 3).toNat = 128*n ∧ ∀ q, 30 ≤ q → u q = m q := by
  let a := prefixWork36 m
  let b := prefixWork40 a
  let u := prefixWork47 b
  have h0 : (a 0).toNat = n := by
    change (m 0 - 1 - 1).toNat = _
    have hh := scan_nat_sub (m 0) 1 (by omega)
    rw [scan_nat_sub, hh] <;> omega
  have h1 : (a 1).toNat = 0 := by simp [a,prefixWork36,scanWrite]
  have h3 : (a 0+a 1).toNat = n := by
    rw [scan_nat_add, h0,h1,Nat.add_zero]
    have := (a 0).isLt
    omega
  refine ⟨u,fun ρ => drive_join (drive_join (prefix_at_36_40 ρ 0 m)
    (prefix_at_40_47 ρ 0 a)) (prefix_at_47_48 ρ 0 b),h0,h1,hu,?_,?_⟩
  · change (twiceN (a 0+a 1) 7).toNat = _
    rw [twiceN_exact, h3]
    rw [h3]; exact hs
  · intro q hq
    simp [u,b,a,prefixWork47,prefixWork40,prefixWork36,scanWrite,
      show q ≠ 3 by omega,show q ≠ 2 by omega,show q ≠ 1 by omega,show q ≠ 0 by omega]

theorem word_power {w : Nat} {u v : BitVec w} {k : Nat}
    (hu : u.toNat = 1) (hv : v.toNat = k) (hs : 2^k < 2^w) :
    (u <<< v).toNat = 2^k := by
  rw [word_shl,hu,hv,Nat.one_mul]
  rw [hu,hv,Nat.one_mul]; exact hs

/-- Recover n and compute P, both half lengths, two double-buffer arenas
    and the target, before the first singleton is stored. -/
theorem setup_left {w n l r t : Nat} (ρ : Nat → BitVec w) {m : Nat → BitVec w}
    (hn : 2 ≤ n) (hl : n/2 = l) (hr : n-l = r)
    (hroom : 256*n+4*2^r < 2^w)
    (h0 : (m 0).toNat = n+2) (hu : (1 : BitVec w).toNat = 1)
    (ht : (m (128*n+n)).toNat = t) :
    ∃ u, drive fallback ρ 22 ⟨36,0,m⟩ = .running ⟨58,0,u⟩ ∧
      FixedCells u (128*n) l r t ∧ (u 7).toNat = 256*n ∧
      (u 10).toNat = 256*n+2^r ∧ (u 8).toNat = 256*n+2*2^r ∧
      ∀ q, 30 ≤ q → u q = m q := by
  obtain ⟨a,e,an,az,au,ap,af⟩ := restore h0 hu (by omega)
  let b := prefixWork48 a
  let c := prefixWork52 b
  let d := prefixWork56 c
  have bl : (b 4).toNat = l := by
    change (a 0 >>> a 2).toNat = _
    rw [word_shr _ _ au,an,hl]
  have br : (b 5).toNat = r := by
    change (a 0 - b 4).toNat = _
    rw [scan_nat_sub,an,bl,hr] <;> omega
  have bs : (b 6).toNat = 256*n := by
    change (a 3 <<< a 2).toNat = _
    rw [word_shl] <;> rw [ap,au,Nat.pow_one] <;> omega
  have bc : (b 22).toNat = 2^r := word_power au br (by omega)
  have bz : b 1 = 0 := BitVec.eq_of_toNat_eq az
  have ca : (c 7).toNat = 256*n := by
    change (b 6 + b 1).toNat = _
    simp [bz,bs]
  have ca' : (c 9).toNat = 256*n := by
    change (c 7 + b 1).toNat = _
    simp [bz,ca]
  have cb : (c 10).toNat = 256*n+2^r := by
    change (c 9 + b 22).toNat = _
    rw [scan_nat_add,ca',bc] <;> omega
  have cc : (c 8).toNat = 256*n+2*2^r := by
    change (c 10 + b 22).toNat = _
    rw [scan_nat_add,cb,bc] <;> omega
  have cp : (c 3 + c 0).toNat = 128*n+n := by
    change (a 3 + a 0).toNat = _
    rw [scan_nat_add,ap,an] <;> omega
  have frame (q : Nat) (hq : 30 ≤ q) : c q = m q := by
    rw [← af q hq]
    simp [c,b,prefixWork52,prefixWork48,scanWrite,show q ≠ 4 by omega,
      show q ≠ 5 by omega,show q ≠ 6 by omega,show q ≠ 22 by omega,
      show q ≠ 7 by omega,show q ≠ 8 by omega,show q ≠ 9 by omega,show q ≠ 10 by omega]
  refine ⟨d,drive_join (drive_join (drive_join (e ρ) (prefix_at_48_52 ρ 0 a))
    (prefix_at_52_56 ρ 0 b)) (prefix_at_56_58 ρ 0 c),⟨az,au,ap,bl,br,?_⟩,ca,cb,cc,?_⟩
  · change (scanWrite c 19 (c 3 + c 0) (c 3+c 0).toNat).toNat = _
    rw [cp,stage_write_other _ _ _ _ (by omega),frame _ (by omega),ht]
  · intro q hq
    rw [← frame q hq]
    simp [d,prefixWork56,scanWrite,show q ≠ 19 by omega,show q ≠ 24 by omega]

theorem setup_right {w P l r t A R : Nat} (ρ : Nat → BitVec w) {m : Nat → BitVec w}
    (fixed : FixedCells m P l r t) (ha : (m 9).toNat = A) (hr : (m 8).toNat = R)
    (hs : P+l < 2^w) (hc : R+2^r < 2^w) :
    ∃ u, drive fallback ρ 4 ⟨100,0,m⟩ = .running ⟨104,0,u⟩ ∧
      FixedCells u P l r t ∧ (u 7).toNat = A ∧ (u 8).toNat = R ∧
      (u 16).toNat = P+l ∧ (u 10).toNat = R+2^r ∧ ∀ q, 30 ≤ q → u q = m q := by
  let a := prefixWork100 m
  let b := prefixWork101 a
  have hz : m 1 = 0 := BitVec.eq_of_toNat_eq fixed.zero
  have h22 : (b 22).toNat = 2^r := word_power fixed.one fixed.right (by omega)
  refine ⟨b,drive_join (prefix_at_100_101 ρ 0 m) (prefix_at_101_104 ρ 0 a),
    ⟨fixed.zero,fixed.one,fixed.base,fixed.left,fixed.right,fixed.target⟩,?_,hr,?_,?_,?_⟩
  · change (m 9 + m 1).toNat = _
    simp [hz,ha]
  · change (m 3 + m 4).toNat = _
    rw [scan_nat_add,fixed.base,fixed.left]
    rw [fixed.base,fixed.left]; exact hs
  · change (m 8 + b 22).toNat = _
    rw [scan_nat_add,hr,h22] <;> omega
  · intro q hq
    simp [b,a,prefixWork101,prefixWork100,scanWrite,show q ≠ 16 by omega,
      show q ≠ 22 by omega, show q ≠ 7 by omega, show q ≠ 10 by omega]

#print axioms word_power
#print axioms setup_left
#print axioms setup_right
end SpeedrunDraft
