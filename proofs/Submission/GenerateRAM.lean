import Submission.SetupRAM

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 2000000

/-- Include the six real instructions that seed the loop. The outside
    equality is relative to memory *before* that store. -/
theorem generate_half {w P o K Z C D l r t pc : Nat} {f : Nat → Nat}
    (ρ : Nat → BitVec w) (side : Bool) {m u : Nat → BitVec w}
    (arena : Arena w P o K Z C D) (hf : ∀ i, f i ≤ D)
    (fixed : FixedCells m P l r t)
    (driveSeed : drive fallback ρ 6 ⟨pc,0,m⟩ = .running ⟨outerPC side,0,u⟩)
    (init : Outer u P o K 0 Z (Z+C) ∧ (u Z).toNat = 0 ∧ ∀ q, Outside Z C q → u q = m q)
    (input : ∀ i, i < K → (m (P+(o+i))).toNat = f (o+i)) :
    ∃ c v A a, c + 24 ≤ 14*K + 32*2^K ∧
      drive fallback ρ c ⟨pc,0,m⟩ = .running ⟨outerExit side,0,v⟩ ∧
      (A = Z ∨ A = Z+C) ∧ (v 9).toNat = A ∧ HalfSums f o K a ∧
      (∀ i, i < 2^K → (v (A+i)).toNat = a i) ∧ FixedCells v P l r t ∧
      (∀ q, Outside Z C q → v q = m q) := by
  obtain ⟨regs,seed,frame⟩ := init
  have read (i : Nat) (hi : i < K) : (u (P+(o+i))).toNat = f (o+i) := by
    have := arena.low
    have := arena.disjoint
    rw [frame _ (by unfold Outside; omega),input i hi]
  obtain ⟨c,v,A,a,hc,run,ab,src,ha,data,fr⟩ :=
    outer_full ρ side u arena hf regs seed read
  have outside (q : Nat) (hq : Outside Z C q) := (fr q hq).trans (frame q hq)
  exact ⟨6+c,v,A,a,by omega,drive_join driveSeed run,ab,src,ha,data,
    fixed_frame fixed (fun q hq => outside q (by unfold Outside; omega)),outside⟩

theorem setup_scan {w P l r t A B : Nat} {m : Nat → BitVec w} {a b : Nat → Nat}
    (ρ : Nat → BitVec w) (fixed : FixedCells m P l r t)
    (hA : 30 ≤ A) (hB : 30 ≤ B)
    (sa : 2^l < 2^w) (sb : 2^r < 2^w)
    (ha : (m 7).toNat = A) (hb : (m 9).toNat = B)
    (da : ∀ i, i < 2^l → (m (A+i)).toNat = a i)
    (db : ∀ i, i < 2^r → (m (B+i)).toNat = b i) :
    ∃ u, drive fallback ρ 5 ⟨146,0,m⟩ = .running ⟨151,0,u⟩ ∧
      ScanRep u a b (2^l) (2^r) t A B 0 (2^r) := by
  let p := prefixWork146 m
  let u := prefixWork147 p
  have hz : m 1 = 0 := BitVec.eq_of_toNat_eq fixed.zero
  have h8 : (u 8).toNat = B := by
    change (m 9 + m 1).toNat = _
    simp [hz,hb]
  have h25 : (u 25).toNat = 2^l := word_power fixed.one fixed.left sa
  have h26 : (u 26).toNat = 2^r := word_power fixed.one fixed.right sb
  have frame (q : Nat) (hq : 30 ≤ q) : u q = m q := by
    simp [u,p,prefixWork147,prefixWork146,scanWrite,show q ≠ 8 by omega,
      show q ≠ 25 by omega,show q ≠ 26 by omega,show q ≠ 27 by omega,show q ≠ 28 by omega]
  refine ⟨u,drive_join (prefix_at_146_147 ρ 0 m) (prefix_at_147_151 ρ 0 p),
    ⟨⟨fixed.zero,fixed.one,ha,h8,fixed.target,h25,h26,?_,?_⟩,?_,?_,Nat.zero_le _,Nat.le_refl _⟩⟩
  · intro i hi; rw [frame _ (by omega),da i hi]
  · intro i hi; rw [frame _ (by omega),db i hi]
  · change (m 1 + m 1).toNat = _
    simp [hz]
  · change (u 26 + m 1).toNat = _
    simp [hz,h26]

#print axioms generate_half
#print axioms setup_scan
end SpeedrunDraft
