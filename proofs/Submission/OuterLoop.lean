import Submission.MergeContent
import Submission.HalfSums

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem drive_join {w : Nat} {ρ : Nat → BitVec w} {s t u : Config w} {a b : Nat}
    (h : drive fallback ρ a s = .running t) (g : drive fallback ρ b t = .running u) :
    drive fallback ρ (a+b) s = .running u := by
  rw [drive_add, h]; exact g

def outerPC (side : Bool) : Nat := if side then 110 else 64
def outerExit (side : Bool) : Nat := if side then 146 else 100

/-- P is the base of the copied input. The two buffers occupy [Z,Z+2*C). -/
structure Arena (w P o K Z C D : Nat) : Prop where
  low : 30 ≤ P
  disjoint : P+o+K ≤ Z
  capacity : 2^K ≤ C
  room : Z+2*C < 2^w
  values : K*D < 2^w

def Outside (Z C q : Nat) : Prop :=
  q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ q = 8 ∨ q = 24 ∨
  (30 ≤ q ∧ (q < Z ∨ Z+2*C ≤ q))

structure Outer {w : Nat} (m : Nat → BitVec w) (P o K k A B : Nat) : Prop where
  zero : (m 1).toNat = 0
  one : (m 2).toNat = 1
  src : (m 9).toNat = A
  dst : (m 10).toNat = B
  size : (m 11).toNat = 2^k
  stop : (m 12).toNat = P+o+K
  ptr : (m 13).toNat = P+o+k

private theorem outer_enter {w P o K k A B : Nat} {m : Nat → BitVec w}
    (ρ : Nat → BitVec w) (side : Bool) (h : Outer m P o K k A B) (hk : k < K) :
    drive fallback ρ 5 ⟨outerPC side,0,m⟩ = .running ⟨mergePC side,0,prefixWork66 m⟩ := by
  have lt : m 13 < m 12 := by rw [BitVec.lt_def, h.ptr, h.stop]; omega
  cases side
  · have e := prefix_at_64_65 ρ 0 m
    rw [ite_eq_left lt] at e
    exact drive_join e (prefix_at_66_70 ρ 0 m)
  · have e := prefix_at_110_111 ρ 0 m
    rw [ite_eq_left lt] at e
    exact drive_join e (prefix_at_112_116 ρ 0 m)

private theorem outer_exit {w P o K A B : Nat} {m : Nat → BitVec w}
    (ρ : Nat → BitVec w) (side : Bool) (h : Outer m P o K K A B) :
    drive fallback ρ 2 ⟨outerPC side,0,m⟩ = .running ⟨outerExit side,0,m⟩ := by
  have ge : ¬ m 13 < m 12 := by rw [BitVec.lt_def,h.ptr,h.stop]; omega
  have lt : m 1 < m 2 := by rw [BitVec.lt_def,h.zero,h.one]; decide
  cases side
  · have e := prefix_at_64_65 ρ 0 m
    have g := prefix_at_65_66 ρ 0 m
    rw [ite_eq_right ge] at e
    rw [ite_eq_left lt] at g
    exact drive_join e g
  · have e := prefix_at_110_111 ρ 0 m
    have g := prefix_at_111_112 ρ 0 m
    rw [ite_eq_right ge] at e
    rw [ite_eq_left lt] at g
    exact drive_join e g

private theorem outer_swap {w : Nat} {m : Nat → BitVec w}
    (ρ : Nat → BitVec w) (side : Bool) (hz : (m 1).toNat = 0) (hu : (m 2).toNat = 1) :
    drive fallback ρ 6 ⟨mergeExit side,0,m⟩ = .running ⟨outerPC side,0,prefixWork94 m⟩ := by
  have lt : prefixWork94 m 1 < prefixWork94 m 2 := by
    rw [BitVec.lt_def]; simp [prefixWork94, scanWrite,hz,hu]
  cases side
  · have e := prefix_at_99_100 ρ 0 (prefixWork94 m)
    rw [ite_eq_left lt] at e
    exact drive_join (prefix_at_94_99 ρ 0 m) e
  · have e := prefix_at_145_146 ρ 0 (prefixWork94 m)
    rw [ite_eq_left lt] at e
    exact drive_join (prefix_at_140_145 ρ 0 m) e

private theorem prepare_merge {w P o K k A B D : Nat} {m : Nat → BitVec w}
    {a f : Nat → Nat} (h : Outer m P o K k A B)
    (ha : HalfSums f o k a) (hf : ∀ i, f i ≤ D) (hk : k < K)
    (hs : K*D < 2^w) (hA : 30 ≤ A) (hB : 30 ≤ B)
    (he : A+2^k ≤ 2^w) (he' : B+2*2^k < 2^w)
    (hd : A+2^k ≤ B ∨ B+2*2^k ≤ A)
    (read : (m (P+(o+k))).toNat = f (o+k))
    (data : ∀ i, i < 2^k → (m (A+i)).toNat = a i) :
    MergeRep (prefixWork66 m) a A B (2^k) (f (o+k)) 0 0 := by
  have hz : m 1 = 0 := BitVec.eq_of_toNat_eq h.zero
  refine ⟨hA,hB,he,he',hd,?_,Nat.zero_le _,Nat.zero_le _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hb := half_bound ha hf i hi
    have hc := Nat.mul_le_mul_right D hk
    rw [Nat.succ_mul] at hc
    have := hf (o+k)
    omega
  · exact h.zero
  · exact h.one
  · exact h.src
  · exact h.dst
  · exact h.size
  · simp [prefixWork66,scanWrite,hz]
  · simp [prefixWork66,scanWrite,hz]
  · simpa [prefixWork66,scanWrite,hz] using h.dst
  · simpa [prefixWork66,scanWrite,h.ptr,Nat.add_assoc] using read
  · intro i hi
    rw [show prefixWork66 m (A+i) = m (A+i) by
      simp [prefixWork66,scanWrite,show A+i ≠ 21 by omega,show A+i ≠ 14 by omega,
        show A+i ≠ 15 by omega,show A+i ≠ 23 by omega]]
    exact data i hi

private theorem post_merge {w P o K k A B : Nat} {m : Nat → BitVec w}
    {a : Nat → Nat} {d : Nat} (h : MergeRep m a A B (2^k) d (2^k) (2^k))
    (he : (m 12).toNat = P+o+K) (hp : (m 13).toNat = P+o+k)
    (hn : P+o+k+1 < 2^w) : Outer (prefixWork94 m) P o K (k+1) B A := by
  have hz : m 1 = 0 := BitVec.eq_of_toNat_eq h.zero_cell
  refine ⟨h.zero_cell,h.one_cell,?_,?_,?_,he,?_⟩
  · simpa [prefixWork94,scanWrite,hz] using h.new_cell
  · simpa [prefixWork94,scanWrite,hz] using h.old_cell
  · change (m 11 + m 11).toNat = _
    have := h.new_end
    rw [scan_nat_add, h.size_cell, Nat.pow_succ] <;> have := h.size_cell <;> omega
  · change (m 13 + m 2).toNat = _
    rw [scan_nat_add, hp, h.one_cell] <;> have := h.one_cell <;> omega

private theorem pre_frame {w : Nat} (m : Nat → BitVec w) (q : Nat)
    (h : q ≠ 23 ∧ q ≠ 14 ∧ q ≠ 15 ∧ q ≠ 21) : prefixWork66 m q = m q := by
  obtain ⟨a,b,c,d⟩ := h
  simp [prefixWork66,scanWrite,a,b,c,d]

private theorem post_frame {w : Nat} (m : Nat → BitVec w) (q : Nat)
    (h : q ≠ 19 ∧ q ≠ 9 ∧ q ≠ 10 ∧ q ≠ 11 ∧ q ≠ 13) : prefixWork94 m q = m q := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp [prefixWork94,scanWrite,a,b,c,d,e]

/-- After k iterations, exactly one of the two buffers is live. The cost
    potential counts all previously merged source lengths, including k=0. -/
theorem outer_induction {w P o K Z C D : Nat} {f : Nat → Nat}
    (ρ : Nat → BitVec w) (side : Bool) (m₀ : Nat → BitVec w)
    (arena : Arena w P o K Z C D) (hf : ∀ i, f i ≤ D)
    (h₀ : Outer m₀ P o K 0 Z (Z+C)) (seed : (m₀ Z).toNat = 0)
    (input : ∀ i, i < K → (m₀ (P+(o+i))).toNat = f (o+i))
    (k : Nat) (hk : k ≤ K) :
    ∃ c m A B a, c + 32 ≤ 14*k + 32*2^k ∧
      drive fallback ρ c ⟨outerPC side,0,m₀⟩ = .running ⟨outerPC side,0,m⟩ ∧
      ((A = Z ∧ B = Z+C) ∨ (A = Z+C ∧ B = Z)) ∧
      Outer m P o K k A B ∧ HalfSums f o k a ∧
      (∀ i, i < 2^k → (m (A+i)).toNat = a i) ∧
      (∀ q, Outside Z C q → m q = m₀ q) := by
  induction k with
  | zero =>
    refine ⟨0,m₀,Z,Z+C,fun _ => 0,by decide,rfl,Or.inl ⟨rfl,rfl⟩,h₀,
      half_zero f o,?_,fun _ _ => rfl⟩
    intro i hi
    rw [Nat.pow_zero] at hi
    rw [show i = 0 by omega, Nat.add_zero]; exact seed
  | succ k ih =>
    obtain ⟨c,m,A,B,a,hc,run,ab,regs,ha,data,frame⟩ := ih (by omega)
    have hP := arena.low
    have hZ := arena.disjoint
    have hmax := arena.room
    have hcap := Nat.le_trans (stage_pow_mono hk) arena.capacity
    rw [Nat.pow_succ] at hcap
    have hA : 30 ≤ A := by omega
    have hB : 30 ≤ B := by omega
    have read := input k hk
    rw [← frame _ (by unfold Outside; omega)] at read
    have ready := prepare_merge regs ha hf hk arena.values hA hB (by omega)
      (by omega) (by omega) read data
    obtain ⟨t,u,ht,merge,done,sort,counts,untouched⟩ :=
      merge_ram_full ρ 0 side ready ha.sorted
    have stop : (u 12).toNat = P+o+K := by
      rw [untouched 12 (by omega)]; exact regs.stop
    have ptr : (u 13).toNat = P+o+k := by
      rw [untouched 13 (by omega)]; exact regs.ptr
    have next := post_merge done stop ptr (by omega)
    have swap := outer_swap ρ side done.zero_cell done.one_cell
    refine ⟨c+5+t+6,prefixWork94 u,B,A,fun i => (u (B+i)).toNat,?_,
      drive_join (drive_join (drive_join run (outer_enter ρ side regs hk)) merge) swap,
      by omega,next,half_next ha sort counts,?_,?_⟩
    · rw [Nat.pow_succ]; omega
    · intro i _
      rw [post_frame _ _ (by omega)]
    · intro q hq
      have hout := hq
      unfold Outside at hout
      rw [post_frame _ _ (by omega), untouched _ (by omega),
          pre_frame _ _ (by omega), frame q hq]

theorem outer_full {w P o K Z C D : Nat} {f : Nat → Nat}
    (ρ : Nat → BitVec w) (side : Bool) (m₀ : Nat → BitVec w)
    (arena : Arena w P o K Z C D) (hf : ∀ i, f i ≤ D)
    (h₀ : Outer m₀ P o K 0 Z (Z+C)) (seed : (m₀ Z).toNat = 0)
    (input : ∀ i, i < K → (m₀ (P+(o+i))).toNat = f (o+i)) :
    ∃ c m A a, c + 30 ≤ 14*K + 32*2^K ∧
      drive fallback ρ c ⟨outerPC side,0,m₀⟩ = .running ⟨outerExit side,0,m⟩ ∧
      (A = Z ∨ A = Z+C) ∧ (m 9).toNat = A ∧ HalfSums f o K a ∧
      (∀ i, i < 2^K → (m (A+i)).toNat = a i) ∧
      (∀ q, Outside Z C q → m q = m₀ q) := by
  obtain ⟨c,m,A,B,a,hc,run,ab,regs,ha,data,frame⟩ :=
    outer_induction ρ side m₀ arena hf h₀ seed input K (Nat.le_refl _)
  exact ⟨c+2,m,A,a,by omega,drive_join run (outer_exit ρ side regs),
    by omega,regs.src,ha,data,frame⟩

#print axioms drive_join
#print axioms outer_induction
#print axioms outer_full
end SpeedrunDraft
