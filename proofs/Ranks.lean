import SplitCode
namespace Stage49.Randomness
open Stage48.Randomness BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 1400000

structure RunPair where
  left : Nat
  right : Nat

abbrev Occurrence := Nat × Nat × Nat

def span : List RunPair → Nat
  | [] => 0
  | g::gs => g.left*g.right + span gs

/-- Linear specification of lookup by prior sums. Use the matched group index,
    left occurrence and right occurrence, without compacting invalid frequencies. -/
def unrank : List RunPair → Nat → Nat → Occurrence
  | [], _, _ => (0,0,0)
  | g::gs, a, i =>
    if i < g.left*g.right then (a,i/g.right,i%g.right)
    else unrank gs (a+1) (i-g.left*g.right)

def groupPay : List RunPair → Nat → (Occurrence → Nat) → Nat
  | [], _, _ => 0
  | g::gs, a, f => total g.left (fun i => total g.right (fun j => f (a,i,j))) +
      groupPay gs (a+1) f

theorem unrank_sum (gs : List RunPair) (a : Nat) (f : Occurrence → Nat) :
    total (span gs) (fun i => f (unrank gs a i)) = groupPay gs a f := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [span,groupPay,total_append]
    congr 1
    · rw [Nat.mul_comm g.left, total_blocks]
      apply totals
      intro i hi
      apply totals
      intro j hj
      have hv : j + g.right*i < g.left*g.right := by
        apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right hj _)
        rw [Nat.add_comm,← Nat.mul_succ,Nat.mul_comm g.left]
        exact Nat.mul_le_mul_left _ hi
      rw [unrank,ite_eq_left hv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
        Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]
    · rw [← ih]
      apply totals
      intro i _
      rw [unrank,ite_eq_right (show ¬i+g.left*g.right < g.left*g.right by omega),
        Nat.add_sub_cancel]

theorem unrank_group (prior suffix : List RunPair) (g : RunPair) (a i : Nat)
    (lo : span prior ≤ i) (hi : i < span prior + g.left*g.right) :
    unrank (prior ++ g::suffix) a i =
      (a+prior.length, (i-span prior)/g.right, (i-span prior)%g.right) := by
  induction prior generalizing a i with
  | nil => simp [span] at lo hi ⊢; rw [unrank,ite_eq_left hi]
  | cons p ps ih =>
    rw [span] at lo hi
    rw [List.cons_append,unrank,ite_eq_right (by omega),
      ih (a+1) (i-p.left*p.right) (by omega) (by omega), List.length_cons,span,
      Nat.sub_sub, show a+1+ps.length = a+(ps.length+1) by omega]

variable {w B R A D H M N : Nat} {v : Bool}

/-- A nonempty rank menu uses exactly one word per draw. -/
theorem rank_law {gs : List RunPair} (hp : 0 < span gs) (hm : B%span gs ≤ M)
    (K : Occurrence → Tree) (f : Occurrence → Nat)
    (hk : ∀ i, i < span gs →
      Approx B M R A D v (K (unrank gs 0 i)) H (f (unrank gs 0 i))) :
    Approx B M R A (span gs * D) v
      (.ask (span gs) (fun i => K (unrank gs 0 i))) (H+1) (groupPay gs 0 f) := by
  rw [← unrank_sum]
  exact Approx.menu hp hm hk

def manyRanks (gs : List RunPair) : Nat → (List Occurrence → Tree) → Tree
  | 0,K => K []
  | n+1,K => .ask (span gs) (fun i =>
      manyRanks gs n (fun t => K (unrank gs 0 i :: t)))

def manyPay (gs : List RunPair) : Nat → (List Occurrence → Nat) → Nat
  | 0,f => f []
  | n+1,f => groupPay gs 0 (fun x => manyPay gs n (fun t => f (x::t)))

/-- Ranks are sampled with replacement. No draw is made for an empty list. -/
def rankSamples (gs : List RunPair) (N : Nat) (K : List Occurrence → Tree) : Tree :=
  if span gs = 0 then K [] else manyRanks gs N K

theorem draws_law (gs : List RunPair) (K : List Occurrence → Tree)
    (f : List Occurrence → Nat) (hm : B%span gs ≤ M)
    (hk : ∀ l, Approx B M R A D v (K l) H (f l)) :
    let n := if span gs = 0 then 0 else N
    Approx B M R A (span gs ^ n * D) v (rankSamples gs N K)
      (H+n) (manyPay gs n f) := by
  unfold rankSamples
  by_cases h : span gs = 0
  · simp only [h,↓reduceIte,Nat.pow_zero,Nat.one_mul,Nat.add_zero,manyPay]
    exact hk []
  · simp only [ite_eq_right h]
    induction N generalizing K f with
    | zero =>
      rw [manyPay,manyRanks,Nat.pow_zero,Nat.one_mul]
      exact hk _
    | succ n ih =>
      rw [manyPay,manyRanks,Nat.pow_succ,Nat.mul_comm (span gs ^ n),Nat.mul_assoc,
        ← Nat.add_assoc H]
      apply rank_law (by omega) hm (fun x => manyRanks gs n (fun t => K (x::t))) (fun x => manyPay gs n (fun t => f (x::t)))
      intro i _
      exact ih _ _ (fun u => hk _)

/-- Input registers 0,1,2 hold rank, prior, width. The surrounding binary
    search must establish the selected run interval. -/
def unpackCode (_ : Nat) : List Instr := [.sub 3 0 1,.div 4 3 2,.rem 5 3 2]

theorem unpack_drive (pre tail : List Instr) (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (prior suffix : List RunPair) (g : RunPair)
    (h1 : (m 1).toNat = span prior) (h2 : (m 2).toNat = g.right)
    (lo : span prior ≤ (m 0).toNat) (hi : (m 0).toNat < span prior + g.left*g.right) :
    ∃ m', drive (splice pre unpackCode tail) ρ 3 ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+3,r,m'⟩ ∧
      unrank (prior ++ g::suffix) 0 (m 0).toNat =
        (prior.length,(m' 4).toNat,(m' 5).toNat) ∧
      (m' 4).toNat < g.left ∧ (m' 5).toNat < g.right ∧
      ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → m' x = m x := by
  let P := splice pre unpackCode tail
  have h := at_pc pre tail unpackCode
  have p0 : P.getD pre.length .reject = .sub 3 0 1 := h 0 (by simp [unpackCode])
  have p1 : P.getD (pre.length+1) .reject = .div 4 3 2 := h 1 (by simp [unpackCode])
  have p2 : P.getD (pre.length+2) .reject = .rem 5 3 2 := h 2 (by simp [unpackCode])
  unfold P at *
  let z := m 0 - m 1
  let m' := fun x : Nat => if x=5 then z % m 2 else if x=4 then z / m 2 else
    if x=3 then z else m x
  have hz : z.toNat = (m 0).toNat - span prior := by
    rw [show z = m 0 - m 1 from rfl,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def,h1]; exact lo),h1]
  have hp : 0 < g.right := by
    have hneq : g.right ≠ 0 := fun he => by rw [he,Nat.mul_zero] at hi; omega
    omega
  have h4 : (m' 4).toNat = ((m 0).toNat - span prior)/g.right := by
    change (z / m 2).toNat = _
    rw [BitVec.toNat_udiv,hz,h2]
  have h5 : (m' 5).toNat = ((m 0).toNat - span prior)%g.right := by
    change (z % m 2).toNat = _
    rw [BitVec.toNat_umod,hz,h2]
  refine ⟨m',?_,?_,?_,?_,?_⟩
  · simp +decide only [drive,tick,p0,p1,p2,Nat.add_assoc,Nat.reduceAdd,↓reduceIte]; rfl
  · rw [unrank_group _ _ _ _ _ lo hi,h4,h5,Nat.zero_add]
  · rw [h4,Nat.div_lt_iff_lt_mul hp]; omega
  · rw [h5]; exact Nat.mod_lt _ hp
  · intro x h3 h4' h5'; simp [m',h3,h4',h5']

#print axioms unrank_sum
#print axioms unrank_group
#print axioms draws_law
#print axioms unpack_drive
end Stage49.Randomness
