import SplitCode
namespace Stage49.Randomness
open Stage48.Randomness BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 1400000
variable {w P u v B M R A D H : Nat} {goal : Bool}

structure Odds where
  num : Nat
  den : Nat

/-- P is the star sentinel. Even a star consumes a private second word.
    The following history sees neither a discarded rank nor a quotient. -/
def label (P : Nat) (a : Odds) (K : Nat → Tree) :=
  Tree.ask a.den (fun i => .ask P (fun j => K (if i < a.num then j else P)))

def labelPay (P : Nat) (a : Odds) (f : Nat → Nat) :=
  a.num * total P f + (a.den-a.num)*(P*f P)

theorem label_law {a : Odds} (hP : 0 < P) (hd : 0 < a.den) (hn : a.num ≤ a.den)
    (hPm : B%P ≤ M) (hdm : B%a.den ≤ M)
    (K : Nat → Tree) (f : Nat → Nat)
    (hk : ∀ x, x ≤ P → Approx B M R A D goal (K x) H (f x)) :
    Approx B M R A (a.den*(P*D)) goal (label P a K) (H+2) (labelPay P a f) := by
  unfold label labelPay
  rw [← two_bins _ _ _ _ hn]
  apply Approx.menu hd hdm
  intro i hi
  by_cases h : i < a.num
  · simp only [ite_eq_left h]
    exact Approx.menu hP hPm (fun x hx => hk x (Nat.le_of_lt hx))
  · simp only [ite_eq_right h]
    rw [← total_const P (f P)]
    exact Approx.menu hP hPm (fun _ _ => hk P (Nat.le_refl _))

/-- Flatten all (pattern,block,row,coordinate) seed positions in a fixed
    deterministic order before applying the score tests. Repeated odds do
    not cause repeated seeds. The continuation may depend on every label. -/
def labels (P : Nat) : List Odds → (List Nat → Tree) → Tree
  | [], K => K []
  | a::as, K => label P a (fun x => labels P as (fun u => K (x::u)))

def labelsPay (P : Nat) : List Odds → (List Nat → Nat) → Nat
  | [], f => f []
  | a::as, f => labelPay P a (fun x => labelsPay P as (fun u => f (x::u)))

def labelsDen (P D : Nat) : List Odds → Nat
  | [] => D
  | a::as => a.den*(P*labelsDen P D as)

theorem labels_law (hP : 0 < P) (hPm : B%P ≤ M)
    (as : List Odds) (ha : ∀ a ∈ as, 0 < a.den ∧ a.num ≤ a.den ∧ B%a.den ≤ M)
    (K : List Nat → Tree) (f : List Nat → Nat)
    (hk : ∀ xs, xs.length = as.length → (∀ x ∈ xs, x ≤ P) →
      Approx B M R A D goal (K xs) H (f xs)) :
    Approx B M R A (labelsDen P D as) goal (labels P as K) (H+2*as.length)
      (labelsPay P as f) := by
  induction as generalizing K f with
  | nil => exact hk [] rfl (by simp)
  | cons a as ih =>
    obtain ⟨hd,hn,hm⟩ := ha a (by simp)
    rw [labelsDen,labels,labelsPay,List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    apply label_law hP hd hn hPm hm
    intro x hx
    apply ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    intro xs hl hm'
    apply hk
    · simp [hl]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hm' _ hy

def drawLabel (ρ : Nat → BitVec w) (r P : Nat) (a : Odds) : Nat :=
  if (ρ r).toNat % a.den < a.num then (ρ (r+1)).toNat % P else P

theorem label_read (ρ : Nat → BitVec w) (r P : Nat) (a : Odds) (K : Nat → Tree) :
    (label P a K).read (fun i => ρ (r+i)) =
      (K (drawLabel ρ r P a)).read (fun i => ρ (r+2+i)) := by
  rw [label,Tree.read,Tree.read]
  have he : (fun i => ρ (r+(i+1+1))) = (fun i => ρ (r+2+i)) := by
    funext i; rw [show r+(i+1+1)=r+2+i by omega]
  rw [he]; rfl

/-- Cells 0..2 are u,v,P. Cell 3 receives the encoded label. Cell 4
    is erased on exit. Both paths consume two independent words. -/
def labelCode (p : Nat) : List Instr :=
  [.rand 4,.rem 4 4 1,.rand 3,.rem 3 3 2,.blt 4 0 (p+6),.or 3 2 2,.sub 4 4 4]

theorem label_drive (pre tail : List Instr) (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) (h0 : (m 0).toNat = u) (h1 : (m 1).toNat = v)
    (h2 : (m 2).toNat = P) :
    ∃ k ≤ 7, ∃ m', drive (splice pre labelCode tail) ρ k ⟨pre.length,r,m⟩ =
      .running ⟨pre.length+7,r+2,m'⟩ ∧
      (m' 3).toNat = drawLabel ρ r P ⟨u,v⟩ ∧ m' 4 = 0 ∧
      ∀ x, x ≠ 3 → x ≠ 4 → m' x = m x := by
  let Q := splice pre labelCode tail
  have h := at_pc pre tail labelCode
  have p0 : Q.getD pre.length .reject = .rand 4 := h 0 (by simp [labelCode])
  have p1 : Q.getD (pre.length+1) .reject = .rem 4 4 1 := h 1 (by simp [labelCode])
  have p2 : Q.getD (pre.length+2) .reject = .rand 3 := h 2 (by simp [labelCode])
  have p3 : Q.getD (pre.length+3) .reject = .rem 3 3 2 := h 3 (by simp [labelCode])
  have p4 : Q.getD (pre.length+4) .reject = .blt 4 0 (pre.length+6) := h 4 (by simp [labelCode])
  have p5 : Q.getD (pre.length+5) .reject = .or 3 2 2 := h 5 (by simp [labelCode])
  have p6 : Q.getD (pre.length+6) .reject = .sub 4 4 4 := h 6 (by simp [labelCode])
  unfold Q at *
  by_cases e : (ρ r).toNat % v < u
  · refine ⟨6,by decide,(fun x => if x=4 then 0 else if x=3 then ρ (r+1) % m 2 else m x),?_,?_,?_,?_⟩
    · simp +decide only [drive,tick,p0,p1,p2,p3,p4,p6,BitVec.lt_def,
        BitVec.toNat_umod,h0,h1,e,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
      congr 2
      funext x
      by_cases h4 : x=4 <;> by_cases h3 : x=3 <;> simp [h4,h3]
    · simp [drawLabel,e,BitVec.toNat_umod,h2]
    · simp
    · intro x h3 h4; simp [h3,h4]
  · refine ⟨7,by decide,(fun x => if x=4 then 0 else if x=3 then m 2 else m x),?_,?_,?_,?_⟩
    · simp +decide only [drive,tick,p0,p1,p2,p3,p4,p5,p6,BitVec.lt_def,
        BitVec.toNat_umod,h0,h1,e,↓reduceIte,Nat.add_assoc,Nat.reduceAdd]
      congr 2
      funext x
      by_cases h4 : x=4 <;> by_cases h3 : x=3 <;> simp [h4,h3]
    · simp [drawLabel,e,h2]
    · simp
    · intro x h3 h4; simp [h3,h4]

#print axioms label_law
#print axioms labels_law
#print axioms label_read
#print axioms label_drive
end Stage49.Randomness
