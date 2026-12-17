import Arena51
import PrimeSuccess51
import Open50

/-! Protected successful-prefix refinement of the existing prime sampler.
    The physical 15-word sampler and its retry law are unchanged. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage49.Randomness (primeCode splice at_pc PrimeState primeTest candidate rootCap sameAbove)
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

private theorem prime_step_eq {s z y : Config w}
    (h : tick P ρ s = .running z) (t : Traced P ρ s 1 y) : z = y := by
  have ht := t.1
  rw [Steps,drive,h] at ht
  exact Outcome.running.inj ht

private theorem prime_local_step {i r : Nat} {z : Config w}
    (hi : i < 15) (e : P.getD (p+i) .reject = (primeCode p).getD i .reject)
    (h : tick P ρ ⟨p+i,r,m⟩ = .running z) :
    Traced P ρ ⟨p+i,r,m⟩ 1 z ∧ p ≤ z.pc ∧ z.pc ≤ p+15 := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  · subst i
    change P.getD (p+0) .reject = .blt 2 1 (p+2) at e
    have tr := branch (a:=2) (b:=1) (i:=p+2) (beginTrace P ρ (p+0) r m) e (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    split <;> simp only <;> omega
  · subst i
    change P.getD (p+1) .reject = .reject at e
    rw [tick,e] at h
    contradiction
  · subst i
    change P.getD (p+2) .reject = .sub 1 1 3 at e
    have tr := sub (i:=1) (a:=1) (b:=3) (beginTrace P ρ (p+2) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+2+1 ∧ p+2+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+3) .reject = .rand 4 at e
    have tr := Stage50.Opening.draw (ρ:=ρ) (m:=m) (r:=r) e (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+3+1 ∧ p+3+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+4) .reject = .rem 4 4 0 at e
    have tr := prep_rem (i:=4) (a:=4) (b:=0) (beginTrace P ρ (p+4) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+4+1 ∧ p+4+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+5) .reject = .add 4 4 0 at e
    have tr := add (i:=4) (a:=4) (b:=0) (beginTrace P ρ (p+5) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+5+1 ∧ p+5+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+6) .reject = .add 4 4 3 at e
    have tr := add (i:=4) (a:=4) (b:=3) (beginTrace P ρ (p+6) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+6+1 ∧ p+6+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+7) .reject = .add 5 3 3 at e
    have tr := add (i:=5) (a:=3) (b:=3) (beginTrace P ρ (p+7) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+7+1 ∧ p+7+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+8) .reject = .div 6 4 5 at e
    have tr := prep_div (i:=6) (a:=4) (b:=5) (beginTrace P ρ (p+8) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+8+1 ∧ p+8+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+9) .reject = .blt 6 5 (p+15) at e
    have tr := branch (a:=6) (b:=5) (i:=p+15) (beginTrace P ρ (p+9) r m) e (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    split <;> simp only <;> omega
  · subst i
    change P.getD (p+10) .reject = .rem 6 4 5 at e
    have tr := prep_rem (i:=6) (a:=4) (b:=5) (beginTrace P ρ (p+10) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+10+1 ∧ p+10+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+11) .reject = .blt 2 6 (p+13) at e
    have tr := branch (a:=2) (b:=6) (i:=p+13) (beginTrace P ρ (p+11) r m) e (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    split <;> simp only <;> omega
  · subst i
    change P.getD (p+12) .reject = .blt 2 3 (p) at e
    have tr := branch (a:=2) (b:=3) (i:=p) (beginTrace P ρ (p+12) r m) e (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    split <;> simp only <;> omega
  · subst i
    change P.getD (p+13) .reject = .add 5 5 3 at e
    have tr := add (i:=5) (a:=5) (b:=3) (beginTrace P ρ (p+13) r m) e rfl (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    change p ≤ p+13+1 ∧ p+13+1 ≤ p+15
    constructor <;> omega
  · subst i
    change P.getD (p+14) .reject = .blt 2 3 (p+8) at e
    have tr := branch (a:=2) (b:=3) (i:=p+8) (beginTrace P ρ (p+14) r m) e (by decide) (by decide)
    have eq := prime_step_eq h tr
    rw [eq]
    refine ⟨tr,?_⟩
    split <;> simp only <;> omega

private theorem prime_exit_code (pre : List Instr) :
    (splice pre primeCode []).getD (pre.length+15) .reject = .reject := by
  have hlen : (splice pre primeCode []).length = pre.length+15 := by
    simp only [splice,List.length_append,List.length_nil,Nat.add_zero]
    rfl
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  rfl

/-- On any running finite prefix of the isolated sampler, the same
    instructions can execute inside the real program under the watchdog.
    At the isolated exit the next instruction rejects, so the running
    prefix cannot have crossed the continuation prematurely. -/
theorem prime_trace_lift (pre tail : List Instr) (t pc r : Nat)
    (m ρ : Mem w) (z : Config w)
    (hp : pre.length ≤ pc) (hq : pc ≤ pre.length+15)
    (h : drive (splice pre primeCode []) ρ t ⟨pc,r,m⟩ = .running z) :
    Traced (splice pre primeCode tail) ρ ⟨pc,r,m⟩ t z := by
  induction t generalizing pc r m with
  | zero =>
    have eq : (⟨pc,r,m⟩ : Config w) = z := Outcome.running.inj h
    subst z
    exact beginTrace _ _ _ _ _
  | succ t ih =>
    have hlt : pc < pre.length+15 := by
      by_cases he : pc < pre.length+15
      · exact he
      · have eq : pc = pre.length+15 := by omega
        rw [drive,eq,tick,prime_exit_code] at h
        contradiction
    let i := pc-pre.length
    have ilt : i < 15 := by omega
    have eq : pre.length+i = pc := by omega
    have e0 := at_pc pre [] primeCode i (show i < (primeCode pre.length).length from ilt)
    have e1 := at_pc pre tail primeCode i (show i < (primeCode pre.length).length from ilt)
    rw [eq] at e0
    have same : tick (splice pre primeCode tail) ρ ⟨pc,r,m⟩ =
        tick (splice pre primeCode []) ρ ⟨pc,r,m⟩ := by
      have e' := e1
      rw [eq] at e'
      simp only [tick,e0,e']
    rw [drive] at h
    cases he : tick (splice pre primeCode []) ρ ⟨pc,r,m⟩ with
    | halted b => rw [he] at h; contradiction
    | running u =>
      rw [he] at h
      have he' := same.trans he
      rw [←eq] at he'
      obtain ⟨tr,hu,hv⟩ := prime_local_step ilt e1 he'
      rw [eq] at tr
      have rest := ih u.pc u.r u.mem hu hv (by cases u; exact h)
      have rest' : Traced (splice pre primeCode tail) ρ u t z := by
        cases u
        exact rest
      change Traced (splice pre primeCode tail) ρ ⟨pc,r,m⟩ (t+1) z
      rw [Nat.add_comm t 1]
      exact tr.join rest'

/-- Accepted prime execution with exact first-success index, exact cap,
    protected trace, and no modification above sampler scratch 0..6. -/
theorem prime_success_trace {L k j : Nat} (pre tail : List Instr)
    (h : PrimeState m L k) (hj : j < k) (r : Nat)
    (hbad : ∀ i, i < j → primeTest L ((ρ (r+i)).toNat % 2^L) = false)
    (hok : primeTest L ((ρ (r+j)).toNat % 2^L) = true) :
    ∃ t ≤ (12+6*rootCap L)*(j+1), ∃ out,
      Traced (splice pre primeCode tail) ρ ⟨pre.length,r,m⟩ t
        ⟨pre.length+15,r+j+1,out⟩ ∧
      PrimeState out L (k-j-1) ∧ sameAbove m out ∧
      (out 4).toNat = candidate L ((ρ (r+j)).toNat % 2^L) := by
  obtain ⟨t,ht,out,run,state,frame,val⟩ :=
    Stage49.Randomness.prime_success_drive pre [] ρ r h j hj hbad hok
  exact ⟨t,ht,out,prime_trace_lift pre tail t pre.length r m ρ _
    (by omega) (by omega) run,state,frame,val⟩

#print axioms prime_local_step
#print axioms prime_trace_lift
#print axioms prime_success_trace
end Stage51.Composition
