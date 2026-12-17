import PlanOrder51
import AliasPrimary51

/-! Same-tape event refinement for the existing PhysicalInstance.found field.
No success theorem, additional assumptions on the random law, or change to
FinitePlan. Directly matches Agent1's alias_primary_trace51 at 45535575.
Source candidate: replay with official pinned toolchain before use. -/
namespace Stage51.Probability
open BigOSpeedrun.SubsetSum Stage48.Randomness Stage49.Randomness
set_option maxHeartbeats 2000000

/-- Exact attempt index and cursor, including all rejected proposals. -/
theorem firstGood_physical {w d k r z s : Nat} (ρ : Nat → BitVec w)
    (g : Nat → Bool) (h : firstGood ρ d g k r=some (z,s)) :
    ∃ j<k, s=r+j+1 ∧ z=(ρ (r+j)).toNat%d ∧
      (∀ i<j, g ((ρ (r+i)).toNat%d)=false) ∧ g z=true := by
  induction k generalizing r with
  | zero => simp [firstGood] at h
  | succ k ih =>
    by_cases hg : g ((ρ r).toNat%d)=true
    · simp only [firstGood,hg,if_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨hz,hs⟩ := h
      refine ⟨0,by omega,by omega,by simpa using hz.symm,?_,?_⟩
      · intro i hi; omega
      · rw [←hz]; exact hg
    · simp only [firstGood,hg,if_false] at h
      obtain ⟨j,hj,hs,hz,hr,hyes⟩ := ih h
      refine ⟨j+1,by omega,by omega,?_,?_,hyes⟩
      · rwa [show r+1+j=r+(j+1) by omega] at hz
      · intro i hi
        cases i with
        | zero => simpa using Bool.eq_false_iff.mpr hg
        | succ i =>
          have e := hr i (by omega)
          rwa [show r+1+i=r+(i+1) by omega] at e

/-- The concrete list delivered to the probability continuation is read
from exactly the cells filled by Agent1's PhaseInv. -/
theorem residueList_get51 {w : Nat} (ρ : Nat → BitVec w) (P n r i : Nat)
    (hi : i<n) : (residueList ρ P n r).getD i 0=(ρ (r+i)).toNat%P := by
  induction n generalizing r i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [residueList]
    | succ i =>
      simpa [residueList,show r+1+i=r+(i+1) by omega] using
        ih (r+1) i (by omega)

theorem residueList_length51 {w : Nat} (ρ : Nat → BitVec w) (P n r : Nat) :
    (residueList ρ P n r).length=n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [residueList,ih]

theorem phase_bank_physical51 {w F n P r : Nat} {ρ m : Nat → BitVec w}
    (h : Stage51.Composition.PhaseInv ρ m F n P r n) (i : Fin n) :
    (m (F+i.val)).toNat=(residueList ρ P n r).getD i.val 0 := by
  rw [residueList_get51 ρ P n r i.val i.isLt]
  exact h.occupied i.val i.isLt

/-- The same opening history is supplied to both physical arms. -/
theorem candidate_read_opening51 {w : Nat} (ρ : Nat → BitVec w)
    (n B : Nat) (s : CandidateSpec) :
    (candidatePlan n B s).tape.read ρ =
      let u := tieList ρ B n 0
      let a := splitMask ρ (2*Stage49.RAM.middle n) (Stage49.RAM.middle n) n
      match s.route u a with
      | .inl b => b
      | .inr q => (sharedPlan n (primary n) (fun P phases =>
          probeSequence (fun x K => rowPlan n (secondary n) q P (s.patterns u a P x)
            (fun bank hs => K (bank,hs))) phases
            (fun hs => .leaf (s.accept u a P phases hs)))).tape.read
                (fun i => ρ (n+2*Stage49.RAM.middle n+i)) := by
  unfold candidatePlan
  rw [open_tape]
  have h := read_opening ρ n B 0
    (fun u a => (match s.route u a with
      | .inl b => FinitePlan.leaf b
      | .inr q => sharedPlan n (primary n) (fun P phases =>
        probeSequence (fun x K => rowPlan n (secondary n) q P (s.patterns u a P x)
          (fun bank hs => K (bank,hs))) phases
          (fun hs => .leaf (s.accept u a P phases hs)))).tape)
  simp only [Nat.zero_add] at h
  refine h.trans ?_
  simp only
  split <;> rfl

/-- No random rank word is consumed for either zero or direct menus;
    otherwise exactly the original samples are read, even invalid ranks. -/
def rankRead51 {w : Nat} (ρ : Nat → BitVec w) (d samples r : Nat)
    (direct : Bool) : List Nat × Nat :=
  if d=0 then ([],r) else if direct then (List.range d,r)
  else (residueList ρ d samples r,r+samples)

theorem ranks_read_physical51 {w : Nat} (ρ : Nat → BitVec w) (d samples r : Nat)
    (direct : Bool) (K : List Nat → FinitePlan) :
    (ranksPlan d samples direct K).tape.read (fun i => ρ (r+i)) =
      let z := rankRead51 ρ d samples r direct
      (K z.1).tape.read (fun i => ρ (z.2+i)) := by
  rw [ranks_tape,rank_read]
  unfold rankRead51
  by_cases hd : d=0
  · simp [hd]
  · by_cases hdir : direct=true <;> simp [hd,hdir]

/-- Decode the pattern history that the existing patternPlan actually
    observes. None denotes the original cap/rejection branch, not an
    empty rank menu. -/
def patternRead51 {w : Nat} (ρ : Nat → BitVec w) (P : Nat)
    (s : PatternSpec) (r : Nat) : Option (PatternHistory × Nat) :=
  let xs := labelsRead ρ P s.odds r
  let t := r+2*s.odds.length
  match s.matchMenu xs with
  | none => none
  | some (d,direct) =>
    let z := rankRead51 ρ d s.samples t direct
    some ((xs,z.1),z.2)

theorem pattern_read_physical51 {w : Nat} (ρ : Nat → BitVec w) (P : Nat)
    (s : PatternSpec) (r : Nat) (K : PatternHistory → FinitePlan) :
    (patternPlan P s K).tape.read (fun i => ρ (r+i)) =
      match patternRead51 ρ P s r with
      | none => false
      | some (z,t) => (K z).tape.read (fun i => ρ (t+i)) := by
  unfold patternPlan
  rw [labels_tape,labels_read]
  unfold patternRead51
  cases h : s.matchMenu (labelsRead ρ P s.odds r) with
  | none => simp only [h] <;> rfl
  | some a =>
    rcases a with ⟨d,direct⟩
    simp only [h]
    rw [ranks_read_physical51]

def patternsRead51 {w : Nat} (ρ : Nat → BitVec w) (P : Nat) :
    List PatternSpec → Nat → Option (List PatternHistory × Nat)
  | [],r => some ([],r)
  | s::ss,r => match patternRead51 ρ P s r with
    | none => none
    | some (z,t) => match patternsRead51 ρ P ss t with
      | none => none
      | some (zs,v) => some (z::zs,v)

theorem patterns_read_physical51 {w : Nat} (ρ : Nat → BitVec w) (P : Nat)
    (ss : List PatternSpec) (r : Nat) (K : List PatternHistory → FinitePlan) :
    (patternSequence P ss K).tape.read (fun i => ρ (r+i)) =
      match patternsRead51 ρ P ss r with
      | none => false
      | some (zs,t) => (K zs).tape.read (fun i => ρ (t+i)) := by
  induction ss generalizing r K with
  | nil => rfl
  | cons s ss ih =>
    rw [patternSequence,pattern_read_physical51,patternsRead51]
    cases h : patternRead51 ρ P s r with
    | none => rfl
    | some a =>
      rcases a with ⟨z,t⟩
      simp only
      rw [ih]
      split <;> rfl

def rowRead51 {w : Nat} (ρ : Nat → BitVec w) (n L q P : Nat)
    (spec : List (Nat × Nat) → Option (List PatternSpec)) (r : Nat) : Option (RowHistory × Nat) :=
  match bankRead ρ n L q r with
  | none => none
  | some (b,t) => match spec b with
    | none => none
    | some ss => match patternsRead51 ρ P ss t with
      | none => none
      | some (zs,v) => some ((b,zs),v)

theorem row_read_physical51 {w : Nat} (ρ : Nat → BitVec w) (n L q P : Nat)
    (spec : List (Nat × Nat) → Option (List PatternSpec)) (r : Nat)
    (K : List (Nat × Nat) → List PatternHistory → FinitePlan) :
    (rowPlan n L q P spec K).tape.read (fun i => ρ (r+i)) =
      match rowRead51 ρ n L q P spec r with
      | none => false
      | some ((b,zs),t) => (K b zs).tape.read (fun i => ρ (t+i)) := by
  unfold rowPlan
  rw [bank_tape,bank_read]
  unfold rowRead51
  cases h : bankRead ρ n L q r with
  | none => rfl
  | some a =>
    rcases a with ⟨b,t⟩
    cases e : spec b with
    | none => simp only [e] <;> rfl
    | some ss =>
      simp only [e]
      rw [patterns_read_physical51]
      split <;> rfl

/-- The sequential residual histories share one phase list and one
advancing physical cursor. This decoder never redraws the base phase. -/
def probesRead51 {w : Nat} (ρ : Nat → BitVec w) (n L q P : Nat)
    (spec : List Nat → List (Nat × Nat) → Option (List PatternSpec)) :
    List (List Nat) → Nat → Option (List RowHistory × Nat)
  | [],r => some ([],r)
  | x::xs,r => match rowRead51 ρ n L q P (spec x) r with
    | none => none
    | some (z,t) => match probesRead51 ρ n L q P spec xs t with
      | none => none
      | some (zs,v) => some (z::zs,v)

theorem probes_read_physical51 {w : Nat} (ρ : Nat → BitVec w) (n L q P : Nat)
    (spec : List Nat → List (Nat × Nat) → Option (List PatternSpec))
    (xs : List (List Nat)) (r : Nat) (K : List RowHistory → FinitePlan) :
    (probeSequence (fun x C => rowPlan n L q P (spec x) (fun b hs => C (b,hs))) xs K).tape.read
        (fun i => ρ (r+i)) =
      match probesRead51 ρ n L q P spec xs r with
      | none => false
      | some (zs,t) => (K zs).tape.read (fun i => ρ (t+i)) := by
  induction xs generalizing r K with
  | nil => rfl
  | cons x xs ih =>
    rw [probeSequence,row_read_physical51,probesRead51]
    cases h : rowRead51 ρ n L q P (spec x) r with
    | none => rfl
    | some a =>
      rcases a with ⟨⟨b,hs⟩,t⟩
      simp only
      rw [ih]
      split <;> rfl

/-- Exact continuation after the shared primary and phase prefix.
All unsuccessful prime searches and cap failures are false leaves. -/
theorem shared_suffix_read51 {w : Nat} (ρ : Nat → BitVec w) (n q r : Nat)
    (s : CandidateSpec) (u : List Nat) (a : List Bool) :
    (sharedPlan n (primary n) (fun P phases =>
      probeSequence (fun x K => rowPlan n (secondary n) q P (s.patterns u a P x)
        (fun bank hs => K (bank,hs))) phases
        (fun hs => .leaf (s.accept u a P phases hs)))).tape.read (fun i => ρ (r+i)) =
      match firstGood ρ (2^primary n) (primeTest (primary n)) (attempts n (primary n)) r with
      | none => false
      | some (z,t) =>
        let P := candidate (primary n) z
        let phases := probePhases P n (residueList ρ P n t)
        match probesRead51 ρ n (secondary n) q P (s.patterns u a P) phases (t+n) with
        | none => false
        | some (hs,_) => s.accept u a P phases hs := by
  rw [shared_tape,sharedPhase_read]
  cases h : firstGood ρ (2^primary n) (primeTest (primary n)) (attempts n (primary n)) r with
  | none => rfl
  | some a0 =>
    rcases a0 with ⟨z,t⟩
    simp only
    rw [probes_read_physical51]
    split <;> rfl

#print axioms probes_read_physical51
#print axioms shared_suffix_read51
#print axioms firstGood_physical
#print axioms residueList_get51
#print axioms residueList_length51
#print axioms phase_bank_physical51
#print axioms candidate_read_opening51
#print axioms ranks_read_physical51
#print axioms pattern_read_physical51
#print axioms patterns_read_physical51
#print axioms row_read_physical51
end Stage51.Probability
