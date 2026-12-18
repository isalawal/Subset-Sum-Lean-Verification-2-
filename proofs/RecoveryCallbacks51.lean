import RowCallbacks51

/-! The actual good-row history to witness check, on the exact support
of the base residue plan. No extra random phase, oracle, or success
default is introduced. Candidate source, pending kernel replay. -/
namespace Stage51.Probability.FinalRow
open BigOSpeedrun.SubsetSum GateB.Numerics GateB.Numerics.Statistical.Sequential
open Stage49.Randomness Stage51.Probability BankTransport RowTransport
open Stage51.Probability.RecoveryTransport Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

variable {P n : ℕ} [NeZero P]

theorem phaseFromList_values (v : Phase P n) :
    phaseFromList P n (phaseValues v)=v := by
  funext i
  apply Fin.ext
  change ((phaseValues v).getD i.val 0)%P=(v i).val
  rw [phase_getD,Nat.mod_eq_of_lt (v i).isLt]

theorem values_phaseFromList (ps : List ℕ) (hs : Supported P n ps) :
    phaseValues (phaseFromList P n ps)=ps := by
  apply List.ext_getElem
  · simpa [phaseValues] using hs.1.symm
  · intro i hi hi'
    have hn : i<n := by simpa [hs.1] using hi'
    let k : Fin n := ⟨i,hn⟩
    rw [List.getElem_eq_getD 0,List.getElem_eq_getD 0]
    change (phaseValues (phaseFromList P n ps)).getD k.val 0=ps.getD k.val 0
    rw [phase_getD]
    change (ps.getD i 0)%P=ps.getD i 0
    have hm : ps.getD i 0∈ps := by
      rw [←List.getElem_eq_getD 0]
      exact List.getElem_mem hi'
    exact Nat.mod_eq_of_lt (hs.2 _ hm)

def probeIndex {n : ℕ} (i : Option (Fin n)) : ℕ :=
  i.elim 0 (fun j=>j.val+1)

theorem probeIndex_lt (i : Option (Fin n)) : probeIndex i<n+1 := by
  cases i with
  | none => simp [probeIndex]
  | some j => exact Nat.succ_lt_succ j.isLt

theorem probePhases_length (P n : ℕ) (ps : List ℕ) :
    (probePhases P n ps).length=n+1 := by
  simp [probePhases,Nat.add_comm]

theorem probe_none (v : Phase P n) : probe v none=v := by
  funext k
  simp [probe,offset]

theorem probePhases_at (ps : List ℕ) (hs : Supported P n ps)
    (i : Option (Fin n)) :
    (probePhases P n ps).getD (probeIndex i) [] =
      phaseValues (probe (phaseFromList P n ps) i) := by
  cases i with
  | none => simp [probePhases,probeIndex,probe_none,values_phaseFromList ps hs]
  | some j =>
      change ((List.range n).map (fun i=>halfTurn P i ps)).getD j.val [] =
        phaseValues (probe (phaseFromList P n ps) (some j))
      have hl : j.val<((List.range n).map (fun i=>halfTurn P i ps)).length := by
        simpa using j.isLt
      have he : ((List.range n).map (fun i=>halfTurn P i ps)).getD j.val [] =
          halfTurn P j.val ps := by
        rw [←List.getElem_eq_getD [],List.getElem_map,List.getElem_range] <;> exact hl
      rw [he]
      calc
        halfTurn P j.val ps =
            halfTurn P j.val (phaseValues (phaseFromList P n ps)) :=
          congrArg (halfTurn P j.val) (values_phaseFromList ps hs).symm
        _ = _ := probe_list (phaseFromList P n ps) j

theorem forall2_getD {A B : Type} {R : A→B→Prop}
    {xs : List A} {ys : List B} (h : List.Forall₂ R xs ys)
    (a : A) (b : B) (k : ℕ) (hk : k<xs.length) :
    R (xs.getD k a) (ys.getD k b) := by
  induction h generalizing k with
  | nil => simp at hk
  | @cons x y xs ys hxy htail ih =>
      cases k with
      | zero => simpa using hxy
      | succ k =>
          simp only [List.getD_cons_succ]
          exact ih k (by simpa using hk)

/-- Unpack the actual Boolean good without any new hypotheses. -/
theorem good_fields (hn : 2^256≤n) (z : Instance n)
    (u : List ℕ) (a : List Bool) (ps : List ℕ) (h : RowHistory)
    (hg : good hn z u a P ps h=true) :
    FinalAlias.aliasBad z u a P [] h.1=false ∧
      ∀ j, ‖physicalChecksumIdeal hn (ConcretePrefix.tied z u)
        (phaseFromList P n ps) (historyByMenu n h.2) (FinalAlias.target z j) -
        Stage48.Reduction.fourier (ConcretePrefix.tied z u)
          (phaseFromList P n ps) (FinalAlias.target z j)‖≤1/16 := by
  unfold good at hg
  rw [dif_pos (NeZero.pos P),Bool.and_eq_true] at hg
  refine ⟨?_,?_⟩
  · have h0 := hg.1
    cases he : FinalAlias.aliasBad z u a P ps h.1 with
    | false => exact he
    | true => simp [he] at h0
  · exact of_decide_eq_true hg.2

/-- On reachable base phases every actual recorded row is the exact
indexed probe demanded by physical_recover. This is the supported
replacement of the overly broad old recovery premise. -/
theorem accept_recover_supported (hn : 2^256≤n) (z : Instance n)
    (u : List ℕ) (a : List Bool) (hu : ConcretePrefix.tieGood z u=true)
    (ha : ConcretePrefix.cutGood z u a=true) (hp : 2≤P)
    (ps : List ℕ) (hs : List RowHistory) (hps : Supported P n ps)
    (hgood : List.Forall₂ (fun p h=>good hn z u a P p h=true)
      (probePhases P n ps) hs) :
    accept hn z u a P (probePhases P n ps) hs=true := by
  let v := phaseFromList P n ps
  let banks := fun i : Option (Fin n)=>(hs.getD (probeIndex i) ([],[])).1
  let histories := fun i : Option (Fin n)=>historyByMenu n (hs.getD (probeIndex i) ([],[])).2
  have hfields (i : Option (Fin n)) :=
    good_fields (P:=P) hn z u a
      ((probePhases P n ps).getD (probeIndex i) [])
      (hs.getD (probeIndex i) ([],[]))
      (forall2_getD hgood [] ([],[]) (probeIndex i) (by
        rw [probePhases_length]
        exact probeIndex_lt i))
  have hb : ∀ i, FinalAlias.aliasBad z u a P [] (banks i)=false :=
    fun i=>(hfields i).1
  have hstat : ∀ i j, ‖physicalChecksumIdeal hn (ConcretePrefix.tied z u)
      (probe v i) (histories i) (FinalAlias.target z j) -
      Stage48.Reduction.fourier (ConcretePrefix.tied z u) (probe v i)
        (FinalAlias.target z j)‖≤1/16 := by
    intro i j
    have h := (hfields i).2 j
    rw [probePhases_at ps hps i,phaseFromList_values] at h
    exact h
  have hhit := FinalNumericalRecovery.physical_recover hn z u hu a ha hp v banks histories hb hstat
  unfold accept
  rw [dif_pos (NeZero.pos P)]
  apply decide_eq_true
  change Stage50.Wire.hit z.a z.t
    (Stage50.Wire.wrap (FinalNumericalRecovery.physicalSignal hn z u a v banks histories))
  exact hhit

/-- Soundness for EVERY history, including malformed lists: accepted
means an original indexed subset sums to the ordinary integer target. -/
theorem accept_sound {n : ℕ} (hn : 2^256≤n) (z : Instance n)
    (u : List ℕ) (a : List Bool) (P : ℕ) (ps : List (List ℕ))
    (hs : List RowHistory) (h : accept hn z u a P ps hs=true) : z.yes := by
  unfold accept at h
  split at h
  · rename_i hp
    letI : NeZero P := ⟨hp.ne'⟩
    obtain ⟨j,hj⟩ := of_decide_eq_true h
    let d := Stage50.Wire.wrap (FinalNumericalRecovery.physicalSignal hn z u a
      (phaseFromList P n (ps.getD 0 []))
      (fun i=>(hs.getD (probeIndex i) ([],[])).1)
      (fun i=>historyByMenu n (hs.getD (probeIndex i) ([],[])).2))
    change Stage50.Wire.value z.a d j=z.t at hj
    refine ⟨fun i=>decide (14≤(Stage50.Wire.pair d j i).1 ∨
      14≤(Stage50.Wire.pair d j i).2),?_⟩
    simpa [Stage50.Wire.value] using hj
  · contradiction

#print axioms phaseFromList_values
#print axioms values_phaseFromList
#print axioms probePhases_at
#print axioms forall2_getD
#print axioms good_fields
#print axioms accept_recover_supported
#print axioms accept_sound
end
end Stage51.Probability.FinalRow
