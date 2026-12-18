import WeightedJointTransport51
import Batteries.Tactic.OpenPrivate

/-! Candidate sequential-history bridge. No alteration to the verified
Run44 sources. The raw product is solely a mathematical integration
device; the physical tape remains sequential and short-circuited. -/
namespace GateB.Numerics.Statistical.Sequential
open GateB.Numerics GateB.Numerics.Statistical GateB.Numerics.Statistical.Weight
open Stage46 Stage47 Stage48.Reduction Stage49.Sampling Stage49.Randomness
open Stage51.Probability Stage51.Probability.RowTransport
open Stage51.Probability.RankVectorTransport SubsetSumTransfer Finset
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
open private encodePhysicalToken physicalRankIdeal physicalRankPayment physicalHistoryRanks
  physicalDirect PaymentIndex bankEnumeration physicalLabelCount from TableRealization51

/-- Real expectation with no continuation on a rejected menu. -/
def rankMean (d N : ℕ) (direct : Bool) (f : List ℕ→ℝ) : ℝ :=
  if d=0 then f [] else if direct then f (List.range d) else phaseMean d N f

def fixedStep (s : PatternSpec) (labels : List ℕ) (f : PatternHistory→ℝ) : ℝ :=
  match s.matchMenu labels with
  | none => 0
  | some (d,direct) => rankMean d s.samples direct (fun rs=>f (labels,rs))

def fixedSeq : List PatternSpec→List (List ℕ)→(List PatternHistory→ℝ)→ℝ
  | [], _, f => f []
  | _::_, [], _ => 0
  | s::ss, a::as, f => fixedStep s a (fun h=>fixedSeq ss as (fun hs=>f (h::hs)))

theorem patternPlan_mean (P : ℕ) (s : PatternSpec) (K : PatternHistory→FinitePlan) :
    (patternPlan P s K).idealReal =
      labelListMean P s.odds (fun labels=>fixedStep s labels (fun h=>(K h).idealReal)) := by
  unfold patternPlan
  rw [labels_real]
  congr 1
  funext labels
  unfold fixedStep
  cases h : s.matchMenu labels with
  | none => rfl
  | some v =>
    rcases v with ⟨d,direct⟩
    exact ranks_real d s.samples direct (fun rs=>K (labels,rs))

/-- Exchange two finite sums, including empty alphabets. -/
theorem finiteMean_range_swap {B : Type*} [Fintype B] (d : ℕ) (F : B→ℕ→ℝ) :
    finiteMean (fun b=>meanRange d (F b)) =
      meanRange d (fun r=>finiteMean (fun b=>F b r)) := by
  unfold finiteMean meanRange
  rw [←sum_div,←sum_div,div_div,div_div,sum_comm,mul_comm (d:ℝ)]

/-- Exchange a future independent bank with the earlier rank list. -/
theorem finiteMean_phase_swap {B : Type*} [Fintype B] (d N : ℕ)
    (F : B→List ℕ→ℝ) :
    finiteMean (fun b=>phaseMean d N (F b)) =
      phaseMean d N (fun rs=>finiteMean (fun b=>F b rs)) := by
  induction N generalizing F with
  | zero => rfl
  | succ N ih =>
    simp only [phaseMean]
    rw [finiteMean_range_swap]
    congr 1
    funext r
    exact ih (fun b rs=>F b (r::rs))

theorem finiteMean_fixedStep_swap {B : Type*} [Fintype B] [Nonempty B]
    (s : PatternSpec) (a : List ℕ) (F : B→PatternHistory→ℝ) :
    finiteMean (fun b=>fixedStep s a (F b)) =
      fixedStep s a (fun h=>finiteMean (fun b=>F b h)) := by
  unfold fixedStep
  cases h : s.matchMenu a with
  | none => exact finiteMean_const 0
  | some v =>
    rcases v with ⟨d,direct⟩
    unfold rankMean
    by_cases hd : d=0
    · simp only [hd,if_true]
    · cases direct with
      | false =>
        simp only [hd,if_false,Bool.false_eq_true]
        exact finiteMean_phase_swap d s.samples (fun b rs=>F b (a,rs))
      | true => simp only [hd,if_false,if_true]

/-- The label law of one raw activation/residue pair; inactive residue
fibres have their original weight, and a=D causes no sentinel. -/
theorem rawToken_mean (P a D : ℕ) (f : ℕ→ℝ) :
    finiteMean (fun t : TableToken D P=>f (encodePhysicalToken a t)) =
      labelMean P ⟨a,D⟩ f := by
  rw [finiteMean_pair]
  unfold labelMean
  rw [range_fin_mean]
  unfold finiteMean encodePhysicalToken
  simp only [Fintype.card_fin]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [range_fin_mean]

theorem rawLabels_mean (P a D L : ℕ) (hP : 0<P) (hD : 0<D)
    (f : List ℕ→ℝ) :
    finiteMean (fun b : Fin L→TableToken D P=>
      f (List.ofFn (fun j=>encodePhysicalToken a (b j)))) =
      labelListMean P (List.replicate L ⟨a,D⟩) f := by
  letI : Nonempty (TableToken D P) := ⟨(⟨0,hD⟩,⟨0,hP⟩)⟩
  induction L generalizing f with
  | zero =>
    simp only [List.ofFn_zero,List.replicate_zero,labelListMean]
    exact finiteMean_const _
  | succ L ih =>
    let e := Fin.consEquiv (n:=L) (fun _=>TableToken D P)
    rw [←finiteMean_equiv e (fun b : Fin (L+1)→TableToken D P=>
      f (List.ofFn (fun j=>encodePhysicalToken a (b j)))),finiteMean_pair]
    have he (t : TableToken D P) (b : Fin L→TableToken D P) :
        List.ofFn (fun j=>encodePhysicalToken a ((e (t,b)) j)) =
          encodePhysicalToken a t :: List.ofFn (fun j=>encodePhysicalToken a (b j)) := by
      simp [e,List.ofFn_succ,Fin.consEquiv,Fin.cons_zero,Fin.cons_succ]
    have hinner (t : TableToken D P) :
        finiteMean (fun b : Fin L→TableToken D P=>
          f (List.ofFn (fun j=>encodePhysicalToken a ((e (t,b)) j)))) =
        labelListMean P (List.replicate L ⟨a,D⟩)
          (fun zs=>f (encodePhysicalToken a t::zs)) := by
      calc
        _ = finiteMean (fun b : Fin L→TableToken D P=>
          f (encodePhysicalToken a t::List.ofFn (fun j=>encodePhysicalToken a (b j)))) := by
            congr 1
            funext b
            rw [he]
        _ = _ := ih (fun zs=>f (encodePhysicalToken a t::zs))
    calc
      _ = finiteMean (fun t : TableToken D P=>labelListMean P (List.replicate L ⟨a,D⟩)
          (fun zs=>f (encodePhysicalToken a t::zs))) := by
            congr 1
            funext t
            exact hinner t
      _ = _ := by
        simpa only [List.replicate_succ,labelListMean] using
          (rawToken_mean P a D (fun z=>labelListMean P (List.replicate L ⟨a,D⟩)
            (fun zs=>f (z::zs))))

variable {P n : ℕ} [NeZero P]

theorem frozenLabels_mean (hn : 2^256≤n) (c : Fin n→ℕ)
    (x : Phase P n) (pat : PatternMenu (frozenG n)) (f : List ℕ→ℝ) :
    finiteMean (fun b : PatternBank P (blockAt hn) pat=>
      f (physicalLabelHistory hn pat b)) =
      labelListMean P (physicalPatternSpec hn c x pat).odds f := by
  rw [physicalLabelHistory_mean]
  exact rawLabels_mean P (activationNum (blockAt hn) pat)
    (activationDen (blockAt hn) pat) (physicalLabelCount hn pat) (NeZero.pos P)
    (activation_natural (by omega : 0<n) (blockAt hn) pat).1 f

/-- Entire adaptive sequential observation lifted to an unconditioned
product of full banks. The proof exchanges rank averages with the
unused future banks, without inventing extra tape reads. -/
theorem sequence_full_mean (P : ℕ) (m : ℕ)
    (B : Fin m→Type) [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
    (s : Fin m→PatternSpec) (label : ∀ j,B j→List ℕ)
    (h : ∀ j f, finiteMean (fun b : B j=>f (label j b))=labelListMean P (s j).odds f)
    (K : List PatternHistory→FinitePlan) :
    (patternSequence P (List.ofFn s) K).idealReal =
      finiteMean (fun b : ∀ j,B j=>fixedSeq (List.ofFn s)
        (List.ofFn (fun j=>label j (b j))) (fun hs=>(K hs).idealReal)) := by
  induction m generalizing K with
  | zero =>
    simp only [List.ofFn_zero,patternSequence,fixedSeq]
    exact (finiteMean_const _).symm
  | succ m ih =>
    rw [List.ofFn_succ,patternSequence,patternPlan_mean]
    let e := Fin.consEquiv B
    rw [←finiteMean_equiv e (fun b : ∀ j,B j=>
          fixedSeq (s 0 :: List.ofFn (fun i=>s i.succ))
            (List.ofFn (fun j=>label j (b j))) (fun hs=>(K hs).idealReal)),finiteMean_pair]
    have he (b : B 0) (bs : ∀ j : Fin m,B j.succ) :
        List.ofFn (fun j=>label j ((e (b,bs)) j)) =
          label 0 b::List.ofFn (fun j=>label j.succ (bs j)) := by
      simp [List.ofFn_succ,e,Fin.consEquiv,Fin.cons_zero,Fin.cons_succ]
    simp only [he,fixedSeq,finiteMean_fixedStep_swap]
    -- Name the complete payoff explicitly: the rewrite cannot infer a
    -- higher-order function under the fixedStep application.
    let F : List ℕ→ℝ := fun a=>fixedStep (s 0) a (fun z=>
      finiteMean (fun b : ∀ j : Fin m,B j.succ=>
        fixedSeq (List.ofFn (fun j=>s j.succ))
          (List.ofFn (fun j=>label j.succ (b j))) (fun hs=>(K (z::hs)).idealReal)))
    have h0 := h 0 F
    change _ = finiteMean (fun b : B 0=>F (label 0 b))
    rw [h0]
    congr 1
    funext a
    dsimp only [F]
    congr 1
    funext z
    exact ih (fun j=>B j.succ) (fun j=>s j.succ)
      (fun j=>label j.succ) (fun j=>h j.succ) (fun hs=>K (z::hs))

theorem frozen_specs_order (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n) :
    physicalPatternSpecs hn c x =
      List.ofFn (fun j : Fin (frozenJ n)=>physicalPatternSpec hn c x (frozenMenu n j)) := by
  apply List.ext_getElem
  · simp [physicalPatternSpecs,frozenJ]
  · intro i hi hi'
    simp only [physicalPatternSpecs,List.getElem_map,List.getElem_ofFn] <;> rfl

theorem frozen_full_mean (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (K : List PatternHistory→FinitePlan) :
    (patternSequence P (physicalPatternSpecs hn c x) K).idealReal =
      finiteMean (fun u : BankIndex P hn=>fixedSeq (physicalPatternSpecs hn c x)
        (List.ofFn (fun j=>physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j)))
        (fun hs=>(K hs).idealReal)) := by
  let B := fun j : Fin (frozenJ n)=>PatternBank P (blockAt hn) (frozenMenu n j)
  letI (j : Fin (frozenJ n)) : Nonempty (B j) :=
    ⟨fun _ _ => (⟨0,(activation_natural (by omega : 0<n) (blockAt hn)
      (frozenMenu n j)).1⟩,⟨0,NeZero.pos P⟩)⟩
  rw [frozen_specs_order hn c x]
  rw [sequence_full_mean P (frozenJ n) B _ _
    (fun j f=>frozenLabels_mean hn c x (frozenMenu n j) f) K]
  exact (finiteMean_equiv (bankEnumeration (P:=P) (blockAt hn) (frozenMenu n)) _).symm

/-- No history is zipped against the wrong menu index. The menu code,
rather than its potentially noninjective aggregate, determines the
position. The default is used only outside a complete history. -/
def historyByMenu (n : ℕ) (hs : List PatternHistory) :
    PatternMenu (frozenG n)→PatternHistory :=
  fun p=>hs.getD ((frozenMenu n).symm p).val ([],[])

theorem historyByMenu_index (n : ℕ) (hs : List PatternHistory)
    (j : Fin (frozenJ n)) :
    historyByMenu n hs (frozenMenu n j)=hs.getD j.val ([],[]) := by
  simp [historyByMenu]

/-- The actual sigma-indexed checksum sum, with rank multiplicities
intact, equals the sum of per-menu accumulated vectors. -/
theorem checksum_columns (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (hs : List PatternHistory) (rho : ℕ) :
    physicalChecksumIdeal hn c x (historyByMenu n hs) rho =
      ∑ j : Fin (frozenJ n),
        accumulate (fun r=>physicalRankIdeal hn c x (frozenMenu n j)
          (hs.getD j.val ([],[])).1 r rho) 0
          (physicalHistoryRanks hn c x (frozenMenu n j) (hs.getD j.val ([],[]))) := by
  unfold physicalChecksumIdeal PaymentIndex
  rw [Fintype.sum_sigma]
  let f := fun pat : PatternMenu (frozenG n)=>
    ∑ r : Fin (physicalHistoryRanks hn c x pat (historyByMenu n hs pat)).length,
      physicalRankIdeal hn c x pat (historyByMenu n hs pat).1
        ((physicalHistoryRanks hn c x pat (historyByMenu n hs pat)).get r) rho
  change (∑ pat,f pat)=_
  rw [←Fintype.sum_equiv (frozenMenu n) (fun j=>f (frozenMenu n j)) f (fun _=>rfl)]
  apply sum_congr rfl
  intro j _
  -- Rewrite the history on the nondependent side before expanding the
  -- sigma-indexed finite sum, rather than rewriting a Fin-bound in place.
  rw [←historyByMenu_index n hs j]
  simp only [f,accumulate_sum,zero_add]
  rw [←List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn,List.getElem_map] <;> rfl

/-- Support-aware phase average: the list length and all rank bounds
are available to every payoff test, without any rejection or retry. -/
theorem phase_support {d N : ℕ} (f : List ℕ→ℝ)
    (hf : ∀ rs, rs.length=N → (∀ r∈rs,r<d) → f rs=0) :
    phaseMean d N f=0 := by
  have hh := phaseMean_congr_valid d N f (fun _=>0) hf
  rw [hh]
  clear hh hf
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [phaseMean,ih,meanRange,sum_const_zero,zero_div]

/-- Success probabilities bounded uniformly even when match menus
reject. This is needed on dishonest banks, not a normalization of
a subprobability law to one. -/
theorem fixedSeq_unit (ss : List PatternSpec) (as : List (List ℕ))
    (f : List PatternHistory→ℝ) (hf : ∀ h, 0≤f h ∧ f h≤1) :
    0≤fixedSeq ss as f ∧ fixedSeq ss as f≤1 := by
  induction ss generalizing as f with
  | nil => exact hf []
  | cons s ss ih =>
    cases as with
    | nil => simp [fixedSeq]
    | cons a as =>
      simp only [fixedSeq,fixedStep]
      cases hm : s.matchMenu a with
      | none => simp
      | some v =>
        rcases v with ⟨d,direct⟩
        unfold rankMean
        by_cases hd : d=0
        · simp only [hd,if_true]
          exact ih as _ (fun h=>hf _)
        · cases direct with
          | true =>
            simp only [hd,if_false,if_true]
            exact ih as _ (fun h=>hf _)
          | false =>
            simp only [hd,if_false,Bool.false_eq_true]
            have h0 := phase_mono d s.samples (fun _=>0)
              (fun rs=>fixedSeq ss as (fun hs=>f ((a,rs)::hs)))
              (fun rs=>(ih as _ (fun h=>hf _)).1)
            have h1 := phase_mono d s.samples
              (fun rs=>fixedSeq ss as (fun hs=>f ((a,rs)::hs))) (fun _=>1)
              (fun rs=>(ih as _ (fun h=>hf _)).2)
            rw [phase_const (Nat.pos_of_ne_zero hd)] at h0 h1
            exact ⟨h0,h1⟩

/-- Fixed histories contain exactly one output per menu on success.
Tests which agree on complete histories have equal success integrals. -/
theorem fixedSeq_congr_length (ss : List PatternSpec) (as : List (List ℕ))
    (f g : List PatternHistory→ℝ) (h : ∀ hs, hs.length=ss.length → f hs=g hs) :
    fixedSeq ss as f=fixedSeq ss as g := by
  induction ss generalizing as f g with
  | nil => exact h [] rfl
  | cons s ss ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [fixedSeq]
      congr 1
      funext z
      apply ih
      intro hs hh
      apply h (z::hs)
      simp [hh]

/-- Indexed observation of a complete ordered history. The base is
used only for unvisited columns; no target-wise resampling. -/
def observe {I V : Type} [DecidableEq I] (value : I→PatternHistory→V)
    (base : I→V) : List I→List PatternHistory→I→V
  | j::js,h::hs => Function.update (observe value base js hs) j (value j h)
  | _,_ => base

theorem observe_get {I V : Type} [DecidableEq I]
    (value : I→PatternHistory→V) (base : I→V)
    (js : List I) (hs : List PatternHistory) (hj : js.Nodup)
    (hl : hs.length=js.length) (i : Fin js.length) :
    observe value base js hs (js.get i) =
      value (js.get i) (hs.get (i.cast hl.symm)) := by
  induction js generalizing hs with
  | nil => exact Fin.elim0 i
  | cons j js ih =>
    cases hs with
    | nil => simp at hl
    | cons h hs =>
      have hh : hs.length=js.length := by simpa using hl
      refine Fin.cases ?_ (fun k=>?_) i
      · change Function.update (observe value base js hs) j (value j h) j = value j h
        simp only [Function.update_self]
      · have hn : js.get k ≠ j := by
          intro he
          exact (List.nodup_cons.mp hj).1 (he ▸ List.get_mem _ _)
        change Function.update (observe value base js hs) j (value j h) (js.get k) =
          value (js.get k) (hs.get (k.cast hh.symm))
        rw [Function.update_of_ne hn]
        exact ih hs (List.nodup_cons.mp hj).2 hh k

theorem fixedSeq_observe {I V : Type} [DecidableEq I]
    (s : I→PatternSpec) (labels : I→List ℕ) (value : I→PatternHistory→V)
    (q : I→Law V) (base : I→V)
    (h : ∀ j f, fixedStep (s j) (labels j) (fun z=>f (value j z))=(q j).ev f)
    (js : List I) (f : (I→V)→ℝ) :
    fixedSeq (js.map s) (js.map labels) (fun hs=>f (observe value base js hs)) =
      (Law.columns q base js).ev f := by
  induction js generalizing f with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,fixedSeq,observe,Law.columns,Law.bind,Law.certain]
    have he (z : PatternHistory) :
        fixedSeq (js.map s) (js.map labels)
          (fun hs=>f (Function.update (observe value base js hs) j (value j z))) =
        (Law.columns q base js).ev (fun v=>f (Function.update v j (value j z))) :=
      ih (fun v=>f (Function.update v j (value j z)))
    simp_rw [he]
    exact h j (fun a=>(Law.columns q base js).ev (fun v=>f (Function.update v j a)))

/-- Any two positive uniform rank words can be integrated in either
order. Both rank vectors remain intact. -/
theorem rankPhase_swap (d e N M : ℕ) (hd : 0<d) (he : 0<e)
    (f : List ℕ→List ℕ→ℝ) :
    phaseMean d N (fun r=>phaseMean e M (f r)) =
      phaseMean e M (fun s=>phaseMean d N (fun r=>f r s)) := by
  simp_rw [phase_cube hd,phase_cube he]
  have hh := finiteMean_swap (fun (r : Fin N→Fin d) (s : Fin M→Fin e)=>
    f (phaseValues r) (phaseValues s))
  simpa [finiteMean,Fintype.card_pi] using hh


/-- Explicit commutation of physical column laws. Unlike a claim for
arbitrary abstract Law values, this follows from finite uniform sums. -/
theorem physicalColumn_comm {T : ℕ} (d e N M : ℕ) (a b : Bool)
    (p q : ℕ→Fin T→ℂ) (f : (Fin T→ℂ)→(Fin T→ℂ)→ℝ) :
    (physicalColumnLaw d N a p).ev (fun x=>(physicalColumnLaw e M b q).ev (f x)) =
      (physicalColumnLaw e M b q).ev (fun y=>(physicalColumnLaw d N a p).ev
        (fun x=>f x y)) := by
  simp_rw [physicalColumnLaw_ev]
  by_cases hd : d=0 <;> by_cases he : e=0 <;>
    cases a <;> cases b <;> simp only [hd,he,if_true,if_false,Bool.false_eq_true]
  exact rankPhase_swap d e N M (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he)
    (fun r s=>f (accumulate p 0 r) (accumulate q 0 s))

/-- Order invariance for a list of distinct columns with pairwise
commuting expectation kernels. Duplicate menu visits are not allowed. -/
theorem columns_perm {I V : Type} [DecidableEq I]
    (q : I→Law V) (base : I→V)
    (comm : ∀ (i j : I) (f : V→V→ℝ), (q i).ev (fun a=>(q j).ev (f a)) =
      (q j).ev (fun b=>(q i).ev (fun a=>f a b)))
    {l r : List I} (hp : l.Perm r) (hn : l.Nodup) (f : (I→V)→ℝ) :
    (Law.columns q base l).ev f=(Law.columns q base r).ev f := by
  induction hp generalizing f with
  | nil => rfl
  | cons j hp ih =>
    simp only [Law.columns,Law.bind,Law.certain]
    congr 1
    funext a
    exact ih (List.nodup_cons.mp hn).2 (fun v=>f (Function.update v j a))
  | swap i j l =>
    have hij : i≠j := by
      intro hh
      subst i
      exact (List.nodup_cons.mp hn).1 (by simp)
    simp only [Law.columns,Law.bind,Law.certain]
    rw [comm j i]
    congr 1
    funext a
    congr 1
    funext b
    congr 1
    funext v
    congr 1
    funext k
    by_cases hi : k=i <;> by_cases hj : k=j <;>
      simp [Function.update,hi,hj,hij,hij.symm] at *
  | trans hp hq ihp ihq =>
    exact (ihp hn f).trans (ihq (hp.nodup_iff.mp hn) f)

/-- The concrete observed value of a single recorded history. -/
def columnValue {T : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (target : Fin T→ℕ) (j : Fin (frozenJ n)) (h : PatternHistory) : Fin T→ℂ :=
  accumulate (fun r i=>physicalRankIdeal hn c x (frozenMenu n j)
    h.1 r (target i)) 0 (physicalHistoryRanks hn c x (frozenMenu n j) h)

theorem rank_target_mod (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (pat : PatternMenu (frozenG n)) (a : List ℕ) (r t : ℕ) :
    physicalRankIdeal hn c x pat a r t =
      physicalRankIdeal hn c x pat a r (t:Fin P).val := by
  unfold physicalRankIdeal
  cases physicalRankPayment hn c x pat a r <;>
    simp [Fin.val_natCast,Nat.mod_mod]

theorem accumulate_apply {T : ℕ} (p : ℕ→Fin T→ℂ) (rs : List ℕ)
    (z : Fin T→ℂ) (i : Fin T) :
    accumulate p z rs i=accumulate (fun r=>p r i) (z i) rs := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih => exact ih (z+p r)

theorem frozen_step_law {T : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (u : BankIndex P hn) (hon : Honest c x
      (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
      (trials ((actualFrozenGrid (P:=P) hn c).plans u) x))
    (target : Fin T→ℕ) (j : Fin (frozenJ n)) (f : (Fin T→ℂ)→ℝ) :
    fixedStep (physicalPatternSpec hn c x (frozenMenu n j))
      (physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j))
      (fun h=>f (columnValue hn c x target j h)) =
      (one (aggregatePattern (blockAt hn) (frozenMenu n j))
        (trialAt hn c x u j) (fun i=>(target i:Fin P))
        (2^Stage49.Randomness.digits n)).ev f := by
  let pat := frozenMenu n j
  let a := physicalLabelHistory hn pat (bankAt hn u j)
  let d := (trialAt hn c x u j).labels.indices.card
  let N := 2^Stage49.Randomness.digits n
  let direct := physicalDirect hn pat
  let p := fun r i=>physicalRankIdeal hn c x pat a r ((target i:Fin P).val)
  have hm : (physicalPatternSpec hn c x pat).matchMenu a=some (d,direct) :=
    honest_menu hn c x u hon j
  rw [←frozen_column_mean hn c x u hon j (fun i=>(target i:Fin P)) f]
  try dsimp only
  change fixedStep (physicalPatternSpec hn c x pat) a
    (fun h=>f (columnValue hn c x target j h)) = _
  unfold fixedStep
  rw [hm]
  change rankMean d N direct (fun rs=>f (columnValue hn c x target j (a,rs))) =
    (if d=0 then f 0 else if direct then f (accumulate p 0 (List.range d))
      else phaseMean d N (fun rs=>f (accumulate p 0 rs)))
  have hv (rs : List ℕ) (hs : d≠0 → direct=false → rs.length=N) :
      columnValue hn c x target j (a,rs)=accumulate p 0
        (if d=0 then [] else if direct then List.range d else rs) := by
    unfold columnValue
    rw [history_ranks_exact hn c x pat a rs d direct hm hs]
    congr 1
    funext r i
    exact rank_target_mod hn c x pat a r (target i)
  unfold rankMean
  by_cases hd : d=0
  · simp only [if_pos hd]
    change f (columnValue hn c x target j (a,[])) = f 0
    rw [hv [] (fun h _=>(h hd).elim),if_pos hd] <;> rfl
  · rw [if_neg hd,if_neg hd]
    cases hc : direct
    · simp only [hc,Bool.false_eq_true,if_false]
      apply phaseMean_congr_valid
      intro rs hl _
      rw [hv rs (fun _ _=>hl),if_neg hd,hc] <;> rfl
    · simp only [hc,if_true]
      rw [hv (List.range d) (fun _ h=>(by rw [hc] at h; contradiction)),
        if_neg hd,hc] <;> rfl

/-- Literal good predicate for the row-local statistical statement.
This predicate is analysis-only, never a runtime Fourier check. -/
def checksumGood {T : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (target : Fin T→ℕ) (hs : List PatternHistory) : Bool :=
  decide (∀ i, ‖physicalChecksumIdeal hn c x (historyByMenu n hs) (target i) -
    fourier c x (target i)‖≤1/16)

theorem checksumGood_observed {T : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (target : Fin T→ℕ) (hs : List PatternHistory) :
    checksumGood hn c x target hs = decide (∀ i,
      ‖(∑ j : Fin (frozenJ n),columnValue hn c x target j
        (hs.getD j.val ([],[])) i)-fourier c x (target i)‖≤1/16) := by
  unfold checksumGood
  simp_rw [checksum_columns, columnValue,accumulate_apply,Pi.zero_apply]

/-- Outer domination after the full bank law and the honest fixed-bank
checksum law. This lemma isolates the remaining integration equality
so it cannot be silently replaced by a conditional probability. -/
theorem row_loss_domination {T : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (target : Fin T→ℕ)
    (hgood : ∀ u : BankIndex P hn,
      Honest c x (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
        (trials ((actualFrozenGrid (P:=P) hn c).plans u) x) →
      1-fixedSeq (physicalPatternSpecs hn c x)
        (List.ofFn (fun j=>physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j)))
        (fun hs=>if checksumGood hn c x target hs then 1 else 0) ≤
        (joint (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
          (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)
          (fun i=>(target i:Fin P)) (2^Stage49.Randomness.digits n)).ev
          (fun v=>Law.indicator (deviations
            (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
            (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)
            (fun i=>(target i:Fin P)) v))) :
    1-(patternSequence P (physicalPatternSpecs hn c x)
      (fun hs=>.leaf (checksumGood hn c x target hs))).idealReal ≤
      actualTableLoss (blockAt hn) (frozenBlock_pos hn) (frozenMenu n) c
        (fun i=>(target i:Fin P)) x := by
  rw [frozen_full_mean]
  let S := physicalPatternSpecs hn c x
  let b := fun u : BankIndex P hn=>List.ofFn
    (fun j=>physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j))
  let f := fun hs=>if checksumGood hn c x target hs then (1:ℝ) else 0
  let H := fun u : BankIndex P hn=>Honest c x
    (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
    (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)
  let D := fun u : BankIndex P hn=>(joint
    (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
    (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)
    (fun i=>(target i:Fin P)) (2^Stage49.Randomness.digits n)).ev
      (fun v=>Law.indicator (deviations
        (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
        (trials ((actualFrozenGrid (P:=P) hn c).plans u) x) (fun i=>(target i:Fin P)) v))
  change 1-finiteMean (fun u=>fixedSeq S (b u) f) ≤
    finiteMean (fun u=>Law.indicator (¬H u)+D u)
  have hpoint (u : BankIndex P hn) : 1-fixedSeq S (b u) f ≤
      Law.indicator (¬H u)+D u := by
    by_cases h : H u
    · have hg : 1-fixedSeq S (b u) f ≤ D u := hgood u h
      simpa only [Law.indicator,h,not_true_eq_false,if_false,zero_add] using hg
    · have hu := fixedSeq_unit S (b u) f (fun hs=>by unfold f; split <;> norm_num)
      have hD : 0≤D u := by
        dsimp [D]
        let law := joint (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
          (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)
          (fun i=>(target i:Fin P)) (2^Stage49.Randomness.digits n)
        rw [←law.const 0]
        exact law.mono (fun _=>Law.indicator_nonneg _)
      simp [Law.indicator,h]
      linarith [hu.1,hD]
  have hne : 0<Fintype.card (FullBank P (blockAt hn) (frozenMenu n)) := by
    letI : Nonempty (FullBank P (blockAt hn) (frozenMenu n)) :=
      ⟨fun j _ _=>(⟨0,(activation_natural (by omega : 0<n) (blockAt hn)
        (frozenMenu n j)).1⟩,⟨0,NeZero.pos P⟩)⟩
    exact Fintype.card_pos
  letI : Nonempty (BankIndex P hn) := ⟨⟨0,hne⟩⟩
  have hh : finiteMean (fun u=>1-fixedSeq S (b u) f) ≤
      finiteMean (fun u=>Law.indicator (¬H u)+D u) := by
    unfold finiteMean
    exact div_le_div_of_nonneg_right (sum_le_sum (fun u _=>hpoint u)) (by positivity)
  have he : finiteMean (fun u : BankIndex P hn=>1-fixedSeq S (b u) f)=
      1-finiteMean (fun u=>fixedSeq S (b u) f) := by
    unfold finiteMean
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sub_div,mul_one,
      div_self (by positivity)]
  rw [he] at hh
  exact hh

/-- The honest-bank bound used in row_loss_domination. The historical
joint runs in its own finite-set enumeration; only the *proof* reorders
the finite integrals to the physical lexicographic menu order. -/
theorem honest_fixed_loss {T : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (target : Fin T→ℕ) (u : BankIndex P hn)
    (hon : Honest c x (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
      (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)) :
    1-fixedSeq (physicalPatternSpecs hn c x)
      (List.ofFn (fun j=>physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j)))
      (fun hs=>if checksumGood hn c x target hs then 1 else 0) ≤
      (joint (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
        (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)
        (fun i=>(target i:Fin P)) (2^Stage49.Randomness.digits n)).ev
        (fun v=>Law.indicator (deviations
          (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
          (trials ((actualFrozenGrid (P:=P) hn c).plans u) x)
          (fun i=>(target i:Fin P)) v)) := by
  let I := Fin (frozenJ n)
  let l : List I := List.finRange (frozenJ n)
  let s := fun j : I=>physicalPatternSpec hn c x (frozenMenu n j)
  let a := fun j : I=>physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j)
  let t := fun j : I=>trialAt hn c x u j
  let pat := fun j : I=>aggregatePattern (blockAt hn) (frozenMenu n j)
  let N := 2^Stage49.Randomness.digits n
  let rho := fun i=>(target i:Fin P)
  let q := fun j=>one (pat j) (t j) rho N
  let p := fun j=>physicalColumnLaw (t j).labels.indices.card N
    (physicalDirect hn (frozenMenu n j))
    (fun r i=>physicalRankIdeal hn c x (frozenMenu n j) (a j) r (rho i).val)
  let value := columnValue hn c x target
  let f := fun v : I→Fin T→ℂ=>
    if ∀ i, ‖(∑ j,v j i)-fourier c x (target i)‖≤1/16 then (1:ℝ) else 0
  let loss := fun v=>Law.indicator (deviations pat t rho v)
  have heq (j : I) (g : (Fin T→ℂ)→ℝ) : (p j).ev g=(q j).ev g := by
    rw [physicalColumnLaw_ev]
    exact frozen_column_mean hn c x u hon j rho g
  have comm (i j : I) (g : (Fin T→ℂ)→(Fin T→ℂ)→ℝ) :
      (q i).ev (fun v=>(q j).ev (g v))=(q j).ev (fun w=>(q i).ev (fun v=>g v w)) := by
    simp_rw [←heq]
    exact physicalColumn_comm _ _ _ _ _ _ _ _ g
  have hnd : l.Nodup := List.nodup_finRange _
  have hl : l = List.ofFn (fun j : I=>j) := rfl
  have hm : l.Perm (univ : Finset I).toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq hnd (Finset.nodup_toList _)
    ext j
    have hj : j ∈ l := by
      rw [hl]
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
    simp [hj]
  have hs : l.map s=physicalPatternSpecs hn c x := by
    rw [hl,List.map_ofFn,frozen_specs_order]
    rfl
  have ha : l.map a=List.ofFn a := by rw [hl,List.map_ofFn]; rfl
  have hobs (zs : List PatternHistory) (hz : zs.length=(l.map s).length) :
      (if checksumGood hn c x target zs then (1:ℝ) else 0)=
        f (observe value 0 l zs) := by
    have hz' : zs.length=l.length := by simpa using hz
    have hval (j : I) : observe value 0 l zs j=value j (zs.getD j.val ([],[])) := by
      let k : Fin l.length := ⟨j.val,by rw [hl,List.length_ofFn]; exact j.isLt⟩
      have hj : l.get k=j := by
        apply Fin.ext
        simp [l,k,List.finRange]
      have hh := observe_get value 0 l zs hnd hz' k
      rw [hj] at hh
      rw [hh]
      congr 1
      rw [List.get_eq_getElem,List.getElem_eq_getD ([],[])] <;> rfl
    rw [checksumGood_observed]
    simp only [f,decide_eq_true_eq,hval,value]
    -- The local type alias I may have a different inferred Fintype
    -- instance from Fin (frozenJ n). Both univ finsets contain exactly
    -- the same indices, so transport the checksum by sum_congr.
    let w := fun (j : Fin (frozenJ n)) (i : Fin T)=>
      columnValue hn c x target j (zs.getD j.val ([],[])) i
    have hsum (i : Fin T) : (∑ j : I,w j i)=(∑ j : Fin (frozenJ n),w j i) := by
      apply Finset.sum_congr
      · ext j
        simp only [Finset.mem_univ]
      · intro j _
        rfl
    change (if ∀ i : Fin T, ‖(∑ j : Fin (frozenJ n),w j i)-fourier c x (target i)‖≤1/16
        then (1:ℝ) else 0) =
      if ∀ i : Fin T, ‖(∑ j : I,w j i)-fourier c x (target i)‖≤1/16 then 1 else 0
    have hcrit : (∀ i : Fin T, ‖(∑ j : I,w j i)-fourier c x (target i)‖≤1/16) ↔
        (∀ i : Fin T, ‖(∑ j : Fin (frozenJ n),w j i)-fourier c x (target i)‖≤1/16) := by
      constructor
      · intro h i
        rw [←hsum i]
        exact h i
      · intro h i
        rw [hsum i]
        exact h i
    by_cases ht : ∀ i : Fin T, ‖(∑ j : Fin (frozenJ n),w j i)-fourier c x (target i)‖≤1/16
    · have htI := hcrit.mpr ht
      simp only [if_pos ht,if_pos htI]
    · have htI : ¬(∀ i : Fin T, ‖(∑ j : I,w j i)-fourier c x (target i)‖≤1/16) :=
        fun h=>ht (hcrit.mp h)
      simp only [if_neg ht,if_neg htI]
  have hstep (j : I) (g : (Fin T→ℂ)→ℝ) :
      fixedStep (s j) (a j) (fun z=>g (value j z))=(q j).ev g :=
    frozen_step_law hn c x u hon target j g
  have hjoint : fixedSeq (physicalPatternSpecs hn c x) (List.ofFn a)
        (fun hs=>if checksumGood hn c x target hs then (1:ℝ) else 0) =
      (Law.columns q 0 (univ : Finset I).toList).ev f := by
    rw [←hs,←ha]
    rw [fixedSeq_congr_length _ _ _ _ hobs]
    rw [fixedSeq_observe s a value q 0 hstep l f]
    exact columns_perm q 0 comm hm hnd f
  change 1-fixedSeq (physicalPatternSpecs hn c x) (List.ofFn a)
    (fun hs=>if checksumGood hn c x target hs then (1:ℝ) else 0) ≤
      (Law.columns q 0 (univ : Finset I).toList).ev loss
  rw [hjoint]
  let law := Law.columns q 0 (univ : Finset I).toList
  have hJ : 0<frozenJ n := by
    have h := Fintype.card_congr (frozenMenu n)
    rw [Fintype.card_fin] at h
    rw [h]
    letI : Nonempty (PatternMenu (frozenG n)) := by
      unfold PatternMenu
      infer_instance
    exact Fintype.card_pos
  have hp (v : I→Fin T→ℂ) : 1≤f v+loss v := by
    by_cases hd : deviations pat t rho v
    · simp [f,loss,Law.indicator,hd]
      split <;> norm_num
    · have he : ∀ i : Fin T, ‖(∑ j,v j i)-fourier c x (target i)‖≤1/16 :=
        fun i=>checksums hon target hJ v hd i
      simp only [f,loss,Law.indicator,if_pos he,if_neg hd,add_zero,le_refl]
  have hh := law.mono hp
  rw [law.const,law.add] at hh
  change 1-law.ev f≤law.ev loss
  linarith

/-- Completed mathematical row-local target, expressed using the actual
sequential plan (not an invented product tape). Candidate pending
kernel verification together with all lemmas it imports. -/
theorem frozen_row_loss {T : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (target : Fin T→ℕ) :
    1-(patternSequence P (physicalPatternSpecs hn c x)
      (fun hs=>.leaf (checksumGood hn c x target hs))).idealReal ≤
      actualTableLoss (blockAt hn) (frozenBlock_pos hn) (frozenMenu n) c
        (fun i=>(target i:Fin P)) x :=
  row_loss_domination hn c x target (fun u h=>honest_fixed_loss hn c x target u h)

#print axioms patternPlan_mean
#print axioms finiteMean_range_swap
#print axioms finiteMean_phase_swap
#print axioms finiteMean_fixedStep_swap
#print axioms rawToken_mean
#print axioms rawLabels_mean
#print axioms frozenLabels_mean
#print axioms sequence_full_mean
#print axioms frozen_specs_order
#print axioms frozen_full_mean
#print axioms historyByMenu_index
#print axioms checksum_columns
#print axioms phase_support
#print axioms fixedSeq_unit
#print axioms fixedSeq_congr_length
#print axioms observe_get
#print axioms fixedSeq_observe
#print axioms rankPhase_swap
#print axioms physicalColumn_comm
#print axioms columns_perm
#print axioms rank_target_mod
#print axioms accumulate_apply
#print axioms frozen_step_law
#print axioms checksumGood_observed
#print axioms row_loss_domination
#print axioms honest_fixed_loss
#print axioms frozen_row_loss
end
end GateB.Numerics.Statistical.Sequential
