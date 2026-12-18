import ConcreteRankTransport51
import RankVectorTransport51
import Batteries.Tactic.OpenPrivate

/-! Exact weighted payoff transport, a candidate extension to the Run 44
kernel-verified baseline. All enumeration here is proof-side; none
is an executable replacement for the RAM implementation. -/
namespace GateB.Numerics.Statistical.Weight
open GateB.Numerics GateB.Numerics.Statistical GateB.Numerics.FinalIntegration
open Stage46 Stage47 Stage48.Reduction Stage48.Retune Stage49.Sampling Stage50.Shared
open Stage51.Probability Stage51.Probability.RankVectorTransport Finset
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

open private paymentExponents physicalRankIdeal physicalRankPayment
  physicalMatchRows physicalMatchRows_length matchRows paymentMultiplicity
  paymentMultiplicity_pos bankPass bankEnumeration combineSeed
  physicalPatternBank physicalDirect rows_positive joined_card physicalHistoryRanks
  from TableRealization51

variable {P n g : ℕ} [NeZero P]

/-- The Euclidean residue of a signed integer, including negative
target exponents. It is used only to prove the denotation of unitChar. -/
def intResidue (P : ℕ) [NeZero P] (a : Int) : Fin P :=
  ⟨(a % (P:Int)).toNat, by
    have hp : (0:Int)<P := by exact_mod_cast NeZero.pos P
    have hl := Int.emod_lt_of_pos a hp
    have hn := Int.emod_nonneg a hp.ne'
    omega⟩

theorem intResidue_val (a : Int) :
    ((intResidue P a).val:Int)=a % (P:Int) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne P))

theorem intResidue_nat (a : ℕ) : intResidue P (a:Int)=(a:Fin P) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [intResidue_val, Fin.val_natCast, Int.natCast_emod]

theorem intResidue_fin (a : Fin P) : intResidue P (a.val:Int)=a := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [intResidue_val, Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast a.isLt)]

theorem intResidue_add (a b : Int) :
    intResidue P (a+b)=intResidue P a+intResidue P b := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  simp only [intResidue_val,Fin.val_add,Int.natCast_emod,Int.natCast_add]
  exact Int.add_emod _ _ _

theorem intResidue_mul (a b : Int) :
    intResidue P (a*b)=intResidue P a*intResidue P b := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  simp only [intResidue_val,Fin.val_mul,Int.natCast_emod,Int.natCast_mul]
  exact Int.mul_emod _ _ _

theorem intResidue_neg (a : Int) : intResidue P (-a) = -intResidue P a := by
  have h : intResidue P (-a)+intResidue P a=0 := by
    rw [←intResidue_add,neg_add_cancel]
    exact intResidue_nat (P:=P) 0
  calc
    _ = (intResidue P (-a)+intResidue P a)-intResidue P a := by ring
    _ = _ := by rw [h,zero_sub]

theorem unitChar_residue (a : Int) :
    unitChar a (P:Int)=char (intResidue P a) := by
  rw [←unit_char (intResidue P a)]
  unfold unitChar
  rw [intResidue_val,Int.emod_emod]

theorem target_character (k ρ : Fin P) :
    unitChar (-(k.val:Int)*((ρ.val%P:ℕ):Int)) (P:Int)=char (-(k*ρ)) := by
  rw [Nat.mod_eq_of_lt ρ.isLt,unitChar_residue]
  simp only [intResidue_mul,intResidue_neg,intResidue_fin,neg_mul]

theorem product_character (c : Fin n→ℕ) (x : Phase P n) (k : Fin P) :
    ((paymentExponents c x k.val).map (fun a=>1+unitChar a (P:Int))).prod =
      ∏ i, (1+char (vector c x k i)) := by
  unfold paymentExponents
  rw [List.map_ofFn,List.prod_ofFn]
  apply prod_congr rfl
  intro i _
  have hmod : ((c i%P:ℕ):Fin P)=(c i:Fin P) := by
    apply Fin.ext
    simp only [Fin.val_natCast,Nat.mod_mod]
  have he :
      intResidue P (((x i).val:Int)+(k.val:Int)*((c i%P:ℕ):Int)) =
        vector c x k i := by
    rw [intResidue_add,intResidue_mul,intResidue_fin,intResidue_fin,intResidue_nat,hmod]
    exact add_comm _ _
  change 1+unitChar _ _ = 1+char _
  rw [unitChar_residue,he]

/-- The exact physical polynomial, with the same signed exponent as
the packet and with the literal factor and denominator. -/
theorem weighted_identity (c : Fin n→ℕ) (x : Phase P n) (k ρ : Fin P)
    (factor draws mu : ℕ) (hd : 0<draws) (hm : 0<mu) :
    weightedIdeal (P:Int) (-(k.val:Int)*((ρ.val%P:ℕ):Int))
      (paymentExponents c x k.val) (factor:Int) ((P*draws*mu:ℕ):Int) =
      (factor:ℂ)*(J ρ k (vector c x k)/P/mu)/draws := by
  unfold weightedIdeal
  rw [target_character,product_character]
  change J ρ k (vector c x k) *
    Complex.ofReal (((factor:Int):ℝ)/(((P*draws*mu:ℕ):Int):ℝ)) = _
  -- Rewrite the outer embedding *before* distributing any natural cast.
  have hcast (a : ℕ) : Complex.ofReal ((a:Int):ℝ)=(a:ℂ) := by
    first
    | rw [Int.cast_natCast,Complex.ofReal_natCast]
    | push_cast <;> rfl
    | norm_cast
  rw [Complex.ofReal_div,hcast factor,hcast (P*draws*mu)]
  simp only [Nat.cast_mul]
  have hp : (P:ℂ)≠0 := by exact_mod_cast NeZero.ne P
  have hdc : (draws:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hmc : (mu:ℂ)≠0 := by exact_mod_cast hm.ne'
  field_simp [hp,hdc,hmc] <;> ring

/-- Reconstructed banks have the same full sorted match list as the
historical bank, not merely equal cardinalities. -/
theorem rows_transport (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat)
    (x w : Phase P n) (a H B : ℕ)
    (ha : a=activationNum (frozenBlock (by omega : 0<n)) pat) :
    physicalMatchRows a H B w pat
      (combineSeed (frozenBlock (by omega : 0<n)) pat x
        (physicalPatternBank hn pat (physicalLabelHistory hn pat bank))) =
    physicalMatchRows a H B w pat
      (combineSeed (frozenBlock (by omega : 0<n)) pat x bank) := by
  subst a
  unfold physicalMatchRows
  have he :
      matchRows (activationNum (frozenBlock (by omega : 0<n)) pat) H B w pat
        (combineSeed (frozenBlock (by omega : 0<n)) pat x
          (physicalPatternBank hn pat (physicalLabelHistory hn pat bank))) =
      matchRows (activationNum (frozenBlock (by omega : 0<n)) pat) H B w pat
        (combineSeed (frozenBlock (by omega : 0<n)) pat x bank) := by
    unfold matchRows
    ext v
    simp only [mem_filter,mem_univ,true_and,physical_pass_transport hn pat bank x w]
  rw [he]

/-- Multiplicity transport on the same raw bank, with all row tuples retained. -/
theorem mu_transport (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat)
    (x w : Phase P n) (a B h l : ℕ)
    (ha : a=activationNum (frozenBlock (by omega : 0<n)) pat) :
    paymentMultiplicity a B h l w pat
      (combineSeed (frozenBlock (by omega : 0<n)) pat x
        (physicalPatternBank hn pat (physicalLabelHistory hn pat bank))) =
    paymentMultiplicity a B h l w pat
      (combineSeed (frozenBlock (by omega : 0<n)) pat x bank) := by
  subst a
  unfold paymentMultiplicity
  congr 1
  ext row
  simp only [mem_filter,mem_univ,true_and,physical_pass_transport hn pat bank x w]

/-- A local bridge to the actual frozen dependent payment constructor.
No condition of nonzero payoff is imposed on the rank. -/
theorem rank_ideal_formula (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels : List ℕ) (rank : ℕ) (ρ : Fin P) (d : ℕ) (direct : Bool)
    (hm : (physicalPatternSpec hn c x pat).matchMenu labels=some (d,direct))
    (v : Fin (exactHeight P (digitWidth (frozenBlock (by omega : 0<n)) pat)) ×
      Fin (digitWidth (frozenBlock (by omega : 0<n)) pat) ×
      RowTuple (exactRows (frozenBlock (by omega : 0<n)) pat))
    (hr : (physicalMatchRows
      (activationNum (frozenBlock (by omega : 0<n)) pat)
      (exactHeight P (digitWidth (frozenBlock (by omega : 0<n)) pat))
      (digitWidth (frozenBlock (by omega : 0<n)) pat)
      (fun i=>(c i:Fin P)) pat
      (combineSeed (frozenBlock (by omega : 0<n)) pat x
        (physicalPatternBank hn pat labels)))[rank]?=some v) :
    let block := frozenBlock (by omega : 0<n)
    let B := digitWidth block pat
    let k := v.1.val*B+v.2.1.val
    let mu := paymentMultiplicity (activationNum block pat) B v.1.val v.2.1.val
      (fun i=>(c i:Fin P)) pat (combineSeed block pat x (physicalPatternBank hn pat labels))
    let draws : ℕ := if direct then 1 else 2^Stage49.Randomness.digits n
    let factor : ℕ := if direct then 1 else d
    physicalRankIdeal hn c x pat labels rank ρ.val =
      if hk : k<P then
        if pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩) then
          (factor:ℂ)*(J ρ ⟨k,hk⟩ (vector c x ⟨k,hk⟩)/P/mu)/draws
        else 0
      else 0 := by
  dsimp only
  let block := frozenBlock (by omega : 0<n)
  let B := digitWidth block pat
  let k := v.1.val*B+v.2.1.val
  let seed := combineSeed block pat x (physicalPatternBank hn pat labels)
  let mu := paymentMultiplicity (activationNum block pat) B v.1.val v.2.1.val
    (fun i=>(c i:Fin P)) pat seed
  let draws : ℕ := if direct then 1 else 2^Stage49.Randomness.digits n
  let factor : ℕ := if direct then 1 else d
  change physicalRankIdeal hn c x pat labels rank ρ.val =
    if hk : k<P then
      if pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩) then
        (factor:ℂ)*(J ρ ⟨k,hk⟩ (vector c x ⟨k,hk⟩)/P/mu)/draws
      else 0
    else 0
  have hmu : 0<mu := paymentMultiplicity_pos (activationNum block pat)
    (exactHeight P B) B (fun i=>(c i:Fin P)) pat seed rank v hr
  have hdraw : 0<draws := by dsimp [draws]; split <;> positivity
  let proj := fun v : PhysicalPayment n => (v.frequency,v.factor,v.denominator)
  -- The match constructs a proof-dependent payment certificate. Project
  -- its data first; do not try to rewrite the dependent match via simp.
  have hpayment : (physicalRankPayment hn c x pat labels rank).map proj =
      if hk : k<P then
        if pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩) then
          some (k,factor,P*draws*mu)
        else none
      else none := by
    unfold physicalRankPayment
    split
    · rename_i hnone
      rw [hm] at hnone <;> contradiction
    · rename_i hsome
      simp only [hm,Option.some.injEq,Prod.mk.injEq] at hsome
      obtain ⟨hd,hdir⟩ := hsome
      subst_vars
      -- split leaves a constructor-headed dependent matcher in the
      -- target. Normalize its iota and zeta redexes BEFORE splitting
      -- again, otherwise split selects the same menu matcher twice.
      dsimp only
      split
      · rename_i hnone
        first
        | contradiction
        | rw [hr] at hnone <;> contradiction
      · rename_i hsome'
        simp only [hr,Option.some.injEq] at hsome'
        subst_vars
        -- Rank substitution may already normalize the matcher.
        -- A no-progress simplification is harmless, not a proof failure.
        try dsimp only
        -- subst_vars may choose the fresh matcher-bound row instead
        -- of the original name v. Use the surviving local definition k
        -- and normalize its aliases, never refer to the eliminated v.
        by_cases hk : k<P
        · have hk' := hk
          try dsimp only [k,B,block] at hk'
          simp only [dif_pos hk,dif_pos hk']
          by_cases he : pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩)
          · have he' := he
            try dsimp only [k,B,block] at he'
            simp only [if_pos he,if_pos he'] <;> rfl
          · have he' := he
            try dsimp only [k,B,block] at he'
            simp only [if_neg he,if_neg he'] <;> rfl
        · have hk' := hk
          try dsimp only [k,B,block] at hk'
          simp only [dif_neg hk,dif_neg hk'] <;> rfl
  let eval : Option (ℕ×ℕ×ℕ)→ℂ := fun y =>
    match y with
    | none => 0
    | some (q,f,D) =>
      weightedIdeal (P:Int) (-(q:Int)*((ρ.val%P:ℕ):Int))
        (paymentExponents c x q) (f:Int) (D:Int)
  have hEval : physicalRankIdeal hn c x pat labels rank ρ.val =
      eval ((physicalRankPayment hn c x pat labels rank).map proj) := by
    unfold physicalRankIdeal
    cases physicalRankPayment hn c x pat labels rank <;> rfl
  rw [hEval,hpayment]
  by_cases hk : k<P
  · by_cases he : pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩)
    · simp only [dif_pos hk,if_pos he,eval]
      exact weighted_identity c x ⟨k,hk⟩ ρ factor draws mu hdraw hmu
    · simp only [dif_pos hk,if_neg he,eval]
  · simp only [dif_neg hk,eval]

/-- Explicit permutation of ranks, with val preserved by the length cast. -/
def finSizeEquiv {a b : ℕ} (h : a=b) : Fin a ≃ Fin b where
  toFun i := i.cast h
  invFun i := i.cast h.symm
  left_inv i := Fin.ext rfl
  right_inv i := Fin.ext rfl

theorem sorted_rank_value {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a H B : ℕ) (w : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block)
    (r : Fin (physicalMatchRows a H B w pat seed).length) :
    (sortedRankEquiv hR a H B w pat seed r).val =
      let v := (physicalMatchRows a H B w pat seed).get r
      ((v.1.val,v.2.1.val),fun b=>(v.2.2 b).val) := by
  rfl

/- The following names are abbreviations of the frozen definitions,
not new numerical algorithms. -/
abbrev blockAt (hn : 2^256≤n) := frozenBlock (by omega : 0<n)
abbrev BankIndex (P : ℕ) (hn : 2^256≤n) :=
  Fin (Fintype.card (FullBank P (blockAt hn) (frozenMenu n)))
abbrev bankAt (hn : 2^256≤n) (u : BankIndex P hn) (j : Fin (frozenJ n)) :=
  bankEnumeration (P:=P) (blockAt hn) (frozenMenu n) u j
abbrev seedAt (hn : 2^256≤n) (x : Phase P n)
    (u : BankIndex P hn) (j : Fin (frozenJ n)) :=
  combineSeed (blockAt hn) (frozenMenu n j) x (bankAt hn u j)
abbrev trialAt (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (u : BankIndex P hn) (j : Fin (frozenJ n)) :=
  (trials ((actualFrozenGrid (P:=P) hn c).plans u) x) j
abbrev rowsAt (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (u : BankIndex P hn) (j : Fin (frozenJ n)) :=
  physicalMatchRows (activationNum (blockAt hn) (frozenMenu n j))
    (exactHeight P (digitWidth (blockAt hn) (frozenMenu n j)))
    (digitWidth (blockAt hn) (frozenMenu n j))
    (fun i=>(c i:Fin P)) (frozenMenu n j) (seedAt hn x u j)

theorem rowsAt_length (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (u : BankIndex P hn) (j : Fin (frozenJ n)) :
    (rowsAt hn c x u j).length=(trialAt hn c x u j).labels.indices.card := by
  let block := blockAt hn
  let pat := frozenMenu n j
  let a := activationNum block pat
  let B := digitWidth block pat
  let H := exactHeight P B
  let w : Fin n→Fin P := fun i=>(c i:Fin P)
  let seed := seedAt hn x u j
  change (physicalMatchRows a H B w pat seed).length =
    (joined P H B (bankPass (rows_positive block pat) a B w pat false seed)
      (bankPass (rows_positive block pat) a B w pat true seed)).indices.card
  rw [physicalMatchRows_length,joined_card]

def historicalRank (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (u : BankIndex P hn) (j : Fin (frozenJ n)) :
    Fin (trialAt hn c x u j).labels.indices.card ≃
      ↑(trialAt hn c x u j).labels.indices :=
  (finSizeEquiv (rowsAt_length hn c x u j).symm).trans
    (sortedRankEquiv (rows_positive (blockAt hn) (frozenMenu n j))
      (activationNum (blockAt hn) (frozenMenu n j))
      (exactHeight P (digitWidth (blockAt hn) (frozenMenu n j)))
      (digitWidth (blockAt hn) (frozenMenu n j))
      (fun i=>(c i:Fin P)) (frozenMenu n j) (seedAt hn x u j))

abbrev rowAtRank (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (u : BankIndex P hn) (j : Fin (frozenJ n))
    (r : Fin (trialAt hn c x u j).labels.indices.card) :=
  (rowsAt hn c x u j).get (r.cast (rowsAt_length hn c x u j).symm)

theorem historicalRank_value (hn : 2^256≤n) (c : Fin n→ℕ) (x : Phase P n)
    (u : BankIndex P hn) (j : Fin (frozenJ n))
    (r : Fin (trialAt hn c x u j).labels.indices.card) :
    (historicalRank hn c x u j r).val =
      let v := rowAtRank hn c x u j r
      ((v.1.val,v.2.1.val),fun b=>(v.2.2 b).val) := by
  rfl

/-- Exact payoff for each rank on every honest full bank. Invalid and
ineligible ranks are retained and paid zero. The physical sample weight
is d/N, not a weight for the distinct-frequency quotient. -/
theorem frozen_rank_exact (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (u : BankIndex P hn)
    (hon : Honest c x (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
      (trials ((actualFrozenGrid (P:=P) hn c).plans u) x))
    (j : Fin (frozenJ n))
    (r : Fin (trialAt hn c x u j).labels.indices.card) (ρ : Fin P) :
    let pat := frozenMenu n j
    let t := trialAt hn c x u j
    let m := (historicalRank hn c x u j r).val
    physicalRankIdeal hn c x pat (physicalLabelHistory hn pat (bankAt hn u j)) r.val ρ.val =
      if physicalDirect hn pat then t.part ρ (t.labels.key m)
      else t.pay ρ m/((2^Stage49.Randomness.digits n:ℕ):ℂ) := by
  dsimp only
  let block := blockAt hn
  let grid := actualFrozenGrid (P:=P) hn c
  let pat := frozenMenu n j
  let t := trialAt hn c x u j
  let bank := bankAt hn u j
  let seed := seedAt hn x u j
  let label := physicalLabelHistory hn pat bank
  let reconstructed := combineSeed block pat x (physicalPatternBank hn pat label)
  let a := activationNum block pat
  let B := digitWidth block pat
  let H := exactHeight P B
  let w : Fin n→Fin P := fun i=>(c i:Fin P)
  let v := rowAtRank hn c x u j r
  let m := (historicalRank hn c x u j r).val
  let k := v.1.val*B+v.2.1.val
  let d := t.labels.indices.card
  let direct := physicalDirect hn pat
  let N : ℕ := 2^Stage49.Randomness.digits n
  let mu := paymentMultiplicity a B v.1.val v.2.1.val w pat seed
  let muR := paymentMultiplicity a B v.1.val v.2.1.val w pat reconstructed
  have hmenu : (physicalPatternSpec hn c x pat).matchMenu label=some (d,direct) :=
    honest_menu hn c x u hon j
  have hallowed : grid.allowed u x := by
    by_contra hh
    exact (grid.reject u x hh) hon
  have hr0 : (physicalMatchRows a H B w pat seed)[r.val]?=some v := by
    have hl : r.val<(rowsAt hn c x u j).length :=
      (r.cast (rowsAt_length hn c x u j).symm).isLt
    change (rowsAt hn c x u j)[r.val]?=some v
    rw [List.getElem?_eq_getElem hl]
    rfl
  have hr : (physicalMatchRows a H B w pat reconstructed)[r.val]?=some v := by
    rw [rows_transport hn pat bank x w a H B rfl]
    exact hr0
  have heq := rank_ideal_formula hn c x pat label r.val ρ d direct hmenu v hr
  change physicalRankIdeal hn c x pat label r.val ρ.val =
    (if hk : k<P then
      if pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩) then
        ((if direct then 1 else d:ℕ):ℂ)*
          (J ρ ⟨k,hk⟩ (vector c x ⟨k,hk⟩)/P/muR)/
          ((if direct then 1 else N:ℕ):ℂ)
      else 0
    else 0) at heq
  rw [show muR=mu from mu_transport hn pat bank x w a B v.1.val v.2.1.val rfl] at heq
  change physicalRankIdeal hn c x pat label r.val ρ.val =
    if direct then t.part ρ (t.labels.key m) else t.pay ρ m/(N:ℂ)
  rw [heq]
  have hkey : t.labels.key m = if hk : k<P then some (⟨k,hk⟩:Fin P) else none := by
    rw [show m=((v.1.val,v.2.1.val),fun b=>(v.2.2 b).val) from
      historicalRank_value hn c x u j r]
    change keyAt P B (v.1.val,v.2.1.val) = _
    unfold keyAt
    rw [Nat.mul_comm B v.1.val]
  by_cases hk : k<P
  · rw [dif_pos hk]
    have hke : t.labels.key m=some (⟨k,hk⟩:Fin P) := by rw [hkey,dif_pos hk]
    have hk' : keyAt P B (v.1.val,v.2.1.val)=some (⟨k,hk⟩:Fin P) := by
      unfold keyAt
      rw [Nat.mul_comm B v.1.val,dif_pos hk]
    have hmu : mu=t.labels.mu ⟨k,hk⟩ := by
      change paymentMultiplicity a B v.1.val v.2.1.val w pat seed =
        (joined P H B (bankPass (rows_positive block pat) a B w pat false seed)
          (bankPass (rows_positive block pat) a B w pat true seed)).mu ⟨k,hk⟩
      exact physical_multiplicity (rows_positive block pat) a H B w pat seed
        v.1 v.2.1 ⟨k,hk⟩ (grid.hb j) (grid.hp j) hk'
    have helig : t.eligible ⟨k,hk⟩ ↔
        pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩) := by
      change (grid.allowed u x ∧
        (frozenMenu n).symm (roundedMenu block (frozenBlock_pos hn)
          (vector c x ⟨k,hk⟩))=j) ↔ _
      constructor
      · intro hh
        have ee := congrArg (frozenMenu n) hh.2
        simpa only [Equiv.apply_symm_apply,pat] using ee.symm
      · intro hh
        refine ⟨hallowed,?_⟩
        rw [←hh]
        exact (frozenMenu n).symm_apply_apply j
    have hf : t.freq ⟨k,hk⟩ = vector c x ⟨k,hk⟩ := rfl
    by_cases hpat : pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩)
    · have hh := helig.mpr hpat
      rw [if_pos hpat]
      cases hd : direct <;>
        simp [hd,Trial.pay,Trial.part,Trial.portion,hke,hh,hf,hmu,d]
    · have hh : ¬t.eligible ⟨k,hk⟩ := fun q=>hpat (helig.mp q)
      rw [if_neg hpat]
      cases hd : direct <;>
        simp [hd,Trial.pay,Trial.part,Trial.portion,hke,hh]
  · rw [dif_neg hk]
    have hke : t.labels.key m=none := by rw [hkey,dif_neg hk]
    cases hd : direct <;> simp [hd,Trial.pay,Trial.part,hke]

/-- Equality of two arbitrary tests on supported rank lists. This keeps
unreachable padding out of the argument without conditioning on success. -/
theorem phaseMean_congr_valid (d N : ℕ) (f g : List ℕ→ℝ)
    (h : ∀ rs, rs.length=N → (∀ r∈rs,r<d) → f rs=g rs) :
    phaseMean d N f=phaseMean d N g := by
  induction N generalizing f g with
  | zero =>
    exact h [] rfl (by simp)
  | succ N ih =>
    rw [phaseMean,phaseMean,meanRange,meanRange]
    congr 1
    apply sum_congr rfl
    intro r hr
    apply ih
    intro rs hl hv
    apply h (r::rs)
    · simp [hl]
    · intro z hz
      rcases List.mem_cons.mp hz with hz|hz
      · subst z
        exact mem_range.mp hr
      · exact hv z hz

theorem accumulate_congr {V : Type*} [Add V] (p q : Nat→V)
    (z : V) (rs : List ℕ) (h : ∀ r∈rs,p r=q r) :
    accumulate p z rs=accumulate q z rs := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih =>
    simp only [accumulate]
    rw [h r (by simp)]
    exact ih _ (fun s hs=>h s (List.mem_cons_of_mem _ hs))

theorem accumulate_sum {V : Type*} [AddCommMonoid V] (p : ℕ→V)
    (z : V) (rs : List ℕ) :
    accumulate p z rs=z+(rs.map p).sum := by
  induction rs generalizing z with
  | nil => simp [accumulate]
  | cons r rs ih => simp [accumulate,ih,add_assoc]

theorem accumulate_div {T : ℕ} (p : ℕ→Fin T→ℂ)
    (z : Fin T→ℂ) (rs : List ℕ) (N : ℕ) :
    accumulate (fun r i=>p r i/(N:ℂ)) (fun i=>z i/(N:ℂ)) rs =
      fun i=>accumulate p z rs i/(N:ℂ) := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih =>
    simp only [accumulate]
    have h : (fun i=>z i/(N:ℂ))+(fun i=>p r i/(N:ℂ)) =
        fun i=>(z+p r) i/(N:ℂ) := by
      funext i
      simp only [Pi.add_apply,add_div]
    rw [h,ih]

/-- Identity of the complete sampled target-vector law, not merely the
marginal per-target means. The exact per-rank normalization is used. -/
theorem sampled_vector_mean {T : ℕ} {M : Type}
    (S : Finset M) (hS : S.Nonempty) (e : Fin S.card≃↑S)
    (p : ℕ→Fin T→ℂ) (pay : M→Fin T→ℂ) (N : ℕ)
    (h : ∀ r : Fin S.card, ∀ i, p r.val i=pay (e r).val i/(N:ℂ))
    (f : (Fin T→ℂ)→ℝ) :
    phaseMean S.card N (fun rs=>f (accumulate p 0 rs)) =
      (vectors S hS pay N 0).ev (fun v=>f (fun i=>v i/(N:ℂ))) := by
  let q := liftRank S e pay 0
  rw [←vectors_mean S hS e pay N 0 (fun v=>f (fun i=>v i/(N:ℂ)))]
  apply phaseMean_congr_valid
  intro rs _ hr
  congr 1
  calc
    accumulate p 0 rs =
        accumulate (fun r i=>q r i/(N:ℂ)) 0 rs := by
      apply accumulate_congr
      intro r hmem
      funext i
      have hv := hr r hmem
      simpa only [q,liftRank,dif_pos hv] using h ⟨r,hv⟩ i
    _ = (fun i=>accumulate q 0 rs i/(N:ℂ)) := by
      have he := accumulate_div q (0:Fin T→ℂ) rs N
      have hz : (fun i : Fin T=>(0:Fin T→ℂ) i/(N:ℂ))=0 := by
        funext i
        simp
      rw [hz] at he
      exact he

/-- Full direct rank enumeration sums exactly the same indexed multiset.
In particular, equal frequencies are not deduplicated. -/
theorem direct_vector_sum {T : ℕ} {M : Type}
    (S : Finset M) (e : Fin S.card≃↑S)
    (p : ℕ→Fin T→ℂ) (pay : M→Fin T→ℂ)
    (h : ∀ r : Fin S.card, p r.val=pay (e r).val) :
    accumulate p 0 (List.range S.card)=∑ m∈S,pay m := by
  rw [accumulate_sum,zero_add,←List.sum_toFinset p (List.nodup_range)]
  simp only [List.toFinset_range]
  apply sum_bij (fun r hr=>(e ⟨r,mem_range.mp hr⟩).val)
  · intro r hr
    exact (e ⟨r,mem_range.mp hr⟩).property
  · intro r hr s hs he
    exact congrArg Fin.val (e.injective (Subtype.ext he))
  · intro m hm
    let r := e.symm ⟨m,hm⟩
    exact ⟨r.val,mem_range.mpr r.isLt,by
      change (e r).val=m
      simp [r]⟩
  · intro r hr
    exact h ⟨r,mem_range.mp hr⟩

/-- List reconstruction with no dependent casts in the indexed terms. -/
theorem list_ofFn_getD_exact {A : Type} (xs : List A) (a : A)
    (k : ℕ) (hk : k=xs.length) :
    (List.ofFn (fun i : Fin k=>xs.getD i.val a))=xs := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hk
  · intro i hi hi'
    rw [List.getElem_ofFn,List.getElem_eq_getD a] <;> rfl

theorem list_ofFn_val_range (k : ℕ) :
    (List.ofFn (fun i : Fin k=>i.val))=List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn,List.getElem_range] <;> rfl

/-- The actual stored history has no padding on any supported sampled
rank list. In the direct and empty branches the list is determined by
the match count alone. -/
theorem history_ranks_exact (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels rs : List ℕ) (d : ℕ) (direct : Bool)
    (hm : (physicalPatternSpec hn c x pat).matchMenu labels=some (d,direct))
    (hsize : d≠0 → direct=false → rs.length=2^Stage49.Randomness.digits n) :
    physicalHistoryRanks hn c x pat (labels,rs) =
      if d=0 then [] else if direct then List.range d else rs := by
  unfold physicalHistoryRanks
  simp only [hm]
  by_cases hd : d=0
  · simp [hd,physicalRankDrawCount]
  · cases hc : direct
    · have hl := hsize hd hc
      have hcount : physicalRankDrawCount n d false=rs.length := by
        simp [physicalRankDrawCount,hd,hl]
      simp only [hd,if_false,Bool.false_eq_true]
      exact list_ofFn_getD_exact rs 0 _ hcount
    · have hcount : physicalRankDrawCount n d true=d := by
        simp [physicalRankDrawCount,hd]
      simp only [hd,if_false,if_true]
      rw [list_ofFn_val_range,hcount]

/-- The column-law argument is proved on abstract data. This avoids
kernel reduction of the enormous frozen grid when checking the proof. -/
theorem column_mean_of_rank {T : ℕ} {M : Type}
    (s : Pattern) (t : Trial P n M) (rho : Fin T→Fin P) (N : ℕ)
    (direct : Bool) (p : ℕ→Fin T→ℂ)
    (e : Fin t.labels.indices.card ≃ ↑t.labels.indices)
    (hdir : direct=true ↔ ¬sampled true s)
    (hRank : ∀ (r : Fin t.labels.indices.card) (i : Fin T),
      p r.val i = if direct then t.part (rho i) (t.labels.key (e r).val)
        else t.pay (rho i) (e r).val/(N:ℂ))
    (f : (Fin T→ℂ)→ℝ) :
    (if t.labels.indices.card=0 then f 0 else if direct then
      f (accumulate p 0 (List.range t.labels.indices.card))
      else phaseMean t.labels.indices.card N (fun rs=>f (accumulate p 0 rs))) =
      (one s t rho N).ev f := by
  let d := t.labels.indices.card
  change (if d=0 then f 0 else if direct then f (accumulate p 0 (List.range d))
    else phaseMean d N (fun rs=>f (accumulate p 0 rs)))=(one s t rho N).ev f
  by_cases hz : d=0
  · have hem : t.labels.indices=∅ := card_eq_zero.mp hz
    have hne : ¬t.labels.indices.Nonempty := by simp [hem]
    rw [if_pos hz]
    have hn' : ¬ (sampled true s ∧ t.labels.indices.Nonempty) := fun h=>hne h.2
    rw [one,dif_neg hn']
    simp only [Law.certain,hem,Finset.sum_empty] <;> rfl
  · rw [if_neg hz]
    have hs : t.labels.indices.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hz)
    by_cases hc : direct=true
    · rw [if_pos hc]
      have hn' : ¬(sampled true s ∧ t.labels.indices.Nonempty) :=
        fun h=> (hdir.mp hc) h.1
      have hh : ∀ r : Fin d, p r.val=(fun i=>t.part (rho i) (t.labels.key (e r).val)) := by
        intro r
        funext i
        simpa only [if_pos hc] using hRank r i
      rw [direct_vector_sum t.labels.indices e p (fun m i=>t.part (rho i) (t.labels.key m)) hh]
      simp only [one,dif_neg hn',Law.certain]
      congr 1
      funext i
      rw [Finset.sum_apply]
    · rw [if_neg hc]
      have hsample : sampled true s := by
        by_contra h
        exact hc (hdir.mpr h)
      have hh : ∀ r : Fin d, ∀ i, p r.val i=t.pay (rho i) (e r).val/(N:ℂ) := by
        intro r i
        simpa only [if_neg hc] using hRank r i
      rw [sampled_vector_mean t.labels.indices hs e p (fun m i=>t.pay (rho i) m) N hh f]
      have hbranch : sampled true s ∧ t.labels.indices.Nonempty := ⟨hsample,hs⟩
      rw [one,dif_pos hbranch] <;> rfl

/-- The actual per-column expectation on honest banks, for arbitrary
tests of all target coordinates. The outer sequential bank/guard
transport is separate; this theorem is only a fixed-bank claim. -/
theorem frozen_column_mean {T : ℕ} (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (u : BankIndex P hn)
    (hon : Honest c x (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
      (trials ((actualFrozenGrid (P:=P) hn c).plans u) x))
    (j : Fin (frozenJ n)) (rho : Fin T→Fin P) (f : (Fin T→ℂ)→ℝ) :
    let pat := frozenMenu n j
    let t := trialAt hn c x u j
    let d := t.labels.indices.card
    let N := 2^Stage49.Randomness.digits n
    let p := fun r i => physicalRankIdeal hn c x pat
      (physicalLabelHistory hn pat (bankAt hn u j)) r (rho i).val
    (if d=0 then f 0 else if physicalDirect hn pat then
      f (accumulate p 0 (List.range d))
      else phaseMean d N (fun rs=>f (accumulate p 0 rs))) =
      (one (aggregatePattern (blockAt hn) pat) t rho N).ev f := by
  dsimp only
  exact column_mean_of_rank
    (aggregatePattern (blockAt hn) (frozenMenu n j))
    (trialAt hn c x u j) rho (2^Stage49.Randomness.digits n)
    (physicalDirect hn (frozenMenu n j))
    (fun r i=>physicalRankIdeal hn c x (frozenMenu n j)
      (physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j)) r (rho i).val)
    (historicalRank hn c x u j)
    (physical_direct_iff hn (frozenMenu n j))
    (fun r i=>frozen_rank_exact hn c x u hon j r (rho i)) f

/-- Equality at every full-vector column implies equality for arbitrary
tests of the joint output, preserving the dependence within a column. -/
theorem columns_congr {I A : Type} [DecidableEq I]
    (p q : I→Law A) (base : I→A) (l : List I)
    (h : ∀ j f, (p j).ev f=(q j).ev f)
    (f : (I→A)→ℝ) :
    (Law.columns p base l).ev f=(Law.columns q base l).ev f := by
  induction l generalizing f with
  | nil => rfl
  | cons j js ih =>
    simp only [Law.columns,Law.bind,Law.certain]
    rw [h j]
    congr 1
    funext a
    exact ih (fun v=>f (Function.update v j a))

/-- A normalized rank-list law; the nonempty condition is explicit. -/
def rankListLaw (d N : ℕ) (hd : 0<d) : Law (List ℕ) where
  ev := phaseMean d N
  const := phase_const hd N
  mono := fun h => phase_mono d N _ _ h
  add := phase_add d N

/-- The physical fixed-bank vector law. Neither the empty branch nor
the direct branch draws ranks. -/
def physicalColumnLaw {T : ℕ} (d N : ℕ) (direct : Bool)
    (p : ℕ→Fin T→ℂ) : Law (Fin T→ℂ) :=
  if hd : d=0 then Law.certain 0
  else if direct then Law.certain (accumulate p 0 (List.range d))
  else (rankListLaw d N (Nat.pos_of_ne_zero hd)).bind
    (fun rs=>Law.certain (accumulate p 0 rs))

theorem physicalColumnLaw_ev {T : ℕ} (d N : ℕ) (direct : Bool)
    (p : ℕ→Fin T→ℂ) (f : (Fin T→ℂ)→ℝ) :
    (physicalColumnLaw d N direct p).ev f =
      if d=0 then f 0 else if direct then f (accumulate p 0 (List.range d))
        else phaseMean d N (fun rs=>f (accumulate p 0 rs)) := by
  unfold physicalColumnLaw
  by_cases hd : d=0
  · simp [hd,Law.certain]
  · cases hc : direct <;> simp [hd,hc,Law.certain,Law.bind,rankListLaw]

/-- Both complete joint vector experiments agree on every honest fixed
bank. This does not condition the outer law on the honest event. -/
theorem frozen_columns_mean {T : ℕ} (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (u : BankIndex P hn)
    (hon : Honest c x (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
      (trials ((actualFrozenGrid (P:=P) hn c).plans u) x))
    (rho : Fin T→Fin P) (f : (Fin (frozenJ n)→Fin T→ℂ)→ℝ) :
    let N := 2^Stage49.Randomness.digits n
    let p := fun j r i => physicalRankIdeal hn c x (frozenMenu n j)
      (physicalLabelHistory hn (frozenMenu n j) (bankAt hn u j)) r (rho i).val
    let q := fun j=>physicalColumnLaw (trialAt hn c x u j).labels.indices.card
      N (physicalDirect hn (frozenMenu n j)) (p j)
    (Law.columns q 0 univ.toList).ev f =
      (joint (fun j=>aggregatePattern (blockAt hn) (frozenMenu n j))
        (trials ((actualFrozenGrid (P:=P) hn c).plans u) x) rho N).ev f := by
  dsimp only
  unfold joint
  apply columns_congr
  intro j test
  rw [physicalColumnLaw_ev]
  exact frozen_column_mean hn c x u hon j rho test

/-- Pointwise failure domination on any *unconditioned* coupling law.
An honest, deviation-free outcome must not fail. Dishonest outcomes
are charged in full, including early guard aborts. -/
theorem failure_domination {A : Type} (p : Law A)
    (honest dev fail : A→Prop)
    (h : ∀ a, honest a → ¬dev a → ¬fail a) :
    p.ev (fun a=>Law.indicator (fail a)) ≤
      p.ev (fun a=>Law.indicator (¬honest a)) +
      p.ev (fun a=>Law.indicator (dev a)) := by
  rw [←p.add]
  apply p.mono
  intro a
  by_cases hh : honest a
  · by_cases hd : dev a
    · by_cases hf : fail a <;> norm_num [Law.indicator,hh,hd,hf]
    · have hf := h a hh hd
      norm_num [Law.indicator,hh,hd,hf]
  · by_cases hd : dev a <;> by_cases hf : fail a <;>
      norm_num [Law.indicator,hh,hd,hf]

#print axioms intResidue_val
#print axioms intResidue_nat
#print axioms intResidue_fin
#print axioms intResidue_add
#print axioms intResidue_mul
#print axioms intResidue_neg
#print axioms unitChar_residue
#print axioms target_character
#print axioms product_character
#print axioms weighted_identity
#print axioms rows_transport
#print axioms mu_transport
#print axioms rank_ideal_formula
#print axioms finSizeEquiv
#print axioms sorted_rank_value
#print axioms rowsAt_length
#print axioms historicalRank_value
#print axioms frozen_rank_exact
#print axioms phaseMean_congr_valid
#print axioms accumulate_congr
#print axioms accumulate_sum
#print axioms accumulate_div
#print axioms sampled_vector_mean
#print axioms direct_vector_sum
#print axioms history_ranks_exact
#print axioms frozen_column_mean
#print axioms columns_congr
#print axioms physicalColumnLaw_ev
#print axioms frozen_columns_mean
#print axioms failure_domination
end
end GateB.Numerics.Statistical.Weight
