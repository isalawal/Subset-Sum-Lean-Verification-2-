import MaskTransport51
import SeparationTransport51
import RiskRefine51
import CandidateSuccess51
import Mathlib.Algebra.BigOperators.Fin

/-! Canonical events and route of witness.py, not new callbacks selected
after the random experiment. The weights and original index mask agree
with the historical Decision/Primary50/Ideal50 definitions. The
direct implementation remains Agent1's fixed executable. -/
namespace Stage51.Probability.ConcretePrefix
open Stage51.Probability Stage51.Probability.PrefixTransport
open Stage49.Randomness BigOSpeedrun.SubsetSum Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def tieGood {n : Nat} (x : Instance n) (u : List Nat) : Bool :=
  decide (∃ v : TieVector n (2^tieLog n), tieValues v = u ∧ Isolated x.a v x.t)

def tied {n : Nat} (x : Instance n) (u : List Nat) (i : Fin n) : Nat :=
  (targets n)*x.a i + u.getD i.val 0

def weights {n : Nat} (x : Instance n) (u : List Nat) (i : Nat) : Int :=
  if hi : i<n then (tied x u ⟨i,hi⟩:Int) else 0

def cutGood {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) : Bool :=
  decide (a.length=2*Stage49.RAM.middle n ∧ a.count true=Stage49.RAM.middle n ∧
    MaskTransport.maskOf a ∉ MaskTransport.badCut n (Stage49.RAM.middle n) (weights x u))

def primeBad {n : Nat} (x : Instance n) (u : List Nat) (_a : List Bool) (p : Nat) : Prop :=
  ¬SeparationTransport.separate (Stage49.RAM.middle n)
    (5981*Stage49.RAM.middle n/2000000) (weights x u) p

theorem yes_indexed {n : Nat} (x : Instance n) (hy : x.yes) : Yes x.a x.t := by
  obtain ⟨s,hs⟩ := hy
  refine ⟨univ.filter (fun i => s i = true),?_⟩
  unfold weight
  rw [sum_filter,←Fin.sum_ofFn]
  exact hs

theorem tie_contract {n : Nat} (x : Instance n) (hn : 2^256≤n) (hy : x.yes) :
    1-(tiePlan (2^tieLog n) n (fun u => .leaf (tieGood x u))).idealReal ≤ 1/12 := by
  apply isolation_transport (Nat.pow_pos (by decide)) (tie_range (by omega)).1 (yes_indexed x hy)
  intro v hv
  exact decide_eq_true ⟨v,rfl,hv⟩

theorem cut_contract {n : Nat} (x : Instance n) (hn : 2^256≤n) (u : List Nat) :
    1-(cutPlan (2*Stage49.RAM.middle n) (Stage49.RAM.middle n)
      (fun a => .leaf (cutGood x u a))).idealReal ≤ 1/1024 := by
  apply MaskTransport.cut_transport hn (weights x u)
  intro a hl hc hb
  exact decide_eq_true ⟨hl,hc,hb⟩

theorem tie_get {n B : Nat} (v : TieVector n B) (i : Fin n) :
    (tieValues v).getD i.val 0 = (v i).val+1 := by
  rw [tieValues,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]

theorem tie_bound {n : Nat} (x : Instance n) (u : List Nat)
    (hu : tieGood x u = true) (i : Fin n) : u.getD i.val 0 ≤ 2^tieLog n := by
  obtain ⟨v,rfl,_⟩ := of_decide_eq_true hu
  rw [tie_get]
  exact (v i).isLt

private theorem fold_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => exact (Nat.le_max_left _ _).trans (ih _)

private theorem fold_max_member (xs : List Nat) (a z : Nat) (hz : z∈xs) :
    z ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hz
  | cons x xs ih =>
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (Nat.le_max_right _ _).trans (fold_max_ge xs _)
    · exact ih _ hz

theorem input_bound {n : Nat} (x : Instance n) (i : Fin n) : x.a i≤2^x.bits := by
  have h : x.a i≤x.maxValue := fold_max_member _ _ _
    (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact h.trans (Nat.lt_log2_self (n:=x.maxValue)).le

def envelope (n b : Nat) := 49*n^2*2^b

-- Selective, definition-preserving port of Stage49/reduction/Discrepancy.
theorem transformed_bound {n N v b a : Nat} (hn : 2≤n) (hN : N≤24*n)
    (hv : v≤2^b) (ha : a≤n*N) : (1+n*N)*v+a≤envelope n b := by
  have hNN : n*N≤24*n^2 := by nlinarith
  calc
    _ ≤ 25*n^2 * 2^b + 24*n^2 * 2^b := Nat.add_le_add (Nat.mul_le_mul
      (by nlinarith) hv) ((ha.trans hNN).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    _ = _ := by unfold envelope; ring

theorem envelope_bound {n : Nat} (hn : 2≤n) (b : Nat) :
    7*(n*envelope n b)<2^(b+10*n) := by
  have h : n≤2^n := (Nat.lt_two_pow_self).le
  calc
    _ = 343*n^3*2^b := by unfold envelope; ring
    _ < 2^9 * (2^n)^3 * 2^b :=
      Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right (by decide : 343<2^9) (by positivity))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))) (by positivity)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bounded_sum {n B : Nat} (w : Nat → Int) (hw : ∀ i, (w i).natAbs≤B)
    (S : Finset Nat) (hs : S.card≤n) : (SeparationTransport.sumWeight w S).natAbs≤n*B := by
  have h (R : Finset Nat) : (SeparationTransport.sumWeight w R).natAbs≤R.card*B := by
    induction R using Finset.induction_on with
    | empty => simp [SeparationTransport.sumWeight]
    | @insert x R hx ih =>
      unfold SeparationTransport.sumWeight at *
      rw [sum_insert hx,card_insert_of_notMem hx,add_mul,one_mul,add_comm (_*B)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hw x) ih)
  exact (h S).trans (Nat.mul_le_mul_right _ hs)

theorem weights_bound {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (hu : tieGood x u = true) (i : Nat) :
    (weights x u i).natAbs≤envelope n x.bits := by
  unfold weights
  split
  · rename_i hi
    rw [Int.natAbs_natCast]
    unfold tied targets
    exact transformed_bound (by omega) (tie_range (by omega)).2.1.le
      (input_bound x _) ((tie_bound x u hu _).trans (Nat.le_mul_of_pos_left _ (by omega)))
  · simp

theorem primary_contract {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (hb : x.bits<2^(n/100000000)) (u : List Nat) (hu : tieGood x u = true) (a : List Bool) :
    (∑ p ∈ Stage48.highPrimes (2^primary n), if primeBad x u a p then (1:ℝ) else 0)/
      primeCount (primary n) ≤ 1/1024 := by
  have hw : ∀ X ⊆ range (2*Stage49.RAM.middle n), ∀ Y ⊆ range (2*Stage49.RAM.middle n),
      (SeparationTransport.sumWeight (weights x u) X -
        SeparationTransport.sumWeight (weights x u) Y).natAbs < 2^(x.bits+10*n) := by
    intro X hX Y hY
    have hN : (range (2*Stage49.RAM.middle n)).card≤n := by
      rw [card_range]; unfold Stage49.RAM.middle; omega
    have hx := bounded_sum (weights x u) (weights_bound x hn u hu) X ((card_le_card hX).trans hN)
    have hy := bounded_sum (weights x u) (weights_bound x hn u hu) Y ((card_le_card hY).trans hN)
    rw [sub_eq_add_neg]
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_neg]
    exact lt_of_le_of_lt (by omega : _≤7*(n*envelope n x.bits)) (envelope_bound (by omega) _)
  have h := SeparationTransport.primary_transport (weights x u) hn hb
    (m := Stage49.RAM.middle n) (k := 5981*Stage49.RAM.middle n/2000000) rfl rfl hw
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases hp : SeparationTransport.separate (Stage49.RAM.middle n)
      (5981*Stage49.RAM.middle n/2000000) (weights x u) p <;>
    simp [primeBad,hp]

def supportCount {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) :=
  max (MaskTransport.support (weights x u) (MaskTransport.maskOf a))
    (MaskTransport.support (weights x u) (MaskTransport.opposite (Stage49.RAM.middle n) (MaskTransport.maskOf a)))

def isDirect {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) : Prop :=
  supportCount x u a * 2^((n+1)/2-Stage49.RAM.middle n)≤2^digits n

def reps {n : Nat} (x : Instance n) (u : List Nat) (a : List Bool) :=
  (2^Stage49.RAM.middle n+supportCount x u a-1)/supportCount x u a

/-- Exactly witness.py's route test. The direct callback is the outcome
of the actual original-mask scan, not an existential YES oracle. -/
def actualRoute {n : Nat} (x : Instance n) (direct : List Nat → List Bool → Bool)
    (u : List Nat) (a : List Bool) : Sum Bool Nat :=
  if isDirect x u a then .inl (direct u a) else .inr (rowTrials n (reps x u a))

theorem reps_bound {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (u : List Nat) (a : List Bool) (h : ¬isDirect x u a) :
    reps x u a ≤ 2^((n+1)/2-digits n) := by
  let M := supportCount x u a
  let m := Stage49.RAM.middle n
  let d := digits n
  let H := (n+1)/2
  have hM : 0<M := by
    by_contra! hz
    have hz' : supportCount x u a=0 := Nat.eq_zero_of_le_zero hz
    exact h (by simp [isDirect,hz'])
  have hm : m≤H := by unfold m H Stage49.RAM.middle; omega
  have hd : d≤H := by unfold d H digits; omega
  have hs : 2^d < M*2^(H-m) := Nat.lt_of_not_ge h
  have he : (2:Nat)^d*2^(H-d)=2^m*2^(H-m) := by
    rw [←pow_add,←pow_add,Nat.add_sub_of_le hd,Nat.add_sub_of_le hm]
  have hh := Nat.mul_lt_mul_of_pos_right hs (show 0 < (2:Nat)^(H-d) from Nat.pow_pos (by decide))
  rw [he] at hh
  have hh' : (2:Nat)^m*2^(H-m)<(M*2^(H-d))*2^(H-m) :=
    hh.trans_eq (by ac_rfl)
  have hb : 2^m<M*2^(H-d) := Nat.lt_of_mul_lt_mul_right hh'
  change (2^m+M-1)/M≤2^(H-d)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hM).mpr
  rw [Nat.succ_mul,Nat.mul_comm (2^(H-d)) M]
  omega

theorem route_trials {n : Nat} (x : Instance n) (hn : 2^256≤n)
    (direct : List Nat → List Bool → Bool) (u : List Nat) (a : List Bool) (q : Nat)
    (h : actualRoute x direct u a = .inr q) :
    q ≤ rowTrials n (2^((n+1)/2-digits n)) := by
  unfold actualRoute at h
  split at h
  · contradiction
  · rename_i hs
    have he := Sum.inr.inj h
    rw [←he]
    unfold rowTrials
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (reps_bound x hn u a hs))

#print axioms yes_indexed
#print axioms tie_contract
#print axioms cut_contract
#print axioms primary_contract
#print axioms reps_bound
#print axioms route_trials
end
end Stage51.Probability.ConcretePrefix
