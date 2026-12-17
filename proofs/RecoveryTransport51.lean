import PhaseValues51
import Wrap50
import Decode50
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Selective exact-mathematics port of Decision, WitnessPhase, Nibble,
Decode50 and Isolated50. This is not a fixed-point numerical evaluator:
Agent2 supplies the actual residual accuracy, Agent1 supplies the actual
packet and mask trace. The one isolated target is safe under centering;
other target rows may wrap arbitrarily. -/
namespace Stage51.Probability.RecoveryTransport
open BigOSpeedrun.SubsetSum Stage51.Probability
open Stage51.Probability.PrefixTransport Stage51.Probability.RowTransport
open Stage50.Wire Stage49.Randomness Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {n P : Nat} [NeZero P]
abbrev Phase (P n : Nat) := Fin n → Fin P

def angle (v : Fin P) : ℝ := 2*Real.pi*(v.val:ℝ)/P
def character (v : Fin P) : ℂ := Complex.exp ((angle v:ℂ)*Complex.I)

theorem norm_character (v : Fin P) : ‖character v‖=1 := by
  rw [character,Complex.norm_exp]
  simp [Complex.mul_re]

theorem character_zero : character (0:Fin P)=1 := by simp [character,angle]

theorem character_add (v w : Fin P) : character (v+w)=character v*character w := by
  let k := (v.val+w.val)/P
  have hp : (P:ℝ)≠0 := by exact_mod_cast NeZero.ne P
  have hn : (v+w).val+P*k=v.val+w.val := by
    rw [Fin.val_add]
    exact Nat.mod_add_div _ _
  have h : ((v+w).val:ℝ)+(P:ℝ)*(k:ℝ)=(v.val:ℝ)+w.val := by exact_mod_cast hn
  have ha : angle v+angle w=angle (v+w)+(k:ℝ)*(2*Real.pi) := by
    unfold angle
    field_simp
    first
    | linear_combination -h
    | linear_combination -(2*Real.pi)*h
    | linear_combination h
    | linear_combination (2*Real.pi)*h
  unfold character
  rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add,ha,Complex.ofReal_add,add_mul,Complex.exp_add]
  have he : (((k:ℝ)*(2*Real.pi):ℝ):ℂ)*Complex.I=(k:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_nat_mul_two_pi_mul_I,mul_one]

def phase (v : Phase P n) (S : Finset (Fin n)) := character (∑ i∈S,v i)
def turn (P : Nat) [NeZero P] : Fin P := ⟨P/2,by have := NeZero.pos P; omega⟩
def offset (P : Nat) [NeZero P] (i : Option (Fin n)) : Phase P n :=
  fun j => if i=some j then turn P else 0
def probe (v : Phase P n) (i : Option (Fin n)) := v+offset P i

theorem turn_separation (hP : 2≤P) : 1≤‖character (turn P)-1‖ := by
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have lo : (P:ℝ)≤4*(↑(P/2:Nat):ℝ) := by exact_mod_cast (by omega : P≤4*(P/2))
  have hi : 2*(↑(P/2:Nat):ℝ)≤P := by exact_mod_cast (by omega : 2*(P/2)≤P)
  have re : (character (turn P)).re≤0 := by
    rw [character,Complex.exp_ofReal_mul_I_re]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · change Real.pi/2≤2*Real.pi*(↑(P/2:Nat):ℝ)/P
      rw [le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le]
    · change 2*Real.pi*(↑(P/2:Nat):ℝ)/P≤_
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,mul_pos Real.pi_pos hp]
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,Complex.one_re,abs_of_nonpos (by linarith)]
  linarith

theorem phase_change (v : Phase P n) (i : Fin n) (S : Finset (Fin n)) :
    phase (probe v (some i)) S=phase v S*(if i∈S then character (turn P) else 1) := by
  have e : (∑ j∈S,offset P (some i) j)=if i∈S then turn P else 0 := by
    simp [offset,eq_comm]
  rw [phase,phase,probe]
  simp only [Pi.add_apply,sum_add_distrib,e,character_add]
  split <;> simp [character_zero]

theorem halfTurn_length (P i : Nat) (xs : List Nat) :
    (halfTurn P i xs).length=xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i <;> simp [halfTurn,ih]

theorem halfTurn_getD (P i j : Nat) (xs : List Nat) (hi : i<xs.length) :
    (halfTurn P i xs).getD j 0=
      if i=j then (xs.getD j 0+P/2)%P else xs.getD j 0 := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i <;> cases j <;> simp [halfTurn,List.getD_cons_zero,List.getD_cons_succ]
    exact ih _ _ (by simpa using hi)

theorem phase_getD (v : Phase P n) (i : Fin n) :
    (phaseValues v).getD i.val 0=(v i).val := by
  rw [phaseValues,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]

/-- The proof uses the SAME half-turn list as candidatePlan, not a new
phase sample. This is the exact correspondence to the indexed phase. -/
theorem probe_list (v : Phase P n) (i : Fin n) :
    halfTurn P i.val (phaseValues v)=phaseValues (probe v (some i)) := by
  apply List.ext_getElem
  · simp [halfTurn_length,phaseValues]
  · intro j hj hj'
    have hjn : j<n := by simpa [phaseValues] using hj'
    let k : Fin n := ⟨j,hjn⟩
    rw [List.getElem_eq_getD 0,List.getElem_eq_getD 0,
      halfTurn_getD P i.val j (phaseValues v) (by simpa [phaseValues] using i.isLt)]
    change (if i.val=k.val then ((phaseValues v).getD k.val 0+P/2)%P
      else (phaseValues v).getD k.val 0)=(phaseValues (probe v (some i))).getD k.val 0
    rw [phase_getD,phase_getD]
    by_cases e : i=k
    · have hv : i.val=k.val := congrArg Fin.val e
      simp [e,hv,probe,offset,Fin.val_add,turn]
    · have hne : i.val≠k.val := fun h => e (Fin.ext h)
      simp [hne,probe,offset,e]

def truth (c : Fin n → Nat) (v : Phase P n) (t : Nat) :=
  ∑ S ∈ (univ:Finset (Fin n)).powerset, if weight c S=t then phase v S else 0

private theorem cost_lt {B : Nat} (v : TieVector n B) (S : Finset (Fin n)) :
    cost v S<1+n*B := by
  have h : cost v S≤S.card*B := by
    unfold cost
    calc
      _≤∑ _i∈S,B := sum_le_sum fun i _ => (v i).isLt
      _=_ := by simp
  have hc : S.card≤n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact (Nat.lt_succ_of_le (h.trans (Nat.mul_le_mul_right _ hc))).trans_eq (by omega)

private theorem encode_weight (x : Instance n) (v : TieVector n (2^tieLog n))
    (S : Finset (Fin n)) :
    weight (ConcretePrefix.tied x (tieValues v)) S=targets n*weight x.a S+cost v S := by
  unfold weight cost ConcretePrefix.tied
  simp only [ConcretePrefix.tie_get,sum_add_distrib,←mul_sum]

/-- Actual encoded target equals a unique indexed original subset at
the minimum tie cost, including repeated input values and target zero. -/
theorem isolated_signal (x : Instance n) (u : List Nat) (hu : ConcretePrefix.tieGood x u=true)
    (v : Phase P n) :
    ∃ S : Finset (Fin n), weight x.a S=x.t ∧ ∃ j : Fin (targets n),
      ∀ i : Option (Fin n),
        truth (ConcretePrefix.tied x u) (probe v i) (targets n*x.t+j.val)=phase (probe v i) S := by
  obtain ⟨ties,rfl,hs⟩ := of_decide_eq_true hu
  obtain ⟨S,hS,hmin⟩ := hs
  have hcost : cost ties S<targets n := cost_lt ties S
  let j : Fin (targets n) := ⟨_,hcost⟩
  refine ⟨S,hS,j,?_⟩
  intro i
  unfold truth
  have henc : weight (ConcretePrefix.tied x (tieValues ties)) S=targets n*x.t+j.val := by
    rw [encode_weight,hS]
  rw [sum_eq_single_of_mem S (mem_powerset.mpr (subset_univ S)),if_pos henc]
  intro R _ hR
  apply if_neg
  intro h
  rw [encode_weight] at h
  have hpos : 0<targets n := by unfold targets; omega
  have hcostR : cost ties R<targets n := cost_lt ties R
  have he := congrArg (fun a => a/targets n) h
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hcostR,
    Nat.add_comm (targets n*x.t),Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt j.isLt,
    zero_add,zero_add] at he
  rw [he] at h
  exact hR (hmin R he (Nat.add_left_cancel h).le)

def point (n : Nat) (a : Int × Int) : ℂ := ⟨(a.1:ℝ)/scale n,(a.2:ℝ)/scale n⟩
def evaluate {T : Nat} (d : Signal n T) (j : Fin T) (i : Option (Fin n)) : ℂ :=
  point n (d j i)

def bit (z : ℂ) : Prop := 14≤32*|z.re| ∨ 14≤32*|z.im|

theorem off {z : ℂ} (h : ‖z‖≤3/8) : ¬bit z := by
  unfold bit
  push_neg
  constructor <;> linarith [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]

theorem onBit {z : ℂ} (h : 5/8≤‖z‖) : bit z := by
  unfold bit
  by_contra! small
  have b {u : ℝ} (hs : 32*|u|<14) : u*u<(14/32:ℝ)^2 := by
    rw [←pow_two,←sq_abs]
    exact pow_lt_pow_left₀ (by linarith) (abs_nonneg _) (by decide)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/8) h 2
  rw [Complex.sq_norm,Complex.normSq_apply] at e
  linarith only [e,b small.1,b small.2]

theorem decode_bits (hP : 2≤P) (v : Phase P n) (S : Finset (Fin n))
    (d : Option (Fin n) → ℂ) (h : ∀ i, ‖d i-phase (probe v i) S‖≤3/16) (i : Fin n) :
    bit (d (some i)-d none) ↔ i∈S := by
  have h₀ := h none
  rw [show probe v none=v by ext; simp [probe,offset]] at h₀
  have h₁ := h (some i)
  rw [phase_change] at h₁
  by_cases hi : i∈S
  · rw [if_pos hi] at h₁
    refine iff_of_true (onBit ?_) hi
    have b : 1≤‖phase v S*character (turn P)-phase v S‖ := by
      rw [←mul_sub_one,norm_mul,phase,norm_character,one_mul]
      exact turn_separation hP
    have h₂ := abs_norm_sub_norm_le (d (some i)-d none) (phase v S*character (turn P)-phase v S)
    rw [show d (some i)-d none-(phase v S*character (turn P)-phase v S)=
      d (some i)-phase v S*character (turn P)-(d none-phase v S) by ring] at h₂
    linarith only [b,h₀,h₁,(abs_le.mp (h₂.trans (norm_sub_le _ _))).1]
  · rw [if_neg hi,mul_one] at h₁
    refine iff_of_false (off ?_) hi
    rw [show d (some i)-d none=(d (some i)-phase v S)-(d none-phase v S) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [h₀,h₁])

theorem clip_bit (u v : Int) :
    14≤clip n u v ↔ 14≤32*|(v:ℝ)/scale n-(u:ℝ)/scale n| := by
  exact (Stage50.Wire.clipped (n:=n) u v).trans (Stage49.Probe.significant _)

theorem center_small {D : Nat} {v : Int} (hd : 0<D) (hv : |(v:ℝ)/D|<2) :
    center D v=v := by
  have h : (0:ℝ)<D := by exact_mod_cast hd
  obtain ⟨a,b⟩ := abs_lt.mp hv
  have lo : (-2:ℝ)*D<v := (lt_div_iff₀ h).mp a
  have hi : (v:ℝ)<2*D := (div_lt_iff₀ h).mp b
  exact id_center (by exact_mod_cast lo.le) (by exact_mod_cast hi)

theorem wrap_same {T : Nat} (d : Signal n T) (j : Fin T) (i : Option (Fin n))
    (h : ‖evaluate d j i‖<2) : evaluate (wrap d) j i=evaluate d j i := by
  have hD : 0<scale n := Nat.pow_pos (by decide)
  have hr := (Complex.abs_re_le_norm (evaluate d j i)).trans_lt h
  have hi := (Complex.abs_im_le_norm (evaluate d j i)).trans_lt h
  have e : wrap d j i=d j i := Prod.ext (center_small hD hr) (center_small hD hi)
  unfold evaluate
  rw [e]

theorem value_mask {T : Nat} (c : Fin n → Nat) (d : Signal n T) (j : Fin T) :
    value c d j=weight c (univ.filter fun i => bit (evaluate d j (some i)-evaluate d j none)) := by
  rw [value,List.sum_ofFn,weight,sum_filter]
  apply sum_congr rfl
  intro i _
  have hc : (14 ≤ (pair d j i).1 ∨ 14 ≤ (pair d j i).2) ↔
      bit (evaluate d j (some i)-evaluate d j none) := by
    exact or_congr (clip_bit (n:=n) (d j none).1 (d j (some i)).1)
      (clip_bit (n:=n) (d j none).2 (d j (some i)).2)
  by_cases h : 14 ≤ (pair d j i).1 ∨ 14 ≤ (pair d j i).2
  · simp only [if_pos h,if_pos (hc.mp h)]
  · have h' : ¬bit (evaluate d j (some i)-evaluate d j none) := fun hb => h (hc.mpr hb)
    simp only [if_neg h,if_neg h']

/-- Actual wrapped integer nibble test, not an abstract norm oracle. -/
theorem one_row {T : Nat} (x : Instance n) (d : Signal n T) (hP : 2≤P)
    (v : Phase P n) (S : Finset (Fin n)) (hs : weight x.a S=x.t) (j : Fin T)
    (ok : ∀ i, ‖evaluate d j i-phase (probe v i) S‖≤3/16) :
    hit x.a x.t (wrap d) := by
  have e (i : Option (Fin n)) : ‖evaluate (wrap d) j i-phase (probe v i) S‖≤3/16 := by
    have a : ‖phase (probe v i) S‖=1 := by rw [phase,norm_character]
    have b := (abs_le.mp (abs_norm_sub_norm_le (evaluate d j i) (phase (probe v i) S))).2
    rw [wrap_same d j i (by linarith only [b,a,ok i])]
    exact ok i
  have hm : univ.filter (fun i => bit (evaluate (wrap d) j (some i)-evaluate (wrap d) j none))=S := by
    ext i
    rw [mem_filter,and_iff_right (mem_univ _)]
    exact decode_bits hP v S _ e i
  exact ⟨j,by rw [value_mask,hm,hs]⟩

/-- The exact recovery guarantee needed by the physical acceptance
callback. The 3/16 residual accuracy is the original combined bound
(1/16 statistical + 1/8 numerical), not a strengthened tolerance. -/
theorem recover_packet (x : Instance n) (u : List Nat) (hu : ConcretePrefix.tieGood x u=true)
    (hP : 2≤P) (v : Phase P n) (d : Signal n (targets n))
    (ok : ∀ j i, ‖evaluate d j i-truth (ConcretePrefix.tied x u) (probe v i)
      (targets n*x.t+j.val)‖≤3/16) :
    hit x.a x.t (wrap d) := by
  obtain ⟨S,hs,j,he⟩ := isolated_signal x u hu v
  apply one_row x d hP v S hs j
  intro i
  rw [←he i]
  exact ok j i

#print axioms character_add
#print axioms turn_separation
#print axioms probe_list
#print axioms isolated_signal
#print axioms decode_bits
#print axioms clip_bit
#print axioms one_row
#print axioms recover_packet
end
end Stage51.Probability.RecoveryTransport
