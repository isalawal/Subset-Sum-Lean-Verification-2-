import PrefixTransport51
import RawBudget51
import Mathlib.Data.Finset.Powerset

/-! Exact balanced-cut transport to the historical layer of index sets.
The cut exception is the same support statistic as Stage48.Join.bad,
not a new structural event. Only its combinatorial source closure is
used. No numerical evaluator, RAM, or score-gap port is duplicated. -/
namespace Stage51.Probability.MaskTransport
open Stage48.Randomness Stage49.Randomness Stage51.Probability
open Stage51.Probability.PrefixTransport Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def listLayer : Nat → Nat → Finset (List Bool)
  | 0,s => if s=0 then {[]} else ∅
  | d+1,s => (if s=0 then ∅ else (listLayer d (s-1)).image (List.cons true)) ∪
    (listLayer d s).image (List.cons false)

theorem mem_listLayer (d s : Nat) (a : List Bool) :
    a ∈ listLayer d s ↔ a.length=d ∧ a.count true=s := by
  induction d generalizing s a with
  | zero => cases a <;> simp [listLayer] <;> split <;> simp_all [eq_comm]
  | succ d ih =>
    cases a with
    | nil => simp [listLayer]; split <;> simp
    | cons b a =>
      cases b <;> cases s <;> simp [listLayer,ih,Nat.succ_eq_add_one]

private theorem head_disjoint (A B : Finset (List Bool)) :
    Disjoint (A.image (List.cons true)) (B.image (List.cons false)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,hb⟩ := mem_image.mp hy
  cases hb

private theorem sum_cons (A : Finset (List Bool)) (b : Bool) (f : List Bool → Nat) :
    (∑ a ∈ A.image (List.cons b), f a) = ∑ a ∈ A, f (b::a) :=
  sum_image (fun a _ c _ h => (List.cons.inj h).2)

theorem layer_sum (d s : Nat) (f : List Bool → Nat) :
    subsetSum d s f = ∑ a ∈ listLayer d s, f a := by
  induction d generalizing s f with
  | zero => by_cases h : s=0 <;> simp [subsetSum,listLayer,h]
  | succ d ih =>
    by_cases h : s=0
    · simp [subsetSum,listLayer,h,sum_cons,ih]
    · rw [subsetSum,listLayer,if_neg h,if_neg h,sum_union (head_disjoint _ _),sum_cons,sum_cons,ih,ih]

def maskOf : List Bool → Finset Nat
  | [] => ∅
  | b::xs => if b then insert 0 ((maskOf xs).image Nat.succ)
    else (maskOf xs).image Nat.succ

theorem mask_zero (b : Bool) (xs : List Bool) :
    0 ∈ maskOf (b::xs) ↔ b=true := by
  cases b <;> simp [maskOf]

theorem mask_succ (b : Bool) (xs : List Bool) (i : Nat) :
    i+1 ∈ maskOf (b::xs) ↔ i ∈ maskOf xs := by
  cases b <;> simp [maskOf,Nat.succ_eq_add_one]

theorem mask_card (a : List Bool) : (maskOf a).card = a.count true := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    have h : 0 ∉ (maskOf a).image Nat.succ := by simp
    cases b <;> simp [maskOf,card_insert_of_notMem h,card_image_of_injective _ Nat.succ_injective,ih,Nat.add_comm]

theorem mask_range (a : List Bool) : maskOf a ⊆ range a.length := by
  induction a with
  | nil => simp [maskOf]
  | cons b a ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have h := mem_range.mp (ih ((mask_succ b a i).mp hi))
      exact mem_range.mpr (by simp; omega)

theorem mask_inj (a b : List Bool) (hl : a.length=b.length) (hm : maskOf a=maskOf b) :
    a=b := by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have h : x=y := by
        have e : x=true ↔ y=true := by rw [←mask_zero x xs,hm,mask_zero]
        cases x <;> cases y <;> simp_all
      have ht : maskOf xs=maskOf ys := by
        ext i
        rw [←mask_succ x xs i,hm,mask_succ]
      exact congrArg₂ List.cons h (ih ys (by simpa using hl) ht)

theorem mask_surj (d : Nat) (A : Finset Nat) (hA : A ⊆ range d) :
    ∃ a : List Bool, a.length=d ∧ maskOf a=A := by
  induction d generalizing A with
  | zero =>
    have e : A=∅ := by simpa using hA
    exact ⟨[],rfl,e.symm⟩
  | succ d ih =>
    let T := (range d).filter (fun i => i+1 ∈ A)
    obtain ⟨xs,hxs,hT⟩ := ih T (filter_subset _ _)
    refine ⟨decide (0∈A)::xs,by simp [hxs],?_⟩
    ext i
    cases i with
    | zero => rw [mask_zero]; simp
    | succ i =>
      rw [mask_succ,hT,mem_filter]
      exact ⟨And.right,fun hi => ⟨mem_range.mpr (by have := mem_range.mp (hA hi); omega),hi⟩⟩

def exactLayer (d s : Nat) := (range d).powersetCard s

theorem layer_mask_sum (d s : Nat) (f : Finset Nat → Nat) :
    subsetSum d s (fun a => f (maskOf a)) = ∑ A ∈ exactLayer d s, f A := by
  rw [layer_sum]
  apply sum_bij (fun a _ => maskOf a)
  · intro a ha
    obtain ⟨hl,hc⟩ := (mem_listLayer d s a).mp ha
    exact mem_powersetCard.mpr ⟨by simpa only [hl] using mask_range a,by rw [mask_card,hc]⟩
  · intro a ha b hb h
    exact mask_inj a b (((mem_listLayer d s a).mp ha).1.trans ((mem_listLayer d s b).mp hb).1.symm) h
  · intro A ha
    obtain ⟨hr,hc⟩ := mem_powersetCard.mp ha
    obtain ⟨a,hl,hm⟩ := mask_surj d A hr
    refine ⟨a,(mem_listLayer d s a).mpr ⟨hl,?_⟩,hm⟩
    rw [←mask_card,hm,hc]
  · intro a _; rfl

private theorem mult_factorial (d : Nat) : mult d = Nat.factorial d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [next_mult,ih,Nat.factorial_succ]

/-- The actual cutPlan induces the uniform distribution over the
historical exactLayer, including the exact physical index order. -/
theorem cut_uniform {d s : Nat} (hs : s≤d) (good : Finset Nat → Bool) :
    (cutPlan d s (fun a => .leaf (good (maskOf a)))).idealReal =
      (∑ A ∈ exactLayer d s, if good A then (1:ℝ) else 0)/(d.choose s:ℝ) := by
  have hsum := layer_mask_sum d s (fun A => if good A then (1:Nat) else 0)
  rw [cut_event hs,mix,hsum,mult_factorial,mult_factorial,mult_factorial]
  have he := Nat.choose_mul_factorial_mul_factorial hs
  rw [←he]
  push_cast
  have h₁ : (0:ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have h₂ : (0:ℝ) < (d-s).factorial := by exact_mod_cast Nat.factorial_pos (d-s)
  have h₃ : (0:ℝ) < d.choose s := by exact_mod_cast Nat.choose_pos hs
  field_simp <;> ring

def sumWeight (w : Nat → Int) (S : Finset Nat) := ∑ i ∈ S, w i
def support (w : Nat → Int) (R : Finset Nat) := (R.powerset.image (sumWeight w)).card
def opposite (m : Nat) (A : Finset Nat) := range (2*m) \ A

theorem opposite_mem (m : Nat) {A : Finset Nat} (ha : A∈exactLayer (2*m) m) :
    opposite m A∈exactLayer (2*m) m := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [opposite,card_sdiff,inter_eq_left.mpr hs,card_range,hc]; omega⟩

theorem opposite_twice (m : Nat) {A : Finset Nat} (ha : A∈exactLayer (2*m) m) :
    opposite m (opposite m A)=A := by
  ext i
  have hi : i∈A → i∈range (2*m) := fun h => (mem_powersetCard.mp ha).1 h
  simp only [opposite,mem_sdiff]
  tauto

theorem sum_opposite (m : Nat) (w : Nat → Int) :
    (∑ A∈exactLayer (2*m) m, support w (opposite m A)) =
      ∑ A∈exactLayer (2*m) m, support w A := by
  apply sum_bij (fun A _ => opposite m A)
  · exact fun _ h => opposite_mem m h
  · intro A ha B hb h
    exact (opposite_twice m ha).symm.trans ((congrArg (opposite m) h).trans (opposite_twice m hb))
  · exact fun A ha => ⟨opposite m A,opposite_mem m ha,opposite_twice m ha⟩
  · exact fun _ _ => rfl

def exceptional {α : Type*} (S : Finset α) (a b : α → Nat) (n : Nat) : Finset α :=
  S.filter fun i => n^2*(∑ j∈S, a j) < S.card * max (a i) (b i)

-- Historical Stage48.Bounds.exceptional_bound, isolated from unrelated
-- analytic modules. Same statement and same finite counting proof.
theorem exceptional_bound {α : Type*} (S : Finset α) (a b : α → Nat) (n : Nat)
    (hs : (∑ i∈S,b i) = ∑ i∈S,a i) :
    n^2*(exceptional S a b n).card ≤ 2*S.card := by
  let M := ∑ i∈S,a i
  let E := exceptional S a b n
  by_cases hz : M=0
  · have ht : (∑ i∈S,(a i+b i))=0 := by
      rw [sum_add_distrib,hs]; exact congrArg (fun x => x+x) hz
    have hem : E=∅ := by
      ext i
      simp
      intro hi
      obtain ⟨hi,hgt⟩ := mem_filter.mp hi
      have hv : a i+b i ≤ ∑ j∈S,(a j+b j) :=
        single_le_sum (f := fun j => a j+b j) (fun _ _ => Nat.zero_le _) hi
      have h0 : max (a i) (b i)=0 := by omega
      rw [h0,mul_zero] at hgt
      omega
    change n^2*E.card ≤ _
    simp [hem]
  have hpos : 0<M := by omega
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = ∑ _i∈E,n^2*M := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; unfold E; ring
    _ ≤ ∑ i∈E,S.card*(a i+b i) := by
      apply sum_le_sum
      intro i hi
      have hg := (mem_filter.mp hi).2
      exact hg.le.trans (Nat.mul_le_mul_left _ (by omega))
    _ ≤ ∑ i∈S,S.card*(a i+b i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro _ _ _
      exact Nat.zero_le _
    _ = _ := by rw [←mul_sum,sum_add_distrib,hs]; unfold M; ring

def badCut (n m : Nat) (w : Nat → Int) :=
  exceptional (exactLayer (2*m) m) (support w) (fun A => support w (opposite m A)) n

theorem bad_cut_bound (n m : Nat) (w : Nat → Int) :
    n^2*(badCut n m w).card ≤ 2*(exactLayer (2*m) m).card :=
  exceptional_bound _ _ _ _ (sum_opposite m w)

theorem cut_transport {n m : Nat} (hn : 2^256≤n) (w : Nat → Int)
    (good : List Bool → Bool)
    (hg : ∀ a, a.length=2*m → a.count true=m → maskOf a∉badCut n m w → good a=true) :
    1-(cutPlan (2*m) m (fun a => .leaf (good a))).idealReal ≤ 1/1024 := by
  -- Work directly with the audited integer layer count to transport the
  -- historical pointwise implication, not just the special mask payoff.
  let G := fun A : Finset Nat => decide (A∉badCut n m w)
  have hcount : subsetSum (2*m) m (fun a => if G (maskOf a) then 1 else 0) ≤
      subsetSum (2*m) m (fun a => if good a then 1 else 0) := by
    rw [layer_sum,layer_sum]
    apply sum_le_sum
    intro a ha
    obtain ⟨hl,hc⟩ := (mem_listLayer _ _ _).mp ha
    by_cases he : maskOf a∈badCut n m w
    · simp [G,he]
    · simp [G,he,hg a hl hc he]
  have hmass : (cutPlan (2*m) m (fun a => .leaf (G (maskOf a)))).idealReal ≤
      (cutPlan (2*m) m (fun a => .leaf (good a))).idealReal := by
    rw [cut_event (by omega),cut_event (by omega)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_le_mul_left (mult m*mult (2*m-m)) hcount
  have hU := cut_uniform (d := 2*m) (s := m) (by omega) G
  let S := exactLayer (2*m) m
  let E := badCut n m w
  have he : E⊆S := filter_subset _ _
  have hCard : S.card=(2*m).choose m := by simp [S,exactLayer]
  have hPos : (0:ℝ)<((2*m).choose m:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m≤2*m)
  have hsum : (∑ A∈S, if G A then (1:ℝ) else 0)=(S.card:ℝ)-E.card := by
    rw [←sum_filter]
    have h : S.filter (fun A => G A = true)=S\E := by
      ext A; simp [G,E]
    rw [h,sum_const,nsmul_eq_mul,mul_one,card_sdiff,inter_eq_left.mpr he,Nat.cast_sub (card_le_card he)]
  have hRisk : 1-(cutPlan (2*m) m (fun a => .leaf (good a))).idealReal ≤
      (E.card:ℝ)/((2*m).choose m:ℝ) := by
    rw [hU] at hmass
    change (∑ A∈S,if G A then (1:ℝ) else 0)/((2*m).choose m:ℝ) ≤ _ at hmass
    rw [hsum,hCard,sub_div,div_self hPos.ne'] at hmass
    linarith
  have hbad : (n:ℝ)^2*E.card ≤ 2*((2*m).choose m:ℝ) := by
    exact_mod_cast (show n^2*E.card ≤ 2*(2*m).choose m by rw [←hCard]; exact bad_cut_bound n m w)
  have hN : (0:ℝ)<(n:ℝ)^2 := by positivity
  have hr : (E.card:ℝ)/((2*m).choose m:ℝ) ≤ 2/(n:ℝ)^2 := by
    apply (div_le_div_iff₀ hPos hN).mpr
    simpa only [mul_comm] using hbad
  have hl := LossBudget.split_loss hn
  linarith only [hRisk,hr,hl]

#print axioms mem_listLayer
#print axioms layer_mask_sum
#print axioms cut_uniform
#print axioms exceptional_bound
#print axioms bad_cut_bound
#print axioms cut_transport
end
end Stage51.Probability.MaskTransport
