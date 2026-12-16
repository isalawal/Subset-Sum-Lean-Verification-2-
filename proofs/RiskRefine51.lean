import PlanOrder51
import FiniteReal51
import PrimeDensityPort51
import RawBudget51

/-! Same-plan risk refinement of the historical Shared50.raw,
Round50.early, Primary50.exception and Menu50.over_primes argument.
The continuation is the actual finite reference-order plan, not a new
independent experiment. False leaves include every early rejection.
No score, table construction, or RAM trace is proved in this module. -/
namespace Stage51.Probability
open Stage48.Randomness Stage49.Randomness Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem ideal_unit (Q : FinitePlan) : 0 ≤ Q.idealReal ∧ Q.idealReal ≤ 1 := by
  induction Q with
  | leaf b => cases b <;> norm_num [FinitePlan.idealReal]
  | menu d next ih =>
    rw [FinitePlan.idealReal]
    constructor
    · exact div_nonneg (sum_nonneg fun i _ => (ih i).1) (by positivity)
    · by_cases hd : d=0
      · simp [hd]
      · apply (div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast Nat.pos_of_ne_zero hd)).mpr
        rw [one_mul]
        exact (sum_le_sum (fun i _ => (ih i).2)).trans_eq (by simp)
  | capped d g k next ih =>
    rw [FinitePlan.idealReal]
    constructor
    · apply div_nonneg _ (by positivity)
      apply sum_nonneg
      intro i _
      split
      · exact (ih i).1
      · exact le_rfl
    · by_cases hd : acceptedCount d g = 0
      · simp [hd]
      · apply (div_le_iff₀ (show (0:ℝ) < acceptedCount d g by exact_mod_cast Nat.pos_of_ne_zero hd)).mpr
        rw [one_mul,acceptedCount,selected,prime_total_range,Nat.cast_sum]
        apply sum_le_sum
        intro i _
        split
        · simpa using (ih i).2
        · simp

/-- Positive homogeneity and monotonicity for the continuation's ideal
mass. A stopped subroutine returns false irrespective of the suffix. -/
def Respects {α : Type} (F : (α → FinitePlan) → FinitePlan) : Prop :=
  ∀ (c : ℝ), 0 ≤ c → ∀ K L, (∀ z, c*(L z).idealReal ≤ (K z).idealReal) →
    c*(F L).idealReal ≤ (F K).idealReal

private theorem menu_mono (d : Nat) (c : ℝ) {K L : Nat → FinitePlan}
    (h : ∀ i, i < d → c*(L i).idealReal ≤ (K i).idealReal) :
    c*(FinitePlan.menu d L).idealReal ≤ (FinitePlan.menu d K).idealReal := by
  rw [FinitePlan.idealReal,FinitePlan.idealReal,←mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)

private theorem cap_mono (d k : Nat) (g : Nat → Bool) (c : ℝ) {K L : Nat → FinitePlan}
    (h : ∀ i, i < d → g i = true → c*(L i).idealReal ≤ (K i).idealReal) :
    c*(FinitePlan.capped d g k L).idealReal ≤ (FinitePlan.capped d g k K).idealReal := by
  rw [FinitePlan.idealReal,FinitePlan.idealReal,←mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  by_cases hg : g i = true
  · simpa [hg] using h i (mem_range.mp hi) hg
  · simp [hg]

theorem residue_respects (d n : Nat) : Respects (residuePlan d n) := by
  induction n with
  | zero => intro c hc K L h; exact h []
  | succ n ih =>
    intro c hc K L h
    rw [residuePlan,residuePlan]
    apply menu_mono
    intro i _
    exact ih c hc _ _ (fun xs => h (i::xs))

theorem bank_respects (n L q : Nat) : Respects (bankPlan n L q) := by
  induction q with
  | zero => intro c hc K L h; exact h []
  | succ q ih =>
    intro c hc K F h
    rw [bankPlan,bankPlan,primePlan,primePlan]
    apply cap_mono
    intro z hz hg
    apply menu_mono
    intro y _
    exact ih c hc _ _ (fun xs => h ((candidate L z,y)::xs))

theorem labels_respects (P : Nat) (as : List Odds) : Respects (labelsPlan P as) := by
  induction as with
  | nil => intro c hc K L h; exact h []
  | cons a as ih =>
    intro c hc K L h
    rw [labelsPlan,labelsPlan]
    apply menu_mono
    intro i hi
    apply menu_mono
    intro y hy
    exact ih c hc _ _ (fun xs => h ((if i < a.num then y else P)::xs))

theorem ranks_respects (P N : Nat) (direct : Bool) : Respects (ranksPlan P N direct) := by
  intro c hc K L h
  unfold ranksPlan
  by_cases he : P=0
  · simp only [he,if_true]; exact h []
  · simp only [he,if_false]
    cases direct
    · exact residue_respects P N c hc K L h
    · exact h (List.range P)

theorem pattern_respects (P : Nat) (s : PatternSpec) : Respects (patternPlan P s) := by
  intro c hc K L h
  unfold patternPlan
  apply labels_respects P s.odds c hc
  intro xs
  cases e : s.matchMenu xs with
  | none => simp [FinitePlan.idealReal]
  | some a =>
    rcases a with ⟨d,direct⟩
    exact ranks_respects d s.samples direct c hc _ _ (fun rs => h (xs,rs))

theorem patterns_respects (P : Nat) (ss : List PatternSpec) : Respects (patternSequence P ss) := by
  induction ss with
  | nil => intro c hc K L h; exact h []
  | cons s ss ih =>
    intro c hc K L h
    rw [patternSequence,patternSequence]
    apply pattern_respects P s c hc
    intro z
    exact ih c hc _ _ (fun zs => h (z::zs))

theorem row_respects (n L q P : Nat)
    (spec : List (Nat × Nat) → Option (List PatternSpec)) :
    Respects (fun K : RowHistory → FinitePlan =>
      rowPlan n L q P spec (fun b hs => K (b,hs))) := by
  intro c hc K F h
  unfold rowPlan
  apply bank_respects n L q c hc
  intro b
  cases e : spec b with
  | none => simp [FinitePlan.idealReal]
  | some ss => exact patterns_respects P ss c hc _ _ (fun hs => h (b,hs))

def rowRisk {α : Type} (row : List Nat → (α → FinitePlan) → FinitePlan)
    (safe : List Nat → α → Bool) (x : List Nat) : ℝ :=
  1-(row x (fun z => .leaf (safe x z))).idealReal

/-- All probes are at a fixed shared base phase, not independently
redrawn phases. This bound also applies when a failed row stops the
entire computation: missing suffix mass counts as failure. -/
theorem sequential_risk {α : Type}
    (row : List Nat → (α → FinitePlan) → FinitePlan)
    (hr : ∀ x, Respects (row x))
    (safe : List Nat → α → Bool) (xs : List (List Nat))
    (accept : List α → Bool)
    (hgood : ∀ zs, List.Forall₂ (fun x z => safe x z = true) xs zs → accept zs = true) :
    1-(probeSequence row xs (fun zs => .leaf (accept zs))).idealReal ≤
      (xs.map (rowRisk row safe)).sum := by
  induction xs generalizing accept with
  | nil =>
    have ha := hgood [] List.Forall₂.nil
    simp [probeSequence,ha,FinitePlan.idealReal]
  | cons x xs ih =>
    let S := (xs.map (rowRisk row safe)).sum
    let s := (row x (fun z => .leaf (safe x z))).idealReal
    have hnon : ∀ ys : List (List Nat), 0 ≤ (ys.map (rowRisk row safe)).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys h =>
        simp only [List.map_cons,List.sum_cons]
        exact add_nonneg (sub_nonneg.mpr (ideal_unit _).2) h
    have hS : 0 ≤ S := hnon xs
    have hs := ideal_unit (row x (fun z => .leaf (safe x z)))
    change 1-(row x (fun z => probeSequence row xs (fun zs => .leaf (accept (z::zs))))).idealReal ≤ 1-s+S
    by_cases h : 1-S ≤ 0
    · have h0 := (ideal_unit (row x (fun z => probeSequence row xs
          (fun zs => .leaf (accept (z::zs)))))).1
      change 0 ≤ s ∧ s ≤ 1 at hs
      linarith
    · have hcont : ∀ z, (1-S)*(FinitePlan.leaf (safe x z)).idealReal ≤
          (probeSequence row xs (fun zs => .leaf (accept (z::zs)))).idealReal := by
        intro z
        by_cases hz : safe x z = true
        · have ht := ih (fun zs => accept (z::zs))
              (fun zs hzs => hgood (z::zs) (List.Forall₂.cons hz hzs))
          change 1 - _ ≤ S at ht
          simp only [FinitePlan.idealReal,hz,if_true,mul_one]
          linarith
        · simp [FinitePlan.idealReal,hz]
          exact (ideal_unit _).1
      have hm := hr x (1-S) (by linarith) _ _ hcont
      change (1-S)*s ≤ _ at hm
      change 0 ≤ s ∧ s ≤ 1 at hs
      have hprod := mul_nonneg hS (sub_nonneg.mpr hs.2)
      nlinarith only [hm,hprod]

/-- The accepted prime menu is the same historical uniform highPrimes
law, with arbitrary real continuation (not just natural payoff). -/
theorem prime_real (n L : Nat) (K : Nat → FinitePlan) :
    (primePlan n L K).idealReal =
      (∑ p ∈ Stage48.highPrimes (2^L), (K p).idealReal) / primeCount L := by
  rw [primePlan,FinitePlan.idealReal]
  change (∑ i ∈ range (2^L), if primeTest L i then (K (candidate L i)).idealReal else 0) /
    (primeCount L:ℝ) = _
  congr 1
  rw [←sum_filter]
  apply sum_bij (fun i _ => candidate L i)
  · intro i hi
    exact (accepted_prime (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2
  · intro i hi j hj h
    unfold candidate at h
    omega
  · intro p hp
    have h := (Stage48.mem_high.mp hp).2
    have hi : p-(2^L+1) < 2^L := by omega
    have he : candidate L (p-(2^L+1)) = p := by unfold candidate; omega
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr hi,
      (accepted_prime hi).mpr (by rw [he]; exact hp)⟩,he⟩
  · intro i _; rfl

/-- Historical exception inequality on the actual capped-primary
continuation. Work is averaged over ALL accepted primes; even on a bad
separation prime, its nonnegative work allowance is not deleted. -/
theorem primary_exception (n L : Nat) (hL : 20 ≤ L)
    (K : Nat → FinitePlan) (badPrime : Nat → Prop) (work : Nat → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ p ∈ Stage48.highPrimes (2^L), 0 ≤ work p)
    (hg : ∀ p ∈ Stage48.highPrimes (2^L), ¬badPrime p →
      1-(K p).idealReal ≤ c+work p) :
    1-(primePlan n L K).idealReal ≤
      (∑ p ∈ Stage48.highPrimes (2^L), (if badPrime p then (1:ℝ) else 0)) /
        primeCount L + c + (∑ p ∈ Stage48.highPrimes (2^L), work p)/primeCount L := by
  classical
  let S := Stage48.highPrimes (2^L)
  have hpos : 0 < primeCount L := by
    have h := prime_density_port L hL
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.mul_zero] at h
    exact (Nat.not_le_of_gt (Nat.pow_pos (by decide))) h
  have hD : (0:ℝ) < primeCount L := by exact_mod_cast hpos
  have hcard : (S.card:ℝ) = primeCount L := by exact_mod_cast (exact_prime_count L).symm
  rw [prime_real]
  change 1-(∑ p ∈ S, (K p).idealReal)/primeCount L ≤
    (∑ p ∈ S, if badPrime p then (1:ℝ) else 0)/primeCount L + c + (∑ p ∈ S,work p)/primeCount L
  have h := sum_le_sum (s := S) (f := fun p => 1-(K p).idealReal)
      (g := fun p => (if badPrime p then (1:ℝ) else 0)+c+work p) (fun p hp => by
        by_cases he : badPrime p
        · simp only [he,if_true]
          have h1 := (ideal_unit (K p)).1
          linarith only [h1,hc,hw p hp]
        · simpa [he] using hg p hp he)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hcard,mul_one] at h
  have hh := div_le_div_of_nonneg_right h hD.le
  rw [sub_div,add_div,add_div,div_self hD.ne',mul_div_cancel_left₀ _ hD.ne'] at hh
  exact hh

/-- Normalized uniform finite phase menus, in their exact list order.
No product of phase alphabets is ever drawn by the RAM. -/
def meanRange (d : Nat) (f : Nat → ℝ) : ℝ :=
  (∑ i ∈ range d, f i)/d

def phaseMean (P : Nat) : Nat → (List Nat → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => meanRange P (fun i => phaseMean P n (fun xs => f (i::xs)))

theorem phase_mono (P n : Nat) (f g : List Nat → ℝ) (h : ∀ xs, f xs ≤ g xs) :
    phaseMean P n f ≤ phaseMean P n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [phaseMean,phaseMean,meanRange,meanRange]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih _ _ (fun xs => h (i::xs))) (by positivity)

theorem phase_const {P : Nat} (hp : 0 < P) (n : Nat) (a : ℝ) :
    phaseMean P n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hP : (P:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
    simp only [phaseMean,ih,meanRange,sum_const,card_range,nsmul_eq_mul]
    field_simp

theorem phase_add (P n : Nat) (f g : List Nat → ℝ) :
    phaseMean P n (fun xs => f xs+g xs) = phaseMean P n f+phaseMean P n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [phaseMean,ih,meanRange,sum_add_distrib,add_div]

theorem phase_sub (P n : Nat) (f g : List Nat → ℝ) :
    phaseMean P n (fun xs => f xs-g xs) = phaseMean P n f-phaseMean P n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [phaseMean,ih,meanRange,sum_sub_distrib,sub_div]

theorem residue_real (P n : Nat) (K : List Nat → FinitePlan) :
    (residuePlan P n K).idealReal = phaseMean P n (fun xs => (K xs).idealReal) := by
  induction n generalizing K with
  | zero => rfl
  | succ n ih => simp only [residuePlan,FinitePlan.idealReal,phaseMean,meanRange,ih]

private theorem modular_repr {P i : Nat} (hp : 0 < P) (hi : i < P) (r : Nat) :
    (i+r)%P = if i+r%P < P then i+r%P else i+r%P-P := by
  have hr := Nat.mod_lt r hp
  rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem mean_rotate {P : Nat} (hp : 0 < P) (r : Nat) (f : Nat → ℝ) :
    meanRange P (fun i => f ((i+r)%P)) = meanRange P f := by
  unfold meanRange
  congr 1
  apply sum_bij (fun i _ => (i+r)%P)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ hp)
  · intro i hi j hj h
    have ha := mem_range.mp hi
    have hb := mem_range.mp hj
    rw [modular_repr hp ha,modular_repr hp hb] at h
    split at h <;> split at h <;> omega
  · intro j hj
    have ha := mem_range.mp hj
    have hr := Nat.mod_lt r hp
    let i := if r%P ≤ j then j-r%P else j+P-r%P
    have hi : i < P := by unfold i; split <;> omega
    refine ⟨i,mem_range.mpr hi,?_⟩
    rw [modular_repr hp hi]
    unfold i
    by_cases h : r%P ≤ j
    · rw [if_pos h]
      have ht : j-r%P+r%P < P := by omega
      rw [if_pos ht]; omega
    · rw [if_neg h]
      have ht : ¬j+P-r%P+r%P < P := by omega
      rw [if_neg ht]; omega
  · intro i _; rfl

/-- This is a one-coordinate permutation of the SAME phase distribution.
It is not a claim that the resulting probes are mutually independent. -/
theorem phase_translate {P n i : Nat} (hp : 0 < P) (hi : i < n)
    (f : List Nat → ℝ) :
    phaseMean P n (fun x => f (halfTurn P i x)) = phaseMean P n f := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [phaseMean,halfTurn]
      exact mean_rotate hp (P/2) (fun j => phaseMean P n (fun xs => f (j::xs)))
    | succ i =>
      simp only [phaseMean,halfTurn]
      unfold meanRange
      congr 1
      apply sum_congr rfl
      intro j _
      exact ih (by omega) (fun xs => f (j::xs))

theorem phase_list_sum {P : Nat} (hp : 0 < P) (n : Nat)
    (fs : List (List Nat → ℝ)) :
    phaseMean P n (fun x => (fs.map (fun f => f x)).sum) =
      (fs.map (phaseMean P n)).sum := by
  induction fs with
  | nil => simpa using phase_const hp n 0
  | cons f fs ih =>
    simp only [List.map_cons,List.sum_cons,phase_add,ih]

theorem phase_probe_sum {P : Nat} (hp : 0 < P) (n : Nat) (f : List Nat → ℝ) :
    phaseMean P n (fun x => ((probePhases P n x).map f).sum) =
      ((n:ℝ)+1)*phaseMean P n f := by
  let fs := (List.range n).map (fun i => fun x => f (halfTurn P i x))
  have he (x : List Nat) : ((probePhases P n x).map f).sum =
      f x+(fs.map (fun g => g x)).sum := by
    simp only [probePhases,List.map_cons,List.sum_cons,fs,List.map_map,Function.comp_def]
  simp only [he,phase_add,phase_list_sum hp]
  have hc : fs.map (phaseMean P n) = List.replicate n (phaseMean P n f) := by
    unfold fs
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < n := by simpa using hi
      simp only [List.getElem_map,Function.comp_apply,List.getElem_range,List.getElem_replicate]
      exact phase_translate hp hi' f
  rw [hc]
  simp [List.sum_replicate,nsmul_eq_mul,add_mul,add_comm]

/-- Port of Shared50.raw for the actual reference-order plan. The shared
phase marginal and the sequential reject-aware union inequality are
both established, without assuming any unconditional probe independence. -/
theorem shared_phase_risk {α : Type} {P n : Nat} (hp : 0 < P)
    (row : List Nat → (α → FinitePlan) → FinitePlan)
    (hr : ∀ x, Respects (row x))
    (safe : List Nat → α → Bool) (accept : List Nat → List α → Bool)
    (hgood : ∀ x zs, List.Forall₂ (fun p z => safe p z = true) (probePhases P n x) zs →
      accept x zs = true) :
    1-(residuePlan P n (fun x => probeSequence row (probePhases P n x)
        (fun zs => .leaf (accept x zs)))).idealReal ≤
      ((n:ℝ)+1)*phaseMean P n (rowRisk row safe) := by
  rw [residue_real]
  conv_lhs => rw [←phase_const hp n 1,←phase_sub]
  rw [←phase_probe_sum hp]
  exact phase_mono P n _ _ (fun x => sequential_risk row hr safe (probePhases P n x)
    (accept x) (hgood x))

theorem tie_respects (B n : Nat) : Respects (tiePlan B n) := by
  induction n with
  | zero => intro c hc K L h; exact h []
  | succ n ih =>
    intro c hc K L h
    rw [tiePlan,tiePlan]
    apply menu_mono
    intro i _
    exact ih c hc _ _ (fun xs => h ((i+1)::xs))

theorem cut_respects (d s : Nat) : Respects (cutPlan d s) := by
  induction d generalizing s with
  | zero => intro c hc K L h; exact h []
  | succ d ih =>
    intro c hc K L h
    rw [cutPlan,cutPlan]
    apply menu_mono
    intro i _
    by_cases hi : i < s
    · simp only [hi,if_true]
      exact ih (s-1) c hc _ _ (fun xs => h (true::xs))
    · simp only [hi,if_false]
      exact ih s c hc _ _ (fun xs => h (false::xs))

/-- Historical exception argument on an actual finite prefix, which
allows arbitrary adaptive suffixes. The bad mass is evaluated using the
same prefix, not an independently chosen distribution. -/
theorem prefix_exception {α : Type} {F : (α → FinitePlan) → FinitePlan}
    (hr : Respects F) (good : α → Bool) (K : α → FinitePlan)
    (e c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (he : 1-(F (fun z => .leaf (good z))).idealReal ≤ e)
    (hg : ∀ z, good z = true → 1-(K z).idealReal ≤ c) :
    1-(F K).idealReal ≤ e+c := by
  have hcont : ∀ z, (1-c)*(FinitePlan.leaf (good z)).idealReal ≤ (K z).idealReal := by
    intro z
    by_cases hz : good z = true
    · simp only [FinitePlan.idealReal,hz,if_true,mul_one]
      linarith only [hg z hz]
    · simp [FinitePlan.idealReal,hz]
      exact (ideal_unit _).1
  have hm := hr (1-c) (by linarith) _ _ hcont
  have hp := (ideal_unit (F (fun z => .leaf (good z)))).2
  have hprod := mul_nonneg hc (sub_nonneg.mpr hp)
  nlinarith only [hm,hprod,he]

/-- The four historical local losses, in their original numerical form.
The separate work term is already multiplied by n+1. -/
def localLoss (n P T J g l : Nat) : ℝ :=
  (T:ℝ)*2^n/2^(n^6) +
  256*(T:ℝ)*(J:ℝ)^3*LossBudget.unitWeight (2-19/2000000*n) +
  (P:ℝ)*g*Real.exp (-LossBudget.unitWeight (3*(l:ℝ)/100000000)/2) +
  3*(J:ℝ)*LossBudget.unitWeight (-6*(n:ℝ)/100000000+g+3)

theorem four_losses {n P T J g l : Nat} (hn : 2^256 ≤ n)
    (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (hP : P ≤ 2^n) (hT : T ≤ 25*n^2) (hJ : J ≤ 2^(102*g)) :
    ((n:ℝ)+1)*localLoss n P T J g l ≤ 4/1024 := by
  unfold localLoss
  rw [mul_add,mul_add,mul_add]
  linarith only [RawBudget.aliasMiss hn hT,RawBudget.sampling hn hg' hJ hT,
    RawBudget.coverage hn hg hg' hl hP,RawBudget.count hn hg' hJ]

def rowFor (n : Nat) (s : CandidateSpec) (u : List Nat) (a : List Bool) (q P : Nat)
    (x : List Nat) (K : RowHistory → FinitePlan) :=
  rowPlan n (secondary n) q P (s.patterns u a P x) (fun b hs => K (b,hs))

def primeSuffix (n : Nat) (s : CandidateSpec) (u : List Nat) (a : List Bool) (q P : Nat) :=
  residuePlan P n (fun x => probeSequence (rowFor n s u a q P) (probePhases P n x)
    (fun hs => .leaf (s.accept u a P (probePhases P n x) hs)))

def routeSuffix (n : Nat) (s : CandidateSpec) (u : List Nat) (a : List Bool) :=
  match s.route u a with
  | .inl b => FinitePlan.leaf b
  | .inr q => primePlan n (primary n) (primeSuffix n s u a q)

/-- The prefix is the same opening, not a newly sampled tie/cut. -/
theorem candidate_suffix_eq (n B : Nat) (s : CandidateSpec) :
    candidatePlan n B s = openPlan n B (routeSuffix n s) := by
  rfl

/-- Exact event contracts required for the historical Coupled.charged
risk refinement. They concern the actual finite plan. No field is an
assumed total risk bound. In particular the local first moments are
unconditioned over seeds/phases and the work mean is over ALL primaries.

Agent2 supplies actual table projections and score/first-moment bounds;
Agent1 supplies actual same-program execution traces. The isolation,
split, separation, alias and sampling projection must be linked to the
historical proofs, not replaced by empirical bounds. -/
structure HistoricalRiskContracts (n B J g l : Nat) (s : CandidateSpec)
    (tieGood : List Nat → Bool) (cutGood : List Nat → List Bool → Bool)
    (primeBad : List Nat → List Bool → Nat → Prop)
    (work : List Nat → List Bool → Nat → ℝ)
    (rowGood : List Nat → List Bool → Nat → List Nat → RowHistory → Bool) : Prop where
  isolation : 1-(tiePlan B n (fun u => .leaf (tieGood u))).idealReal ≤ 1/12
  split : ∀ u, tieGood u = true →
    1-(cutPlan (2*Stage49.RAM.middle n) (Stage49.RAM.middle n)
      (fun a => .leaf (cutGood u a))).idealReal ≤ 1/1024
  direct : ∀ u a b, tieGood u = true → cutGood u a = true →
    s.route u a = .inl b → b = true
  separation : ∀ u a q, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    (∑ p ∈ Stage48.highPrimes (2^primary n), (if primeBad u a p then (1:ℝ) else 0)) /
      primeCount (primary n) ≤ 1/1024
  workNonneg : ∀ u a p, 0 ≤ work u a p
  workMean : ∀ u a q, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    (∑ p ∈ Stage48.highPrimes (2^primary n), work u a p)/primeCount (primary n) ≤ 1/1024
  rows : ∀ u a q p, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    p ∈ Stage48.highPrimes (2^primary n) → ¬primeBad u a p →
    phaseMean p n (rowRisk (rowFor n s u a q p) (rowGood u a p)) ≤
      localLoss n p (targets n) J g l + work u a p/((n:ℝ)+1)
  recover : ∀ u a q p x zs, tieGood u = true → cutGood u a = true → s.route u a = .inr q →
    p ∈ Stage48.highPrimes (2^primary n) → ¬primeBad u a p →
    List.Forall₂ (fun phase z => rowGood u a p phase z = true) (probePhases p n x) zs →
    s.accept u a p (probePhases p n x) zs = true

/-- Same-plan port of the outer Coupled.charged risk composition.
Uses exact prefix, unconditioned primary work, shared-phase marginal,
and four raw loss bounds. The contracts are still separate obligations;
this theorem does not assert that a concrete Tables instance exists. -/
theorem candidate_risk {n B J g l : Nat} (hn : 2^256 ≤ n)
    (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l) (hJ : J ≤ 2^(102*g))
    (s : CandidateSpec)
    (tieGood : List Nat → Bool) (cutGood : List Nat → List Bool → Bool)
    (primeBad : List Nat → List Bool → Nat → Prop) (work : List Nat → List Bool → Nat → ℝ)
    (rowGood : List Nat → List Bool → Nat → List Nat → RowHistory → Bool)
    (h : HistoricalRiskContracts n B J g l s tieGood cutGood primeBad work rowGood) :
    1-(candidatePlan n B s).idealReal ≤ 1/12+7/1024 := by
  have hn' : 1024 ≤ n := by omega
  have hL := frozen_primes hn'
  have hT := (tie_range (by omega : 1 ≤ n)).2.2
  have localRisk (u : List Nat) (a : List Bool) (hu : tieGood u = true) (ha : cutGood u a = true) :
      1-(routeSuffix n s u a).idealReal ≤ 6/1024 := by
    unfold routeSuffix
    cases e : s.route u a with
    | inl b =>
      simp only [h.direct u a b hu ha e,FinitePlan.idealReal,if_true]
      norm_num
    | inr q =>
      have bound (p : Nat) (hp : p ∈ Stage48.highPrimes (2^primary n))
          (hgood : ¬primeBad u a p) :
          1-(primeSuffix n s u a q p).idealReal ≤ 4/1024+work u a p := by
        have hh := Stage48.mem_high.mp hp
        have hp0 := hh.1.pos
        have hpN : p ≤ 2^n := by
          apply hh.2.2.trans
          rw [Nat.mul_comm 2,←Nat.pow_succ]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hh' := shared_phase_risk hp0 (rowFor n s u a q p)
          (fun phase => row_respects n (secondary n) q p (s.patterns u a p phase))
          (rowGood u a p) (fun x zs => s.accept u a p (probePhases p n x) zs)
          (fun x zs hzs => h.recover u a q p x zs hu ha e hp hgood hzs)
        have hm := mul_le_mul_of_nonneg_left (h.rows u a q p hu ha e hp hgood)
          (show 0 ≤ (n:ℝ)+1 by positivity)
        have he : ((n:ℝ)+1)*(work u a p/((n:ℝ)+1)) = work u a p := by
          field_simp
        rw [mul_add,he] at hm
        unfold primeSuffix
        linarith only [hh',hm,four_losses hn hg hg' hl hpN hT hJ]
      have main := primary_exception n (primary n) hL.1 (primeSuffix n s u a q)
        (primeBad u a) (work u a) (4/1024) (by norm_num) (fun p _ => h.workNonneg u a p) bound
      linarith only [main,h.separation u a q hu ha e,h.workMean u a q hu ha e]
  rw [candidate_suffix_eq,openPlan]
  exact prefix_exception (tie_respects B n) tieGood _ (1/12) (7/1024)
    (by norm_num) (by norm_num) h.isolation (fun u hu => by
      have ht := prefix_exception (cut_respects (2*Stage49.RAM.middle n) (Stage49.RAM.middle n))
        (cutGood u) (routeSuffix n s u) (1/1024) (6/1024)
        (by norm_num) (by norm_num) (h.split u hu) (fun a ha => localRisk u a hu ha)
      linarith only [ht])

#print axioms prefix_exception
#print axioms four_losses
#print axioms candidate_suffix_eq
#print axioms candidate_risk

#print axioms residue_real
#print axioms mean_rotate
#print axioms phase_translate
#print axioms phase_probe_sum
#print axioms shared_phase_risk

#print axioms ideal_unit
#print axioms row_respects
#print axioms sequential_risk
#print axioms prime_real
#print axioms primary_exception
end
end Stage51.Probability
