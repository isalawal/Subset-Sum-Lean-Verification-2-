import Nibble

/-! One uniform phase, n+1 translated probes. The stopping flag is explicit.
Failure quantifies over every admissible implementation perturbation, even
an adversarial choice after all probes have been run. -/
namespace Stage50.Shared
open Stage47 Stage48.Reduction Stage49.Probe Stage49.Sampling SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {P n B T : ℕ} [NeZero P]

def avg (α : Type) [Fintype α] [Nonempty α] : Law α :=
  Law.uniform univ univ_nonempty

theorem mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (avg α).ev f = circleMean f := by
  simp only [avg,Law.uniform,card_univ,circleMean]

theorem swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    circleMean (fun x => circleMean (f x)) =
    circleMean (fun y => circleMean fun x => f x y) := by
  simp only [circleMean,← sum_div]
  rw [sum_comm,div_right_comm]

abbrev Index (n : ℕ) := Option (Fin n)
abbrev Row (T : ℕ) := Option (Fin T → ℂ)
abbrev Output (n T : ℕ) := Index n → Row T

/-- Each row contains all targets under the same trials and ranks, or a
stopped run. Each column gets fresh seeds given a single shared base phase. -/
def probes (run : Phase P n → Law (Row T)) (x : Phase P n) :=
  Law.columns (fun i => run (probe x i)) (fun _ => none) univ.toList

def experiment (run : Phase P n → Law (Row T)) : Law (Output n T) :=
  (avg (Phase P n)).bind (probes run)

def inaccurate (c : Fin n → ℕ) (t : Fin T → ℕ) (x : Phase P n) : Row T → Prop
  | none => False
  | some v => ∃ j, 1/16 < ‖v j - truth c x (t j)‖

def rejected (c : Fin n → ℕ) (t : Fin T → ℕ) (x : Phase P n) (r : Row T) :=
  inaccurate c t x r ∨ r = none

def abnormal (run : Phase P n → Law (Row T)) (E : Phase P n → Row T → Prop) :=
  circleMean (fun x => (run x).ev (fun r => Law.indicator (E x r)))

def stopped (run : Phase P n → Law (Row T)) :=
  abnormal run (fun _ r => r = none)

theorem decompose (run : Phase P n → Law (Row T)) (c : Fin n → ℕ) (t : Fin T → ℕ) :
    abnormal run (rejected c t) = abnormal run (inaccurate c t) + stopped run := by
  have e (x : Phase P n) (r : Row T) :
      Law.indicator (rejected c t x r) =
      Law.indicator (inaccurate c t x r) + Law.indicator (r = none) := by
    cases r <;> simp [Law.indicator,rejected,inaccurate]
  simp only [stopped,abnormal,e,Law.add,circleMean,sum_add_distrib,add_div]

/-- No conditioning on earlier successful probes. -/
theorem raw (run : Phase P n → Law (Row T)) (E : Phase P n → Row T → Prop) :
    circleMean (fun x => (probes run x).ev (fun y =>
      Law.indicator (∃ i, E (probe x i) (y i)))) ≤
      ((n:ℝ)+1)*abnormal run E := by
  rw [← mean]
  let p := avg (Phase P n)
  have single (i : Index n) :
      p.ev (fun x => (probes run x).ev
        (fun y => Law.indicator (E (probe x i) (y i)))) = abnormal run E := by
    have point (x : Phase P n) :
        (probes run x).ev (fun y => Law.indicator (E (probe x i) (y i))) =
        (run (probe x i)).ev (fun r => Law.indicator (E (probe x i) r)) :=
      Law.marginal _ _ _ (i:=i) (by simp) (fun r => Law.indicator (E (probe x i) r))
    simp only [point,p,mean,abnormal,circleMean]
    rw [Stage49.Probe.uniform i (fun z => (run z).ev (fun r => Law.indicator (E z r)))]
  apply (p.mono (fun x => (probes run x).union (fun i y => E (probe x i) (y i)))).trans_eq
  rw [p.finite_sum univ (fun i x => (probes run x).ev
    (fun y => Law.indicator (E (probe x i) (y i))))]
  simp only [single,sum_const,card_univ,Index,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

def mask (d : Index n → ℂ) : Finset (Fin n) :=
  univ.filter fun i => bit (d (some i) - d none)

def admissible (y : Output n T) (d : Fin T → Index n → ℂ) :=
  ∀ i, ∃ v, y i = some v ∧ ∀ j, ‖d j i - v j‖ ≤ 1/8

def missed (c : Fin n → ℕ) (t : ℕ) (y : Output n T) :=
  (∃ i, y i = none) ∨
  ∃ d, admissible y d ∧ ¬∃ j, weight c (mask (d j)) = t

/-- A NO instance can never pass the final verification, even off the good event. -/
theorem no (c : Fin n → ℕ) (t : ℕ) (h : ¬Yes c t) (d : Fin T → Index n → ℂ) :
    ¬∃ j, weight c (mask (d j)) = t := by
  rintro ⟨j,hj⟩
  exact h ⟨_,hj⟩

theorem recover (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hP : 2 ≤ P) (hi : Isolated c u t) (x : Phase P n)
    (y : Output n (radix n B)) (h : missed c t y) :
    ∃ i, rejected (encode c u) (target t) (probe x i) (y i) := by
  rcases h with ⟨i,hh⟩ | ⟨d,hd,hbad⟩
  · exact ⟨i,Or.inr hh⟩
  by_contra bad
  obtain ⟨S,hs,unique⟩ := hi
  let j : Fin (radix n B) := ⟨_,cost_lt u S⟩
  have accurate (i : Index n) : ‖d j i - phase (probe x i) S‖ ≤ 3/16 := by
    obtain ⟨v,hv,hpert⟩ := hd i
    have hv' : ‖v j - truth (encode c u) (probe x i) (target t j)‖ ≤ 1/16 := by
      apply le_of_not_gt
      intro e
      exact bad ⟨i,Or.inl (by rw [hv]; exact ⟨j,e⟩)⟩
    have e : truth (encode c u) (probe x i) (target t j) = phase (probe x i) S := by
      rw [truth,sum_eq_single_of_mem S (mem_powerset.mpr (subset_univ S)),
        if_pos ((encoded _ _ _ j _).mpr ⟨hs,rfl⟩)]
      intro R _ hr
      apply if_neg
      intro he
      obtain ⟨h₁,h₂⟩ := (encoded _ _ _ _ _).mp he
      exact hr (unique R h₁ h₂.le)
    rw [e] at hv'
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v j) _).trans (by linarith only [hv',hpert j])
  have hm : mask (d j) = S := by
    ext i
    rw [mask,mem_filter,and_iff_right (mem_univ _)]
    exact decode_nibbles hP x S (d j) accurate i
  exact hbad ⟨j,by rw [hm]; exact hs⟩

theorem joint_failure (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hP : 2 ≤ P) (hi : Isolated c u t)
    (run : Phase P n → Law (Row (radix n B))) :
    (experiment run).ev (fun y => Law.indicator (missed c t y)) ≤
      ((n:ℝ)+1)*(abnormal run (inaccurate (encode c u) (target t)) + stopped run) := by
  rw [← decompose]
  apply le_trans _ (raw run (rejected (encode c u) (target t)))
  rw [← mean]
  apply (avg _).mono
  intro x
  apply (probes run x).mono
  intro y
  by_cases e : missed c t y
  · simp [Law.indicator,e,recover c u t hP hi x y e]
  · simpa [Law.indicator,e] using Law.indicator_nonneg
      (∃ i, rejected (encode c u) (target t) (probe x i) (y i))

#print axioms swap
#print axioms decompose
#print axioms raw
#print axioms no
#print axioms recover
#print axioms joint_failure
end
end Stage50.Shared
