import Shared50

/-! One row, with a single joint estimator for all transformed targets and
the physical alias bank. Stopping is charged before any conditioning. -/
namespace Stage50.Shared
open scoped Fin.NatCast
open Stage47 Stage48 Stage48.Reduction Stage48.Retune Stage49.Physical
open Stage49.Probe Stage49.Sampling SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
variable {P n m k T L q J U N : ℕ} [NeZero P] {M : Type}

def row (c : Fin n → ℕ) (m k : ℕ) (A : Stage49.Physical.Mask) (t : Fin T → ℕ)
    (x : Phase P n) (s : Fin J → Pattern) (a : Fin J → Trial P n M)
    (v : Fin J → Fin T → ℂ) (b : Bank T (n+1) q) (timeout : Prop) : Row T :=
  if Honest c x s a ∧ ¬timeout then
    some (fun i => (∑ j, v j i) - payout c m k A t x b i)
  else none

theorem charge (c : Fin n → ℕ) (m k : ℕ) {A : Stage49.Physical.Mask} (t : Fin T → ℕ)
    (e : Prepared (instanceOf c P m k A) n L q)
    (x : Phase P n) (s : Fin J → Pattern) (a : Fin J → Trial P n M)
    (hJ : 0 < J) (v : Fin J → Fin T → ℂ)
    (timeout : Bank T (n+1) (n^12*q) → Prop) :
    (bankLaw T (n+1) (n^12*q) e.hl).ev (fun b =>
      Law.indicator (inaccurate c t x (row c m k A t x s a v b (timeout b)))) ≤
      (T:ℝ)*2^n / 2^(n^6) + Law.indicator (deviations s a (fun i => (t i:Fin P)) v) := by
  let z := instanceOf c P m k A
  let F := lost z (fun i => (t i:ℤ)) (n+1) L (n^12*q)
  let E := deviations s a (fun i => (t i:Fin P)) v
  let D := bankLaw T (n+1) (n^12*q) e.hl
  have h := bank_loss e (sizes c P k e.hm.le e.ha) (Nat.le_succ n) t
  apply le_trans _ (add_le_add h (le_refl (Law.indicator E)))
  change D.ev _ ≤ D.ev (fun b => Law.indicator (b ∈ F)) + Law.indicator E
  rw [←D.const (Law.indicator E),←D.add]
  simp only [D,bankLaw,Law.uniform]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro b hb
  by_cases he : E
  · simp only [Law.indicator,he,if_true]
    split_ifs <;> norm_num
  by_cases hf : b ∈ F
  · simp only [Law.indicator,hf,if_true]
    split_ifs <;> norm_num
  have ok : ¬ inaccurate c t x (row c m k A t x s a v b (timeout b)) := by
    unfold row
    split
    · rename_i hh
      rintro ⟨i,hi⟩
      apply not_lt.mpr _ hi
      have hp : payout c m k A t x b i = aliases c x (t i) :=
        exact_packets c x m k A t e.hm.le e.ha b hb hf i
      dsimp only
      rw [hp,← cancel,sub_sub_sub_cancel_right]
      exact checksums hh.1 t hJ v he i
    · exact not_false
  rw [Law.indicator,if_neg ok]
  exact add_nonneg (Law.indicator_nonneg _) (Law.indicator_nonneg _)

/-- Fresh seeds for a pattern family, one joint vector of estimates at
all targets, all n+1 carry slots per target. A timeout or a failed honest
guard is an explicit loss. The product order of disjoint draws is immaterial. -/
def run (c : Fin n → ℕ) (m k : ℕ) (A : Stage49.Physical.Mask) (t : Fin T → ℕ)
    (s : Fin J → Pattern) (a : Fin U → Fin J → Plan P n M)
    (hU : 0 < U) (hl : 20 ≤ L) (N : ℕ)
    (timeout : Fin U → Phase P n → Bank T (n+1) (n^12*q) → Prop)
    (x : Phase P n) : Law (Row T) :=
  letI : Nonempty (Fin U) := ⟨⟨0,hU⟩⟩
  (avg (Fin U)).bind (fun u =>
    let r := trials (a u) x
    (joint s r (fun i => (t i:Fin P)) N).bind (fun v =>
      (bankLaw T (n+1) (n^12*q) hl).bind (fun b =>
        Law.certain (row c m k A t x s r v b (timeout u x b)))))

def dishonest (c : Fin n → ℕ) (s : Fin J → Pattern)
    (a : Fin U → Fin J → Plan P n M) :=
  circleMean (fun u => circleMean (fun x =>
    Law.indicator (¬Honest c x s (trials (a u) x))))

def late (hl : 20 ≤ L)
    (timeout : Fin U → Phase P n → Bank T (n+1) (n^12*q) → Prop) :=
  circleMean (fun u => circleMean (fun x =>
    (bankLaw T (n+1) (n^12*q) hl).ev (fun b => Law.indicator (timeout u x b))))

theorem early (c : Fin n → ℕ) (m k : ℕ) (A : Stage49.Physical.Mask) (t : Fin T → ℕ)
    (s : Fin J → Pattern) (a : Fin U → Fin J → Plan P n M)
    (hU : 0 < U) (hl : 20 ≤ L) (N : ℕ)
    (timeout : Fin U → Phase P n → Bank T (n+1) (n^12*q) → Prop) :
    stopped (run c m k A t s a hU hl N timeout) ≤ dishonest c s a + late hl timeout := by
  letI : Nonempty (Fin U) := ⟨⟨0,hU⟩⟩
  simp only [stopped,abnormal,run,Law.bind,Law.certain,mean,dishonest,late]
  rw [swap]
  simp only [← mean,← Law.add]
  apply (avg (Fin U)).mono
  intro u
  apply (avg (Phase P n)).mono
  intro x
  let r := trials (a u) x
  let σ := joint s r (fun i => (t i:Fin P)) N
  let D := bankLaw T (n+1) (n^12*q) hl
  apply le_trans _ (σ.const _).le
  apply σ.mono
  intro v
  rw [← D.const (Law.indicator (¬Honest c x s r)),← D.add]
  apply D.mono
  intro b
  unfold row
  by_cases ha : Honest c x s r <;> by_cases hb : timeout u x b <;>
    simp [r] at ha <;> simp [r,ha,hb,Law.indicator]

theorem cost (c : Fin n → ℕ) (m k : ℕ) {A : Stage49.Physical.Mask} (t : Fin T → ℕ)
    (e : Prepared (instanceOf c P m k A) n L q)
    (s : Fin J → Pattern) (a : Fin U → Fin J → Plan P n M)
    (hJ : 0 < J) (hU : 0 < U) (hP : 36 ≤ P)
    (hp : unitWeight (size true*n-2) ≤ P) (hN : unitWeight (time true*n) ≤ (N:ℝ))
    (timeout : Fin U → Phase P n → Bank T (n+1) (n^12*q) → Prop) :
    abnormal (run c m k A t s a hU e.hl N timeout) (inaccurate c t) ≤
      (T:ℝ)*2^n / 2^(n^6) + 256*(T:ℝ)*(J:ℝ)^3*tailBound n := by
  letI : Nonempty (Fin U) := ⟨⟨0,hU⟩⟩
  let ρ := fun i => (t i:Fin P)
  apply le_trans _ (add_le_add le_rfl (integrated s a ρ hJ hU hP hp hN))
  simp only [abnormal,run,Law.bind,Law.certain,mean]
  rw [swap]
  apply average_le
  intro u
  apply average_le
  intro x
  let r := trials (a u) x
  let σ := joint s r ρ N
  refine (σ.mono (fun v => charge c m k t e x s r hJ v (timeout u x))).trans_eq ?_
  rw [σ.add,σ.const]

#print axioms charge
#print axioms early
#print axioms cost
end
end Stage50.Shared
