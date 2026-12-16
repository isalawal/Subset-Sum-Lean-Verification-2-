import Overflow50
import Menu50

/- Connect the complete bank work estimate to the exact law used in
Stage50.Shared.Limits. No timeout charged to a conditional prime law. -/
namespace Stage50.Cost
open Stage47 Stage48 Stage48.Reduction Stage49 Stage49.Physical Stage49.Frozen
open Stage49.Sampling Stage50.Shared Finset SmallLayer.Cube SubsetSumTransfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

variable {n b B m k P T U L q : ℕ} {c : Fin n → ℕ} {A : Physical.Mask}

def base (c : Fin n → ℕ) (m k : ℕ) (A : Physical.Mask) :=
  instanceOf c 0 m k A

theorem discrepancy (u : Ties n B) (hn : 2 ≤ n) (hB : B ≤ 24*n)
    (hv : ∀ i, c i ≤ 2^b) {t : ℕ} (ht : t ≤ 2^b)
    (hm : 2*m ≤ n) (ha : A ∈ exactLayer (2*m) m) (k : ℕ) :
    let z := base (encode c u) m k A
    ∀ j : Fin (radix n B), ∀ i ∈ accounts z,
      (whole z.w i - target t j).natAbs < 2^(b+10*n) := by
  intro z j i hi
  have hw (i : ℕ) : (z.w i).natAbs ≤ envelope n b := by
    unfold z base instanceOf
    dsimp
    split
    · rename_i h
      rw [Int.natAbs_natCast,encode,radix,Nat.add_comm (n*B) 1]
      exact transformed_bound hn hB (hv _) ((u ⟨i,h⟩).isLt.trans_le
        (Nat.le_mul_of_pos_left _ (by omega)))
    · simp
  have hr : (target t j : ℤ).natAbs ≤ envelope n b := by
    rw [Int.natAbs_natCast]
    change (n*B+1)*t+j.val ≤ _
    rw [Nat.add_comm (n*B) 1]
    exact transformed_bound hn hB ht (by exact Nat.le_of_lt_succ j.isLt)
  exact signed_range (z:={z with target := target t j}) hw hr hn
    (sizes (encode c u) 0 k hm ha) i hi

theorem bound_late [NeZero P] (hl : 20 ≤ L) (hU : 0 < U)
    (τ : Fin U → Phase P n → Bank T (n+1) (n^12*q) → Prop)
    (F : Bank T (n+1) (n^12*q) → Prop)
    (h : ∀ s x b, τ s x b → F b) :
    late hl τ ≤ (bankLaw T (n+1) (n^12*q) hl).ev (fun b => Law.indicator (F b)) := by
  letI : Nonempty (Fin U) := ⟨⟨0,hU⟩⟩
  let σ := bankLaw T (n+1) (n^12*q) hl
  unfold late
  rw [← Stage50.Shared.mean]
  apply le_trans _ ((avg (Fin U)).const _).le
  apply Law.mono
  intro s
  rw [← Stage50.Shared.mean]
  apply le_trans _ ((avg (Phase P n)).const _).le
  apply Law.mono
  intro x
  apply σ.mono
  intro b
  by_cases ht : τ s x b
  · simp [Law.indicator,ht,h s x b ht]
  · rw [Law.indicator,if_neg ht]
    exact Law.indicator_nonneg _

theorem prefix_work (hn : 2^256 ≤ n) (hB : B ≤ 24*n)
    (hv : ∀ i, c i ≤ 2^b) {t : ℕ} (ht : t ≤ 2^b)
    (hm : 2*m ≤ n) (ha : A ∈ exactLayer (2*m) m)
    (d : Family c B m k) (u : Ties n B)
    {cut : ℕ} (hcut : 0 < cut)
    (hbudget :
       let z := base (encode c u) m k A
       1024*(n+1)*(radix n B*(n+1)*(n^12*rounds z)*factor (hlog n) (b+10*n) z) ≤
         2^(hlog n)*(2*2^(llog n))*cut)
    (hτ : ∀ (p : ℕ) [NeZero p], p ∈ highPrimes (2^(hlog n)) →
      ∀ s x a, (d u A p).timeout s x a →
        overflow (n^12*rounds (base (encode c u) m k A)) (base (encode c u) m k A)
          (fun i => (target t i:ℤ)) cut p a) :
    (Law.uniform _ (primaries hn)).ev (workAt hn d u A) ≤ 1/1024 := by
  let z := base (encode c u) m k A
  let f := fun p => (bankLaw (radix n B) (n+1) (n^12*rounds z) (lower_log hn)).ev
    (fun a => Law.indicator (overflow (n^12*rounds z) z (fun i => (target t i:ℤ)) cut p a))
  have hn' : 2 ≤ n := by omega
  have bound : ((n+1:ℕ):ℝ) * (Law.uniform _ (primaries hn)).ev f ≤ 1/1024 :=
    tail (hlog_min hn) (lower_log hn) _ (discrepancy u hn' hB hv ht hm ha k) hcut hbudget
  refine le_trans ?_ bound
  simp only [Law.uniform]
  rw [←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun p hp => ?_
  have hz : p ≠ 0 := (mem_high.mp hp).1.ne_zero
  letI : NeZero p := ⟨hz⟩
  simp only [workAt,dif_pos hz,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (bound_late (lower_log hn) (d u A p).hU _
    (overflow (n^12*rounds z) z (fun i => (target t i:ℤ)) cut p) (hτ p hp)) (by positivity)

#print axioms discrepancy
#print axioms bound_late
#print axioms prefix_work
end
end Stage50.Cost
