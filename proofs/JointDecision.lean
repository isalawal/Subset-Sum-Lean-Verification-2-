import Checksums
import Discrepancy

/-! Single guarded two-sided decision bound. The experiment integrates the
actual four-key correction and the same rank vector for all targets. -/
namespace Stage49.Sampling
open scoped Fin.NatCast
open Stage47 Stage48 Stage48.Reduction Stage48.Retune SubsetSumTransfer Finset
open Stage49.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {P n m k B T C L q Q J U N : ℕ} [NeZero P] {M : Type}

def payout (c : Fin n → ℕ) (m k : ℕ) (A : Physical.Mask) (t : Fin T → ℕ)
    (x : Phase P n) (b : Bank T C Q) (i : Fin T) :=
  let z := instanceOf c P m k A
  evaluate z c x (result z (fun i => (t i:ℤ)) b i)

def perturbed {n J : ℕ} (c : Fin n → ℕ) (B : ℕ) (t : ℕ)
    (v : Fin J → Fin (radix n B) → ℂ) (z : Fin (radix n B) → ℂ) :=
  ∃ V Z : Fin (radix n B) → ℂ,
    (∀ i, ‖V i - ∑ j, v j i‖ ≤ 1/16) ∧
    (∀ i, ‖Z i - z i‖ ≤ 1/16) ∧
    ¬ ((∃ i, 1/2 ≤ ‖V i - Z i‖) ↔ Yes c t)

theorem stable (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hi : Yes c t → Isolated c u t) (x : Phase P n) (s : Fin J → Pattern)
    (a : Fin J → Trial P n M) (h : Honest (encode c u) x s a)
    (hJ : 0 < J) (v : Fin J → Fin (radix n B) → ℂ)
    (hv : ¬ deviations s a (fun i => (target t i:Fin P)) v) :
    ¬ perturbed c B t v (fun i => aliases (encode c u) x (target t i)) := by
  rintro ⟨V,Z,hV,hZ,hfail⟩
  apply hfail
  apply decision c u x t V Z _ hZ hi
  intro i
  have e := checksums h (target t) hJ v hv i
  have d := hV i
  rw [show V i - fourier (encode c u) x (target t i) =
    (V i - ∑ j, v j i) + ((∑ j, v j i) - fourier (encode c u) x (target t i)) by ring]
  exact (norm_add_le _ _).trans (by linarith only [d,e])

theorem banks_pos (T C Q : ℕ) (hl : 20 ≤ L) : 0 < (banks T C L Q).card := by
  have hp : 0 < (highPrimes (2^L)).card := by
    have hh := dyadic_count L hl
    have hz : 0 < 2^L := by positivity
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,mul_zero] at hh
    omega
  rw [banks,Fintype.card_piFinset]
  apply prod_pos
  intro i _
  rw [tapes_card,Join.pairs]
  positivity

def bankLaw (T C Q : ℕ) (hl : 20 ≤ L) :=
  Law.uniform (banks T C L Q) (card_pos.mp (banks_pos T C Q hl))

theorem bank_loss {z : Problem} (e : Prepared z n L q) (hw : Width z n)
    (hc : n ≤ C) (t : Fin T → ℕ) :
    (bankLaw T C (n^12*q) e.hl).ev
      (fun b => Law.indicator (b ∈ lost z (fun i => (t i:ℤ)) C L (n^12*q))) ≤
        (T:ℝ)*2^n / 2^(n^6) := by
  let G := banks T C L (n^12*q)
  let F := lost z (fun i => (t i:ℤ)) C L (n^12*q)
  have hs : F ⊆ G := filter_subset _ _
  have hg : 0 < (G.card:ℝ) := by exact_mod_cast banks_pos _ _ _ e.hl
  have h : (2:ℝ)^(n^6)*F.card ≤ T*2^n*G.card := by
    exact_mod_cast simultaneous hc e hw (fun i => (t i:ℤ))
  change (∑ b ∈ G, Law.indicator (b ∈ F)) / G.card ≤ _
  have hi (b) : Law.indicator (b ∈ F) = if b ∈ F then (1:ℝ) else 0 := by
    by_cases h : b ∈ F <;> simp [Law.indicator,h]
  simp only [hi]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one,
    div_le_div_iff₀ hg (by positivity),mul_comm]
  exact h

def guardFailure (c : Fin n → ℕ) (u : Fin n → Fin B) (t m k : ℕ) (A : Physical.Mask)
    (s : Fin J → Pattern) (a : Fin J → Trial P n M) (x : Phase P n)
    (v : Fin J → Fin (radix n B) → ℂ) (b : Bank (radix n B) C Q) :=
  Honest (encode c u) x s a ∧
    perturbed c B t v (payout (encode c u) m k A (target t) x b)

theorem one_phase (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hi : Yes c t → Isolated c u t) {A : Physical.Mask}
    (e : Prepared (instanceOf (encode c u) P m k A) n L q) (hc : n ≤ C)
    (x : Phase P n) (s : Fin J → Pattern) (a : Fin J → Trial P n M) (hJ : 0 < J)
    (v : Fin J → Fin (radix n B) → ℂ) :
    (bankLaw (radix n B) C (n^12*q) e.hl).ev (fun b =>
      Law.indicator (guardFailure c u t m k A s a x v b)) ≤
        (radix n B:ℝ)*2^n / 2^(n^6) +
          Law.indicator (deviations s a (fun i => (target t i:Fin P)) v) := by
  let D := bankLaw (radix n B) C (n^12*q) e.hl
  let z := instanceOf (encode c u) P m k A
  let F := lost z (fun i => ((target t (B:=B) (n:=n) i):ℤ)) C L (n^12*q)
  let E := deviations s a (fun i => (target t i:Fin P)) v
  have h := bank_loss e (sizes (encode c u) P k e.hm.le e.ha) hc (target t (n:=n) (B:=B))
  apply le_trans _ (add_le_add h (le_refl (Law.indicator E)))
  change D.ev _ ≤ D.ev (fun b => Law.indicator (b ∈ F)) + Law.indicator E
  rw [← D.const (Law.indicator E),← D.add]
  simp only [D,bankLaw,Law.uniform]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro b hb
  by_cases he : E
  · simp only [Law.indicator,he,if_true]
    split_ifs <;> norm_num
  by_cases hf : b ∈ F
  · change _ ≤ Law.indicator (b ∈ F) + Law.indicator E
    simp only [Law.indicator,he,hf,if_false,if_true]
    split_ifs <;> norm_num
  have ok : ¬ guardFailure c u t m k A s a x v b := by
    rintro ⟨ha,bad⟩
    have eq : payout (encode c u) m k A (target t) x b =
        fun i => aliases (encode c u) x (target t i) :=
      funext fun i => exact_packets (encode c u) x m k A (target t) e.hm.le e.ha b hb hf i
    rw [eq] at bad
    exact stable _ _ _ hi _ _ _ ha hJ _ he bad
  rw [Law.indicator,if_neg ok]
  exact add_nonneg (Law.indicator_nonneg _) (Law.indicator_nonneg _)


theorem average_le {α : Type} [Fintype α] [Nonempty α] {f g : α → ℝ} {d : ℝ}
    (h : ∀ x, f x ≤ d + g x) : circleMean f ≤ d + circleMean g := by
  have hα : (Fintype.card α:ℝ) ≠ 0 := by positivity
  unfold circleMean
  exact (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x))
    (by positivity)).trans_eq (by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hα])

/-- Probability of a threshold error under the coverage and count guard,
even allowing arbitrary perturbations up to 1/16 on both computed sums.
The bound is simultaneous over all transformed targets. -/
theorem guarded_decision (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hi : Yes c t → Isolated c u t) {A : Physical.Mask}
    (e : Prepared (instanceOf (encode c u) P m k A) n L q) (hc : n ≤ C)
    (s : Fin J → Pattern) (a : Fin U → Fin J → Plan P n M)
    (hJ : 0 < J) (hU : 0 < U) (hP : 36 ≤ P)
    (hp : unitWeight (size true*n-2) ≤ P) (hN : unitWeight (time true*n) ≤ (N:ℝ)) :
    let R := radix n B
    let ρ := fun i : Fin R => (target t i : Fin P)
    let D := bankLaw R C (n^12*q) e.hl
    circleMean (fun seed => circleMean (fun x =>
      let r := trials (a seed) x
      (joint s r ρ N).ev (fun v => D.ev (fun b =>
        Law.indicator (guardFailure c u t m k A s r x v b))))) ≤
      (R:ℝ)*2^n / 2^(n^6) + 256 * (R:ℝ) * (J:ℝ)^3 * tailBound n := by
  intro R ρ D
  letI : Nonempty (Fin U) := ⟨⟨0,hU⟩⟩
  apply le_trans _ (add_le_add le_rfl (integrated s a ρ hJ hU hP hp hN))
  apply average_le
  intro seed
  apply average_le
  intro x
  let r := trials (a seed) x
  let σ := joint s r ρ N
  refine (σ.mono (fun v => one_phase c u t hi e hc x s r hJ v)).trans_eq ?_
  rw [σ.add,σ.const]

#print axioms guarded_decision
#print axioms stable
#print axioms banks_pos
#print axioms bank_loss
#print axioms one_phase
end
end Stage49.Sampling
