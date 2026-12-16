import Tail50
import Isolation50

/-! Costs of the two remaining prefix exceptions before invoking the
shared-phase experiment. Keep work costs averaged over all primes. -/
namespace Stage50.Shared
open Stage47 Stage48 Stage48.Reduction Stage48.Retune Stage49 Stage49.Physical
open Stage49.Probe Stage49.Sampling Stage49.Randomness Stage49.Frozen
open SubsetSumTransfer SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
variable {P n m k B b g : ℕ}

theorem realized {α : Type} (S : Finset α) (hS : S.Nonempty) (F : α → Prop) [DecidablePred F] :
    (Law.uniform S hS).ev (fun a => Law.indicator (F a)) =
      ((S.filter F).card : ℝ)/S.card := by
  rw [event]
  congr 3
  ext x
  simp

theorem cuts (m : ℕ) : (exactLayer (2*m) m).Nonempty := by
  exact ⟨range m, mem_powersetCard.mpr ⟨range_mono (by omega), card_range _⟩⟩

theorem cut_loss (hn : 2^256 ≤ n) (m : ℕ) (w : ℕ → ℤ) :
    (Law.uniform _ (cuts m)).ev (fun A => Law.indicator (A ∈ Join.bad n m w)) ≤
    1/1024 := by
  rw [realized]
  have hh := huge hn
  have h₀ := Join.bad_bound n m w
  have h₁ : ((exactLayer (2*m) m).filter (fun A => A ∈ Join.bad n m w)).card ≤
      (Join.bad n m w).card := card_le_card (fun A hA => (mem_filter.mp hA).2)
  have hc : 0 < ((exactLayer (2*m) m).card:ℝ) := by exact_mod_cast card_pos.mpr (cuts m)
  apply le_trans _ (split_loss hn)
  have hn0 : 0 < n := by omega
  apply (div_le_div_iff₀ hc (by positivity)).mpr
  rw [mul_comm _ ((n:ℝ)^2)]
  norm_cast
  exact (Nat.mul_le_mul_left _ h₁).trans h₀

theorem hlog_min (hn : 2^256 ≤ n) : 20 ≤ hlog n := by
  have := huge hn
  unfold hlog
  omega

theorem primaries (hn : 2^256 ≤ n) : (highPrimes (2^(hlog n))).Nonempty := by
  apply card_pos.mp
  have h := dyadic_count _ (hlog_min hn)
  have h₂ : 0 < 2^(hlog n) := by positivity
  by_contra hz
  rw [Nat.eq_zero_of_not_pos hz,mul_zero] at h
  omega

def weights (c : Fin n → ℕ) (u : Ties n B) := (instanceOf (encode c u) 0 0 0 ∅).w

theorem bits (c : Fin n → ℕ) (u : Ties n B)
    (hn : 2^256 ≤ n) (hB : B ≤ 24*n) (hm : m=487*n/1000)
    (hv : ∀ i, c i ≤ 2^b) :
    ∀ X ⊆ range (2*m), ∀ Y ⊆ range (2*m),
      (sumWeight (weights c u) X -
       sumWeight (weights c u) Y).natAbs < 2^(b+10*n) := by
  have hn' : 2 ≤ n := le_trans (by decide : 2 ≤ 2^256) hn
  have hw : ∀ i, (weights c u i).natAbs ≤ envelope n b := by
    intro i
    unfold weights instanceOf
    dsimp
    split
    · rename_i h
      rw [Int.natAbs_natCast,encode,radix,Nat.add_comm (n*B) 1]
      exact transformed_bound hn' hB (hv _) ((u ⟨i,h⟩).isLt.trans_le
        (Nat.le_mul_of_pos_left _ (by omega)))
    · simp
  have hcard : ∀ S ⊆ range (2*m), S.card ≤ n := by
    intro S h
    exact (card_le_card h).trans (by rw [card_range]; omega)
  intro X hX Y hY
  rw [sub_eq_add_neg]
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rw [Int.natAbs_neg]
  apply lt_of_le_of_lt (Nat.add_le_add (bounded_sum _ hw (hcard _ hX))
      (bounded_sum _ hw (hcard _ hY)))
  exact lt_of_le_of_lt (by omega : _ ≤ 7*(n*envelope n b)) (envelope_bound hn' b)

theorem primary_loss (c : Fin n → ℕ) (u : Ties n B)
    (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (hB : B ≤ 24*n)
    (hv : ∀ i, c i ≤ 2^b) :
    (Law.uniform _ (primaries hn)).ev
      (fun p => Law.indicator (¬Join.separate m k (weights c u) p)) ≤ 1/1024 := by
  let S := highPrimes (2^(hlog n))
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr (primaries hn)
  rw [realized]
  apply le_trans _ (sparse_loss hn hb hm hk)
  apply (div_le_div_iff₀ hc (by positivity)).mpr
  have h := Join.bad_primary (k:=k) (hlog_min hn) (bits c u hn hB hm hv)
  have ha : 2^(hlog n) * (S.filter (fun p => ¬Join.separate m k (weights c u) p)).card ≤
      (2*m).choose (4*k)*2^(8*k)*3*(b+10*n)*S.card := by
    apply h.trans_eq
    rw [show 8*k = 4*k+4*k by omega,pow_add]
    unfold S
    ring
  rw [mul_comm _ ((2:ℝ)^(515766*n/1000000))]
  exact_mod_cast ha

theorem exception {α : Type} (S : Finset α) (hS : S.Nonempty)
    (E : α → Prop) (f g : α → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (h₁ : ∀ i ∈ S, f i ≤ 1) (h₂ : ∀ i ∈ S, 0 ≤ g i)
    (h : ∀ i ∈ S, ¬E i → f i ≤ d + g i) :
    (Law.uniform S hS).ev f ≤
      (Law.uniform S hS).ev (fun i => Law.indicator (E i)) + d + (Law.uniform S hS).ev g := by
  let p := Law.uniform S hS
  rw [←p.const d,←p.add,←p.add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  by_cases he : E i
  · rw [Law.indicator,if_pos he]
    linarith only [h₁ i hi,h₂ i hi,hd]
  rw [Law.indicator,if_neg he,zero_add]
  exact h i hi he

#print axioms realized
#print axioms cuts
#print axioms cut_loss
#print axioms hlog_min
#print axioms primaries
#print axioms bits
#print axioms primary_loss
#print axioms exception
end
end Stage50.Shared
