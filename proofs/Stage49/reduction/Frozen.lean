import JointDecision
import Loss49

/-! Specialization to the actual symmetric parameters. Independent review
of the entropy estimate and finite numerical losses is in randomness/. -/
namespace Stage49.Frozen
open scoped Fin.NatCast
open Stage47 Stage48 Stage48.Frontier Stage48.Reduction Stage48.Retune
open Stage49.Physical Stage49.Sampling Stage49.Randomness
open SmallLayer.Cube SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {n P B m k g J U : ℕ} {M : Type}

def hlog (n : ℕ) := 515766*n/1000000
def llog (n : ℕ) := 286202*n/10000000
def digits (n : ℕ) := (487148*n+999999)/1000000
def counts (z : Problem) := max (Frontier.support z.w z.A) (Frontier.support z.w z.coreB)
def rounds (z : Problem) := (2^z.m + counts z - 1) / counts z

theorem lower_log (hn : 2^256 ≤ n) : 20 ≤ llog n := by
  have h := huge hn
  unfold llog
  omega

theorem round_bounds (z : Problem) (ha : z.A ∈ exactLayer (2*z.m) z.m) :
    2^z.m ≤ rounds z * counts z ∧ rounds z * counts z ≤ 2*2^z.m := by
  have h : 0 < counts z :=
    lt_of_lt_of_le (card_pos.mpr
      (show (z.A.powerset.image (sumWeight z.w)).Nonempty from
        ⟨_,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩)) (le_max_left _ _)
  have hu (S : Physical.Mask) (hh : S.card = z.m) :
      Frontier.support z.w S ≤ 2^z.m :=
    card_image_le.trans_eq ((card_powerset S).trans (by rw [hh]))
  have u : counts z ≤ 2^z.m :=
    max_le (hu _ (mem_powersetCard.mp ha).2)
      (hu _ (mem_powersetCard.mp (Frontier.opposite_mem _ ha)).2)
  have v := Nat.div_mul_le_self (2^z.m + counts z - 1) (counts z)
  have r := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (rounds z))
  rw [Nat.succ_mul] at r
  unfold rounds at *
  omega

theorem primary (hn : 2^256 ≤ n) (hp : P ∈ highPrimes (2^(hlog n))) :
    36 ≤ P ∧ P ≤ 2^(3*n/5+1) ∧ unitWeight (size true*n - 2) ≤ P := by
  have hb := huge hn
  obtain ⟨_,lo,hi⟩ := mem_high.mp hp
  have hlu : 6 ≤ hlog n := by unfold hlog; omega
  refine ⟨(by decide : 36 ≤ 2^6).trans
      ((Nat.pow_le_pow_right (by decide) hlu).trans lo.le),?_,?_⟩
  · rw [pow_succ',mul_comm]
    rw [mul_comm] at hi
    exact hi.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by unfold hlog; omega)))
  · have he : (515766:ℝ)*n ≤ 1000000*(hlog n+1:ℝ) :=
      by exact_mod_cast (show 515766*n ≤ 1000000*(hlog n+1) by unfold hlog; omega)
    apply le_trans _ (show (2:ℝ)^(hlog n) ≤ P by exact_mod_cast lo.le)
    rw [← exp_bits,unitWeight,Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ lambda_pos.le
    simp only [size,if_true]
    linarith only [he]

theorem samples (n : ℕ) : unitWeight (time true*n) ≤ ((2^(digits n):ℕ):ℝ) := by
  have h : (487148:ℝ)*n ≤ 1000000*digits n :=
    by exact_mod_cast (show 487148*n ≤ 1000000*digits n by unfold digits; omega)
  push_cast
  rw [← exp_bits,unitWeight,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ lambda_pos.le
  simp only [time,if_true]
  linarith only [h]

theorem ready {z : Problem} (hn : 2^256 ≤ n)
    (hm : z.m=487*n/1000) (hk : z.k=5981*z.m/2000000)
    (ha : z.A ∈ exactLayer (2*z.m) z.m)
    (hp : z.P ∈ highPrimes (2^(hlog n)))
    (hs : z.A ∉ Join.bad n z.m z.w)
    (hd : Join.separate z.m z.k z.w z.P) :
    Prepared z n (llog n) (rounds z) := by
  have hh := huge hn
  obtain ⟨hP,hp,_⟩ := primary hn hp
  exact ⟨by omega,by omega,ha,by omega,hs,(round_bounds z ha).1,hd,lower_log hn,
    representation hn hm hk,hp,by omega⟩

variable [NeZero P]
theorem error (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hn : 2^256 ≤ n) (hB : B ≤ 24*n)
    (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (hi : Yes c t → Isolated c u t) {A : Physical.Mask}
    (ha : A ∈ exactLayer (2*m) m) (hp : P ∈ highPrimes (2^(hlog n)))
    (hs : A ∉ Join.bad n m (instanceOf (encode c u) P m k A).w)
    (hd : Join.separate m k (instanceOf (encode c u) P m k A).w P)
    (s : Fin J → Pattern) (a : Fin U → Fin J → Plan P n M)
    (hg : (g-1)^2 < n) (hj : J ≤ 2^(102*g)) (hJ : 0 < J) (hU : 0 < U) :
    let R := radix n B
    let ρ := fun i : Fin R => (target t i : Fin P)
    let z := instanceOf (encode c u) P m k A
    let D := bankLaw R (n+1) (n^12*rounds z) (lower_log hn)
    circleMean (fun seed => circleMean (fun x =>
      let r := trials (a seed) x
      (joint s r ρ (2^(digits n))).ev (fun v => D.ev (fun b =>
        Law.indicator (guardFailure c u t m k A s r x v b))))) ≤ (1:ℝ)/512 := by
  intro R ρ z D
  have hR : R ≤ 25*n^2 := by
    have h := huge hn
    unfold R radix
    nlinarith
  have e := ready (z:=z) hn hm hk ha hp hs hd
  obtain ⟨hP,_,hp⟩ := primary hn hp
  apply (guarded_decision c u t hi e (Nat.le_succ n) s a hJ hU hP hp (samples n)).trans
  exact (add_le_add (alias_loss hn hR) (sampling_loss hn hg hj hR)).trans (by norm_num)

#print axioms round_bounds
#print axioms primary
#print axioms ready
#print axioms error
end
end Stage49.Frozen
