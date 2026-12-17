import Primary50
import Isolated50

/-! One event protects both the unbounded residual decoder and the
periodic integer realization. Their errors are charged only once. -/
namespace Stage50.Shared
open Stage47 Stage48 Stage48.Reduction Stage48.Retune Stage49 Stage49.Physical
open Stage49.Probe Stage49.Sampling Stage49.Randomness Stage49.Frozen
open SubsetSumTransfer SmallLayer.Cube Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {P n m k B g T : ℕ} [NeZero P]
variable {A : Physical.Mask} {c : Fin n → ℕ} {u : Fin n → Fin B}

def unsafeRow (c : Fin n → ℕ) (t : ℕ) (y : Output n T) :=
  missed c t y ∨ Wire.lost c t y

theorem union_loss (c : Fin n → ℕ) (u : Fin n → Fin B) (t : ℕ)
    (hP : 2 ≤ P) (hi : Isolated c u t)
    (run : Phase P n → Law (Row (radix n B))) :
    (experiment run).ev (fun y => Law.indicator (unsafeRow c t y)) ≤
      ((n:ℝ)+1)*(abnormal run (inaccurate (encode c u) (target t)) + stopped run) := by
  rw [← decompose]
  apply le_trans _ (raw run (rejected (encode c u) (target t)))
  rw [← mean]
  apply (Stage50.Shared.avg _).mono
  intro x
  apply (probes run x).mono
  intro y
  by_cases e : unsafeRow c t y
  · have h := e.elim (recover c u t hP hi x y) (Wire.obstruction c u t hP hi x y)
    simp [Law.indicator,e,h]
  · simpa [Law.indicator,e] using Law.indicator_nonneg
      (∃ i, rejected (encode c u) (target t) (probe x i) (y i))

theorem both_guards (t : ℕ)
    (hn : 2^256 ≤ n) (hB : B ≤ 24*n)
    (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (hi : Isolated c u t) (ha : A ∈ exactLayer (2*m) m)
    (hp : P ∈ highPrimes (2^(hlog n)))
    (hs : A ∉ Join.bad n m (instanceOf (encode c u) P m k A).w)
    (hd : Join.separate m k (instanceOf (encode c u) P m k A).w P)
    (D : Design P (encode c u) m k A (radix n B))
    (hg : (g-1)^2 < n) (hj : D.J ≤ 2^(102*g)) :
    (search t hn D).ev (fun y => Law.indicator (unsafeRow c t y)) ≤
      2/1024 + ((n:ℝ)+1)*(dishonest (encode c u) D.s D.a + late (lower_log hn) D.timeout) := by
  have hR : radix n B ≤ 25*n^2 := by
    have hh := huge hn
    unfold radix
    nlinarith
  have e := ready (z:=instanceOf (encode c u) P m k A) hn hm hk ha hp hs hd
  obtain ⟨hP,_,hp⟩ := primary hn hp
  unfold search
  apply (union_loss _ _ _ (by omega : 2 ≤ P) hi _).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (cost _ m k (target t) e D.s D.a D.hJ D.hU hP hp (samples n) D.timeout)
      (early _ m k A (target t) D.s D.a D.hU (lower_log hn) (2^(Frozen.digits n)) D.timeout))
    (show 0 ≤ (n:ℝ)+1 by positivity)).trans
  rw [mul_add,mul_add]
  refine add_le_add ?_ le_rfl
  exact (add_le_add (Raw.aliasMiss hn hR) (Raw.sampling hn hg hj hR)).trans (by norm_num)

#print axioms union_loss
#print axioms both_guards
end
end Stage50.Shared
