import Round50
import Raw50

/-! Freeze the symmetric parameters for one primary prime. Keep the cost of
the alias work cap explicit here. It only has to be small on average over
the primary primes, not conditional on successful separation. -/
namespace Stage50.Shared
open Stage47 Stage48 Stage48.Reduction Stage48.Retune Stage49 Stage49.Physical
open Stage49.Probe Stage49.Sampling Stage49.Randomness Stage49.Frozen
open SubsetSumTransfer SmallLayer.Cube Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {P n m k B g : ℕ} [NeZero P]

/-- Data needed before the first phase, for a given cut, ties and prime.
The plan type is finite-seeded, with no assumption about honesty. -/
structure Design (P : ℕ) [NeZero P] (c : Fin n → ℕ) (m k : ℕ) (A : Physical.Mask) (T : ℕ) where
  M : Type
  J : ℕ
  U : ℕ
  s : Fin J → Pattern
  a : Fin U → Fin J → Plan P n M
  hJ : 0 < J
  hU : 0 < U
  timeout : Fin U → Phase P n → Bank T (n+1) (n^12*rounds (instanceOf c P m k A)) → Prop

variable {A : Physical.Mask} {c : Fin n → ℕ} {u : Fin n → Fin B}

def search (t : ℕ) (hn : 2^256 ≤ n)
    (D : Design P (encode c u) m k A (radix n B)) :=
  experiment (run (encode c u) m k A (target t) D.s D.a D.hU (lower_log hn)
    (2^(Frozen.digits n)) D.timeout)

theorem guarded (t : ℕ)
    (hn : 2^256 ≤ n) (hB : B ≤ 24*n)
    (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (hi : Isolated c u t) (ha : A ∈ exactLayer (2*m) m)
    (hp : P ∈ highPrimes (2^(hlog n)))
    (hs : A ∉ Join.bad n m (instanceOf (encode c u) P m k A).w)
    (hd : Join.separate m k (instanceOf (encode c u) P m k A).w P)
    (D : Design P (encode c u) m k A (radix n B))
    (hg : (g-1)^2 < n) (hj : D.J ≤ 2^(102*g)) :
    (search t hn D).ev (fun y => Law.indicator (missed c t y)) ≤
      2/1024 + ((n:ℝ)+1)*(dishonest (encode c u) D.s D.a + late (lower_log hn) D.timeout) := by
  have hR : radix n B ≤ 25*n^2 := by
    have hh := huge hn
    unfold radix
    nlinarith
  have e := ready (z:=instanceOf (encode c u) P m k A) hn hm hk ha hp hs hd
  obtain ⟨hP,_,hp⟩ := primary hn hp
  unfold search
  apply (joint_failure _ _ _ (by omega : 2 ≤ P) hi _).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (cost _ m k (target t) e D.s D.a D.hJ D.hU hP hp (samples n) D.timeout)
      (early _ m k A (target t) D.s D.a D.hU (lower_log hn) (2^(Frozen.digits n)) D.timeout))
    (show 0 ≤ (n:ℝ)+1 by positivity)).trans
  rw [mul_add,mul_add]
  refine add_le_add ?_ le_rfl
  exact (add_le_add (Raw.aliasMiss hn hR) (Raw.sampling hn hg hj hR)).trans (by norm_num)

theorem table_budget (hn : 2^256 ≤ n) (D : Design P (encode c u) m k A (radix n B))
    {l : ℕ} (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (hp : P ≤ 2^n) (hj : D.J ≤ 2^(102*g))
    (h : dishonest (encode c u) D.s D.a ≤
      (P:ℝ)*g*Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2) +
      3*D.J*unitWeight (-6*(n:ℝ)/100000000+g+3)) :
    ((n:ℝ)+1)*dishonest (encode c u) D.s D.a ≤ 2/1024 := by
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+1)).trans
  rw [mul_add]
  exact (add_le_add (Raw.coverage hn hg hg' hl hp) (Raw.count hn hg' hj)).trans (by norm_num)

#print axioms guarded
#print axioms table_budget
end
end Stage50.Shared
