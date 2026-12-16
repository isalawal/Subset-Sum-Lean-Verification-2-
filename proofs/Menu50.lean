import Combined50

/-! The adaptive high-level ideal law at frozen sizes. The terminal direct
set is specified extensionally, and the search event checks every allowable
rounding of the same estimated nominal rows. -/
namespace Stage50.Shared
open Stage47 Stage48 Stage48.Reduction Stage48.Retune Stage49 Stage49.Physical
open Stage49.Probe Stage49.Sampling Stage49.Randomness Stage49.Frozen
open SubsetSumTransfer SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {n m k B b g l : ℕ} {c : Fin n → ℕ}
abbrev Family (c : Fin n → ℕ) (B m k : ℕ) :=
  ∀ (u : Ties n B) (A : Physical.Mask) (P : ℕ) [NeZero P],
    Design P (encode c u) m k A (radix n B)

abbrev Leaf (n B : ℕ) := Sum (Finset (Finset (Fin n))) (Output n (radix n B))

def direct (c : Fin n → ℕ) (u : Ties n B) (t : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S => ∃ j : Fin (radix n B), weight (encode c u) S = target t j

theorem direct_exact (c : Fin n → ℕ) (u : Ties n B) (t : ℕ) :
    direct c u t = univ.filter (fun S => weight c S = t) := by
  ext S
  simp only [direct,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨j,hj⟩ => ((encoded c u t j S).mp hj).1,
    fun hs => ⟨⟨_,cost_lt u S⟩,(encoded _ _ _ _ _).mpr ⟨hs,rfl⟩⟩⟩

def fail (c : Fin n → ℕ) (t : ℕ) : Leaf n B → Prop
  | .inl S => ¬S.Nonempty
  | .inr y => unsafeRow c t y

def risk (c : Fin n → ℕ) (t : ℕ) (σ : Law (Leaf n B)) :=
  σ.ev (fun y => Law.indicator (fail c t y))

theorem risk_one (c : Fin n → ℕ) (t : ℕ) (σ : Law (Leaf n B)) :
    risk c t σ ≤ 1 := by
  apply le_trans _ (σ.const 1).le
  apply σ.mono
  intro y
  unfold Law.indicator
  split <;> norm_num

def onPrime (t : ℕ) (hn : 2^256 ≤ n) (d : Family c B m k)
    (u : Ties n B) (A : Physical.Mask) (p : ℕ) : Law (Leaf n B) :=
  if hz : p ≠ 0 then
    letI : NeZero p := ⟨hz⟩
    (search t hn (d u A p)).bind (fun y => Law.certain (.inr y))
  else Law.certain (.inl ∅)

def workAt (hn : 2^256 ≤ n) (d : Family c B m k)
    (u : Ties n B) (A : Physical.Mask) (p : ℕ) :=
  if hz : p ≠ 0 then
    letI : NeZero p := ⟨hz⟩
    ((n:ℝ)+1) * late (lower_log hn) (d u A p).timeout
  else 0

/-- The table budget is a seed and phase average, before any rank
conditioning. The work budget is averaged over the original prime law. -/
structure Limits (hn : 2^256 ≤ n) (d : Family c B m k)
    (u : Ties n B) (A : Physical.Mask) (g l : ℕ) : Prop where
  size : ∀ (P : ℕ) [NeZero P], P ∈ highPrimes (2^(hlog n)) →
    (d u A P).J ≤ 2^(102*g)
  tables : ∀ (P : ℕ) [NeZero P], P ∈ highPrimes (2^(hlog n)) →
    let D := d u A P
    dishonest (encode c u) D.s D.a ≤
      (P:ℝ)*g*Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2) +
      3*D.J*unitWeight (-6*(n:ℝ)/100000000+g+3)
  work : (Law.uniform _ (primaries hn)).ev (workAt hn d u A) ≤ 1/1024

theorem work_nonneg (hn : 2^256 ≤ n) (d : Family c B m k)
    (u : Ties n B) (A : Physical.Mask) (p : ℕ) :
    0 ≤ workAt hn d u A p := by
  unfold workAt
  split
  · apply mul_nonneg (by positivity)
    unfold late circleMean
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro z _
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro x _
    simp only [bankLaw,Law.uniform]
    exact div_nonneg (sum_nonneg (fun _ _ => Law.indicator_nonneg _)) (by positivity)
  · exact le_rfl

theorem over_primes (t : ℕ) (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (hB : B ≤ 24*n)
    (hv : ∀ i, c i ≤ 2^b) (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (d : Family c B m k) (u : Ties n B) (A : Physical.Mask)
    (hi : Isolated c u t) (ha : A ∈ exactLayer (2*m) m)
    (hs : A ∉ Join.bad n m (weights c u)) (lim : Limits hn d u A g l) :
    risk c t ((Law.uniform _ (primaries hn)).bind (onPrime t hn d u A)) ≤ 6/1024 := by
  let E := fun p => ¬Join.separate m k (weights c u) p
  let f := fun p => risk c t (onPrime t hn d u A p)
  have bound (p : ℕ) (hp : p ∈ highPrimes (2^(hlog n))) (he : ¬E p) :
      f p ≤ 4/1024 + workAt hn d u A p := by
    have hh := huge hn
    obtain ⟨h₀,h₁,_⟩ := primary hn hp
    have hz : p ≠ 0 := by omega
    letI : NeZero p := ⟨hz⟩
    have h₂ : p ≤ 2^n := h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h₃ : Join.separate m k (weights c u) p := not_not.mp he
    have main := both_guards t hn hB hm hk hi ha hp hs h₃ (d u A p) hg' (lim.size p hp)
    have tbl := table_budget hn (d u A p) hg hg' hl h₂ (lim.size p hp) (lim.tables p hp)
    simp only [f,onPrime,workAt,dif_pos hz]
    apply main.trans
    rw [mul_add,← add_assoc]
    exact add_le_add_right (le_trans (add_le_add_left tbl _) (by norm_num)) _
  let q := Law.uniform _ (primaries hn)
  have h := exception _ (primaries hn) E f (workAt hn d u A) (4/1024) (by norm_num)
      (fun p _ => risk_one c t _) (fun p _ => work_nonneg _ _ _ _ _) bound
  apply h.trans
  exact (add_le_add (add_le_add_right (primary_loss c u hn hb hm hk hB hv) _)
    lim.work).trans (by norm_num)

#print axioms direct_exact
#print axioms risk_one
#print axioms work_nonneg
#print axioms over_primes
end
end Stage50.Shared
