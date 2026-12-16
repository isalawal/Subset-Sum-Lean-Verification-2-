import Coverage50
import Ideal50

/-! Bridge from concrete block marginal identities, first moments and
uncapped work to the analytical leaf majority for the same plan family. -/
namespace Stage50.Shared
open Stage47 Stage48 Stage48.Reduction Stage48.Retune Stage49 Stage49.Checksum
open Stage49.Sampling Stage49.Randomness Stage49.Frozen
open SubsetSumTransfer SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {n m k B b g l U J P : ℕ} [NeZero P] {c : Fin n → ℕ} {s : Fin J → Pattern}

/-- A marginal per fixed phase and designated block. The same seed
may be used across all frequencies and even all designated blocks. -/
def Realizes (r : Grid P g U c s) (l : ℕ) (x : Phase P n) (k : Fin P) (b : Fin g) :=
  let I := fibres r.block b
  let y := r.t x k
  ∃ (a D N : ℕ) (hd : 0 < D) (z : Phase P n)
    (H L : Fin n → Option (Fin P) → ℝ),
    a ≤ D ∧ 13500000000000000000 ≤ I.card ∧ l ≤ I.card ∧
    (∀ i t, |H i t - high (vector c x k) i t/lambda₂| ≤ err) ∧
    (∀ i t, |L i t - low P n i t/lambda₂| ≤ err) ∧
    unitWeight (((a:ℝ)/D*(shape I y).D+4*eps)*I.card) ≤ N ∧
    circleMean (fun u => Law.indicator (r.uncovered k b u x)) =
      (Labels.bank (Labels.row a hd z I.toList) N).ev (fun ts =>
        Law.indicator (Labels.empty (Labels.accepted I y ((a:ℝ)/D) H L) ts))

theorem marginal (r : Grid P g U c s)
    (x : Phase P n) (k : Fin P) (b : Fin g) (h : Realizes r l x k b) :
    circleMean (fun u => Law.indicator (r.uncovered k b u x)) ≤ Grid.miss l := by
  obtain ⟨a,D,N,hd,z,H,L,ha,len,hl,hH,hL,hr,e⟩ := h
  rw [e]
  exact Labels.designated hd ha z (vector c x k) _ _ H L len hl
    (fun i => (r.eval x k i).1) (fun i => (r.eval x k i).2.1)
    (fun i => (r.eval x k i).2.2) hH hL hr

structure Setup (P g : ℕ) [NeZero P] (c : Fin n → ℕ) (m k : ℕ) (A : Physical.Mask) (T : ℕ) where
  J : ℕ
  U : ℕ
  s : Fin J → Pattern
  grid : Grid P g U c s
  hJ : 0 < J
  hU : 0 < U
  timeout : Fin U → Phase P n →
    Physical.Bank T (n+1) (n^12*rounds (Physical.instanceOf c P m k A)) → Prop

abbrev Inputs (c : Fin n → ℕ) (B m k g : ℕ) :=
  ∀ (u : Ties n B) (A : Physical.Mask) (P : ℕ) [NeZero P],
    Setup P g (encode c u) m k A (radix n B)

def build (F : Inputs c B m k g) : Family c B m k :=
  fun u A p _ =>
    let r := F u A p
    ⟨MatchIndex g,r.J,r.U,r.s,r.grid.plans,r.hJ,r.hU,r.timeout⟩

def prework (hn : 2^256 ≤ n) (F : Inputs c B m k g) (u : Ties n B) (A : Physical.Mask) (p : ℕ) :=
  if hz : p ≠ 0 then
    letI : NeZero p := ⟨hz⟩
    late (lower_log hn) (F u A p).timeout
  else 0

/-- All expectations are taken under the corresponding unconditioned
menus. In particular `load` is a first moment of normalized physical
entry counts plus all matches, with no conditioning on plan success. -/
structure Data (hn : 2^256 ≤ n) (F : Inputs c B m k g)
    (u : Ties n B) (A : Physical.Mask) (l : ℕ) : Prop where
  size : ∀ p [NeZero p], p ∈ highPrimes (2^(hlog n)) → (F u A p).J ≤ 2^(102*g)
  projection : ∀ p [NeZero p], p ∈ highPrimes (2^(hlog n)) →
    ∀ x k b, Realizes (F u A p).grid l x k b
  counts : ∀ p [NeZero p], p ∈ highPrimes (2^(hlog n)) →
    let R := F u A p
    letI : NeZero R.U := ⟨R.hU.ne'⟩
    ∀ j, (Grid.pairLaw p n R.U).ev (fun z => R.grid.load j z.1 z.2) ≤ 3*Grid.ratio n g
  work : (Law.uniform _ (primaries hn)).ev (prework hn F u A) ≤
    (n:ℝ)^200 * unitWeight (-98*(n:ℝ)/100000000)

theorem limits (hn : 2^256 ≤ n) (F : Inputs c B m k g) (u : Ties n B) (A : Physical.Mask)
    (h : Data hn F u A l) : Limits hn (build F) u A g l := by
  refine ⟨fun p _ hp => h.size p hp,?_,?_⟩
  · intro p inst hp
    let R := F u A p
    letI : NeZero R.U := ⟨R.hU.ne'⟩
    have hn' := huge hn
    exact Grid.aggregate R.grid (by omega) (h.counts p hp)
      (fun x k b => marginal R.grid x k b (h.projection p hp x k b))
  · have eq (p : ℕ) :
        workAt hn (build F) u A p = ((n:ℝ)+1)*prework hn F u A p := by
      by_cases h' : p = 0
      · simp [workAt,prework,h']
      simp only [workAt,prework,build,dif_pos h']
    apply le_trans _ (Raw.work hn)
    apply le_trans _ (mul_le_mul_of_nonneg_left h.work (by positivity : 0 ≤ (n:ℝ)+1))
    simp only [Law.uniform,eq,← mul_sum,mul_div_assoc,le_refl]

theorem assembled [NeZero B] (t : ℕ) (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (hB : B ≤ 24*n) (hB' : 12*n ≤ B)
    (hv : ∀ i, c i ≤ 2^b) (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (F : Inputs c B m k g) (hy : Yes c t)
    (h : ∀ u, Isolated c u t → ∀ A ∈ exactLayer (2*m) m,
      A ∉ Join.bad n m (weights c u) → ¬slow c u m k A → Data hn F u A l) :
    3/4 ≤ (full t hn (build F)).ev (fun y => Law.indicator (¬fail c t y)) := by
  exact majority t hn hb hm hk hB hB' hv hg hg' hl (build F) hy
    (fun u hi A ha hs he => limits hn F u A (h u hi A ha hs he))

#print axioms marginal
#print axioms limits
#print axioms assembled
end
end Stage50.Shared
