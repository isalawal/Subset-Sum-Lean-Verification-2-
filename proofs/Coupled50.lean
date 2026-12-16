import GuardedBank50
import Fit50
/-! Use the frozen physical work cutoff as the actual overflow predicate
in the experiment. Only the table construction hypotheses remain here. -/
namespace Stage50.Coupled
open Stage47 Stage48 Stage48.Reduction Stage49 Stage49.Randomness Stage49.Frozen
open Stage50.Shared Stage50.Cost SmallLayer.Cube SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {n b B m k g l : ℕ} {c : Fin n → ℕ}

structure Tables (F : Inputs c B m k g) (u : Ties n B) (A : Physical.Mask) (l : ℕ) : Prop where
  size : ∀ p [NeZero p], p ∈ highPrimes (2^(hlog n)) → (F u A p).J ≤ 2^(102*g)
  projection : ∀ p [NeZero p], p ∈ highPrimes (2^(hlog n)) →
    ∀ x k b, Realizes (F u A p).grid l x k b
  counts : ∀ p [NeZero p], p ∈ highPrimes (2^(hlog n)) →
    let R := F u A p
    letI : NeZero R.U := ⟨R.hU.ne'⟩
    ∀ j, (Grid.pairLaw p n R.U).ev (fun z => R.grid.load j z.1 z.2) ≤ 3*Grid.ratio n g

theorem charged [NeZero B] (t : ℕ) (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (hB : B ≤ 24*n) (hB' : 12*n ≤ B)
    (hv : ∀ i, c i ≤ 2^b) (ht : t ≤ 2^b)
    (hg : n ≤ g^2) (hg' : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (F : Inputs c B m k g) (hy : Yes c t)
    (h : ∀ u, Isolated c u t → ∀ A ∈ exactLayer (2*m) m,
      A ∉ Join.bad n m (weights c u) → ¬slow c u m k A → Tables F u A l) :
    risk c t (full t hn (atBudget t (build F))) ≤ 1/12 + 7/1024 := by
  apply ideal t hn hb hm hk hB hB' hv hg hg' hl _ hy
  intro u hi A ha hs he
  have d := h u hi A ha hs he
  refine ⟨fun p _ hp => d.size p hp,?_,guarded_bank hn hb hB hv ht hm hk ha (build F) u⟩
  intro p inst hp
  let R := F u A p
  letI : NeZero R.U := ⟨R.hU.ne'⟩
  have hn' := huge hn
  exact Grid.aggregate R.grid (by omega) (d.counts p hp)
    (fun x k b => marginal R.grid x k b (d.projection p hp x k b))

#print axioms charged
end
end Stage50.Coupled
