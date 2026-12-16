import Round50

/-! Gate the plan itself on both physical emission limits. An overrun then
causes a dishonest plan, including for unsampled cells. Bound the failure
by the sum of the three normalized first moments plus designated block
misses, evaluated before conditioning on any of these events. -/
namespace Stage50.Shared
open scoped Fin.NatCast
open Stage47 Stage48.Reduction Stage48.Retune Stage49.Sampling SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {P n g U J l : ℕ} [NeZero P] {c : Fin n → ℕ} {s : Fin J → Pattern}

structure Grid (P g U : ℕ) [NeZero P] (c : Fin n → ℕ) (s : Fin J → Pattern) where
  H : Fin J → ℕ
  B : Fin J → ℕ
  block : Fin n → Fin g
  hi : Fin U → Phase P n → Fin J → Pass g
  lo : Fin U → Phase P n → Fin J → Pass g
  f : Phase P n → Fin P → Fin J
  t : Phase P n → Fin P → Fin n → Pattern
  hb : ∀ j, 0 < B j
  hp : ∀ j, P ≤ H j * B j
  assign : ∀ x k, s (f x k) = pattern block (t x k)
  eval : ∀ x k i, |(t x k i).D - (scores (vector c x k i)).D| ≤ err ∧
      |(t x k i).A - (scores (vector c x k i)).A| ≤ err ∧
      |(t x k i).E - (scores (vector c x k i)).E| ≤ err

def emitted (N : ℕ) (u : Pass g) := ∑ d ∈ range N, ∏ b, (u d b).card

def cap (n : ℕ) := unitWeight ((time true + 20*eps)*n)

namespace Grid
variable (r : Grid P g U c s)
def allowed (u : Fin U) (x : Phase P n) :=
  ∀ j, emitted (r.H j) (r.hi u x j) ≤ cap n ∧ emitted (r.B j) (r.lo u x j) ≤ cap n

def plans (u : Fin U) (j : Fin J) : Plan P n (MatchIndex g) :=
  ⟨fun k i => k * (c i : Fin P),
   fun x => joined P (r.H j) (r.B j) (r.hi u x j) (r.lo u x j),
   fun x k => r.allowed u x ∧ r.f x k = j⟩

theorem reject (u : Fin U) (x : Phase P n) (ha : ¬r.allowed u x) :
    ¬Honest c x s (trials (r.plans u) x) := by
  intro hon
  obtain ⟨f,hf⟩ := hon.unique
  exact ha (((hf (f 0) 0).mpr rfl).1)

def uncovered (k : Fin P) (b : Fin g) (u : Fin U) (x : Phase P n) :=
  let j := r.f x k
  ¬ (shared (r.hi u x j) (r.lo u x j) (digits (r.B j) k) b).Nonempty

def load (j : Fin J) (u : Fin U) (x : Phase P n) : ℝ :=
  (emitted (r.H j) (r.hi u x j) : ℝ)/cap n +
  (emitted (r.B j) (r.lo u x j) : ℝ)/cap n +
  ((joined P (r.H j) (r.B j) (r.hi u x j) (r.lo u x j)).indices.card : ℝ)/
    ceiling true (s j) n

theorem load_nn (j : Fin J) (u : Fin U) (x : Phase P n) : 0 ≤ r.load j u x := by
  unfold load cap ceiling unitWeight
  positivity

theorem valid_grid (hn : 0 < n) (u : Fin U) (x : Phase P n)
    (h : ∀ j, r.load j u x ≤ 1) (hh : ∀ k b, ¬r.uncovered k b u x) :
    Honest c x s (trials (r.plans u) x) := by
  have hc : 0 < cap n := Real.exp_pos _
  have facts (j : Fin J) :
      emitted (r.H j) (r.hi u x j) ≤ cap n ∧
      emitted (r.B j) (r.lo u x j) ≤ cap n ∧
      (joined P (r.H j) (r.B j) (r.hi u x j) (r.lo u x j)).indices.card ≤
        ceiling true (s j) n := by
    have hw : 0 < ceiling true (s j) n := Real.exp_pos _
    have e := h j
    unfold load at e
    have a := div_nonneg (Nat.cast_nonneg (α:=ℝ) (emitted (r.H j) (r.hi u x j))) hc.le
    have b := div_nonneg (Nat.cast_nonneg (α:=ℝ) (emitted (r.B j) (r.lo u x j))) hc.le
    have d := div_nonneg (Nat.cast_nonneg (α:=ℝ)
      (joined P (r.H j) (r.B j) (r.hi u x j) (r.lo u x j)).indices.card) hw.le
    rw [←div_le_one hc,←div_le_one hc,←div_le_one hw]
    constructor
    · linarith only [b,d,e]
    constructor
    · linarith only [a,d,e]
    · linarith only [a,b,e]
  have ha : r.allowed u x := fun j => ⟨(facts j).1,(facts j).2.1⟩
  have e := joined_honest c x s r.H r.B (r.hi u x) (r.lo u x) (r.f x) (r.t x) r.block
    hn r.hb r.hp (r.assign x) (r.eval x) (fun j => (facts j).2.2)
    (fun k b => not_not.mp (hh k b))
  refine ⟨?_, ⟨r.f x, fun _ _ => and_iff_right ha⟩, fun _ => rfl⟩
  intro j
  exact ⟨(facts j).2.2, fun k hk => (e.good j).2 k hk.2⟩

/-- Markov applied jointly to normalized loads, avoiding any independence
claim for the lists, the match counts or the different designated tuples. -/
theorem point (hn : 0 < n) (u : Fin U) (x : Phase P n) :
    Law.indicator (¬Honest c x s (trials (r.plans u) x)) ≤
      (∑ k, ∑ b, Law.indicator (r.uncovered k b u x)) + ∑ j, r.load j u x := by
  have h₁ := sum_nonneg (s:=univ) (fun k _ => sum_nonneg (s:=univ)
    (fun b _ => Law.indicator_nonneg (r.uncovered k b u x)))
  have h₂ := sum_nonneg (s:=univ) (fun j _ => r.load_nn j u x)
  by_cases h : Honest c x s (trials (r.plans u) x)
  · simpa [Law.indicator,h] using add_nonneg h₁ h₂
  rw [Law.indicator,if_pos h]
  by_cases hm : ∀ j, r.load j u x ≤ 1
  · have hx : ¬∀ k b, ¬r.uncovered k b u x := fun e => h (r.valid_grid hn u x hm e)
    push_neg at hx
    obtain ⟨k,b,hb⟩ := hx
    apply le_add_of_le_of_nonneg _ h₂
    apply le_trans _ (single_le_sum (f:=fun i => ∑ j, Law.indicator (r.uncovered i j u x))
      (fun i _ => sum_nonneg (fun _ _ => Law.indicator_nonneg _)) (mem_univ k))
    apply le_trans _ (single_le_sum (f:=fun j => Law.indicator (r.uncovered k j u x))
      (fun _ _ => Law.indicator_nonneg _) (mem_univ b))
    simp [Law.indicator,hb]
  push_neg at hm
  obtain ⟨j,hj⟩ := hm
  exact le_add_of_nonneg_of_le h₁ (hj.le.trans (single_le_sum
    (f:=fun i => r.load i u x) (fun i _ => r.load_nn i u x) (mem_univ j)))

#print axioms reject
#print axioms valid_grid
#print axioms point
end Grid
end
end Stage50.Shared
