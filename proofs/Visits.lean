import Rows

/-! Charge visits before corrected lookup, without conditioning on a good
primary or charging the (possibly huge) exact-integer interval. -/
namespace Stage49.Physical
open Stage48 Stage48.Frontier SmallLayer.Cube Finset SubsetSumAudit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev Pair := Index × Index
def Problem.ls (z : Problem) : Side := ⟨z.w,z.A,z.left,z.coreB,z.k⟩
def Problem.rs (z : Problem) : Side := ⟨z.w,z.coreB,z.right,z.A,z.k⟩
def accounts (z : Problem) : Finset Pair := z.ls.indices ×ˢ z.rs.indices
def whole (w : ℕ → ℤ) (i : Pair) := integer w i.1 + integer w i.2

def runAt (z : Problem) (P j : ℕ) := slot {z with P:=P} z.target j
def charged (z : Problem) (P : ℕ) (i : Pair) :=
  whole z.w i ≠ z.target ∧ whole z.w i % (P:ℤ) = z.target % (P:ℤ)
def bill (z : Problem) (P : ℕ) := (accounts z).filter (charged z P)
def visits (z : Problem) (P j p y : ℕ) :=
  ((z.ls.rows P) ×ˢ (z.rs.rows P)).filter (fun a =>
    Visit (runAt z P j) p y (total z.w P a.1) (total z.w P a.2))
def pairOf (P : ℕ) (i : Pair) := (raw P i.1,raw P i.2)

variable {z : Problem} {P H L j p y B : ℕ}

theorem charge {i : Pair} (h : Visit (runAt z P j) p y
    (total z.w P (raw P i.1)) (total z.w P (raw P i.2))) : charged z P i := by
  obtain ⟨_,_,_,hb,he⟩ := h
  refine ⟨he,?_⟩
  have hh : whole z.w i % (P:ℤ) =
      (total z.w P (raw P i.1) + total z.w P (raw P i.2)).2 % (P:ℤ) :=
    (raw_mod z.w P i.1).add (raw_mod z.w P i.2)
  rw [hh,hb]
  exact (Int.add_mul_emod_self_left _ _ _).trans (Int.emod_emod _ _)

theorem visits_le (z : Problem) (hp : 0 < P) (j p y : ℕ) :
    (visits z P j p y).card ≤
      ((bill z P).filter (fun i => (total z.w P (raw P i.1)).2 % (p:ℤ) = y)).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := pairOf P))
  rintro ⟨a,b⟩ h
  obtain ⟨hr,hv⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  obtain ⟨i,hi,ha⟩ := mem_image.mp (raw_covers _ hp ha)
  obtain ⟨k,hk,hb⟩ := mem_image.mp (raw_covers _ hp hb)
  change raw P i = a at ha
  change raw P k = b at hb
  subst a b
  exact mem_image.mpr ⟨(i,k),mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hk⟩,charge hv⟩,hv.2.1⟩,rfl⟩

theorem per_prime (z : Problem) (hp : 0 < P) (j p D : ℕ) :
    (∑ y ∈ range D, (visits z P j p y).card) ≤ (bill z P).card := by
  apply (sum_le_sum (fun y _ => visits_le z hp j p y)).trans
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ bill z P, 1 := by
      apply sum_le_sum
      intro i _
      rw [← card_filter]
      apply card_le_one.mpr
      intro a ha b hb
      exact_mod_cast ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    _ = _ := by simp

theorem bills (hh : 20 ≤ H)
    (hs : ∀ i ∈ accounts z, (whole z.w i - z.target).natAbs < 2^B) :
    let R := highPrimes (2^H)
    2^H * (∑ P ∈ R, (bill z P).card) ≤
      z.ls.cost * z.rs.cost * (3*B*R.card) := by
  intro R
  unfold bill
  simp only [card_filter]
  rw [sum_comm,mul_sum]
  have hc : (accounts z).card ≤ z.ls.cost * z.rs.cost := by
    rw [accounts,card_product]
    exact Nat.mul_le_mul (cost_bound _) (cost_bound _)
  calc
    _ ≤ ∑ _ ∈ accounts z, 3*B*R.card := by
      apply sum_le_sum
      intro i hi
      rw [← card_filter]
      by_cases he : whole z.w i = z.target
      · simp [charged,he]
      apply le_trans _ (dyadic_collision hh _ _ he (hs i hi))
      exact Nat.mul_le_mul_left _ (card_le_card (fun P hP =>
        mem_filter.mpr ⟨(mem_filter.mp hP).1,(mem_filter.mp hP).2.2⟩))
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

/-- Divide by #primary × #secondary × 2·2^L to obtain the unconditional
work expectation for one carry and one trial. Both uncorrectable visits
and repeated discoveries are included. -/
theorem visits_bound (L j : ℕ) (hh : 20 ≤ H)
    (hs : ∀ i ∈ accounts z, (whole z.w i - z.target).natAbs < 2^B) :
    let R := highPrimes (2^H)
    let S := highPrimes (2^L)
    2^H * (∑ P ∈ R, ∑ p ∈ S, ∑ y ∈ range (2*2^L), (visits z P j p y).card) ≤
      S.card * (z.ls.cost * z.rs.cost * (3*B*R.card)) := by
  intro R S
  rw [sum_comm]
  apply le_trans _ (Nat.mul_le_mul_left S.card (bills hh hs))
  rw [← mul_left_comm,← smul_eq_mul S.card,← sum_const (s:=S)]
  refine Nat.mul_le_mul_left _ (sum_le_sum ?_)
  exact fun p _ => sum_le_sum (fun P hP => per_prime z (mem_high.mp hP).1.pos j p _)

#print axioms charge
#print axioms visits_le
#print axioms per_prime
#print axioms bills
#print axioms visits_bound
end
end Stage49.Physical
