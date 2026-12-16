import Bank50
/- Control work under the unconditional primary draw. Each row charges
unsuccessful pair comparisons and clipped secondary draws via the fixed
part of the budget, emitted records and all true (pre-correction) visits
via their exact counts. -/
namespace Stage50.Cost
open Finset Stage48 Stage49.Physical Stage49.Sampling
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {T C Q H L B : ℕ} {z : Problem}

def emitted (s : Side) (P : ℕ) (req : Row → ℤ) (d : Draw) :=
  ((s.rows P).filter fun a => d.2 < d.1 ∧ req a % (d.1:ℤ) = d.2).card

def rows (z : Problem) (P j : ℕ) (d : Draw) :=
  emitted z.ls P (fun a => (total z.w P a).2) d +
  emitted z.rs P (fun a => (runAt z P j).carry - (total z.w P a).2) d

def variableCost (z : Problem) (t : Fin T → ℤ) (P : ℕ) (c : Fin T × Fin C) (d : Draw) :=
  let u := {z with target := t c.1}
  rows u P c.2 d + (visits u P c.2 d.1 d.2).card

def factor (H B : ℕ) (z : Problem) :=
  2^H * (z.ls.cost + z.rs.cost) + z.ls.cost*z.rs.cost*(3*B)

theorem rows_le (z : Problem) {P : ℕ} (j p L : ℕ) (hp : 0 < P) :
    (∑ y ∈ range (2*2^L), rows z P j (p,y)) ≤ z.ls.cost + z.rs.cost := by
  simp only [rows,sum_add_distrib]
  exact Nat.add_le_add (records z.ls hp p _ _) (records z.rs hp p _ _)

theorem single (L j : ℕ) (hh : 20 ≤ H)
    (hs : ∀ i ∈ accounts z, (whole z.w i - z.target).natAbs < 2^B) :
    let R := highPrimes (2^H)
    let S := highPrimes (2^L)
    2^H*(∑ P ∈ R, ∑ p ∈ S, ∑ y ∈ range (2*2^L),
      (rows z P j (p,y)+(visits z P j p y).card)) ≤ S.card*(R.card*factor H B z) := by
  intro R S
  have row : (∑ P ∈ R, ∑ p ∈ S, ∑ y ∈ range (2*2^L), rows z P j (p,y)) ≤
      ∑ _ ∈ R, ∑ _ ∈ S, (z.ls.cost+z.rs.cost) :=
    sum_le_sum fun P hP => sum_le_sum fun p _ =>
      rows_le z j p L (mem_high.mp hP).1.pos
  simp only [sum_const,smul_eq_mul] at row
  simp only [sum_add_distrib,mul_add]
  refine (Nat.add_le_add (Nat.mul_le_mul_left (2^H) row)
    (visits_bound L j hh hs)).trans_eq ?_
  unfold factor R S
  ring

def spent (Q : ℕ) (z : Problem) (t : Fin T → ℤ) :=
  batch T C Q (variableCost z t)

theorem mean (hh : 20 ≤ H) (hl : 20 ≤ L) (t : Fin T → ℤ)
    (hs : ∀ j, ∀ i ∈ accounts z, (whole z.w i - t j).natAbs < 2^B) :
    let R := highPrimes (2^H)
    let G := banks T C L Q
    2^H*(2*2^L)*(∑ P ∈ R, ∑ b ∈ G, spent Q z t P b) ≤
      G.card*(T*C)*Q*(R.card*factor H B z) := by
  intro R G
  apply aggregate hl (variableCost z t) R
  exact fun j => single (z:={z with target:=t j.1}) L j.2 hh (hs j.1)

def overflow (Q : ℕ) (z : Problem) (t : Fin T → ℤ) (cut P : ℕ) (b : Bank T C Q) :=
  cut ≤ spent Q z t P b

theorem markov (hh : 20 ≤ H) (hl : 20 ≤ L) (t : Fin T → ℤ)
    (hs : ∀ j, ∀ i ∈ accounts z, (whole z.w i - t j).natAbs < 2^B)
    (cut : ℕ) :
    let R := highPrimes (2^H)
    let G := banks T C L Q
    2^H*(2*2^L)*cut*(∑ P ∈ R, (G.filter (overflow Q z t cut P)).card) ≤
      G.card*(T*C)*Q*(R.card*factor H B z) := by
  intro R G
  rw [Nat.mul_assoc (2^H*(2*2^L)),mul_sum R _ cut]
  apply le_trans _ (mean (C:=C) (Q:=Q) hh hl t hs)
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun P _ => ?_
  rw [Nat.mul_comm,←smul_eq_mul,←sum_const,sum_filter]
  apply sum_le_sum
  intro b _
  split
  · assumption
  · omega

theorem tail (hh : 20 ≤ H) (hl : 20 ≤ L) (t : Fin T → ℤ)
    (hs : ∀ j, ∀ i ∈ accounts z, (whole z.w i - t j).natAbs < 2^B)
    {cut copies : ℕ} (hcut : 0 < cut)
    (hbudget : 1024*copies*((T*C)*Q*factor H B z) ≤ 2^H*(2*2^L)*cut) :
    (copies:ℝ) * (Law.uniform _ (card_pos.mp (menu_pos hh))).ev (fun P =>
      (bankLaw T C Q hl).ev fun b => Law.indicator (overflow Q z t cut P b)) ≤ 1/1024 := by
  let R := highPrimes (2^H)
  let G := banks T C L Q
  let N := ∑ P ∈ R, (G.filter (overflow Q z t cut P)).card
  have hp : 0 < 2^H*(2*2^L)*cut := by positivity
  have he : 1024*copies*N ≤ G.card*R.card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ (markov (C:=C) (Q:=Q) hh hl t hs cut)).trans
    calc
      _ = 1024*copies*((T*C)*Q*factor H B z)*(G.card*R.card) := by unfold R G; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hbudget
  have hr : 0 < (R.card:ℝ) := by exact_mod_cast menu_pos hh
  have hg : 0 < (G.card:ℝ) := by exact_mod_cast banks_pos T C Q hl
  have hrow (P : ℕ) :
      (bankLaw T C Q hl).ev (fun b => Law.indicator (overflow Q z t cut P b)) =
      ((G.filter (overflow Q z t cut P)).card:ℝ) / G.card := by
    simp only [bankLaw,Law.uniform,Law.indicator,G,card_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  simp_rw [hrow]
  change (copies:ℝ) * ((∑ P ∈ R, ((G.filter (overflow Q z t cut P)).card:ℝ) / G.card) /
    R.card) ≤ _
  rw [←sum_div,←Nat.cast_sum,div_div,←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<1024)).mpr
  rw [one_mul,mul_comm _ (1024:ℝ),←mul_assoc]
  exact_mod_cast he

#print axioms rows_le
#print axioms single
#print axioms mean
#print axioms markov
#print axioms tail
end
end Stage50.Cost
