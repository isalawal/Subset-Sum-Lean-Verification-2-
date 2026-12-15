import Outer
import Mathlib.Tactic.LinearCombination
import ElementaryBox

namespace Stage47
open Stage46 Finset Complex
set_option maxHeartbeats 1200000
def rCoeffs : List ℤ := [-21906005, -57136765, 2029217, 3551486, -29980185, -20394946, 12081306, -4071583, -3584483, -660591, -397568, 735657, 755777, -395701, 11408, 118944, 91094482, 978939, 47965898, -34814355, -7188544, 4893526, 1238565, -11736225, -1523226, -2207372, 278004, 168841, -661187, -334316, 232815, -7321]
def sCoeffs : List ℤ := [-20768810, 61179054, 2610896, 833729, -22022497, 21035204, 20472932, 2052141, -4696229, -1896746, 2939626, 690519, -355518, -299964, -5183, 129567, 96406193, 1400760, 38659280, 31952202, -7687640, -961920, -2874402, 10172019, -1842775, -3534599, -1090244, 275432, 606609, -344306, -147865, -5656]

abbrev coeffDen : ℤ := 100000000
def entry (a : List ℤ) (j : ℕ) := a[j]?.getD 0
noncomputable def co (a : List ℤ) (off : ℕ) : Coefs :=
  fun j => (entry a (j.val + off) : ℝ) / coeffDen
noncomputable def trigR (a : List ℤ) (x : ℝ) :=
  ∑ j ∈ range 16,
    ((entry a j : ℝ) / coeffDen * Real.cos (((j:ℝ)+1)*x) +
    (entry a (j+16) : ℝ) / coeffDen * Real.sin (((j:ℝ)+1)*x))
noncomputable def waveR (a : List ℤ) := poly (co a 0) (co a 16)
theorem coe_trig (a : List ℤ) (x : ℝ) :
    (trigR a x : ℂ) = waveR a x := by
  unfold trigR waveR poly co
  rw [← Fin.sum_univ_eq_sum_range]
  push_cast
  simp

theorem shift_trig (a : List ℤ) (x : ℝ) :
    trigR a (x+T) = trigR a x := by
  apply ofReal_injective
  rw [coe_trig,coe_trig,ofReal_add]
  exact poly_period _ _ _

theorem node_add (n i j : ℕ) : node n (i+j) = node n i + node n j := by
  unfold node; push_cast; ring

theorem node_period {n : ℕ} (hn : 0 < n) (j : ℕ) :
    node n j = node n (j%n) + (j/n : ℕ)*T := by
  have e : (↑(j%n):ℝ) + (n:ℝ)*(↑(j/n):ℝ) = (j:ℝ) := by exact_mod_cast Nat.mod_add_div j n
  unfold node
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [← e]
  field_simp [hn'] <;> ring

def angle (n i : ℕ) := mul piBox (frac (2*i) n)
def table (n i : ℕ) := trig (angle n (i%n))
theorem angle_ok (n i : ℕ) : Holds (angle n i) (node n i) := by
  have h := mul_ok pi_ok (frac_ok (2*i) n)
  push_cast at h
  unfold node T
  rw [show (2:ℝ)*Real.pi*i/n = Real.pi*(2*i/n) by ring]
  exact h

theorem table_ok {n : ℕ} (hn : 0 < n) (i : ℕ) :
    Holds (table n i).1 (Real.cos (node n i)) ∧
    Holds (table n i).2 (Real.sin (node n i)) := by
  rw [node_period hn i,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]
  exact trig_box_ok (angle_ok n (i%n))

def sample (a : List ℤ) (n i : ℕ) : Box :=
  total (fun j =>
    let t := table n ((j+1)*i)
    add (mul (frac (entry a j) coeffDen) t.1)
        (mul (frac (entry a (j+16)) coeffDen) t.2)) 16

theorem sample_ok (a : List ℤ) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    Holds (sample a n i) (trigR a (node n i)) := by
  apply total_ok
  intro j _
  have t := table_ok hn ((j+1)*i)
  have e : node n ((j+1)*i) = (↑j+1)*node n i := by unfold node; push_cast; ring
  rw [e] at t
  exact add_ok (mul_ok (frac_ok _ _) t.1) (mul_ok (frac_ok _ _) t.2)

def ratio (z : ℤ) (n : ℤ := 10000000000) := frac z n
noncomputable def κ : ℝ := 103462910 / 100000000
noncomputable def p : ℝ := 846825883 / 100000000
noncomputable def q : ℝ := 827946618 / 100000000
noncomputable def τ : ℝ := 4873405528 / 10000000000
noncomputable def η : ℝ := 5159974155 / 10000000000
noncomputable def Δ := η - τ
noncomputable def α := Δ / (2*τ-η)
noncomputable def lambda₂ := Real.log 2
noncomputable def rhoC : ℝ := 5159949155 / 10000000000
noncomputable def rhoF : ℝ := 5159959155 / 10000000000

def κb := frac 103462910 coeffDen
def pb := frac 846825883 coeffDen
def qb := frac 827946618 coeffDen
def Δb := ratio 286568627
def αb := frac 286568627 4586836901
def lambdab := ln (whole 2)
def ρcb := ratio 5159949155
def ρfb := ratio 5159959155
theorem κ_ok : Holds κb κ := by simpa [κ,κb,coeffDen] using frac_ok 103462910 coeffDen
theorem p_ok : Holds pb p := by simpa [p,pb,coeffDen] using frac_ok 846825883 coeffDen
theorem q_ok : Holds qb q := by simpa [q,qb,coeffDen] using frac_ok 827946618 coeffDen
theorem delta_ok : Holds Δb Δ := by
  have t : Δ = (↑(286568627:ℤ) : ℝ)/↑(10000000000:ℤ) := by norm_num [Δ,η,τ]
  rw [t]; exact frac_ok _ _
theorem alpha_ok : Holds αb α := by
  have t : α = (↑(286568627:ℤ) : ℝ)/↑(4586836901:ℤ) := by norm_num [α,Δ,η,τ]
  rw [t]; exact frac_ok _ _
theorem lambda_ok : Holds lambdab lambda₂ := ln_ok (by simpa using whole_ok 2)
theorem ρc_ok : Holds ρcb rhoC := by simpa [rhoC,ρcb,ratio] using frac_ok 5159949155 10000000000
theorem ρf_ok : Holds ρfb rhoF := by simpa [rhoF,ρfb,ratio] using frac_ok 5159959155 10000000000

#print axioms coe_trig
#print axioms sample_ok
#print axioms alpha_ok
end Stage47
