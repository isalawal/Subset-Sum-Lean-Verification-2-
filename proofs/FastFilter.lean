import FastFunctions
namespace Stage47.Fast
open Finset Stage46
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
def piI := widen (point 31415926535897932384626433832795028841971) 1000000
def L := widen (point 6931471805599453094172321214581765680755) 3000000000000000000000
theorem piI_ok : Holds piI Real.pi := (fits_ok pi_ok (by decide +kernel)).2
theorem L_ok : Holds L lambda₂ := (fits_ok lambda_ok (by decide +kernel)).2
def ftab (n ct st i : ℕ) :=
  let a := fastTrig (mul piI (frac (2*i) n))
  let b := tab ct st i
  fits a.1 b.1 && fits a.2 b.2
theorem ftab_ok {n ct st : ℕ} (hn : 0 < n) (h : AtAll n (ftab n ct st)) (i : ℕ) :
    Holds (tab ct st (i%n)).1 (Real.cos (node n i)) ∧
    Holds (tab ct st (i%n)).2 (Real.sin (node n i)) := by
  let j := i%n
  have a := mul_ok piI_ok (frac_ok (2*j) n)
  push_cast at a
  have e : Real.pi * (2*↑j/n) = node n j := by unfold node T; ring
  rw [e] at a
  have p := h (i%n) (Nat.mod_lt _ hn)
  simp only [ftab,Bool.and_eq_true] at p
  have t := fastTrig_ok a
  rw [node_period hn i,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]
  exact ⟨(fits_ok t.1 p.1).2,(fits_ok t.2 p.2).2⟩

def coefficientSum (a : List ℤ) (n ct st i : ℕ) (j : ℕ) :=
  let k := (j+1)*i%n
  entry a j * (↑(get ct k)-2*D) + entry a (j+16) * (↑(get st k)-2*D)
def fastPoly (a : List ℤ) (n ct st i : ℕ) :=
  let z := signedSum (coefficientSum a n ct st i) 16
  widen (Box.mk (z/coeffDen) (up z coeffDen) true) 32000000000000

def Small (a : List ℤ) := ∀ j < 32, |(entry a j:ℝ)/coeffDen| ≤ 1
theorem smallR : Small rCoeffs := by
  intro j hj
  have h : ∀ j : Fin 32, |entry rCoeffs j| ≤ coeffDen := by decide +kernel
  have ht : |(entry rCoeffs j:ℝ)| ≤ (coeffDen:ℝ) := by exact_mod_cast h ⟨j,hj⟩
  rw [abs_div,abs_of_pos (by norm_num [coeffDen] : (0:ℝ)<coeffDen)]
  exact div_le_one_of_le₀ ht (by norm_num [coeffDen])
theorem smallS : Small sCoeffs := by
  intro j hj
  have h : ∀ j : Fin 32, |entry sCoeffs j| ≤ coeffDen := by decide +kernel
  have ht : |(entry sCoeffs j:ℝ)| ≤ (coeffDen:ℝ) := by exact_mod_cast h ⟨j,hj⟩
  rw [abs_div,abs_of_pos (by norm_num [coeffDen] : (0:ℝ)<coeffDen)]
  exact div_le_one_of_le₀ ht (by norm_num [coeffDen])

theorem term_ok {t i : ℕ} {x : ℝ} {j : ℤ} (hj : |(j:ℝ)/coeffDen| ≤ 1)
    (h : Holds (guess t i (2*D) 1000000000000) x) :
    |(j:ℝ)/coeffDen*x-val (j*(↑(get t i)-2*D))/coeffDen| ≤ val 1000000000000 := by
  let k := (↑(get t i):ℤ)-2*D
  have l : |x-val k| ≤ val 1000000000000 := by
    obtain ⟨u,v⟩ := h rfl
    change val (k-1000000000000) ≤ x at u
    change x ≤ val (k+1000000000000) at v
    rw [val_sub] at u; rw [val_add] at v
    rw [abs_le]; constructor <;> linarith
  have eq : val (j*k) / coeffDen = (j:ℝ)/coeffDen * val k := by
    unfold val; push_cast; ring
  rw [eq,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hj).trans l

theorem poly_ok {a : List ℤ} (ha : Small a) {n ct st : ℕ} (hn : 0 < n)
    (h : AtAll n (ftab n ct st)) (i : ℕ) :
    Holds (fastPoly a n ct st i) (value a n i) := by
  let f := coefficientSum a n ct st i
  apply widen_ok (x := val (signedSum f 16)/coeffDen)
  · intro _; exact rounded _ (show 0 < coeffDen by decide)
  have vs (m : ℕ) : val (signedSum f m) = ∑ j ∈ range m, val (f j) := by
    induction m with
    | zero => simp [signedSum]
    | succ m ih => rw [signedSum,val_add,ih,sum_range_succ]
  unfold value trigR
  rw [vs,sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let r := val 1000000000000
  apply le_trans (b := ∑ _j ∈ range 16, (r+r))
  · apply sum_le_sum
    intro j hj
    have t := ftab_ok hn h ((j+1)*i)
    rw [show node n ((j+1)*i) = (↑j+1)*node n i by unfold node; push_cast; ring] at t
    have u := mem_range.mp hj
    simp only [f,coefficientSum,val_add,add_div,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (term_ok (ha j (by omega)) t.1)
      (term_ok (ha (j+16) (by omega)) t.2))
  · norm_num [r,val,D]
#print axioms ftab_ok
#print axioms poly_ok
end Stage47.Fast
