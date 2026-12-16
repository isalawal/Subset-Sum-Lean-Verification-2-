import Moments
namespace Stage47
open Stage46 Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem bitlog_ok {a : Box} {x : ℝ} (h : Holds a x) : Holds (bitlog a) (lg x) :=
  divide_ok (ln_ok h) lambda_ok

theorem outerBox_ok {a c h k : Box} {x y z w : ℝ} (ha : Holds a x)
    (hc : Holds c y) (hh : Holds h z) (hk : Holds k w) :
    Holds (outerBox a c h k).1 (formula false x y z w) ∧
    Holds (outerBox a c h k).2 (formula true x y z w) := by
  have one : Holds (whole 1) 1 := by simpa using whole_ok 1
  have two : Holds (whole 2) 2 := by simpa using whole_ok 2
  have r := divide_ok hh hc
  have l := bitlog_ok hc
  have u := sub_ok (add_ok (mul_ok (sub_ok κ_ok one) r) l) hk
  have v := add_ok (sub_ok (mul_ok (sub_ok two κ_ok) r) (mul_ok two l)) hk
  have f := add_ok two (mul_ok two ha)
  exact ⟨mul_ok f (ex_ok (mul_ok lambda_ok (mul_ok p_ok (sub_ok delta_ok u)))),
    mul_ok f (ex_ok (mul_ok lambda_ok (mul_ok q_ok (sub_ok (mul_ok alpha_ok v) u))))⟩

variable {P n : ℕ} {g : ℤ}
theorem Case.valid (e : Case P n g) : P=0 ∨ 16 < P := by
  unfold Case Large at e; omega
theorem z_ok {a : List ℤ} {z : ℕ} (e : Case P n g) (h : env a Real.cosh < 4)
    (t : ∀ i < n, Holds (raw z i) (unitWeight (κ * value a n i))) :
    Holds (widen (zBox n z) (32*g)) (Z P a) := by
  apply widen_ok (scale_ok (total_ok n t) n)
  exact e.gap (b := 32) (by simpa using z_strip a h) (grid_normal n a)

structure Verified (n ct st c h : ℕ) (g : ℤ) (k : Box) : Prop where
  table : ∀ i < n, Holds (guess ct i (2*D) 1000000000000) (Real.cos (node n i))
  cval : ∀ i < n, Holds (cGuess c i) (cAvg n i)
  hval : ∀ i < n, Holds (hGuess h i) (hAvg n i)
  norm : ∀ P, Case P n g → Holds k (K P)
  safe : k.ok = true ∧ val k.hi ≤ 596/1000

variable {ct st c h : ℕ} {k : Box}
theorem verify {f u r t v s : ℕ} (hn : 0 < n)
    (ht : AtAll n (tabCheck n ct st))
    (hr : AtAll n (inputCheck rCoeffs n ct st f u r))
    (hs : AtAll n (inputCheck sCoeffs n ct st t v s))
    (hc : AtAll n (corrCheck n f t u v c h))
    (hk : fits (normBox n r s g) k = true)
    (hb : below k (frac 596 1000) = true) : Verified n ct st c h g k := by
  have R := inputs_ok hn ht hr
  have S := inputs_ok hn ht hs
  have C0 (i : ℕ) : Holds (corr n f t i) (cAvg n i) :=
    corr_ok hn (f := wgt rCoeffs n) (g := wgt sCoeffs n) R.basic S.basic i
  have H0 (i : ℕ) : Holds (hBox n f t u v i) (hAvg n i) := by
    have eight : Holds (whole 8) 8 := by simpa using whole_ok 8
    exact sub_ok (add_ok (corr_ok hn (f := wg4 rCoeffs n) (g := wgt sCoeffs n) R.high S.basic i)
      (corr_ok hn (f := wgt rCoeffs n) (g := wg4 sCoeffs n) R.basic S.high i))
      (mul_ok eight (C0 i))
  constructor
  · intro i hi
    have a := (tab_ok hn ht i).1
    rw [Nat.mod_eq_of_lt hi] at a
    exact a
  · intro i hi
    have a := hc i hi
    rw [corrCheck,Bool.and_eq_true] at a
    exact (fits_ok (C0 i) a.1).2
  · intro i hi
    have a := hc i hi
    rw [corrCheck,Bool.and_eq_true] at a
    exact (fits_ok (H0 i) a.2).2
  · intro P e
    have x := z_ok (a := rCoeffs) e (by linarith [normR]) R.norm
    have y := z_ok (a := sCoeffs) e (by linarith [normS]) S.norm
    exact (fits_ok (add_ok (bitlog_ok x) (bitlog_ok y)) hk).2
  · simp [below] at hb
    have x := (frac_ok 596 1000 hb.1.2).1
    have y := (leVal hb.2.le).trans x
    exact ⟨hb.1.1,by simpa using y⟩

def pick {α : Type} (b : Bool) (p : α × α) := if b then p.2 else p.1
theorem Verified.node_ok (t : Verified n ct st c h g k) (e : Case P n g) (i : ℕ)
    (hi : i < n) (b : Bool) :
    Holds (pick b (elem ct c h g k i)) (realWeight P b (node n i)) := by
  have v := widen_ok (t.cval i hi) (e.gap (b := 256) (by simpa using c_strip (node n i)) (grid_c e.pos i))
  have u := widen_ok (t.hval i hi) (e.gap (b := 2048) (by simpa using h_strip (node n i)) (grid_h e.pos i))
  have H := outerBox_ok (t.table i hi) v u (t.norm P e)
  cases b
  · exact H.1
  · exact H.2

theorem Verified.mean_ok (t : Verified n ct st c h g k) (e : Case P n g) (b : Bool)
    {v : Box} (hv : Holds v (avg n (fun i => realWeight P b (node n i)))) :
    Holds (widen v (163840*g)) (moment P b) := by
  have s := weight_strip e.valid ((t.norm P e t.safe.1).2.trans t.safe.2) b
  apply widen_ok hv
  exact e.gap (b := 163840) (by simpa using s) (grid_eq _ _ _ (fun j => weight_real e.valid b _))

theorem Verified.direct (t : Verified n ct st c h 0 k) (hn : 16 < n) (b : Bool) :
    Holds (scaleDown (total (fun i => pick b (elem ct c h 0 k i)) n) n) (moment n b) := by
  have e : Case n n 0 := Or.inr ⟨rfl,hn,rfl⟩
  have eq : moment n b = avg n (fun i => realWeight n b (node n i)) := by
    rw [moment,mean,if_neg (by omega),grid_eq _ _ (fun i => realWeight n b (node n i))
      (fun j => weight_real e.valid b _),Complex.ofReal_re]
  rw [eq]
  exact scale_ok (total_ok n (fun i hi => t.node_ok e i hi b)) n
#print axioms verify
#print axioms Verified.node_ok
#print axioms Verified.mean_ok
#print axioms Verified.direct
end Stage47
