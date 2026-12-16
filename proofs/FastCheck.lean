import FastFilter
namespace Stage47.Fast
open Finset Stage46
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
def inputCheck (a : List ℤ) (n ct st f w z i : ℕ) :=
  let v := fastPoly a n ct st i
  let y := exponential (mul L v)
  fits y (raw f i) && fits (mul y (add v (whole 4))) (raw w i) &&
    fits (exponential (mul Stage47.Fast.L (mul κb v))) (raw z i)
theorem inputs_ok {n ct st f w z : ℕ} {a : List ℤ} (ha : Small a) (hn : 0 < n)
    (ht : AtAll n (ftab n ct st))
    (e : AtAll n (inputCheck a n ct st f w z)) : Samples a n f w z := by
  have v (i : ℕ) := poly_ok ha hn ht i
  have y (i : ℕ) := exponential_ok (mul_ok L_ok (v i))
  have eq (i : ℕ) (hi : i < n) := e i hi
  unfold inputCheck at eq
  simp only [Bool.and_eq_true] at eq
  constructor
  · intro i hi
    exact (fits_ok (y i) (eq i hi).1.1).2
  · intro i hi
    have h : Holds (whole 4) 4 := by simpa using whole_ok 4
    exact (fits_ok (mul_ok (y i) (add_ok (v i) h)) (eq i hi).1.2).2
  · intro i hi
    exact (fits_ok (exponential_ok (mul_ok L_ok (mul_ok κ_ok (v i)))) (eq i hi).2).2
variable {ct st c h n : ℕ} {k : Box} {g : ℤ}
theorem verify {f u r t v s : ℕ} (hn : 0 < n)
    (ht : AtAll n (ftab n ct st))
    (hr : AtAll n (inputCheck rCoeffs n ct st f u r))
    (hs : AtAll n (inputCheck sCoeffs n ct st t v s))
    (hc : AtAll n (corrCheck n f t u v c h))
    (hk : fits (normBox n r s g) k = true)
    (hb : below k (frac 596 1000) = true) : Verified n ct st c h g k := by
  have R := inputs_ok smallR hn ht hr
  have S := inputs_ok smallS hn ht hs
  have C0 (i : ℕ) : Holds (corr n f t i) (cAvg n i) :=
    corr_ok hn (f := wgt rCoeffs n) (g := wgt sCoeffs n) R.basic S.basic i
  have H0 (i : ℕ) : Holds (hBox n f t u v i) (hAvg n i) := by
    have eight : Holds (whole 8) 8 := by simpa using whole_ok 8
    exact sub_ok (add_ok (corr_ok hn (f := wg4 rCoeffs n) (g := wgt sCoeffs n) R.high S.basic i)
      (corr_ok hn (f := wgt rCoeffs n) (g := wg4 sCoeffs n) R.basic S.high i))
      (mul_ok eight (C0 i))
  constructor
  · intro i hi
    have a := (ftab_ok hn ht i).1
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

def bitlog (a : Box) := divide (logarithm a) L
theorem bitlog_ok {a : Box} {x : ℝ} (h : Holds a x) : Holds (bitlog a) (lg x) :=
  divide_ok (logarithm_ok h) L_ok
def outerBox (cosx C H K : Box) : Box × Box :=
  let y := divide H C
  let L := bitlog C
  let u := sub (add (mul (sub κb (whole 1)) y) L) K
  let w := add (sub (mul (sub (whole 2) κb) y) (mul (whole 2) L)) K
  let fac := add (whole 2) (mul (whole 2) cosx)
  (mul fac (exponential (mul Stage47.Fast.L (mul pb (sub Δb u)))),
   mul fac (exponential (mul Stage47.Fast.L (mul qb (sub (mul αb w) u)))))
def elem (ct c h : ℕ) (g : ℤ) (K : Box) (i : ℕ) :=
  outerBox (guess ct i (2*D) 1000000000000) (widen (cGuess c i) (256*g))
    (widen (hGuess h i) (2048*g)) K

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
  exact ⟨mul_ok f (exponential_ok (mul_ok L_ok (mul_ok p_ok (sub_ok delta_ok u)))),
    mul_ok f (exponential_ok (mul_ok L_ok (mul_ok q_ok (sub_ok (mul_ok alpha_ok v) u))))⟩

theorem node_sound (t : Verified n ct st c h g k) {P : ℕ} (e : Case P n g) (i : ℕ)
    (hi : i < n) (b : Bool) :
    Holds (pick b (elem ct c h g k i)) (realWeight P b (node n i)) := by
  have v := widen_ok (t.cval i hi) (e.gap (b := 256) (by simpa using c_strip (node n i)) (grid_c e.pos i))
  have u := widen_ok (t.hval i hi) (e.gap (b := 2048) (by simpa using h_strip (node n i)) (grid_h e.pos i))
  have H := outerBox_ok (t.table i hi) v u (t.norm P e)
  cases b
  · exact H.1
  · exact H.2

def oCheck (ct c h a b : ℕ) (k : Box) (i : ℕ) :=
  boundPair (elem ct c h 0 k i) (oGuess a i,oGuess b i)
theorem direct_compare {n ct st c h a b : ℕ} {k : Box}
    (t : Verified n ct st c h 0 k) (hn : 16 < n)
    (ht : AtAll n (oCheck ct c h a b k))
    (ha : checkEnd n a = true) (hb : checkEnd n b = true) : Good n := by
  have e : Case n n 0 := Or.inr ⟨rfl,hn,rfl⟩
  have f (d : Bool) : moment n d = avg n (fun i => realWeight n d (Stage46.node n i)) := by
    rw [moment,mean,if_neg (by omega),grid_eq _ _ (fun i => realWeight n d (Stage46.node n i))
      (fun j => weight_real e.valid d _),Complex.ofReal_re]
  have h₁ : Holds (checkMean n a) (moment n false) := by
    rw [f]; apply scale_ok; apply total_ok
    intro i hi
    have hv := ht i hi
    rw [oCheck,boundPair,Bool.and_eq_true] at hv
    exact (fits_ok (node_sound t e i hi false) hv.1).2
  have h₂ : Holds (checkMean n b) (moment n true) := by
    rw [f]; apply scale_ok; apply total_ok
    intro i hi
    have hv := ht i hi
    rw [oCheck,boundPair,Bool.and_eq_true] at hv
    exact (fits_ok (node_sound t e i hi true) hv.2).2
  rw [checkEnd,Bool.and_eq_true,decide_eq_true_eq] at ha hb
  exact ⟨upper_log h₁ ρc_ok ha.1 ha.2,upper_log h₂ ρc_ok hb.1 hb.2⟩


#print axioms inputs_ok
#print axioms verify
#print axioms outerBox_ok
#print axioms direct_compare
end Stage47.Fast
