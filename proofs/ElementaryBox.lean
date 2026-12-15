import Interval
import Elementary
import Alternating
namespace Stage47
open Finset Stage46
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def bp (a : Box) : ℕ → Box
  | 0 => whole 1
  | n+1 => mul (bp a n) a
def within (a : Box) (l r : ℤ) := decide (l ≤ a.lo ∧ a.hi ≤ r)
theorem within_ok {a : Box} {l r : ℤ} {x : ℝ} (h : Holds a x)
    (e : (a.ok && within a l r) = true) : val l ≤ x ∧ x ≤ val r := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨u,v⟩ := h p
  obtain ⟨s,t⟩ := of_decide_eq_true (show decide (l ≤ a.lo ∧ a.hi ≤ r) = true from q)
  exact ⟨(leVal s).trans u,v.trans (leVal t)⟩

theorem bp_ok {a : Box} {x : ℝ} (h : Holds a x) (n : ℕ) : Holds (bp a n) (x^n) := by
  induction n with
  | zero => simpa [bp] using whole_ok 1
  | succ n ih => rw [bp,pow_succ]; exact mul_ok ih h

def expSmall (a : Box) :=
  guardBox (widen (total (fun j => scaleDown (bp a j) j.factorial) 26) 1000000)
    (a.ok && within a (-(D/2)) (D/2))

theorem small_ok {a : Box} {x : ℝ} (ha : Holds a x) : Holds (expSmall a) (Real.exp x) := by
  apply guard_ok
  intro e
  have h := within_ok ha e
  have hx : |x| ≤ 1/2 := by
    rw [abs_le]; norm_num [val,D] at h; constructor <;> linarith
  apply widen_ok (total_ok (g := fun j => x^j / j.factorial) 26
    (fun j _ => scale_ok (bp_ok ha j) j.factorial))
  exact (exponential_remainder x hx 26 (by decide)).trans (by norm_num [val,D,Nat.factorial])

def squares (a : Box) : ℕ → Box
  | 0 => a
  | n+1 => let v := squares a n; mul v v

theorem squares_ok {a : Box} {x : ℝ} (h : Holds a (Real.exp x)) (n : ℕ) :
    Holds (squares a n) (Real.exp (2^n*x)) := by
  induction n with
  | zero => simpa [squares] using h
  | succ n ih =>
    rw [squares,show (2:ℝ)^(n+1)*x=2^n*x+2^n*x by ring,Real.exp_add]
    exact mul_ok ih ih

def ex (a : Box) := squares (expSmall (scaleDown a 128)) 7
theorem ex_ok {a : Box} {x : ℝ} (h : Holds a x) : Holds (ex a) (Real.exp x) := by
  have k := squares_ok (small_ok (scale_ok h 128)) 7
  rw [show (2:ℝ)^7 * (x/↑(128:ℕ)) = x by norm_num; ring] at k
  exact k

def logSeries (a : Box) :=
  total (fun i => scaleDown (bp a (i+1)) (i+1)) 64
def logArg (a : Box) := divide (sub a (whole 1)) (add a (whole 1))
def ln (a : Box) :=
  let z := logArg a
  guardBox (widen (sub (logSeries z) (logSeries (neg z))) 2000000000000000000000)
    (a.ok && decide (0 < a.lo) && (z.ok && within z (-(D/2)) (D/2)))

theorem logSeries_ok {a : Box} {x : ℝ} (h : Holds a x) : Holds (logSeries a) (logPoly x 64) := by
  apply total_ok
  intro i _
  simpa using scale_ok (bp_ok h (i+1)) (i+1)

theorem ln_ok {a : Box} {x : ℝ} (ha : Holds a x) : Holds (ln a) (Real.log x) := by
  apply guard_ok
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨t,u⟩ := Bool.and_eq_true_iff.mp p
  have hp : (0:ℤ) < a.lo := of_decide_eq_true u
  have hx : 0 < x := (div_pos (by exact_mod_cast hp : (0:ℝ)<a.lo) dr).trans_le (ha t).1
  have ho : Holds (whole 1) 1 := by simpa using whole_ok 1
  let z := (x-1)/(x+1)
  have h : Holds (logArg a) z := divide_ok (sub_ok ha ho) (add_ok ha ho)
  have hz : |z| ≤ 1/2 := by
    have k := within_ok h q
    norm_num [val,D] at k
    rw [abs_le]; constructor <;> linarith
  have he : (1+z)/(1-z) = x := by
    have hne : 1-z ≠ 0 := by linarith [(abs_le.mp hz).2]
    apply (div_eq_iff hne).mpr
    unfold z
    field_simp
    <;> ring
  apply widen_ok (sub_ok (logSeries_ok h) (logSeries_ok (neg_ok h)))
  have ht := logarithm_remainder z hz 64
  rw [he] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz _) (by norm_num)).trans ?_)
  norm_num [val,D]

def atm (n : ℕ) :=
  widen (total (fun j => frac ((-1)^j) ((2*j+1 : ℕ) * (n:ℤ)^(2*j+1))) 100) 1
theorem atm_ok (n : ℕ) (h : 5 ≤ n) : Holds (atm n) (Real.arctan (n:ℝ)⁻¹) := by
  have hn : (5:ℝ) ≤ n := by exact_mod_cast h
  have hp : 0 < (n : ℝ) := by linarith
  have hi : (n:ℝ)⁻¹ ≤ 1/5 := by rw [← one_div]; gcongr
  have ht := atan_enclosure (n:ℝ)⁻¹ (by positivity) (by linarith)
  apply widen_ok (x := ∑ j ∈ range 100, (-1)^j * (n:ℝ)⁻¹^(2*j+1) / ↑(2*j+1 : ℕ))
  · apply total_ok
    intro j _
    have a := frac_ok ((-1)^j) ((2*j+1 : ℕ) * (n:ℤ)^(2*j+1))
    push_cast at a ⊢
    rw [inv_pow,← div_eq_mul_inv,div_div, mul_comm ((n:ℝ)^(2*j+1))]
    exact a
  · exact ht.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi 201)
      (by norm_num : (0:ℝ) ≤ 201)).trans (by norm_num [val,D]))

def piBox := sub (mul (whole 16) (atm 5)) (mul (whole 4) (atm 239))
theorem pi_ok : Holds piBox Real.pi := by
  rw [machin]
  simpa only [piBox,Int.cast_ofNat,Nat.cast_ofNat] using
    sub_ok (mul_ok (whole_ok 16) (atm_ok 5 (by decide))) (mul_ok (whole_ok 4) (atm_ok 239 (by decide)))

def trigPoly (a : Box) (d : ℕ) :=
  total (fun j => let i := 2*j+d; let b := scaleDown (bp a i) i.factorial
                  if j % 2 = 0 then b else neg b) 40
def smallTrig (a : Box) (d : ℕ) := guardBox (widen (trigPoly a d) 1) (a.ok && within a 0 (2*D))
theorem trig_ok {a : Box} {x : ℝ} (h : Holds a x) (d : ℕ) :
    Holds (trigPoly a d) (∑ j ∈ range 40, (-1)^j * trigTerm x d j) := by
  apply total_ok
  intro j _
  have e := scale_ok (bp_ok h (2*j+d)) (2*j+d).factorial
  dsimp only [trigTerm]
  split
  · rename_i hj
    rw [Even.neg_one_pow (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hj)),one_mul]
    exact e
  · rename_i hj
    have odd : Odd j := Nat.odd_iff.mpr (by omega)
    rw [odd.neg_one_pow,neg_one_mul]
    exact neg_ok e

theorem smallTrig_ok {a : Box} {x : ℝ} (h : Holds a x) :
    Holds (smallTrig a 0) (Real.cos x) ∧ Holds (smallTrig a 1) (Real.sin x) := by
  have aux (e : (a.ok && within a 0 (2*D)) = true) : 0 ≤ x ∧ x ≤ 2 := by
    have t := within_ok h e
    norm_num [val,D] at t
    exact t
  constructor
  · apply guard_ok
    intro e
    apply widen_ok (trig_ok h 0)
    exact (cos_enclosure x (aux e).1 (aux e).2).trans (by norm_num [val,D,Nat.factorial])
  · apply guard_ok
    intro e
    apply widen_ok (trig_ok h 1)
    exact (sin_enclosure x (aux e).1 (aux e).2).trans (by norm_num [val,D,Nat.factorial])

def twice (p : Box × Box) :=
  (sub (mul p.1 p.1) (mul p.2 p.2),mul (whole 2) (mul p.2 p.1))
def trig (a : Box) :=
  let b := scaleDown a 4
  twice (twice (smallTrig b 0, smallTrig b 1))
theorem twice_ok {p : Box × Box} {x : ℝ}
    (h : Holds p.1 (Real.cos x) ∧ Holds p.2 (Real.sin x)) :
    Holds (twice p).1 (Real.cos (2*x)) ∧ Holds (twice p).2 (Real.sin (2*x)) := by
  rw [Real.cos_two_mul',Real.sin_two_mul,sq,sq,mul_assoc]
  exact ⟨sub_ok (mul_ok h.1 h.1) (mul_ok h.2 h.2),
    mul_ok (by simpa using whole_ok 2) (mul_ok h.2 h.1)⟩
theorem trig_box_ok {a : Box} {x : ℝ} (h : Holds a x) :
    Holds (trig a).1 (Real.cos x) ∧ Holds (trig a).2 (Real.sin x) := by
  let b := scaleDown a 4
  have k := twice_ok (twice_ok (p := (smallTrig b 0,smallTrig b 1)) (smallTrig_ok (scale_ok h 4)))
  rw [show (2:ℝ)*(2*(x/↑(4:ℕ))) = x by push_cast; ring] at k
  exact k
#print axioms pi_ok
#print axioms ex_ok
#print axioms ln_ok
#print axioms trig_box_ok
end Stage47
