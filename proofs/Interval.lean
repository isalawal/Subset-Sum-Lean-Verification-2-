import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Stage47
open Finset
set_option maxHeartbeats 800000

def D : ℤ := 10000000000000000000000000000000000000000
theorem dpos : 0 < D := by decide
theorem dr : (0:ℝ) < D := by exact_mod_cast dpos

structure Box where
  lo : ℤ
  hi : ℤ
  ok : Bool := true
  deriving Repr

noncomputable def val (z : ℤ) := (z : ℝ) / D
/-- A rejected box conveys no information. Consumers must prove acceptance. -/
def Holds (a : Box) (x : ℝ) : Prop := a.ok = true → val a.lo ≤ x ∧ x ≤ val a.hi
def point (z : ℤ) : Box := ⟨z,z,true⟩
def whole (z : ℤ) := point (z*D)
def neg (a : Box) : Box := ⟨-a.hi,-a.lo,a.ok⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi,a.ok && b.ok⟩
def sub (a b : Box) := add a (neg b)
def widen (a : Box) (z : ℤ) : Box := ⟨a.lo-z,a.hi+z,a.ok⟩
def guardBox (a : Box) (p : Bool) : Box := ⟨a.lo,a.hi,p && a.ok⟩
def ab (a : Box) : Box :=
  ⟨max 0 (max a.lo (-a.hi)),max (-a.lo) a.hi,a.ok⟩

def up (a b : ℤ) := -((-a)/b)
def frac (a b : ℤ) : Box := ⟨a*D/b,up (a*D) b,decide (0 < b)⟩
def hull (a b : Box) : Box := ⟨min a.lo b.lo,max a.hi b.hi,a.ok && b.ok⟩
def corner (i j : ℤ) : Box := ⟨i*j/D,up (i*j) D,true⟩
def mul (a b : Box) : Box :=
  guardBox (hull (hull (corner a.lo b.lo) (corner a.lo b.hi))
    (hull (corner a.hi b.lo) (corner a.hi b.hi))) (a.ok && b.ok)
def invPos (a : Box) : Box := ⟨D*D/a.hi,up (D*D) a.lo,a.ok && decide (0 < a.lo)⟩
def inv (a : Box) := if a.hi < 0 then neg (invPos (neg a)) else invPos a
def divide (a b : Box) := mul a (inv b)
def scaleDown (a : Box) (n : ℕ) : Box :=
  ⟨a.lo/n,up a.hi n,a.ok && decide (0 < n)⟩
def total (f : ℕ → Box) : ℕ → Box
  | 0 => point 0
  | n+1 => add (total f n) (f n)

variable {a b : Box} {x y : ℝ}
theorem leVal {i j : ℤ} (h : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) dr.le
@[simp] theorem val_add (i j : ℤ) : val (i+j) = val i + val j := by simp [val,add_div]
@[simp] theorem val_neg (i : ℤ) : val (-i) = -val i := by simp [val,neg_div]
@[simp] theorem val_sub (i j : ℤ) : val (i-j) = val i - val j := by simp [val,sub_div]
@[simp] theorem val_zero : val 0 = 0 := by simp [val]
theorem point_ok (i : ℤ) : Holds (point i) (val i) := fun _ => ⟨le_rfl,le_rfl⟩
theorem whole_ok (i : ℤ) : Holds (whole i) i := by
  have h := point_ok (i*D)
  simpa [val,dr.ne',whole] using h
theorem neg_ok (h : Holds a x) : Holds (neg a) (-x) := by
  intro e
  simpa [neg] using And.intro (neg_le_neg (h e).2) (neg_le_neg (h e).1)
theorem add_ok (h : Holds a x) (k : Holds b y) : Holds (add a b) (x+y) := by
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  simpa only [add,val_add] using And.intro (add_le_add (h p).1 (k q).1) (add_le_add (h p).2 (k q).2)
theorem sub_ok (h : Holds a x) (k : Holds b y) : Holds (sub a b) (x-y) :=
  add_ok h (neg_ok k)
theorem widen_ok {i : ℤ} (h : Holds a x) (k : |y-x| ≤ val i) : Holds (widen a i) y := by
  intro e
  obtain ⟨l,r⟩ := h e
  obtain ⟨p,q⟩ := abs_le.mp k
  simp only [widen,val_add,val_sub]
  constructor <;> linarith
theorem guard_ok {p : Bool} (h : p = true → Holds a x) : Holds (guardBox a p) x := by
  intro e
  exact h (Bool.and_eq_true_iff.mp e).1 (Bool.and_eq_true_iff.mp e).2
theorem ab_ok (h : Holds a x) : Holds (ab a) |x| := by
  intro e
  obtain ⟨l,r⟩ := h e
  simp only [ab]
  constructor
  · rcases max_choice 0 (max a.lo (-a.hi)) with t|t
    · rw [t,val_zero]; exact abs_nonneg _
    rw [t]
    rcases max_choice a.lo (-a.hi) with u|u
    · rw [u]; exact l.trans (le_abs_self x)
    rw [u,val_neg]; exact (neg_le_neg r).trans (neg_le_abs x)
  · refine abs_le.mpr ⟨?_,r.trans (leVal (le_max_right _ _))⟩
    have u := leVal (le_max_left (-a.lo) a.hi)
    rw [val_neg] at u
    linarith

theorem rounded (i : ℤ) {j : ℤ} (p : 0 < j) :
    val (i/j) ≤ val i / j ∧ val i / j ≤ val (up i j) := by
  have t (m : ℤ) : val (m/j) ≤ val m / j := by
    have k : ((m/j : ℤ) : ℝ) * j ≤ m := by exact_mod_cast Int.ediv_mul_le m p.ne'
    unfold val
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by exact_mod_cast p : (0:ℝ)<j)).mpr k) dr.le
  refine ⟨t i,?_⟩
  simpa [up,neg_div] using neg_le_neg (t (-i))
theorem frac_ok (i j : ℤ) : Holds (frac i j) ((i:ℝ)/j) := by
  intro e
  have p : 0 < j := of_decide_eq_true e
  have t := rounded (i*D) p
  have v : val (i*D) = (i:ℝ) := by simp [val,dr.ne']
  rw [v] at t
  exact t
theorem scale_ok (h : Holds a x) (n : ℕ) : Holds (scaleDown a n) (x/n) := by
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  have hn : (0:ℤ) < n := by exact_mod_cast (of_decide_eq_true q : 0 < n)
  obtain ⟨l,r⟩ := h p
  have t := (rounded a.lo hn).1.trans (div_le_div_of_nonneg_right l (by positivity))
  have u := (div_le_div_of_nonneg_right r (by positivity)).trans (rounded a.hi hn).2
  exact_mod_cast And.intro t u

private theorem linear {A B : Box} {l r t u : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (a : Holds A (u*l)) (b : Holds B (u*r)) : Holds (hull A B) (u*t) := by
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  rcases le_total 0 u with h|h
  · exact ⟨(leVal (min_le_left _ _)).trans ((a p).1.trans (mul_le_mul_of_nonneg_left hl h)),
      (mul_le_mul_of_nonneg_left hr h).trans ((b q).2.trans (leVal (le_max_right _ _)))⟩
  · exact ⟨(leVal (min_le_right _ _)).trans ((b q).1.trans (mul_le_mul_of_nonpos_left hr h)),
      (mul_le_mul_of_nonpos_left hl h).trans ((a p).2.trans (leVal (le_max_left _ _)))⟩

theorem mul_ok (h : Holds a x) (k : Holds b y) : Holds (mul a b) (x*y) := by
  apply guard_ok
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  have aux (i j : ℤ) : Holds (corner i j) (val i * val j) := by
    intro _
    have eq : val i * val j = val (i*j)/D := by simp [val,div_mul_div_comm,div_div_eq_mul_div,div_div]
    rw [eq]; exact rounded _ dpos
  rw [mul_comm]
  refine linear (h p).1 (h p).2 ?_ ?_
  · rw [mul_comm]; exact linear (k q).1 (k q).2 (aux _ _) (aux _ _)
  · rw [mul_comm]; exact linear (k q).1 (k q).2 (aux _ _) (aux _ _)

theorem invPos_ok (h : Holds a x) : Holds (invPos a) x⁻¹ := by
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  have hl : 0 < a.lo := of_decide_eq_true q
  have hr : 0 < val a.lo := div_pos (by exact_mod_cast hl) dr
  obtain ⟨u,v⟩ := h p
  have hx := hr.trans_le u
  have hh : 0 < a.hi := by
    by_contra! hs
    have t := leVal hs
    rw [val_zero] at t
    linarith
  have aux (i : ℤ) : (val i)⁻¹ = val (D*D)/i := by simp [val,dr.ne']
  have s := (one_div_le_one_div_of_le hx v)
  have t := (one_div_le_one_div_of_le hr u)
  rw [one_div,one_div,aux a.hi] at s
  rw [one_div,one_div,aux a.lo] at t
  exact ⟨(rounded _ hh).1.trans s,t.trans (rounded _ hl).2⟩
theorem inv_ok (h : Holds a x) : Holds (inv a) x⁻¹ := by
  unfold inv
  split
  · simpa using neg_ok (invPos_ok (neg_ok h))
  exact invPos_ok h
theorem divide_ok (h : Holds a x) (k : Holds b y) : Holds (divide a b) (x/y) := by
  rw [div_eq_mul_inv]; exact mul_ok h (inv_ok k)

theorem total_ok {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ j < n, Holds (f j) (g j)) : Holds (total f n) (∑ j ∈ range n, g j) := by
  induction n with
  | zero => simp [total]; simpa using point_ok 0
  | succ n ih =>
    rw [total,sum_range_succ]
    exact add_ok (ih fun j hj => h _ (by omega)) (h _ (by omega))

#print axioms rounded
#print axioms add_ok
#print axioms sub_ok
#print axioms mul_ok
#print axioms divide_ok
#print axioms ab_ok
#print axioms widen_ok
#print axioms total_ok
end Stage47
