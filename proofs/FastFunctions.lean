import FastSeries
import Mathlib.Analysis.Calculus.MeanValue
namespace Stage47.Fast
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def bracket (f : ℕ → ℤ) (r : ℤ) (a : Box) :=
  Box.mk (f a.lo.toNat-r) (f a.hi.toNat+r) (a.ok && within a 0 (D/2))
theorem unpack {a : Box} {x : ℝ} (ha : Holds a x)
    (e : (a.ok && within a 0 (D/2)) = true) :
    val a.lo.toNat ≤ x ∧ x ≤ val a.hi.toNat ∧ val a.hi.toNat ≤ 1/2 := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  have l := ha p
  simp [within] at q
  rw [Int.toNat_of_nonneg q.1,Int.toNat_of_nonneg (show 0 ≤ a.hi from by
    by_contra! h
    have t : val a.hi < val 0 := div_lt_div_of_pos_right (by exact_mod_cast h : (a.hi:ℝ) < (↑(0:ℤ):ℝ)) dr
    exact (not_le.mpr t) ((leVal q.1).trans (l.1.trans l.2)))]
  exact ⟨l.1,l.2,(leVal q.2).trans (by norm_num [val,D])⟩

theorem bracket_ok {a : Box} {x : ℝ} (ha : Holds a x)
    (F : ℝ → ℝ) (f : ℕ → ℤ) (r : ℤ)
    (inc : ∀ s t : ℝ, s ≤ t → t ≤ 1/2 → F s ≤ F t)
    (h : ∀ i : ℕ, val i ≤ 1/2 → |F (val i)-val (f i)| ≤ val r) :
    Holds (bracket f r a) (F x) := by
  intro e
  obtain ⟨l,u,z⟩ := unpack ha e
  have hu := u.trans z
  have p := (abs_le.mp (h _ (l.trans hu))).1
  have q := (abs_le.mp (h _ z)).2
  simp only [bracket,val_sub,val_add]
  constructor
  · exact le_trans (by linarith only [p]) (inc _ _ l hu)
  · exact (inc _ _ u z).trans (by linarith only [q])

def logarithm (a : Box) :=
  let z := sub (whole 1) (invPos a)
  guardBox (bracket (fun i => logSum i) 2000000000000000000000 z)
    (a.ok && decide (0 < a.lo))
theorem logarithm_ok {a : Box} {x : ℝ} (h : Holds a x) : Holds (logarithm a) (Real.log x) := by
  apply guard_ok
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  have hl : 0 < a.lo := of_decide_eq_true q
  have hx : 0 < x := (div_pos (by exact_mod_cast hl : (0:ℝ)<a.lo) dr).trans_le (h p).1
  have hu : Holds (whole 1) 1 := by simpa using whole_ok 1
  have s := bracket_ok (sub_ok hu (invPos_ok h)) (fun y => -Real.log (1-y))
    (fun i => logSum i) 2000000000000000000000 (by
      intro s t hs ht
      exact neg_le_neg (Real.log_le_log (by linarith) (by linarith))) fast_log_error
  simpa [Real.log_inv] using s

def pow32 (a : Box) : Box :=
  ⟨a.lo^32/(D^31),up (a.hi^32) (D^31),a.ok && decide (0 ≤ a.lo)⟩
theorem pow32_ok {a : Box} {x : ℝ} (h : Holds a x) : Holds (pow32 a) (x^32) := by
  intro e
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  have hl : 0 ≤ a.lo := of_decide_eq_true q
  have u : 0 ≤ val a.lo := div_nonneg (by exact_mod_cast hl) dr.le
  have eq (i : ℤ) : val (i^32) / (↑(D^31:ℤ):ℝ) = val i ^ 32 := by
    unfold val; push_cast
    rw [div_div,← pow_succ',div_pow]
  have hp : 0 < D^31 := pow_pos dpos _
  have l := (rounded (a.lo^32) hp).1
  have r := (rounded (a.hi^32) hp).2
  rw [eq] at l r
  exact ⟨l.trans (pow_le_pow_left₀ u (h p).1 _),
    (pow_le_pow_left₀ (u.trans (h p).1) (h p).2 _).trans r⟩

def e8 := widen (point 29809579870417282747435920994528886737559679) 100000000000000000
def exponential (a : Box) := divide (pow32 (bracket (fun i => expSum i) 1000100
   (scaleDown (add a (whole 8)) 32))) e8
theorem e8_ok : Holds e8 (Real.exp 8) :=
  (fits_ok (ex_ok (by simpa using whole_ok 8 : Holds (whole 8) 8)) (by decide +kernel)).2
theorem exponential_ok {a : Box} {x : ℝ} (ha : Holds a x) :
    Holds (exponential a) (Real.exp x) := by
  have ht : Holds (whole 8) 8 := by simpa using whole_ok 8
  have t := bracket_ok (scale_ok (add_ok ha ht) 32) Real.exp (fun i => expSum i)
    1000100 (fun _ _ h _ => Real.exp_le_exp.mpr h) fast_exp_error
  have k := divide_ok (pow32_ok t) e8_ok
  rw [← Real.exp_nat_mul,← Real.exp_sub,show (↑(32:ℕ) : ℝ)*((x+8)/↑(32:ℕ))-8=x by
    push_cast; ring] at k
  exact k

def trigPoint (a : Box) (d : ℕ) :=
  guardBox (widen (point (sinSum a.lo.toNat d)) (41+(a.hi-a.lo))) (a.ok && within a 0 (2*D))

theorem trigPoint_ok {a : Box} {x : ℝ} (ha : Holds a x) {d : ℕ} (F : ℝ → ℝ)
    (diff : Differentiable ℝ F) (hb : ∀ z, ‖deriv F z‖ ≤ 1)
    (herr : ∀ i : ℕ, val i ≤ 2 → |F (val i)-val (sinSum i d)| ≤ val 41) :
    Holds (trigPoint a d) (F x) := by
  apply guard_ok
  intro e
  have h := (within_ok ha e).2.trans (show val (2*D) ≤ 2 by norm_num [val,D])
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
  have l := ha p
  simp [within] at q
  apply widen_ok (point_ok _)
  have t := herr a.lo.toNat (by rw [Int.toNat_of_nonneg q.1]; exact l.1.trans h)
  rw [Int.toNat_of_nonneg q.1] at t
  have s := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => diff z) (fun z _ => hb z) (Set.mem_univ (val a.lo)) (Set.mem_univ x)
  rw [Real.norm_eq_abs,one_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l.1)] at s
  rw [val_add,val_sub]
  exact (abs_sub_le _ _ _).trans ((add_le_add s t).trans (by linarith [l.2]))

def fastTrig (a : Box) :=
  let b := scaleDown a 4
  twice (twice (trigPoint b 0,trigPoint b 1))

theorem fastTrig_ok {a : Box} {x : ℝ} (h : Holds a x) :
    Holds (fastTrig a).1 (Real.cos x) ∧ Holds (fastTrig a).2 (Real.sin x) := by
  have H := scale_ok h 4
  have c := trigPoint_ok H Real.cos Real.differentiable_cos
    (fun z => by simpa [Real.deriv_cos] using Real.abs_sin_le_one z) cos_error
  have s := trigPoint_ok H Real.sin Real.differentiable_sin
    (fun z => by simpa [Real.deriv_sin] using Real.abs_cos_le_one z) sin_error
  let b := scaleDown a 4
  have t := twice_ok (twice_ok (p:=(trigPoint b 0,trigPoint b 1)) ⟨c,s⟩)
  rw [show (2:ℝ)*(2*(x/↑(4:ℕ))) = x by push_cast; ring] at t
  exact t
#print axioms fastTrig_ok
#print axioms exponential_ok
#print axioms logarithm_ok
end Stage47.Fast
