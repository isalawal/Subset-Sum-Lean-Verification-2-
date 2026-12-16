import Certificate
namespace Stage47
open Stage46 Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem sum_blocks (f : ℕ → ℝ) (m k : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range k, f (i*k+j)) = ∑ j ∈ range (m*k), f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]

theorem Verified.grouped {ct st c h P m r : ℕ} {g : ℤ} {k : Box}
    (t : Verified (m*r) ct st c h g k) (e : Case P (m*r) g)
    (out : ℕ → Box × Box) (b : Bool)
    (z : AtAll m (fun i => boundPair (block (elem ct c h g k) (i*r) r) (out i))) :
    Holds (widen (scaleDown (total (fun i => pick b (out i)) m) (m*r)) (163840*g)) (moment P b) := by
  apply t.mean_ok e b
  unfold avg
  rw [← sum_blocks]
  apply scale_ok
  apply total_ok
  intro i hi
  have d := z i hi
  change boundPair _ _ = true at d
  rw [boundPair,Bool.and_eq_true] at d
  have u : Holds (total (fun j => pick b (elem ct c h g k (i*r+j))) r)
      (∑ j ∈ range r, realWeight P b (node (m*r) (i*r+j))) := by
    apply total_ok
    intro j hj
    have h' := Nat.mul_le_mul_right r hi
    rw [Nat.succ_mul] at h'
    exact t.node_ok e _ (by omega) b
  cases b
  · exact (fits_ok u d.1).2
  · exact (fits_ok u d.2).2

theorem lower_log {x r : ℝ} {a b : Box} (hx : Holds a x) (hr : Holds b r)
    (h : below (ex (mul lambdab b)) a = true) : r < lg x := by
  have u := strict_ok (ex_ok (mul_ok lambda_ok hr)) hx h
  apply (lt_div_iff₀ lambda_pos).mpr
  rw [mul_comm]
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans u)).mpr u

theorem upper_log {x r : ℝ} {a b : Box} (hx : Holds a x) (hr : Holds b r)
    (h : below a (ex (mul lambdab b)) = true) (pos : 0 < a.lo) : lg x < r := by
  have u := strict_ok hx (ex_ok (mul_ok lambda_ok hr)) h
  have ok : a.ok = true := by simp [below] at h; exact h.1.1
  have hp : 0 < x := (div_pos (by exact_mod_cast pos : (0:ℝ)<a.lo) dr).trans_le (hx ok).1
  apply (div_lt_iff₀ lambda_pos).mpr
  rw [mul_comm]
  exact (Real.log_lt_iff_lt_exp hp).mpr u

theorem rho_lt : rhoC < rhoF := by norm_num [rhoC,rhoF]
#print axioms Verified.grouped
#print axioms upper_log
#print axioms lower_log
end Stage47
