import Binomial49

namespace Stage49.Randomness
open Stage47
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n m k : ℕ}

theorem huge (hn : 2^256 ≤ n) : 1000000000000000 ≤ n := by
  exact le_trans (by decide : 1000000000000000 ≤ (2:ℕ)^256) hn

theorem growth_aux (hb : 1000000000000000 ≤ n) : n ≤ 2^(n/1000000000000) := by
  have h (j : ℕ) (hj : 80 ≤ j) : 1000000000000*(j+1) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  exact le_trans (by omega) (h (n/1000000000000) (by omega))

theorem growth (hn : 2^256 ≤ n) : n ≤ 2^(n/1000000000000) := growth_aux (huge hn)

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) lambda_pos.le

theorem lg_pow (x : ℝ) (i : ℕ) : lg (x^i) = i*lg x := by
  rw [lg,lg,Real.log_pow,mul_div_assoc]

theorem lg_two (i : ℕ) : lg (2^i) = i := by
  have h : lg 2 = 1 := div_self lambda_pos.ne'
  rw [lg_pow,h,mul_one]

theorem lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg (x*y) = lg x + lg y := by
  rw [lg,lg,lg,Real.log_mul hx.ne' hy.ne',add_div]

theorem lg_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lg (x/y) = lg x - lg y := by
  rw [lg,lg,lg,Real.log_div hx.ne' hy.ne',sub_div]

theorem binomial_logs (hk : k=5981*m/2000000) :
    let S := (m:ℝ)*lg (2000000/1994019) + k*lg (1994019/5981)
    lg (m.choose k) ≤ S ∧ S ≤ lg (m.choose k) + lg ((m:ℝ)+1) + 1 := by
  obtain ⟨hu,hl⟩ := sandwich hk
  have hc : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤m)
  have hn : k ≤ m := by omega
  have hu' : lg ((m.choose k:ℝ)*5981^k*1994019^(m-k)) ≤ lg (2000000^m) :=
    lg_mono (by positivity) (by unfold wt at hu; exact_mod_cast hu)
  have hl' : lg (2000000^m) ≤
      lg (((m:ℝ)+1)*2*((m.choose k:ℝ)*5981^k*1994019^(m-k))) :=
    lg_mono (by positivity) (by unfold wt at hl; exact_mod_cast hl)
  dsimp only
  have h : lg 2 = 1 := div_self lambda_pos.ne'
  rw [lg_inv (by norm_num) (by norm_num),lg_inv (by norm_num) (by norm_num)]
  rw [lg_mul (by positivity) (by positivity),
      lg_mul (by positivity) (by positivity)] at hl'
  rw [lg_mul (by positivity) (by positivity),
      lg_mul (by positivity) (by positivity),lg_pow,lg_pow,lg_pow,
      Nat.cast_sub hn] at hu' hl'
  constructor <;> linarith only [hu',hl',h]

theorem exponent_interval (hm : m=487*n/1000) (hk : k=5981*m/2000000) :
    let S := (m:ℝ)*lg (2000000/1994019) + k*lg (1994019/5981)
    28620457/1000000000*n-20 ≤ 2*S ∧ S+k ≤ 1576660232/100000000000*n := by
  dsimp only
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hm' : (1000:ℝ)*m ≤ 487*n := by exact_mod_cast (show 1000*m ≤ 487*n by omega)
  have hm'' : (487:ℝ)*n ≤ 1000*m+1000 := by exact_mod_cast (show 487*n ≤ 1000*m+1000 by omega)
  have hk' : (2000000:ℝ)*k ≤ 5981*m := by exact_mod_cast (show 2000000*k ≤ 5981*m by omega)
  have hk'' : (5981:ℝ)*m ≤ 2000000*k+2000000 := by
    exact_mod_cast (show 5981*m ≤ 2000000*k+2000000 by omega)
  obtain ⟨ha,hb,hc,hd⟩ := shift_logs
  constructor
  · linarith only [hm'',hk'',hn',
      mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg (α:=ℝ) k)]
  · linarith only [hm',hk',hn',
      mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem representation (hn : 2^256 ≤ n) (hm : m=487*n/1000) (hk : k=5981*m/2000000) :
    2^(286202*n/10000000) ≤ m.choose k ^ 2 := by
  let l := n/1000000000000
  let r := 286202*n/10000000
  have hb := huge hn
  have hw : m+1 ≤ 2^l := le_trans (by omega : m+1 ≤ n) (growth hn)
  have hg : lg ((m:ℝ)+1) ≤ l := by
    rw [← lg_two l]
    exact lg_mono (by positivity) (by exact_mod_cast hw)
  have hr : (1000000000:ℝ)*(r+2*(l:ℝ)+22) ≤ 28620457*n := by
    exact_mod_cast (show 1000000000*(r+2*l+22) ≤ 28620457*n by unfold r l; omega)
  have hpow : lg (2^r) ≤ lg ((m.choose k : ℝ)^2) := by
    rw [lg_two,lg_pow]
    push_cast
    linarith only [hr,hg,(binomial_logs hk).2,(exponent_interval hm hk).1]
  have hc : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤m)
  have he : (2:ℝ)^r ≤ (m.choose k : ℝ)^2 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    exact (div_le_div_iff_of_pos_right lambda_pos).mp hpow
  exact_mod_cast he

theorem signed_shift_bound (hm : m=487*n/1000) (hk : k=5981*m/2000000) :
    (m.choose k : ℝ)*2^k ≤ unitWeight (1576660232/100000000000*n) := by
  have hc : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤m)
  have hh : lg ((m.choose k:ℝ)*2^k) ≤ 1576660232/100000000000*n := by
    rw [lg_mul hc (by positivity),lg_two]
    exact (add_le_add (binomial_logs hk).1 (le_refl (k:ℝ))).trans (exponent_interval hm hk).2
  rw [unitWeight,← Real.log_le_iff_le_exp (by positivity),mul_comm lambda₂]
  exact (div_le_iff₀ lambda_pos).mp hh

#print axioms growth
#print axioms binomial_logs
#print axioms exponent_interval
#print axioms representation
#print axioms signed_shift_bound
end Stage49.Randomness
