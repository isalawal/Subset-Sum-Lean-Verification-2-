import Guard49

namespace Stage49.Randomness
open Stage47
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
variable {n g b m k T J P l : ℕ}

theorem exp_loss {A q : ℕ} {e : ℝ} (h : 1024*A ≤ 2^q) (he : e ≤ -(lambda₂*q)) :
    (A:ℝ)*Real.exp e ≤ 1/1024 := by
  apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Nat.cast_nonneg _))
  rw [Real.exp_neg,exp_bits,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm,one_mul]
  exact_mod_cast h

theorem bit_loss {A q : ℕ} {e : ℝ} (h : 1024*A ≤ 2^q) (he : (q:ℝ) ≤ -e) :
    (A:ℝ)*unitWeight e ≤ 1/1024 := by
  apply exp_loss h
  have hh := mul_le_mul_of_nonneg_left he lambda_pos.le
  linarith only [hh]

theorem split_loss (hn : 2^256 ≤ n) : (2:ℝ)/n^2 ≤ 1/1024 := by
  have h : 2048 ≤ n := by have hh := huge hn; omega
  have hh : 2048 ≤ (n:ℝ)^2 := by
    exact_mod_cast h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)

theorem sparse_loss (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) :
    (((2*m).choose (4*k):ℝ) * 2^(8*k) * 3 * ((b:ℝ)+10*n)) /
      2^(515766*n/1000000) ≤ 1/1024 := by
  have hs := sparse_budget hn hb hm hk
  have h := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hs
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast h

theorem alias_loss (hn : 2^256 ≤ n) (hT : T ≤ 25*n^2) :
    ((T:ℝ)*2^n) / 2^(n^6) ≤ 1/1024 := by
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast alias_budget hn hT

theorem work_loss (hn : 2^256 ≤ n) :
    (n:ℝ)^200 * unitWeight (-98*(n:ℝ)/100000000) ≤ 1/1024 := by
  have h : (100000000:ℝ)*((n/100000000:ℕ):ℝ) ≤ n :=
    by exact_mod_cast Nat.mul_div_le n 100000000
  simpa only [Nat.cast_pow] using
    bit_loss (work_budget hn) (e := -98*(n:ℝ)/100000000)
      (by linarith only [h,Nat.cast_nonneg (α:=ℝ) n])

theorem coverage_loss (hn : 2^256 ≤ n) (hg : n ≤ g^2) (hj : (g-1)^2 < n)
    (hl : g-1 ≤ 2*l) (hp : P ≤ 2^n) :
    (P:ℝ)*g * Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2) ≤ 1/1024 := by
  have hh := huge hn
  have hs := small_g hn hj
  have ha : g ≤ 2^n :=
    (show g ≤ n by omega).trans ((growth hn).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb : 1024*(P*g) ≤ 2^(4*n) := by
    have hw := Nat.mul_le_mul_left (2^10) (Nat.mul_le_mul hp ha)
    rw [← pow_add,← pow_add] at hw
    exact hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hr : (8:ℝ)*n ≤ unitWeight (3*(l:ℝ)/100000000) := by
    apply le_trans (show (8:ℝ)*n ≤ 2^(3*l/100000000) by exact_mod_cast coverage_budget hn hg hl)
    rw [← exp_bits,unitWeight]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ lambda_pos.le
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_le (3*l) 100000000
  rw [← Nat.cast_mul]
  apply exp_loss hb
  push_cast
  have hu := mul_le_mul_of_nonneg_right (show lambda₂ ≤ 1 by linarith [lambda_bounds.2])
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [hu,hr]

theorem count_loss (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) (hJ : J ≤ 2^(102*g)) :
    3*(J:ℝ)*unitWeight (-6*(n:ℝ)/100000000+g+3) ≤ 1/1024 := by
  have hs := small_g hn hg
  have hh := huge hn
  have h : (100000000:ℝ)*(((n/100000000:ℕ):ℝ)+g+3) ≤ 6*n :=
    by exact_mod_cast (show 100000000*(n/100000000+g+3) ≤ 6*n by omega)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    bit_loss (count_budget hn hg hJ) (e := -6*(n:ℝ)/100000000+g+3)
      (by linarith only [h])

theorem sampling_loss (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) (hJ : J ≤ 2^(102*g))
    (hT : T ≤ 25*n^2) :
    256*(T:ℝ)*(J:ℝ)^3*unitWeight (2-19/2000000*n) ≤ 1/1024 := by
  have hh := huge hn
  have h : (2000000:ℝ)*(((2*(n/100000000):ℕ):ℝ)+2) ≤ 19*n :=
    by exact_mod_cast (show 2000000*(2*(n/100000000)+2) ≤ 19*n by omega)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
    bit_loss (sampling_budget hn hg hJ hT) (e := 2-19/2000000*n)
      (by linarith only [h])

/-- These are upper bounds on individual event masses. Applying them to
    one common distribution requires only a union inequality, never
    conditional independence of the eight events. -/
theorem total_loss (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (hg : n ≤ g^2) (hj : (g-1)^2 < n) (hl : g-1 ≤ 2*l)
    (hp : P ≤ 2^n) (hJ : J ≤ 2^(102*g)) (hT : T ≤ 25*n^2) :
    1/12 + (2:ℝ)/n^2 +
    (((2*m).choose (4*k):ℝ) * 2^(8*k) * 3 * ((b:ℝ)+10*n)) / 2^(515766*n/1000000) +
    ((T:ℝ)*2^n) / 2^(n^6) +
    (n:ℝ)^200 * unitWeight (-98*(n:ℝ)/100000000) +
    (P:ℝ)*g * Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2) +
    3*(J:ℝ)*unitWeight (-6*(n:ℝ)/100000000+g+3) +
    256*(T:ℝ)*(J:ℝ)^3*unitWeight (2-19/2000000*n) + 1/1024 < 1/10 := by
  linarith only [split_loss hn,sparse_loss hn hb hm hk,alias_loss hn hT,work_loss hn,
    coverage_loss hn hg hj hl hp,count_loss hn hj hJ,sampling_loss hn hj hJ hT]

#print axioms coverage_loss
#print axioms total_loss
end Stage49.Randomness
