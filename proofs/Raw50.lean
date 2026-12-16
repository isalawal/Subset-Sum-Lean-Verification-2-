import Loss49

namespace Stage50.Raw
open Stage47 Stage49.Randomness
set_option maxHeartbeats 2200000
variable {n g b m k T J P l : ℕ}

theorem probes (hn : 2^256 ≤ n) : n+1 ≤ 2^(n/100000000) := by
  have hh := huge hn
  have h := growth hn
  have hc : 2^(n/1000000000000+1) ≤ (2:ℕ)^(n/100000000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hc
  omega

theorem budget {A q : ℕ} (hn : 2^256 ≤ n) (ha : 1024*A ≤ 2^q) :
    1024*((n+1)*A) ≤ 2^(n/100000000+q) := by
  rw [Nat.mul_left_comm, pow_add]
  exact Nat.mul_le_mul (probes hn) ha

theorem aliasMiss (hn : 2^256 ≤ n) (hT : T ≤ 25*n^2) :
    ((n:ℝ)+1)*((T:ℝ)*2^n / 2^(n^6)) ≤ 1/1024 := by
  have hh := huge hn
  have ht := Nat.mul_le_mul_right n hh
  rw [← pow_two] at ht
  have h6 : n^2 ≤ n^6 := Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide)
  have h := Nat.mul_le_mul_right (2^n) (budget hn (target_budget hn hT))
  rw [← pow_add] at h
  have hw := h.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ n^6 by omega))
  rw [← mul_div_assoc, ← mul_assoc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul,mul_comm, mul_assoc]
  simp only [Nat.mul_assoc] at hw
  exact_mod_cast hw

theorem work (hn : 2^256 ≤ n) :
    ((n:ℝ)+1)*((n:ℝ)^200 * unitWeight (-98*(n:ℝ)/100000000)) ≤ 1/1024 := by
  have h : (100000000:ℝ)*((n/100000000:ℕ):ℝ) ≤ n :=
    by exact_mod_cast Nat.mul_div_le n 100000000
  rw [← mul_assoc]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using
    bit_loss (budget hn (work_budget hn)) (e := -98*(n:ℝ)/100000000)
      (by push_cast; linarith only [h,Nat.cast_nonneg (α:=ℝ) n])

theorem coverage (hn : 2^256 ≤ n) (hg : n ≤ g^2) (hj : (g-1)^2 < n)
    (hl : g-1 ≤ 2*l) (hp : P ≤ 2^n) :
    ((n:ℝ)+1)*((P:ℝ)*g * Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2)) ≤ 1/1024 := by
  have hh := huge hn
  have hs := small_g hn hj
  have ha : g ≤ 2^n :=
    (show g ≤ n by omega).trans ((growth hn).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb : 1024*((n+1)*(P*g)) ≤ 2^(4*n) := by
    have hw := Nat.mul_le_mul_left (2^10) (Nat.mul_le_mul (probes hn) (Nat.mul_le_mul hp ha))
    rw [← pow_add,← pow_add,← pow_add] at hw
    exact hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hr : (8:ℝ)*n ≤ unitWeight (3*(l:ℝ)/100000000) := by
    apply le_trans (show (8:ℝ)*n ≤ 2^(3*l/100000000) by exact_mod_cast coverage_budget hn hg hl)
    rw [← exp_bits,unitWeight]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ lambda_pos.le
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_le (3*l) 100000000
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_succ, ← Nat.cast_mul]
  apply exp_loss hb
  push_cast
  have hu := mul_le_mul_of_nonneg_right (show lambda₂ ≤ 1 by linarith [lambda_bounds.2])
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [hu,hr]

theorem count (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) (hJ : J ≤ 2^(102*g)) :
    ((n:ℝ)+1)*(3*(J:ℝ)*unitWeight (-6*(n:ℝ)/100000000+g+3)) ≤ 1/1024 := by
  have hs := small_g hn hg
  have hh := huge hn
  have h : (100000000:ℝ)*(2*((n/100000000:ℕ):ℝ)+g+3) ≤ 6*n :=
    by exact_mod_cast (show 100000000*(2*(n/100000000)+g+3) ≤ 6*n by omega)
  rw [← mul_assoc]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    bit_loss (budget hn (count_budget hn hg hJ)) (e := -6*(n:ℝ)/100000000+g+3)
      (by push_cast; linarith only [h])

theorem sampling (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) (hJ : J ≤ 2^(102*g))
    (hT : T ≤ 25*n^2) :
    ((n:ℝ)+1)*(256*(T:ℝ)*(J:ℝ)^3*unitWeight (2-19/2000000*n)) ≤ 1/1024 := by
  have hh := huge hn
  have h : (2000000:ℝ)*(((3*(n/100000000):ℕ):ℝ)+2) ≤ 19*n :=
    by exact_mod_cast (show 2000000*(3*(n/100000000)+2) ≤ 19*n by omega)
  push_cast at h
  rw [← mul_assoc]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow] using
    bit_loss (budget hn (sampling_budget hn hg hJ hT)) (e := 2-19/2000000*n)
      (by push_cast; linarith only [h])

#print axioms probes
#print axioms budget
#print axioms aliasMiss
#print axioms work
#print axioms coverage
#print axioms count
#print axioms sampling
end Stage50.Raw
