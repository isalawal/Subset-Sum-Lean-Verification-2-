import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Selective source port of the historical exact arithmetic and real
risk ledger, without unrelated log interval/binomial representation proof
dependencies. All parameters and cutoffs retained. The real definitions
below are definitionally identical to Stage47.Frozen.lambda₂ and
Stage47.Inputs.unitWeight. We only need log 2 < 1, not its tight enclosure.
Historical source pin: 97054c8ccbd21584f3567816dd6089648c9afffa.
Stage49/randomness/proof/Rates49.lean  f977d9ec211a8f3718828808fcddf1941d4b8784
Stage49/randomness/proof/Guard49.lean  fcd253d855d12797b3df1f2a44787e332dcf4617
Stage49/randomness/proof/Loss49.lean  8b4794a822d4057a8441afe35fc1b317634c36b4
Stage50/coordinator/proof/Raw50.lean  9c33141d5ab150a72487bc4b3ed39967f71da184
-/
namespace Stage51.Probability.LossBudget
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
noncomputable def lambda₂ := Real.log 2
noncomputable def unitWeight (x : ℝ) := Real.exp (lambda₂*x)
theorem lambda_pos : 0 < lambda₂ := Real.log_pos (by norm_num)
theorem lambda_lt_one : lambda₂ < 1 := by
  unfold lambda₂
  have h := Real.log_lt_sub_one_of_pos (x := (2:ℝ)) (by norm_num) (by norm_num)
  linarith
theorem exp_bits (n : ℕ) : Real.exp (lambda₂*n) = 2^n := by
  rw [mul_comm,Real.exp_nat_mul,lambda₂,Real.exp_log (by norm_num)]
variable {n g b m k T J P l : ℕ}

theorem huge (hn : 2^256 ≤ n) : 1000000000000000 ≤ n := by
  exact le_trans (by decide : 1000000000000000 ≤ (2:ℕ)^256) hn

theorem growth_aux (hb : 1000000000000000 ≤ n) : n ≤ 2^(n/1000000000000) := by
  have h (j : ℕ) (hj : 80 ≤ j) : 1000000000000*(j+1) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  exact le_trans (by omega) (h (n/1000000000000) (by omega))

theorem growth (hn : 2^256 ≤ n) : n ≤ 2^(n/1000000000000) := growth_aux (huge hn)


/-- An intentionally elementary sparse-family bound. The integer tilt 1:128
    leaves 0.45n bits of reserve, including transformed bit length. -/
theorem sparse_tilt (d i : ℕ) (h : i ≤ d) :
    d.choose i ≤ 2^(d/88+617+7*i) := by
  have ht : d.choose i*128^(d-i) ≤ 129^d := by
    have hh : (1+128:ℕ)^d = _ := add_pow 1 128 d
    have hs := Finset.single_le_sum (f:=fun j => (1:ℕ)^j * 128^(d-j) * d.choose j)
      (fun j _ => Nat.zero_le _) (show i ∈ range (d+1) from mem_range.mpr (by omega))
    simp only [Nat.cast_id] at hh
    rw [← hh] at hs
    simpa only [one_pow,one_mul,Nat.mul_comm _ (d.choose i)] using hs
  have hp : (129:ℕ)^d ≤ 2^((d/88+1)*(1+7*88)) := by
    calc
      _ ≤ 129^(88*(d/88+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (129^88)^(d/88+1) := pow_mul ..
      _ ≤ (2^(1+7*88))^(d/88+1) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul, Nat.mul_comm (1+7*88)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 128^(d-i) by positivity)
  refine (ht.trans hp).trans ?_
  rw [show (128:ℕ) = 2^7 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sparse_budget (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) :
    2^(45*n/100) * (1024*((2*m).choose (4*k) * 2^(8*k) * 3 * (b+10*n))) ≤
        2^(515766*n/1000000) := by
  have h0 := huge hn
  have hn' : n ≤ 2^(n/100000000) :=
    (growth hn).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : b+10*n ≤ 2^(n/100000000+4) := by rw [pow_add]; omega
  have ha := sparse_tilt (2*m) (4*k) (by omega)
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (2^(8*k)) ha)
    (show 3 ≤ 2^2 by decide)) hs
  have hf := Nat.mul_le_mul_left (2^(45*n/100)) (Nat.mul_le_mul_left (2^10) ht)
  simp only [← Nat.pow_add] at hf
  exact hf.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem big_g (hn : 2^256 ≤ n) (hg : n ≤ g^2) : 10^37 ≤ g := by
  by_contra! h
  exact (by decide : ¬ (2:ℕ)^256 ≤ (10^37)^2) <|
    hn.trans (hg.trans (Nat.pow_le_pow_left h.le 2))

theorem small_g (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) :
    10^14*g ≤ n := by
  have hh : 10^36 ≤ n := le_trans (by decide) hn
  by_cases h : 10^15 ≤ g-1
  · have ht := Nat.mul_le_mul_right (g-1) h
    rw [pow_two] at hg
    omega
  · omega

theorem chebyshev_budget (hn : 2^256 ≤ n) (hg : n ≤ g^2) (hl : g-1 ≤ 2*l) :
    6*15^2*10^16 ≤ l := by
  have h := big_g hn hg
  omega

theorem coverage_budget (hn : 2^256 ≤ n) (hg : n ≤ g^2) (hl : g-1 ≤ 2*l) :
    8*n ≤ 2^(3*l/100000000) := by
  have hs := big_g hn hg
  have h := growth_aux (n:=g) (by omega)
  have ht := Nat.mul_le_mul_left (2^3) (hg.trans (Nat.pow_le_pow_left h 2))
  rw [← pow_mul, ← pow_add] at ht
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem count_budget (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) (hJ : J ≤ 2^(102*g)) :
    1024*(3*J) ≤ 2^(n/100000000) := by
  have hs := small_g hn hg
  have hh := huge hn
  rw [← mul_assoc]
  have h := Nat.mul_le_mul (show 1024*3 ≤ (2:ℕ)^12 by decide) hJ
  rw [← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem target_budget (hn : 2^256 ≤ n) (hT : T ≤ 25*n^2) :
    1024*T ≤ 2^(n/100000000) := by
  have hh := huge hn
  have h := Nat.mul_le_mul (show 1024*25 ≤ (2:ℕ)^15 by decide)
    (Nat.pow_le_pow_left (growth hn) 2)
  rw [← pow_mul, ← pow_add] at h
  apply le_trans (Nat.mul_le_mul_left 1024 hT)
  rw [← mul_assoc]
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem alias_budget (hn : 2^256 ≤ n) (hT : T ≤ 25*n^2) :
    1024*(T*2^n) ≤ 2^(n^6) := by
  have hh := huge hn
  rw [← mul_assoc]
  have h := Nat.mul_le_mul_right (2^n) (target_budget hn hT)
  rw [← pow_add] at h
  have ht := Nat.mul_le_mul_right n hh
  rw [← pow_two] at ht
  have h6 : n^2 ≤ n^6 := Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide)
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem work_budget (hn : 2^256 ≤ n) :
    1024*n^200 ≤ 2^(n/100000000) := by
  have hh := huge hn
  have h := Nat.mul_le_mul_left (2^10) (Nat.pow_le_pow_left (growth hn) 200)
  rw [← pow_mul, ← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem sampling_budget (hn : 2^256 ≤ n) (hg : (g-1)^2 < n) (hJ : J ≤ 2^(102*g))
    (hT : T ≤ 25*n^2) : 1024*(256*T*J^3) ≤ 2^(2*(n/100000000)) := by
  have hs := small_g hn hg
  have hh := huge hn
  rw [show 1024*(256*T*J^3)=256*(1024*T)*J^3 by ring]
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left (2^8) (target_budget hn hT))
    (Nat.pow_le_pow_left hJ 3)
  rw [← pow_mul, ← pow_add, ← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))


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
  have hu := mul_le_mul_of_nonneg_right (show lambda₂ ≤ 1 from lambda_lt_one.le)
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



#print axioms growth
#print axioms sparse_budget
#print axioms coverage_budget
#print axioms sampling_budget
#print axioms total_loss
end Stage51.Probability.LossBudget

namespace Stage51.Probability.RawBudget
open Stage51.Probability.LossBudget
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
  have hu := mul_le_mul_of_nonneg_right (show lambda₂ ≤ 1 from lambda_lt_one.le)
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
end Stage51.Probability.RawBudget
