import Rates49

namespace Stage49.Randomness
open Stage47 Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {n g b m k T J P l : ℕ}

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

#print axioms sparse_budget
#print axioms coverage_budget
#print axioms sampling_budget
end Stage49.Randomness
