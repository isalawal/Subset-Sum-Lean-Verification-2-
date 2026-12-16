import Rate50
namespace Stage50.Cost
open Finset Stage47 Stage48 Stage49.Frozen Stage49.Randomness Stage49.Physical
open SmallLayer.Cube
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
variable {n m k b B : ℕ}

theorem shifts_le (hm : m=487*n/1000) (hk : k=5981*m/2000000) :
    m.choose k * 2^k ≤ 2^(phi n) := by
  have hp : (1576660232:ℝ) * n ≤ 100000000000 * (phi n:ℝ) := by
    exact_mod_cast (by unfold phi; omega : 1576660232*n ≤ 100000000000 * phi n)
  have hh : (m.choose k : ℝ)*2^k ≤ 2^(phi n) := by
    apply (signed_shift_bound hm hk).trans
    rw [← exp_bits,unitWeight]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hp lambda_pos.le
    linarith only [h]
  exact_mod_cast hh

theorem side (hn : 2^256 ≤ n) (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (s : Side) (h1 : s.core.card = m) (h2 : s.other.card = m) (h3 : s.k = k)
    (h4 : s.tail.card ≤ half n - m)
    (M : ℕ) (hc : Frontier.support s.w s.core ≤ M) :
    s.cost ≤ M * n^4 * 2^(half n-m) * 2^(phi n) := by
  have ht : Frontier.support s.w s.tail ≤ 2^(half n-m) :=
    card_image_le.trans ((card_powerset _).trans_le (Nat.pow_le_pow_right (by decide) h4))
  have hl : n+1 ≤ n^2 := by have := huge hn; nlinarith
  have h5 : s.tail.card+1 ≤ n^2 := by unfold half at h4; omega
  have h6 : s.core.card+1 ≤ n^2 := by omega
  unfold Side.cost
  rw [h2,h3]
  apply (Nat.mul_le_mul (Nat.mul_le_mul hc h6)
    (Nat.mul_le_mul (Nat.mul_le_mul ht h5) (shifts_le hm hk))).trans_eq
  ring

theorem combine (hn : 2^256 ≤ n) (hm : m=487*n/1000)
    (hb : b < 2^(n/100000000)) {M q : ℕ} (hM : M ≤ 2^m) (hq : q*M ≤ 2*2^m)
    (z : Problem) (hl : z.ls.cost ≤ M*n^4*2^(half n-m)*2^(phi n))
    (hr : z.rs.cost ≤ M*n^4*2^(half n-m)*2^(phi n)) :
    q * factor (hlog n) (b+10*n) z ≤ n^12*(high n + pair n) := by
  let W := 2^(half n+phi n)
  have hh := huge hn
  have he : 2^m*2^(half n-m)*2^(phi n) = W := by
    rw [←pow_add, Nat.add_sub_of_le (by unfold half;omega),←pow_add]
  have lim : z.rs.cost ≤ n^4*W := by
    apply hr.trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM))).trans_eq
    rw [←he]; ring
  have bound (c : ℕ) (h : c ≤ M*n^4*2^(half n-m)*2^(phi n)) : q*c ≤ n^5*W := by
    apply (Nat.mul_le_mul_left q h).trans
    simp only [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq))).trans
    rw [←he]
    calc
      _ ≤ n*2^m*n^4*2^(half n-m)*2^(phi n) := by gcongr; omega
      _ = _ := by ring
  have hb' : 3*(b+10*n) ≤ n^3 * 2^(n/100000000) := by
    have hl : 3*(1+10*n) ≤ n^3 := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2 ≤ 3))
      nlinarith
    have he' : 1 ≤ 2^(n/100000000) := Nat.pow_pos (by decide)
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    nlinarith
  unfold factor
  rw [mul_add,mul_add (n^12)]
  apply Nat.add_le_add
  · rw [mul_left_comm q,mul_add q]
    apply (Nat.mul_le_mul_left _ (Nat.add_le_add (bound _ hl) (bound _ hr))).trans
    have hpow : 2*n^5 ≤ n^12 := by
      apply (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)).trans
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    rw [←two_mul,←mul_assoc 2]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hpow)).trans_eq
    unfold high W
    rw [Nat.add_assoc (hlog n),pow_add (2:ℕ) (hlog n)]
    ring
  · rw [←Nat.mul_assoc q,←Nat.mul_assoc q]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (bound _ hl) lim) hb').trans_eq
    have he' : pair n = W*W*2^(n/100000000) := by
      unfold W pair
      rw [←pow_add,←pow_add]
      congr 1
      omega
    rw [he']; ring

#print axioms shifts_le
#print axioms side
#print axioms combine
end Stage50.Cost
