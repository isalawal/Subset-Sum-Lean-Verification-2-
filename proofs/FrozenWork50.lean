import Algebra50
namespace Stage50.Cost
open Finset Stage47 Stage48 Stage48.Reduction Stage49 Stage49.Frozen Stage49.Randomness
open Stage49.Physical Stage49.Sampling SmallLayer.Cube Stage50.Shared
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable {n m k b B : ℕ} {A : Physical.Mask} {c : Fin n → ℕ}

theorem charged (v : Fin n → ℕ) (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000))
    (hm : m=487*n/1000) (hk : k=5981*m/2000000)
    (ha : A ∈ exactLayer (2*m) m) (hB : B ≤ 24*n) :
    let z := base v m k A
    1024*(n+1)*(radix n B*(n+1)*(n^12*rounds z)*factor (hlog n) (b+10*n) z) ≤
      2^(hlog n)*(2*2^(llog n))*cut n := by
  intro z
  have eq : z.A.card = m := (mem_powersetCard.mp ha).2
  have eq' : z.coreB.card = m := (mem_powersetCard.mp (Frontier.opposite_mem _ ha)).2
  have hl : z.left.card ≤ half n-m := by
    simp only [z,base,instanceOf,Nat.card_Ico,half]
    omega
  have hr : z.right.card ≤ half n-m := by
    simp only [z,base,instanceOf,Nat.card_Ico,half]
    omega
  have hu (S : Physical.Mask) (hh : S.card = m) : Frontier.support z.w S ≤ 2^m :=
    card_image_le.trans_eq ((card_powerset S).trans (by rw [hh]))
  have hc : counts z ≤ 2^m := max_le (hu _ eq) (hu _ eq')
  have bound := combine hn hm hb hc (round_bounds z ha).2 z
    (side hn hm hk z.ls eq eq' rfl hl _ (le_max_left _ _))
    (side hn hm hk z.rs eq' eq rfl hr _ (le_max_right _ _))
  have hh := huge hn
  have h1 : n+1 ≤ n^2 := by nlinarith
  have h2 : radix n B ≤ n^3 := by
    unfold radix
    have h0 : n*B ≤ n*(24*n) := Nat.mul_le_mul_left _ hB
    nlinarith [Nat.mul_le_mul_right (n^2) (show 25 ≤ n by omega)]
  have h3 : 1024*(n+1)*(radix n B*(n+1))*n^12 ≤ n^20 := by
    apply (Nat.mul_le_mul_right (n^12) (Nat.mul_le_mul
      (Nat.mul_le_mul (show 1024 ≤ n by omega) h1) (Nat.mul_le_mul h2 h1))).trans_eq
    ring
  apply le_trans _ (absorb hn)
  calc
    _ = 1024*(n+1)*(radix n B*(n+1))*n^12*(rounds z * factor (hlog n) (b+10*n) z) := by ring
    _ ≤ n^20*(n^12*(high n + pair n)) := Nat.mul_le_mul h3 bound
    _ ≤ _ := by
      rw [←mul_assoc,←pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem work (hn : 2^256 ≤ n) (hb : b < 2^(n/100000000)) (hB : B ≤ 24*n)
    (hv : ∀ i, c i ≤ 2^b) {t : ℕ} (ht : t ≤ 2^b)
    (hm : m=487*n/1000) (hk : k=5981*m/2000000) (ha : A ∈ exactLayer (2*m) m)
    (d : Family c B m k) (u : Ties n B)
    (hτ : ∀ (p : ℕ) [NeZero p], p ∈ highPrimes (2^(hlog n)) →
      ∀ s x a, (d u A p).timeout s x a →
        overflow (n^12*rounds (base (encode c u) m k A)) (base (encode c u) m k A)
          (fun i => (target t i:ℤ)) (cut n) p a) :
    (Law.uniform _ (primaries hn)).ev (workAt hn d u A) ≤ 1/1024 :=
  prefix_work hn hB hv ht (by omega) ha d u (Nat.pow_pos (by decide))
    (charged _ hn hb hm hk ha hB) hτ

#print axioms charged
#print axioms work
end Stage50.Cost
