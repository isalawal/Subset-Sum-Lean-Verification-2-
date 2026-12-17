import ConcretePrefix51
import Mathlib.Tactic

/-! Concrete, input-uniform scalar fields for the existing MenuBounds.
No table callback, aggregate success hypothesis or new success interface.
The actual table size/positive denominator/rank caps still have to be
identified with the concrete Agent 2 history. -/
namespace Stage51.Probability.ConcretePrefix
open BigOSpeedrun.SubsetSum Stage49.Randomness
set_option maxHeartbeats 2000000

/-- The physical tie loop's least dyadic ceiling equals the exact plan
    modulus, not merely some power of two in a nearby interval. -/
theorem physical_tie_modulus51 {n N : Nat} (hn : 1≤n)
    (h : Stage49.Ties.Ceiling n N) : N=2^tieLog n := by
  obtain ⟨hlo,hhi,k,hk,hmin⟩ := h
  have hu := (tie_range hn).1
  have hk1 : k≤tieLog n := by
    by_contra! hbad
    exact (Nat.not_lt_of_ge hu) (hmin (tieLog n) hbad)
  have hk2 : tieLog n≤k := by
    by_contra! hbad
    have hkl : k≤(12*n-1).log2 := by unfold tieLog at hbad; omega
    have hpow := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hkl
    have hl := Nat.log2_self_le (n:=12*n-1) (by omega)
    rw [hk] at hlo
    omega
  rw [hk,show k=tieLog n by omega]

/-- The tie and cut menus are positive and fit the existing coupling
    budget M=2^(2*(n+b)). These are the exact MenuBounds fields. -/
theorem tie_cut_menu_room51 {n b : Nat} (hn : 2^256≤n) :
    0<2^tieLog n ∧
    2^wordLength n b % (2^tieLog n)≤2^(2*(n+b)) ∧
    2*Stage49.RAM.middle n≤2^(2*(n+b)) := by
  have hbig := LossBudget.huge hn
  have hN := LossBudget.growth hn
  have hb : 24*n≤2^n := by
    calc
      _ ≤ 32*2^(n/1000000000000) := Nat.mul_le_mul (by decide) hN
      _ = 2^(5+n/1000000000000) := by rw [pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hM : 2^n≤2^(2*(n+b)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0<2^tieLog n := Nat.pow_pos (by decide)
  refine ⟨hpos,?_,?_⟩
  · exact (Nat.mod_lt _ hpos).le.trans
      ((tie_range (by omega)).2.1.le.trans (hb.trans hM))
  · have hc : 2*Stage49.RAM.middle n≤n := by unfold Stage49.RAM.middle; omega
    exact hc.trans (Nat.lt_two_pow_self.le.trans hM)

/-- Primary and secondary word widths, and every accepted primary's
    positive residue modulus, without conditioning on successful leaves. -/
theorem prime_phase_menu_room51 {n b : Nat} (hn : 2^256≤n) :
    (primary n≤wordLength n b ∧ secondary n+1≤wordLength n b) ∧
    ∀ z, z<2^primary n → primeTest (primary n) z=true →
      0<candidate (primary n) z ∧
        2^wordLength n b % candidate (primary n) z≤2^(2*(n+b)) := by
  have hbig := LossBudget.huge hn
  have h := frozen_primes (by omega : 1024≤n)
  refine ⟨⟨by unfold wordLength; omega,by unfold wordLength; omega⟩,?_⟩
  intro z hz _
  have hp : 0<candidate (primary n) z := by unfold candidate; omega
  have hP : candidate (primary n) z≤2^(primary n+1) := by
    unfold candidate
    rw [pow_succ]
    omega
  have hM : 2^(primary n+1)≤2^(2*(n+b)) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hp,(Nat.mod_lt _ hp).le.trans (hP.trans hM)⟩

/-- The actual checksum activation denominator and positive rank menu
    use the old finite Schedule.activation_cap and rank_cap. No modulo
    condition is imposed on an empty menu. -/
theorem activation_menu_room51 {n b d : Nat} (hn : 2^256≤n)
    (hd : 0<d) (hsize : d≤64*10^10*2^28*n) :
    0<d ∧ 2^wordLength n b % d≤2^(2*(n+b)) := by
  have hbig := LossBudget.huge hn
  exact ⟨hd,(Nat.mod_lt _ hd).le.trans (hsize.trans
    ((activation_cap (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))))⟩

theorem positive_rank_menu_room51 {n b h l d : Nat}
    (hh : h≤2^listBits n) (hl : l≤2^listBits n) (hd : d≤h*l) :
    0<d → 2^wordLength n b % d≤2^(2*(n+b)) := by
  intro hp
  exact (Nat.mod_lt _ hp).le.trans (hd.trans ((rank_cap hh hl).trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

#print axioms physical_tie_modulus51
#print axioms tie_cut_menu_room51
#print axioms prime_phase_menu_room51
#print axioms activation_menu_room51
#print axioms positive_rank_menu_room51
end Stage51.Probability.ConcretePrefix
