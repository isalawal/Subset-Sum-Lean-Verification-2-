import Submission.BootstrapSimulation
namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 8000000

def fallbackL (n : Nat) : Nat := 2^(n/2)
def fallbackR (n : Nat) : Nat := 2^(n-n/2)
def fallbackBudget (n : Nat) : Nat := 10+21*n+44*(fallbackL n+fallbackR n)

/-- The exact existing written budget satisfies the official rational BigO
    inequality. A generous constant 39200 avoids a separate sharp ceil bound. -/
theorem fallback_budget_bigO : BigO fallbackBudget (1/2 : Rat) := by
  unfold BigO
  have hden : (1/2 : Rat).den = 2 := by decide +kernel
  have hnum : (1/2 : Rat).num.toNat = 1 := by decide +kernel
  rw [hden, hnum]
  refine ⟨39200, ?_⟩
  intro n hn
  have hhalf : n/2 ≤ n-n/2 := by omega
  have hL : fallbackL n ≤ fallbackR n := stage_pow_mono hhalf
  have hR : n-n/2 ≤ fallbackR n := stage_n_le_pow _
  have hp : 0 < fallbackR n := stage_pow_pos _
  have hnR : n ≤ 2*fallbackR n := by omega
  have hT : fallbackBudget n ≤ 140*fallbackR n := by unfold fallbackBudget; omega
  have hsq : fallbackR n * fallbackR n ≤ 2*2^n := by
    calc
      fallbackR n * fallbackR n = 2 ^ ((n-n/2)+(n-n/2)) := by
        unfold fallbackR
        rw [Nat.pow_add]
      _ ≤ 2 ^ (n+1) := stage_pow_mono (by omega)
      _ = 2*2^n := by rw [Nat.pow_succ, Nat.mul_comm]
  calc
    fallbackBudget n ^ 2 = fallbackBudget n * fallbackBudget n := by simp [Nat.pow_succ]
    _ ≤ (140*fallbackR n)*(140*fallbackR n) := Nat.mul_le_mul hT hT
    _ = (140*140)*(fallbackR n * fallbackR n) := by ac_rfl
    _ ≤ (140*140)*(2*2^n) := Nat.mul_le_mul_left _ hsq
    _ = ((140*140)*2)*2^n := (Nat.mul_assoc _ _ _).symm
    _ = 39200 * 2^(1*n) := by rw [Nat.one_mul] <;> rfl

/-- Exact unresolved prefix interface. This is a *definition*, not a proven
    property of the fallback. A proof must construct the actual machine state
    from the official input, with the bounded number of real instructions. -/
def PrefixCertificate {n : Nat} (x : Instance n)
    (ρ : Nat → BitVec (wordLength n x.bits)) : Prop :=
  ∃ (c A B : Nat) (a b : Nat → Nat) (m : Nat → BitVec (wordLength n x.bits)),
    c ≤ 7+21*n+32*(fallbackL n+fallbackR n) ∧
    drive fallback ρ c ⟨0,0,loadWords _ x.input⟩ = .running ⟨151,0,m⟩ ∧
    ScanLayout (wordLength n x.bits) a b (fallbackL n) (fallbackR n) x.t A B ∧
    increasingPrefix a (fallbackL n) ∧ increasingPrefix b (fallbackR n) ∧
    ScanRep m a b (fallbackL n) (fallbackR n) x.t A B 0 (fallbackR n) ∧
    (x.yes ↔ ∃ u v, u < fallbackL n ∧ v < fallbackR n ∧ a u+b v = x.t)

/-- Composes the verified scan with any *proved* prefix certificate. -/
theorem fallback_run_of_prefix {n : Nat} (x : Instance n)
    (ρ : Nat → BitVec (wordLength n x.bits)) (h : PrefixCertificate x ρ) :
    ∃ b : Bool, run fallback x ρ (fallbackBudget n) = some b ∧ (b = true ↔ x.yes) := by
  obtain ⟨c,A,B,a,b,m,hc,hd,hl,ha,hb,hr,he⟩ := h
  let q := 12*(fallbackL n+fallbackR n)+3
  obtain ⟨v,hv,hve⟩ := scan_ram_full ρ 0 a b (fallbackL n) (fallbackR n) x.t A B hl ha hb m hr
  have hrun : exec fallback ρ (c+q) 0 0 (loadWords _ x.input) = some v := by
    calc
      exec fallback ρ (c+q) 0 0 (loadWords _ x.input) =
          exec fallback ρ q 151 0 m := by
        have hsplit := exec_split fallback ρ c q ⟨0,0,loadWords _ x.input⟩
        rw [hd] at hsplit
        exact hsplit
      _ = some v := hv
  have hbound : c+q ≤ fallbackBudget n := by unfold q fallbackBudget; omega
  have hmore := exec_more_fuel fallback ρ (c+q) (fallbackBudget n-(c+q)) ⟨0,0,loadWords _ x.input⟩ v hrun
  rw [show c+q+(fallbackBudget n-(c+q)) = fallbackBudget n by omega] at hmore
  exact ⟨v,hmore,hve.trans he.symm⟩

/-- Conditional composition theorem, NOT the unconditional fallback result.
    No changes to trusted Correct, BigO, or SolvedInTime. -/
theorem fallback_solved_of_prefix
    (hp : ∀ (n : Nat) (x : Instance n), 2 ≤ n → ∀ ρ, PrefixCertificate x ρ) :
    SolvedInTime (1/2 : Rat) := by
  refine ⟨fallback, ?_, ?_⟩
  · intro n x hn
    obtain ⟨v,hv,he⟩ := fallback_run_of_prefix x (fun _ => 0) (hp n x hn _)
    apply correct_of_all_tapes fallback x (fallbackBudget n) v he
    intro ρ
    obtain ⟨b,hb,hbe⟩ := fallback_run_of_prefix x ρ (hp n x hn ρ)
    have hsame : b = v := by
      cases b with
      | false =>
        cases v with
        | false => rfl
        | true =>
          have hy : x.yes := he.mp rfl
          have hbad : false = true := hbe.mpr hy
          cases hbad
      | true =>
        cases v with
        | true => rfl
        | false =>
          have hy : x.yes := hbe.mp rfl
          have hbad : false = true := he.mpr hy
          cases hbad
    simpa [hsame] using hb
  · intro c
    refine ⟨fallbackBudget, fallback_budget_bigO, ?_⟩
    intro n x hn hbits ρ
    obtain ⟨v,hv,_⟩ := fallback_run_of_prefix x ρ (hp n x hn ρ)
    rw [hv] <;> rfl

#print axioms fallback_budget_bigO
#print axioms fallback_run_of_prefix
#print axioms fallback_solved_of_prefix
end SpeedrunDraft
