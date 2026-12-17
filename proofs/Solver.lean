import Hybrid
import Stage49.ram.proof.Driver

namespace Stage49.Hybrid
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Link Stage49.Lock
open Stage49.Bounds Stage49.Word Stage49.Recovery
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : Nat}

/-- Full official correctness for the protected search on inputs whose target
is a valid bit index. Off the dimension and width guard all targets are exact. -/
theorem protected_correct (x : Instance n) (hn : 2 ≤ n) (ht : x.t < wordLength n x.bits) :
    Correct (program source) x := by
  apply Stage49.Machine.correct _ _ hn
  intro hg hy m hs _
  refine ⟨.stop true,0,0,1,1,Nat.zero_le _,Nat.zero_le _,by decide,by decide,?_,?_⟩
  · exact Stage48.Randomness.Law.stop true 0
  · intro ρ _
    exact found_oracle query ρ hs hy (fits n x.bits hg) (oracle ht)

/-- On every input the guarded solver either submits a verified mask or
returns false. Here the discriminator also protects every large target. -/
theorem exact (x : Instance n) (hn : 2 ≤ n) (ρ : Memory x) :
    ∃ v, run machine x ρ (limit n) = some v ∧ (v = true ↔ x.yes) := by
  by_cases h : small x
  · obtain ⟨m,hs,_,e⟩ := probe_run x hn h ρ
    refine ⟨_,enough (charges n).1 e,accepted,?_⟩
    intro hy
    exact Stage49.Machine.found _ _ _ _ (found_oracle query ρ hs hy (fits n x.bits h.1) (oracle h.2))
  obtain ⟨v,e,hv⟩ := fallback_exact x hn h ρ
  exact ⟨v,enough (charges n).2 e,hv⟩

theorem correct_machine (x : Instance n) (hn : 2 ≤ n) : Correct machine x := by
  classical
  apply correct_of_all_tapes _ _ (limit n) (decide x.yes) (by simp)
  intro ρ
  obtain ⟨v,e,hv⟩ := exact x hn ρ
  rw [e]
  exact congrArg some (Bool.eq_iff_iff.mpr (hv.trans decide_eq_true_iff.symm))

/-- A single finite list for all widths and all n. The general large-target
route uses the exact half-sum algorithm, so the unconditional rate is 1/2. -/
theorem hybrid_solved : SolvedInTime ((1:Rat)/2) := by
  refine ⟨machine,fun _ x hn => correct_machine x hn,?_⟩
  intro _
  refine ⟨limit,half,?_⟩
  intro n x hn _ ρ
  obtain ⟨v,h,_⟩ := exact x hn ρ
  rw [h]; rfl

#print axioms protected_correct
#print axioms exact
#print axioms correct_machine
#print axioms hybrid_solved
end Stage49.Hybrid
