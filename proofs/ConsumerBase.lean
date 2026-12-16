import Specification
import Stage47.proof.Transfer
import Link
namespace Stage47.Spec

theorem haar :
    moment 0 false < 5159949155/10000000000 ∧ moment 0 true < 5159949155/10000000000 := by
  rw [moment_eq, moment_eq]
  exact continuous_actual

theorem uniform_large (P : ℕ) (h : 256 ≤ P) :
    moment P false < 5159949155/10000000000 ∧ moment P true < 5159949155/10000000000 := by
  have e : P = 0 ∨ 16 < P := by omega
  rw [moment_eq,moment_eq,← original_eq e,← original_eq e]
  exact large h

theorem fails35 :
    5159959155/10000000000 < moment 35 false ∧ 5159959155/10000000000 < moment 35 true := by
  rw [moment_eq,moment_eq]
  exact counter35

theorem passes36 :
    moment 36 false < 5159949155/10000000000 ∧ moment 36 true < 5159949155/10000000000 := by
  rw [moment_eq,moment_eq,← original_eq (by decide),← original_eq (by decide)]
  exact at36

theorem fails37 :
    moment 37 false < 5159949155/10000000000 ∧
    5159949155/10000000000 < moment 37 true ∧ moment 37 true < 5159959155/10000000000 := by
  rw [moment_eq,moment_eq]
  exact ⟨counter37.1,counter37.2.2,counter37.2.1⟩

theorem not_monotone_at_cutoff : moment 36 true < moment 37 true :=
  passes36.2.trans fails37.2.1

#check haar
#check uniform_large
#check fails35
#check passes36
#check fails37
#print axioms haar
#print axioms uniform_large
#print axioms fails35
#print axioms passes36
#print axioms fails37
#print axioms not_monotone_at_cutoff
end Stage47.Spec
