import Original
import Certified
import Sweep
namespace Stage47

theorem continuous_actual :
    actual 0 false < rhoC ∧ actual 0 true < rhoC := by
  rw [← original_eq (Or.inl rfl),← original_eq (Or.inl rfl)]
  exact continuous

theorem counter35 : rhoF < actual 35 false ∧ rhoF < actual 35 true := by
  rw [← original_eq (by decide),← original_eq (by decide)]
  exact at35
theorem counter37 : actual 37 false < rhoC ∧ actual 37 true < rhoF ∧ rhoC < actual 37 true := by
  rw [← original_eq (by decide),← original_eq (by decide)]
  exact at37

def From (start : ℕ) (bound : ℝ) :=
  ∀ P : ℕ, start ≤ P → actual P false < bound ∧ actual P true < bound

/-- One closed range of small exact checks, used to join independently
    compiled groups. The final theorem consumes every group. -/
def Span (lo hi : ℕ) := ∀ n, lo ≤ n → n < hi → Good n
theorem append {l m h : ℕ} (left : Span l m) (right : Span m h) : Span l h := by
  intro i h₁ h₂
  rcases lt_or_ge i m with u|u
  · exact left i h₁ u
  · exact right i u h₂
theorem cons {l h : ℕ} (first : Good l) (rest : Span (l+1) h) : Span l h := by
  intro i h₁ h₂
  by_cases e : l = i
  · exact e ▸ first
  · exact rest i (by omega) h₂
theorem empty (n : ℕ) : Span n n := fun _ a b => False.elim (not_lt_of_ge a b)
theorem uniformC (sweep : Span 38 256) : From 38 rhoC := by
  intro P hp
  have h : P = 0 ∨ 16 < P := by omega
  rw [← original_eq h,← original_eq h]
  rcases lt_or_ge P 256 with i|i
  · exact sweep P hp i
  exact large i
theorem uniformF (h : From 38 rhoC) : From 36 rhoF := by
  intro P hp
  rcases eq_or_lt_of_le hp with rfl|hp
  · rw [← original_eq (by decide),← original_eq (by decide)]
    exact ⟨at36.1.trans rho_lt,at36.2.trans rho_lt⟩
  by_cases e : P = 37
  · subst P
    exact ⟨counter37.1.trans rho_lt,counter37.2.1⟩
  obtain ⟨a,b⟩ := h P (by omega)
  exact ⟨a.trans rho_lt,b.trans rho_lt⟩
#print axioms continuous_actual
#print axioms counter35
#print axioms counter37
end Stage47
