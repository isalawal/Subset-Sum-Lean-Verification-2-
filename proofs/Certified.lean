import Finish
import Inputr288
import Inputs288
import Output288
import Table288
import Corr288
import Inputr35
import Inputs35
import Output35
import Table35
import Corr35
import Inputr36
import Inputs36
import Output36
import Table36
import Corr36
import Inputr37
import Inputs37
import Output37
import Table37
import Corr37

namespace Stage47
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open N288 in
theorem uniform_moments {P : ℕ} (hp : Large P) :
    logMoment P false < rhoC ∧ logMoment P true < rhoC := by
  have t : Verified (24*12) ct st c0 h0 largeError Kbound :=
    verify (by decide) TableAll InputrAll InputsAll CorrAll normalizers (by decide +kernel)
  have e : Case P (24*12) largeError := Or.inl ⟨hp,rfl,rfl⟩
  have u := t.grouped e predicted false allOut
  have v := t.grouped e predicted true allOut
  exact ⟨upper_log u ρc_ok N288.compare.1 N288.compare.2.2.1,
    upper_log v ρc_ok N288.compare.2.1 N288.compare.2.2.2⟩

theorem continuous : logMoment 0 false < rhoC ∧ logMoment 0 true < rhoC :=
  uniform_moments (Or.inl rfl)
theorem large {P : ℕ} (hp : 256 ≤ P) :
    logMoment P false < rhoC ∧ logMoment P true < rhoC := uniform_moments (Or.inr hp)

open N35 in
theorem at35 : rhoF < logMoment 35 false ∧ rhoF < logMoment 35 true := by
  have t : Verified 35 ct st c0 h0 0 kb :=
    verify (by decide) TableAll InputrAll InputsAll CorrAll normCheck (by decide +kernel)
  have u := t.direct (by decide) false
  have v := t.direct (by decide) true
  have a := N35.compare
  exact ⟨lower_log u ρf_ok a.1,lower_log v ρf_ok a.2⟩

open N36 in
theorem at36 : logMoment 36 false < rhoC ∧ logMoment 36 true < rhoC := by
  have t : Verified 36 ct st c0 h0 0 kb :=
    verify (by decide) TableAll InputrAll InputsAll CorrAll normCheck (by decide +kernel)
  have u := t.direct (by decide) false
  have v := t.direct (by decide) true
  have a := N36.compare
  exact ⟨upper_log u ρc_ok a.1 a.2.2.1,upper_log v ρc_ok a.2.1 a.2.2.2⟩

open N37 in
theorem at37 : logMoment 37 false < rhoC ∧ logMoment 37 true < rhoF ∧ rhoC < logMoment 37 true := by
  have t : Verified 37 ct st c0 h0 0 kb :=
    verify (by decide) TableAll InputrAll InputsAll CorrAll normCheck (by decide +kernel)
  have u := t.direct (by decide) false
  have v := t.direct (by decide) true
  have a := N37.compare
  exact ⟨upper_log u ρc_ok a.1 a.2.2.1,upper_log v ρf_ok a.2.1 a.2.2.2.1,lower_log v ρc_ok a.2.2.2.2⟩

#print axioms continuous
#print axioms large
#print axioms at35
#print axioms at36
#print axioms at37
end Stage47
