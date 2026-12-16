import Hints36
import Inputs
namespace Stage47.N36
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Inputs0 : allB (inputCheck sCoeffs 36 ct st sf sw sz) 0 12 = true := by decide +kernel
theorem Inputs12 : allB (inputCheck sCoeffs 36 ct st sf sw sz) 12 12 = true := by decide +kernel
theorem Inputs24 : allB (inputCheck sCoeffs 36 ct st sf sw sz) 24 12 = true := by decide +kernel
theorem InputsAll : AtAll 36 (inputCheck sCoeffs 36 ct st sf sw sz) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Inputs0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Inputs12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Inputs24 i (by omega) (by omega)
  omega
#print axioms InputsAll
end Stage47.N36
