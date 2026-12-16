import Hints35
import Inputs
namespace Stage47.N35
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Inputr0 : allB (inputCheck rCoeffs 35 ct st rf rw rz) 0 12 = true := by decide +kernel
theorem Inputr12 : allB (inputCheck rCoeffs 35 ct st rf rw rz) 12 12 = true := by decide +kernel
theorem Inputr24 : allB (inputCheck rCoeffs 35 ct st rf rw rz) 24 11 = true := by decide +kernel
theorem InputrAll : AtAll 35 (inputCheck rCoeffs 35 ct st rf rw rz) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Inputr0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Inputr12 i (by omega) (by omega)
  by_cases h24 : i < 35
  · exact allB_ok Inputr24 i (by omega) (by omega)
  omega
#print axioms InputrAll
end Stage47.N35
