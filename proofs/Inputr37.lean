import Hints37
import Inputs
namespace Stage47.N37
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Inputr0 : allB (inputCheck rCoeffs 37 ct st rf rw rz) 0 12 = true := by decide +kernel
theorem Inputr12 : allB (inputCheck rCoeffs 37 ct st rf rw rz) 12 12 = true := by decide +kernel
theorem Inputr24 : allB (inputCheck rCoeffs 37 ct st rf rw rz) 24 12 = true := by decide +kernel
theorem Inputr36 : allB (inputCheck rCoeffs 37 ct st rf rw rz) 36 1 = true := by decide +kernel
theorem InputrAll : AtAll 37 (inputCheck rCoeffs 37 ct st rf rw rz) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Inputr0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Inputr12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Inputr24 i (by omega) (by omega)
  by_cases h36 : i < 37
  · exact allB_ok Inputr36 i (by omega) (by omega)
  omega
#print axioms InputrAll
end Stage47.N37
