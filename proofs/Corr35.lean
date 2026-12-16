import Hints35
import Correlation
namespace Stage47.N35
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Corr0 : allB (corrCheck 35 rf sf rw sw c0 h0) 0 12 = true := by decide +kernel
theorem Corr12 : allB (corrCheck 35 rf sf rw sw c0 h0) 12 12 = true := by decide +kernel
theorem Corr24 : allB (corrCheck 35 rf sf rw sw c0 h0) 24 11 = true := by decide +kernel
theorem CorrAll : AtAll 35 (corrCheck 35 rf sf rw sw c0 h0) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Corr0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Corr12 i (by omega) (by omega)
  by_cases h24 : i < 35
  · exact allB_ok Corr24 i (by omega) (by omega)
  omega
#print axioms CorrAll
end Stage47.N35
