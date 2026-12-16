import Hints37
import Correlation
namespace Stage47.N37
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Corr0 : allB (corrCheck 37 rf sf rw sw c0 h0) 0 12 = true := by decide +kernel
theorem Corr12 : allB (corrCheck 37 rf sf rw sw c0 h0) 12 12 = true := by decide +kernel
theorem Corr24 : allB (corrCheck 37 rf sf rw sw c0 h0) 24 12 = true := by decide +kernel
theorem Corr36 : allB (corrCheck 37 rf sf rw sw c0 h0) 36 1 = true := by decide +kernel
theorem CorrAll : AtAll 37 (corrCheck 37 rf sf rw sw c0 h0) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Corr0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Corr12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Corr24 i (by omega) (by omega)
  by_cases h36 : i < 37
  · exact allB_ok Corr36 i (by omega) (by omega)
  omega
#print axioms CorrAll
end Stage47.N37
