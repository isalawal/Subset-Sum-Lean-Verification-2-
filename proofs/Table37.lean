import Hints37

namespace Stage47.N37
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Table0 : allB (tabCheck 37 ct st) 0 12 = true := by decide +kernel
theorem Table12 : allB (tabCheck 37 ct st) 12 12 = true := by decide +kernel
theorem Table24 : allB (tabCheck 37 ct st) 24 12 = true := by decide +kernel
theorem Table36 : allB (tabCheck 37 ct st) 36 1 = true := by decide +kernel
theorem TableAll : AtAll 37 (tabCheck 37 ct st) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Table0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Table12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Table24 i (by omega) (by omega)
  by_cases h36 : i < 37
  · exact allB_ok Table36 i (by omega) (by omega)
  omega
#print axioms TableAll
end Stage47.N37
