import Hints288

namespace Stage47.N288
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Table0 : allB (tabCheck 288 ct st) 0 12 = true := by decide +kernel
theorem Table12 : allB (tabCheck 288 ct st) 12 12 = true := by decide +kernel
theorem Table24 : allB (tabCheck 288 ct st) 24 12 = true := by decide +kernel
theorem Table36 : allB (tabCheck 288 ct st) 36 12 = true := by decide +kernel
theorem Table48 : allB (tabCheck 288 ct st) 48 12 = true := by decide +kernel
theorem Table60 : allB (tabCheck 288 ct st) 60 12 = true := by decide +kernel
theorem Table72 : allB (tabCheck 288 ct st) 72 12 = true := by decide +kernel
theorem Table84 : allB (tabCheck 288 ct st) 84 12 = true := by decide +kernel
theorem Table96 : allB (tabCheck 288 ct st) 96 12 = true := by decide +kernel
theorem Table108 : allB (tabCheck 288 ct st) 108 12 = true := by decide +kernel
theorem Table120 : allB (tabCheck 288 ct st) 120 12 = true := by decide +kernel
theorem Table132 : allB (tabCheck 288 ct st) 132 12 = true := by decide +kernel
theorem Table144 : allB (tabCheck 288 ct st) 144 12 = true := by decide +kernel
theorem Table156 : allB (tabCheck 288 ct st) 156 12 = true := by decide +kernel
theorem Table168 : allB (tabCheck 288 ct st) 168 12 = true := by decide +kernel
theorem Table180 : allB (tabCheck 288 ct st) 180 12 = true := by decide +kernel
theorem Table192 : allB (tabCheck 288 ct st) 192 12 = true := by decide +kernel
theorem Table204 : allB (tabCheck 288 ct st) 204 12 = true := by decide +kernel
theorem Table216 : allB (tabCheck 288 ct st) 216 12 = true := by decide +kernel
theorem Table228 : allB (tabCheck 288 ct st) 228 12 = true := by decide +kernel
theorem Table240 : allB (tabCheck 288 ct st) 240 12 = true := by decide +kernel
theorem Table252 : allB (tabCheck 288 ct st) 252 12 = true := by decide +kernel
theorem Table264 : allB (tabCheck 288 ct st) 264 12 = true := by decide +kernel
theorem Table276 : allB (tabCheck 288 ct st) 276 12 = true := by decide +kernel
theorem TableAll : AtAll 288 (tabCheck 288 ct st) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Table0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Table12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Table24 i (by omega) (by omega)
  by_cases h36 : i < 48
  · exact allB_ok Table36 i (by omega) (by omega)
  by_cases h48 : i < 60
  · exact allB_ok Table48 i (by omega) (by omega)
  by_cases h60 : i < 72
  · exact allB_ok Table60 i (by omega) (by omega)
  by_cases h72 : i < 84
  · exact allB_ok Table72 i (by omega) (by omega)
  by_cases h84 : i < 96
  · exact allB_ok Table84 i (by omega) (by omega)
  by_cases h96 : i < 108
  · exact allB_ok Table96 i (by omega) (by omega)
  by_cases h108 : i < 120
  · exact allB_ok Table108 i (by omega) (by omega)
  by_cases h120 : i < 132
  · exact allB_ok Table120 i (by omega) (by omega)
  by_cases h132 : i < 144
  · exact allB_ok Table132 i (by omega) (by omega)
  by_cases h144 : i < 156
  · exact allB_ok Table144 i (by omega) (by omega)
  by_cases h156 : i < 168
  · exact allB_ok Table156 i (by omega) (by omega)
  by_cases h168 : i < 180
  · exact allB_ok Table168 i (by omega) (by omega)
  by_cases h180 : i < 192
  · exact allB_ok Table180 i (by omega) (by omega)
  by_cases h192 : i < 204
  · exact allB_ok Table192 i (by omega) (by omega)
  by_cases h204 : i < 216
  · exact allB_ok Table204 i (by omega) (by omega)
  by_cases h216 : i < 228
  · exact allB_ok Table216 i (by omega) (by omega)
  by_cases h228 : i < 240
  · exact allB_ok Table228 i (by omega) (by omega)
  by_cases h240 : i < 252
  · exact allB_ok Table240 i (by omega) (by omega)
  by_cases h252 : i < 264
  · exact allB_ok Table252 i (by omega) (by omega)
  by_cases h264 : i < 276
  · exact allB_ok Table264 i (by omega) (by omega)
  by_cases h276 : i < 288
  · exact allB_ok Table276 i (by omega) (by omega)
  omega
#print axioms TableAll
end Stage47.N288
