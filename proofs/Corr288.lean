import Hints288
import Correlation
namespace Stage47.N288
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Corr0 : allB (corrCheck 288 rf sf rw sw c0 h0) 0 12 = true := by decide +kernel
theorem Corr12 : allB (corrCheck 288 rf sf rw sw c0 h0) 12 12 = true := by decide +kernel
theorem Corr24 : allB (corrCheck 288 rf sf rw sw c0 h0) 24 12 = true := by decide +kernel
theorem Corr36 : allB (corrCheck 288 rf sf rw sw c0 h0) 36 12 = true := by decide +kernel
theorem Corr48 : allB (corrCheck 288 rf sf rw sw c0 h0) 48 12 = true := by decide +kernel
theorem Corr60 : allB (corrCheck 288 rf sf rw sw c0 h0) 60 12 = true := by decide +kernel
theorem Corr72 : allB (corrCheck 288 rf sf rw sw c0 h0) 72 12 = true := by decide +kernel
theorem Corr84 : allB (corrCheck 288 rf sf rw sw c0 h0) 84 12 = true := by decide +kernel
theorem Corr96 : allB (corrCheck 288 rf sf rw sw c0 h0) 96 12 = true := by decide +kernel
theorem Corr108 : allB (corrCheck 288 rf sf rw sw c0 h0) 108 12 = true := by decide +kernel
theorem Corr120 : allB (corrCheck 288 rf sf rw sw c0 h0) 120 12 = true := by decide +kernel
theorem Corr132 : allB (corrCheck 288 rf sf rw sw c0 h0) 132 12 = true := by decide +kernel
theorem Corr144 : allB (corrCheck 288 rf sf rw sw c0 h0) 144 12 = true := by decide +kernel
theorem Corr156 : allB (corrCheck 288 rf sf rw sw c0 h0) 156 12 = true := by decide +kernel
theorem Corr168 : allB (corrCheck 288 rf sf rw sw c0 h0) 168 12 = true := by decide +kernel
theorem Corr180 : allB (corrCheck 288 rf sf rw sw c0 h0) 180 12 = true := by decide +kernel
theorem Corr192 : allB (corrCheck 288 rf sf rw sw c0 h0) 192 12 = true := by decide +kernel
theorem Corr204 : allB (corrCheck 288 rf sf rw sw c0 h0) 204 12 = true := by decide +kernel
theorem Corr216 : allB (corrCheck 288 rf sf rw sw c0 h0) 216 12 = true := by decide +kernel
theorem Corr228 : allB (corrCheck 288 rf sf rw sw c0 h0) 228 12 = true := by decide +kernel
theorem Corr240 : allB (corrCheck 288 rf sf rw sw c0 h0) 240 12 = true := by decide +kernel
theorem Corr252 : allB (corrCheck 288 rf sf rw sw c0 h0) 252 12 = true := by decide +kernel
theorem Corr264 : allB (corrCheck 288 rf sf rw sw c0 h0) 264 12 = true := by decide +kernel
theorem Corr276 : allB (corrCheck 288 rf sf rw sw c0 h0) 276 12 = true := by decide +kernel
theorem CorrAll : AtAll 288 (corrCheck 288 rf sf rw sw c0 h0) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Corr0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Corr12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Corr24 i (by omega) (by omega)
  by_cases h36 : i < 48
  · exact allB_ok Corr36 i (by omega) (by omega)
  by_cases h48 : i < 60
  · exact allB_ok Corr48 i (by omega) (by omega)
  by_cases h60 : i < 72
  · exact allB_ok Corr60 i (by omega) (by omega)
  by_cases h72 : i < 84
  · exact allB_ok Corr72 i (by omega) (by omega)
  by_cases h84 : i < 96
  · exact allB_ok Corr84 i (by omega) (by omega)
  by_cases h96 : i < 108
  · exact allB_ok Corr96 i (by omega) (by omega)
  by_cases h108 : i < 120
  · exact allB_ok Corr108 i (by omega) (by omega)
  by_cases h120 : i < 132
  · exact allB_ok Corr120 i (by omega) (by omega)
  by_cases h132 : i < 144
  · exact allB_ok Corr132 i (by omega) (by omega)
  by_cases h144 : i < 156
  · exact allB_ok Corr144 i (by omega) (by omega)
  by_cases h156 : i < 168
  · exact allB_ok Corr156 i (by omega) (by omega)
  by_cases h168 : i < 180
  · exact allB_ok Corr168 i (by omega) (by omega)
  by_cases h180 : i < 192
  · exact allB_ok Corr180 i (by omega) (by omega)
  by_cases h192 : i < 204
  · exact allB_ok Corr192 i (by omega) (by omega)
  by_cases h204 : i < 216
  · exact allB_ok Corr204 i (by omega) (by omega)
  by_cases h216 : i < 228
  · exact allB_ok Corr216 i (by omega) (by omega)
  by_cases h228 : i < 240
  · exact allB_ok Corr228 i (by omega) (by omega)
  by_cases h240 : i < 252
  · exact allB_ok Corr240 i (by omega) (by omega)
  by_cases h252 : i < 264
  · exact allB_ok Corr252 i (by omega) (by omega)
  by_cases h264 : i < 276
  · exact allB_ok Corr264 i (by omega) (by omega)
  by_cases h276 : i < 288
  · exact allB_ok Corr276 i (by omega) (by omega)
  omega
#print axioms CorrAll
end Stage47.N288
