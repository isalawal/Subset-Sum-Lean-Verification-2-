import Hints288
import Inputs
namespace Stage47.N288
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000
theorem Inputr0 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 0 12 = true := by decide +kernel
theorem Inputr12 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 12 12 = true := by decide +kernel
theorem Inputr24 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 24 12 = true := by decide +kernel
theorem Inputr36 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 36 12 = true := by decide +kernel
theorem Inputr48 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 48 12 = true := by decide +kernel
theorem Inputr60 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 60 12 = true := by decide +kernel
theorem Inputr72 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 72 12 = true := by decide +kernel
theorem Inputr84 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 84 12 = true := by decide +kernel
theorem Inputr96 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 96 12 = true := by decide +kernel
theorem Inputr108 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 108 12 = true := by decide +kernel
theorem Inputr120 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 120 12 = true := by decide +kernel
theorem Inputr132 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 132 12 = true := by decide +kernel
theorem Inputr144 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 144 12 = true := by decide +kernel
theorem Inputr156 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 156 12 = true := by decide +kernel
theorem Inputr168 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 168 12 = true := by decide +kernel
theorem Inputr180 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 180 12 = true := by decide +kernel
theorem Inputr192 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 192 12 = true := by decide +kernel
theorem Inputr204 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 204 12 = true := by decide +kernel
theorem Inputr216 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 216 12 = true := by decide +kernel
theorem Inputr228 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 228 12 = true := by decide +kernel
theorem Inputr240 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 240 12 = true := by decide +kernel
theorem Inputr252 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 252 12 = true := by decide +kernel
theorem Inputr264 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 264 12 = true := by decide +kernel
theorem Inputr276 : allB (inputCheck rCoeffs 288 ct st rf rw rz) 276 12 = true := by decide +kernel
theorem InputrAll : AtAll 288 (inputCheck rCoeffs 288 ct st rf rw rz) := by
  intro i hi
  by_cases h0 : i < 12
  · exact allB_ok Inputr0 i (by omega) (by omega)
  by_cases h12 : i < 24
  · exact allB_ok Inputr12 i (by omega) (by omega)
  by_cases h24 : i < 36
  · exact allB_ok Inputr24 i (by omega) (by omega)
  by_cases h36 : i < 48
  · exact allB_ok Inputr36 i (by omega) (by omega)
  by_cases h48 : i < 60
  · exact allB_ok Inputr48 i (by omega) (by omega)
  by_cases h60 : i < 72
  · exact allB_ok Inputr60 i (by omega) (by omega)
  by_cases h72 : i < 84
  · exact allB_ok Inputr72 i (by omega) (by omega)
  by_cases h84 : i < 96
  · exact allB_ok Inputr84 i (by omega) (by omega)
  by_cases h96 : i < 108
  · exact allB_ok Inputr96 i (by omega) (by omega)
  by_cases h108 : i < 120
  · exact allB_ok Inputr108 i (by omega) (by omega)
  by_cases h120 : i < 132
  · exact allB_ok Inputr120 i (by omega) (by omega)
  by_cases h132 : i < 144
  · exact allB_ok Inputr132 i (by omega) (by omega)
  by_cases h144 : i < 156
  · exact allB_ok Inputr144 i (by omega) (by omega)
  by_cases h156 : i < 168
  · exact allB_ok Inputr156 i (by omega) (by omega)
  by_cases h168 : i < 180
  · exact allB_ok Inputr168 i (by omega) (by omega)
  by_cases h180 : i < 192
  · exact allB_ok Inputr180 i (by omega) (by omega)
  by_cases h192 : i < 204
  · exact allB_ok Inputr192 i (by omega) (by omega)
  by_cases h204 : i < 216
  · exact allB_ok Inputr204 i (by omega) (by omega)
  by_cases h216 : i < 228
  · exact allB_ok Inputr216 i (by omega) (by omega)
  by_cases h228 : i < 240
  · exact allB_ok Inputr228 i (by omega) (by omega)
  by_cases h240 : i < 252
  · exact allB_ok Inputr240 i (by omega) (by omega)
  by_cases h252 : i < 264
  · exact allB_ok Inputr252 i (by omega) (by omega)
  by_cases h264 : i < 276
  · exact allB_ok Inputr264 i (by omega) (by omega)
  by_cases h276 : i < 288
  · exact allB_ok Inputr276 i (by omega) (by omega)
  omega
#print axioms InputrAll
end Stage47.N288
